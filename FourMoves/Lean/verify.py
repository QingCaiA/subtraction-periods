"""Rebuild all mathematical modules in an empty directory, audit names, then replay in a new kernel."""
from __future__ import annotations
import argparse, datetime, hashlib, json, os, pathlib, platform, re, shutil, subprocess, sys, tempfile, time

Path = pathlib.Path
ROOT = Path(__file__).resolve().parent
ORDER = "Game Cells Opening Gaps Edges Rows Pattern Rigidity Onsets Boundary Main".split()
AUX = ["Audit", "Replay"]
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}

def sha(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda:f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()

def check(ok, why):
    if not ok:
        raise RuntimeError(why)

def save(p, data):
    p.write_bytes((json.dumps(data, ensure_ascii=False, indent=2)+"\n").encode())

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def audit_names(report, expected):
    rx = r"^'(FourMoves\.[^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
    rows = re.findall(rx, report, re.M)
    found = {n:sorted({x.strip() for x in ax.split(",") if x.strip()}) for n, ax in rows}
    check(set(found) == set(expected) and len(rows) == len(expected), "incomplete axiom report")
    for name, deps in found.items():
        check(set(deps) <= PERMITTED, f"forbidden dependency for {name}")
    return found

def run():
    a=argparse.ArgumentParser()
    a.add_argument("--lean", default=shutil.which("lean"))
    a.add_argument("--work", type=Path, help="scratch parent, defaults to system temporary directory")
    a.add_argument("--logs", type=Path, required=True, help="a NEW directory for records")
    args=a.parse_args()
    if not args.lean:
        a.error("provide --lean with the path to the Lean 4.19.0 executable")
    exe=Path(args.lean).resolve(strict=True)
    logs=args.logs.resolve()
    logs.mkdir(parents=True, exist_ok=False)
    lock=json.loads((ROOT/"lock.json").read_bytes())
    check({p.name for p in ROOT.glob("*.lean")} == {m+".lean" for m in ORDER+AUX}, "source set")
    for rel,digest in lock["source"].items():
        check(sha(ROOT/rel) == digest, f"input changed: {rel}")
    notes={"start":stamp(), "host":platform.system(), "python":platform.python_version(),
           "lock_sha256":sha(ROOT/"lock.json"), "order":ORDER, "status":"INCOMPLETE",
           "flags":["-j1","-t0","-DwarningAsError=true"], "commands":[], "olean":{}}
    def flush():save(logs/"commands.json",notes)
    flush()
    if args.work: args.work.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="four-periods-",dir=args.work) as temp:
        cwd=Path(temp).resolve()
        check(not list(cwd.iterdir()),"expected empty build root")
        env=os.environ.copy()
        for k in list(env):
            if k.startswith("LEAN_") or k in ("LEAN_PATH","LEAN_SRC_PATH"):
                del env[k]
        env.update(LEAN_PATH=str(cwd), LEAN_NUM_THREADS="1", PATH=str(exe.parent)+os.pathsep+env["PATH"])
        def invoke(tag, *argv):
            t=time.monotonic()
            p=subprocess.run([str(exe),*argv], cwd=cwd,env=env,stdin=subprocess.DEVNULL,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=False)
            s=p.stdout.decode("utf8","replace").replace("\r\n","\n")
            entry={"argv":["lean", *argv],"exit":p.returncode,"seconds":round(time.monotonic()-t,3)}
            notes["commands"].append(entry)
            entry["stdout_bytes"]=len(p.stdout)
            if tag != "prefix" and s:
                (logs/(tag+".txt")).write_bytes(s.encode())
            flush()
            print(tag,p.returncode,entry["seconds"],flush=True)
            check(p.returncode==0,f"{tag}: {s[-900:]}")
            return s
        version=invoke("version","--version").strip()
        rev=invoke("revision","--githash").strip()
        prefix=Path(invoke("prefix","--print-prefix").strip())
        check(rev == lock["revision"] and "version 4.19.0," in version, "toolchain version")
        notes["version"]=version
        notes["same_host_version"]=version==lock["version"]
        notes["binary_sha256"]=sha(exe)
        # Identical Windows toolchain required for the recorded binary hashes.
        # Other official OS builds report differences and still run the kernel.
        diff=[]
        for rel,digest in lock["toolchain"].items():
            f=prefix/rel
            if not f.is_file() or sha(f)!=digest:diff.append(rel)
        notes["external_differences"]=diff
        flush()
        if notes["same_host_version"]:
            check(not diff, "toolchain input mismatch "+str(diff[:3]))
        else:
            print("Different platform. External binary identity is not claimed.",flush=True)
        names=[]
        scan=[]
        for i,m in enumerate(ORDER+AUX):
            path=ROOT/(m+".lean")
            s=path.read_text(encoding="utf8")
            check(not re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by|extern|run_tac|run_cmd|set_option\s+debug\.skipKernelTC)\b|^\s*(?:private\s+)?(?:axiom|constant|opaque)\s",s,re.M),"source scan: "+m)
            parents=re.findall(r"^import (\S+)$",s,re.M)
            expected={"Replay":["Lean.Replay","Lean.Util.CollectAxioms"],"Audit":["Main"],"Game":["Std"]}
            check(parents==(expected[m] if m in expected else [ORDER[i-1]]), "imports "+m)
            scan.append({"module":m,"imports":parents,"blocked_tokens":0})
            if m in ORDER:
                names+=["FourMoves."+x for x in re.findall(r"^(?:abbrev|theorem|def|instance) ([^\s({]+)",s,re.M)]
            shutil.copyfile(path,cwd/path.name)
            check(sha(cwd/path.name)==lock["source"][path.name], "copy mismatch")
        save(logs/"scan.json",scan)
        check(not list(cwd.glob("*.olean")), "unexpected precompiled project module")
        for m in ORDER:
            invoke("build-"+m,*notes["flags"],"-o",m+".olean",m+".lean")
            notes["olean"][m]=sha(cwd/(m+".olean"))
        audit=invoke("audit",*notes["flags"],"Audit.lean")
        deps=audit_names(audit,names)
        save(logs/"axioms.json",deps)
        check("theorem FourMoves.joint :" in audit,"missing root theorem")
        notes["named_declarations"]=len(deps)
        stream=invoke("replay",*notes["flags"],"--run","Replay.lean")
        check(re.findall(r"^replayed (\S+) ",stream,re.M)==ORDER,"incomplete kernel replay")
        check(re.findall(r"^base-module (\S+)",stream,re.M)==lock["base_modules"],"base import closure changed")
        summary=re.search(r"^PASS replayed=(\d+) theorems=(\d+) skipped=(\d+)$",stream,re.M)
        check(summary,"missing replay summary")
        notes["replayed"],notes["theorem_objects"],notes["compiler_only"]=map(int,summary.groups())
        for m in ORDER:
            check(sha(cwd/(m+".olean"))==notes["olean"][m],"artifact modified")
        for rel,digest in lock["source"].items():
            check(sha(ROOT/rel)==digest, "changed source during build")
        notes.update(status="PASS",end=stamp())
        flush()
        print(summary.group(0), "named=", len(deps),flush=True)
if __name__=="__main__":
    run()
