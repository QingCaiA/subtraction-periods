// Node.js standard library only. Verify just the checked-in sources in a new directory.
import { createHash } from 'node:crypto'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, readdirSync } from 'node:fs'
import { join, dirname } from 'node:path'
import { fileURLToPath } from 'node:url'
import { tmpdir } from 'node:os'

const root = dirname(fileURLToPath(import.meta.url))
const cwd = mkdtempSync(join(tmpdir(), 'subtraction-proof-'))
mkdirSync(join(cwd, 'Subtraction'))
const env = { ...process.env, LEAN_NUM_THREADS: '3' }
delete env.LEAN_PATH
delete env.LEAN_SRC_PATH
const log = []
function emit(line) {
  log.push(line)
  console.log(line)
}
function run(bin, ...args) {
  emit('$ ' + [bin, ...args].join(' '))
  const r = spawnSync(bin, args, {cwd, env, encoding:'utf8', maxBuffer: 8*1024*1024})
  if (r.error) throw r.error
  const out = (r.stdout + r.stderr).replaceAll('\r', '').trimEnd()
  emit(out)
  if (r.status !== 0) throw new Error(bin + ' failed with status ' + r.status)
  emit('exit 0')
  return out
}

const src = ['Subtraction.lean', ...readdirSync(join(root,'Subtraction')).filter(a=>a.endsWith('.lean')).sort().map(a=>'Subtraction/'+a)]
const names = new Set()
const reports = new Set()
emit('Finite subtraction games | clean source build, axiom audit and Lean kernel replay')
emit('Platform ' + process.platform + ' ' + process.arch + ' | Node.js ' + process.version)
emit('SHA-256 with LF line endings')
for (const file of ['lean-toolchain','lakefile.toml','lake-manifest.json',...src,'Audit.lean','verify.mjs']) {
  const txt = readFileSync(join(root,file),'utf8').replaceAll('\r\n','\n')
  emit(createHash('sha256').update(txt).digest('hex') + '  ' + file)
  writeFileSync(join(cwd,file), txt)
  if (!file.endsWith('.lean')) continue
  if (/\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|ofReduceBool|ofReduceNat|run_tac|run_elab|noncomputable)\b/.test(txt))
    throw new Error('Forbidden token in ' + file)
  // All public theorems in this project use the plain theorem command.
  const ns = []
  for (const line of txt.split('\n')) {
    const m = line.match(/^(namespace|theorem|end) (\S+)/)
    if (m && m[1]==='namespace') ns.push(m[2])
    if (m && m[1]==='theorem') names.add([...ns,m[2]].join('.'))
    if (m && m[1]==='end' && ns.at(-1)===m[2]) ns.pop()
    if (/^#print axioms /.test(line)) reports.add(line.slice(14))
  }
}
if (!names.size || names.size !== reports.size || [...names].some(a=>!reports.has(a)))
  throw new Error('Audit.lean coverage mismatch')
if (!run('lean','--version').includes('version 4.36.0,')) throw new Error('Requires Lean 4.36.0')
run('lake','--version')
run('lake','build')
const audit = run('lake','env','lean','-DwarningAsError=true','Audit.lean')
const allowed = new Set(['propext','Classical.choice','Quot.sound'])
const union = new Set()
const seen = new Set()
for (const m of audit.matchAll(/'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)/g)) {
  seen.add(m[1])
  for (const ax of (m[2] || '').split(',').map(a=>a.trim()).filter(Boolean)) {
    if (!allowed.has(ax)) throw new Error('Unexpected axiom ' + ax)
    union.add(ax)
  }
}
for (const name of names) if (!seen.has(name)) throw new Error('Missing axiom report ' + name)
// --fresh checks the root and its entire import closure in an initially
// empty kernel environment. Avoid the parallel prefix mode on Windows.
const replay = run('lake','env','leanchecker','--fresh','-v','Subtraction')
if (!replay.split('\n').includes('replaying Subtraction with --fresh')) throw new Error('Missing replay')
emit('PASS | ' + names.size + ' public theorems audited | ' + src.length + ' project modules | fresh kernel replay of import closure | ' + [...union].sort().join(', '))
if (process.argv.includes('--record')) writeFileSync(join(root,'verification.txt'), log.join('\n')+'\n')
