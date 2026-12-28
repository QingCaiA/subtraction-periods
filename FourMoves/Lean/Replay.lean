import Lean.Replay
import Lean.Util.CollectAxioms

/- Standalone verifier. It imports the toolchain's Std only into the base
   environment. The project is read as data and rechecked by the kernel. -/
open Lean

def units : List Name :=
  [`Game, `Cells, `Opening, `Gaps, `Edges, `Rows, `Pattern, `Rigidity, `Onsets, `Boundary, `Main]

def allowed (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut env ← importModules #[{module := `Std}] {} 0
  IO.println s!"Base Std | {env.header.moduleNames.size} modules"
  for m in env.header.moduleNames do
    IO.println s!"base-module {m}"
  let mut total := 0
  let mut theoremCount := 0
  let mut skipped := 0
  for m in units do
    let (data, _) ← readModuleData (← findOLean m)
    let mut bank : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if let .axiomInfo _ := c then
        throw (IO.userError s!"local axiom {c.name}")
      if c.isUnsafe || c.isPartial then
        IO.println s!"compiler-skip {m} {c.name}"
        if c.isTheorem || c.isPartial ||
           !(c.name.toString.endsWith "._cstage1" || c.name.toString.endsWith "._cstage2") then
          throw (IO.userError s!"non-kernel project declaration {c.name}")
        skipped := skipped + 1
      else
        if env.contains c.name then
          throw (IO.userError s!"duplicate declaration {c.name}")
        bank := bank.insert c.name c
    env ← Environment.replay bank env
    total := total + bank.size
    IO.println s!"replayed {m} {bank.size} of {data.constants.size}"
    let mut state : CollectAxioms.State := {}
    for (n,c) in bank.toList do
      unless env.contains n do throw (IO.userError s!"missing {n}")
      if c.isTheorem then theoremCount := theoremCount + 1
      let (_,st) := ((CollectAxioms.collect n).run env).run state
      state := st
    for a in state.axioms do
      unless allowed a do throw (IO.userError s!"disallowed {m} {a}")
    IO.println s!"dependencies {m} {state.axioms}"
  for n in [`FourMoves.joint, `FourMoves.family, `FourMoves.everyMultiplier,
      `FourMoves.identifies, `FourMoves.edgeA, `FourMoves.edgeB, `FourMoves.word_sg,
      `FourMoves.loss_spectrum, `FourMoves.sg_spectrum, `FourMoves.boundary,
      `FourMoves.three] do
    unless (env.find? n).any (·.isTheorem) do throw (IO.userError s!"missing theorem {n}")
  IO.println s!"PASS replayed={total} theorems={theoremCount} skipped={skipped}"
