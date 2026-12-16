import LeanChecker.Replay
import Lean.Compiler.IR.CompilerM

/- Supplementary replay for Lean 4.28.0. The stock checker drops the current
   module's executable IR. Reattach exactly that IR for native decisions.
   Start the kernel with only the imports of the module under test.
   No proof or new declaration is installed by the IR extension. -/
open Lean

def modules : List Name :=
  [`Period43.Basics,`Period43.Energy,`Period43.Spectrum,`Period43.Symmetry,
   `Period43.Projection,`Period43.Census,`Period43.Reduction,`Period43.Verified,
   `Period43.Affine,`Period43]

def verifyModule (full : Environment) (name : Name) : IO Unit := do
  let some i := full.getModuleIdx? name | throw (IO.userError s!"missing {name}")
  let md := full.header.moduleData[i]!
  let mut base ← importModules md.imports {}
  if (base.getModuleIdx? name).isSome then
    throw (IO.userError s!"unexpected self import {name}")
  let rows := IR.declMapExt.getModuleEntries full i
  for d in rows do
    base := IR.declMapExt.addEntry base d
  let mut cs := {}
  let mut nthm := 0
  let mut recs := 0
  for ci in md.constants do
    -- Lean emits unsafe executable helpers for structural recursion.
    -- They are not proof declarations and LeanChecker excludes them.
    if (ci.isUnsafe || ci.isPartial) && (ci.name matches .str _ "_unsafe_rec") then
      IO.println s!"compiler helper outside kernel replay: {ci.name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
      recs := recs+1
      continue
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"unexpected unsafe or partial declaration {ci.name}")
    if ci matches .axiomInfo _ then
      throw (IO.userError s!"unexpected axiom {ci.name}")
    if ci matches .thmInfo _ then nthm := nthm+1
    cs := cs.insert ci.name ci
  IO.println s!"{name} declarations={md.constants.size-recs} theorems={nthm} IR={rows.size}"
  (← IO.getStdout).flush
  let checked ← base.replay' cs
  for ci in md.constants do
    if ci.isUnsafe || ci.isPartial then continue
    if (checked.toKernelEnv.find? ci.name).isNone then
      throw (IO.userError s!"missing after replay {ci.name}")
  IO.println s!"PASS {name}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `Period43}] {}
  for name in (if args.isEmpty then modules else args.map String.toName) do
    verifyModule full name
