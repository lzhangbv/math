import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

/-- Walk the actual type and proof expressions. Reject extra axioms, unsafe
declarations and placeholders, then recheck the dependency closure starting
with a fresh kernel environment. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod :: targets := args | throw <| IO.userError "Supply a module and theorem names"
  if targets.isEmpty then throw <| IO.userError "Empty theorem list"
  let env ← Lean.importModules #[{module := mod.toName}] {}
  let mut todo := targets.map String.toName
  let mut checked : Std.HashMap Name ConstantInfo := {}
  let mut axs : NameSet := {}
  let mut thms := 0
  while let n :: rem := todo do
    todo := rem
    if checked.contains n then continue
    let some c := env.checked.get.find? n | throw <| IO.userError s!"Unknown name {n}"
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Unsafe or partial {n}"
    if c.isTheorem then thms := thms + 1
    if let .axiomInfo _ := c then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throw <| IO.userError s!"Unapproved axiom {n}"
      axs := axs.insert n
    checked := checked.insert n c
    for d in c.getUsedConstantsAsSet do
      if !checked.contains d then todo := d :: todo
    if let .inductInfo info := c then todo := info.all ++ todo
  IO.println s!"Dependency closure: {checked.size} declarations, {thms} theorem declarations"
  IO.println s!"Axioms: {axs.toList}"
  (← IO.getStdout).flush
  let base ← mkEmptyEnvironment
  let replayed ← base.toKernelEnv.replay checked
  for n in targets.map String.toName do
    let some c := replayed.find? n | throw <| IO.userError s!"Missing replay target {n}"
    unless c.isTheorem do throw <| IO.userError s!"Target is not a theorem {n}"
    IO.println s!"Replayed {n}"
