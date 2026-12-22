import Lean
import RMCompactHE.Paper

/- Verify every declaration, including private helpers and generated code, in
the actual import closure of the paper target. Print that closure for replay. -/
open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let mut mods : Array ModuleIdx := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`RMCompactHE).isPrefixOf m then
      mods := mods.push i
      IO.println s!"{m}"
  let mut count := 0
  let mut thms := 0
  for (n, info) in env.constants.toList do
    if (env.getModuleIdxFor? n).any (fun i => mods.contains i) then
      let extra := (← collectAxioms n).filter (fun a =>
        ! [``propext, ``Classical.choice, ``Quot.sound].contains a)
      unless extra.isEmpty do throwError "Unexpected axioms on {n}: {extra}"
      count := count + 1
      if let .thmInfo _ := info then thms := thms + 1
  IO.println s!"Checked {count} declarations ({thms} theorems) in {mods.size} modules."
