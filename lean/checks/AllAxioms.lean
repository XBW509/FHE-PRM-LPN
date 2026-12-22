import RMCompactHE
open Lean
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless `RMCompactHE |>.isPrefixOf modName do continue
    count := count + 1
    modules := modules.insert modName
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
  if count == 0 then throwError "No imported project declarations checked"
  logInfo m!"Checked {count} declarations in {modules.toList.length} nonempty modules. All use only standard axioms."
