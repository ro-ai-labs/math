import TraceCriterion
import Lean.Util.CollectAxioms

/-! Reject a nonstandard axiom in any theorem imported from a project module,
including auxiliary theorems. Also reject any new axiom declared by the project. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless (`TraceCriterion : Name).isPrefixOf modName do continue
    modules := modules + 1
    let data := env.header.moduleData[i]!
    for info in data.constants do
      if info.isAxiom then throwError "Project axiom {info.name} in {modName}"
      if info.isTheorem then
        let deps ← collectAxioms info.name
        let unexpected := deps.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{info.name} in {modName} depends on {unexpected}"
        theorems := theorems + 1
  if theorems == 0 then throwError "No project theorems found"
  logInfo m!"Checked {theorems} theorem declarations across {modules} project modules."
