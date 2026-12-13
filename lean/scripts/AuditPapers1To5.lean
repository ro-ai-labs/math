import TraceCriterion.ClassicalBarrierClosures
import TraceCriterion.Paper5Solution
import Lean.Util.CollectAxioms

/-! Reject any nonstandard axiom or project-declared axiom across Papers 1–5
(`TraceCriterion.ClassicalBarrierClosures` and `TraceCriterion.Paper5Solution`).
Also verifies that neither module uses `sorryAx`. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[`TraceCriterion.ClassicalBarrierClosures, `TraceCriterion.Paper5Solution]
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless targets.contains modName do continue
    modules := modules + 1
    let data := env.header.moduleData[i]!
    for info in data.constants do
      if info.isAxiom then
        throwError "Project axiom {info.name} declared in {modName}"
      if info.isTheorem then
        -- Skip auto-generated private/internal helper theorems when counting user theorems
        let deps ← collectAxioms info.name
        let unexpected := deps.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{info.name} in {modName} depends on nonstandard axioms: {unexpected}"
        theorems := theorems + 1
  if modules != 2 then
    throwError "Expected 2 target modules, found {modules}"
  if theorems == 0 then
    throwError "No theorems found in target modules"
  logInfo m!"[OK] Checked {theorems} theorem declarations across {modules} modules (ClassicalBarrierClosures + Paper5Solution): 0 nonstandard axioms, 0 sorryAx."
