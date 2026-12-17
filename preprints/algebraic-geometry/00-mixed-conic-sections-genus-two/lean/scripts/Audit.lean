import TraceCriterion
import TraceCriterion.NonsquareMarkedQuotient
import TraceCriterion.RotationPairAgreement
import Lean.Util.CollectAxioms

/-! Kernel axiom audit for Paper 00 (`TraceCriterion`).
Rejects any nonstandard axiom, `sorryAx`, or project-declared axiom across all
Paper 00 modules. -/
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
      if info.isAxiom then
        throwError "Project axiom {info.name} declared in {modName}"
      if info.isTheorem then
        let deps ← collectAxioms info.name
        let unexpected := deps.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{info.name} in {modName} depends on nonstandard axioms: {unexpected}"
        theorems := theorems + 1
  if theorems == 0 then throwError "No Paper 00 theorems found"
  logInfo m!"[OK] Paper 00: audited {theorems} theorem declarations across {modules} modules: 0 nonstandard axioms, 0 sorryAx."
