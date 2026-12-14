import Paper10
import Lean.Util.CollectAxioms

/-! Kernel axiom audit for Paper 10.
Rejects any nonstandard axiom (including `Lean.ofReduceBool` / `native_decide`),
`sorryAx`, or project-declared axiom across both Paper 10 proof modules. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `Paper10.WeightDeformedCocycle,
    `Paper10.UnprojectedGrossStarkCerts
  ]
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
        let deps ← collectAxioms info.name
        let unexpected := deps.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{info.name} in {modName} depends on nonstandard axioms: {unexpected}"
        theorems := theorems + 1
  if modules != 2 then
    throwError "Expected 2 target module(s), found {modules}"
  if theorems != 141 then
    throwError "Expected exactly 141 audited theorem declarations in Paper 10, found {theorems}"
  logInfo m!"[OK] Paper 10: audited {theorems} theorem declarations across {modules} module(s): 0 nonstandard axioms, 0 sorryAx."
