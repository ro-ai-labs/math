import Paper12
import Lean.Util.CollectAxioms

/-! Kernel axiom audit for Paper 12 (`paper12`).
Rejects any nonstandard axiom (including `Lean.ofReduceBool` / `native_decide`),
`sorryAx`, or project-declared axiom across all three Paper 12 proof modules. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `Paper12.AlgebraicTwistLock,
    `Paper12.CoveringAndBufferSearch,
    `Paper12.CauchySNFAndCrossover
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
  if modules != 3 then
    throwError "Expected 3 target module(s), found {modules}"
  if theorems != 193 then
    throwError "Expected exactly 193 audited theorem declarations in Paper 12, found {theorems}"
  logInfo m!"[OK] Paper 12: audited {theorems} theorem declarations across {modules} module(s): 0 nonstandard axioms, 0 sorryAx."
