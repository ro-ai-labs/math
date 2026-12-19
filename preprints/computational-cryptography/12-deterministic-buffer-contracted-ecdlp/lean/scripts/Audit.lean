import Paper12
import Lean.Util.CollectAxioms

/-! Kernel axiom and typed signature-stability audit for Paper 12 (`paper12`).
Rejects any nonstandard axiom (including `Lean.ofReduceBool` / `native_decide`),
`sorryAx`, or project-declared axiom across all four Paper 12 proof modules,
and enforces exact typed signature-stability guards across key theorems including
all 10/10 declarations in `Paper12.FineGrainedBarrier`. -/

section SignatureStability

-- 1. Universal S_3 Twist-Lock (Theorem 2.1)
example {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b x₁ x₂ u y_u : K)
    (hsmooth : ∀ x : K, Paper12.AlgebraicTwistLock.weierstrassCubic a b x = 0 → 3 * x ^ 2 + a ≠ 0)
    (hs3 : Paper12.AlgebraicTwistLock.semaevS3 a b x₁ x₂ u = 0)
    (hyu_ne : y_u ≠ 0)
    (hyu : y_u ^ 2 = Paper12.AlgebraicTwistLock.weierstrassCubic a b u) :
    (∃ y₁ : K, y₁ ^ 2 = Paper12.AlgebraicTwistLock.weierstrassCubic a b x₁) ∧
    (∃ y₂ : K, y₂ ^ 2 = Paper12.AlgebraicTwistLock.weierstrassCubic a b x₂) :=
  Paper12.AlgebraicTwistLock.s3_twist_lock_universal h2 a b x₁ x₂ u y_u hsmooth hs3 hyu_ne hyu

-- 2. Base-B range bound (Theorem 6.1)
example (m B : ℕ) (hm : 1 ≤ m) (hB : 2 * m + 1 ≤ B) :
    B ^ m < 2 * (B - 1) ^ m :=
  Paper12.CoveringAndBufferSearch.baseB_pow_lt_two_mul_pred m B hm hB

-- 3. Open-Terminal Rank Obstruction (Proposition 6.3)
example {K : Type*} [Field K] {n M : ℕ}
    (σ : Equiv.Perm (Fin n)) (u v : Fin M → Fin n → K)
    (hdecomp : (Matrix.of fun i j : Fin n => if σ i = j then (1 : K) else 0) =
      ∑ r : Fin M, Matrix.vecMulVec (u r) (v r)) :
    n ≤ M :=
  Paper12.CoveringAndBufferSearch.permutation_matrix_rank_obstruction σ u v hdecomp

-- 4. Shifted Cauchy SNF valuation telescoping (Theorem 4.1)
example (q r : ℕ) :
    Paper12.CauchySNFAndCrossover.detDivisorVal q (r + 1) =
      Paper12.CauchySNFAndCrossover.detDivisorVal q r + (2 * r + 2 * multiplicity q r.factorial) :=
  Paper12.CauchySNFAndCrossover.snf_valuation_telescoping q r

-- 5. Shifted Cauchy SNF Legendre identity (Theorem 4.1)
example (q : ℕ) [Fact (Nat.Prime q)] (r : ℕ) :
    (q - 1) * (2 * r + 2 * multiplicity q r.factorial) + 2 * (Nat.digits q r).sum = 2 * q * r :=
  Paper12.CauchySNFAndCrossover.snf_legendre_identity q r

-- 6. Pollard-rho crossover barrier (Theorem 7.1)
example (b C a m L : ℝ)
    (hb : 0 < b) (hC : 0 < C) (ha : 0 < a) (hm : 2 < m) (hL : 0 < L)
    (hbeat : b / m + C * a * m * b / Real.sqrt L < b / 2) :
    256 * C ^ 2 * a ^ 2 < L :=
  Paper12.CauchySNFAndCrossover.pollard_rho_crossover_barrier b C a m L hb hC ha hm hL hbeat

-- 7-16. ALL 10/10 Fine-Grained Complexity Barrier declarations (Theorem 6.6)
example {α : Type*} [DecidableEq α] (w x : α) (A : Finset α) (hw : w ∉ A) :
    (if x ∈ insert w A then (1 : ℤ) else 0) - (if x ∈ A then (1 : ℤ) else 0) =
      if x = w then (1 : ℤ) else 0 :=
  Paper12.FineGrainedBarrier.single_coord_diff w x A hw

example {k : ℕ} {ι : Fin k → Type*} [∀ j, DecidableEq (ι j)]
    (R : Finset (∀ j, ι j)) (w : ∀ j, ι j) (hwR : w ∈ R)
    (A : ∀ j, Finset (ι j)) (hwA : ∀ j, w j ∉ A j) :
    ∑ b : Fin k → Bool,
      Paper12.FineGrainedBarrier.hypercubeSign b *
        ((R.filter (fun x => ∀ j, x j ∈ Paper12.FineGrainedBarrier.cornerTuple w A b j)).card : ℤ) = 1 :=
  Paper12.FineGrainedBarrier.hypercube_alternating_indicator_sum R w hwR A hwA

example {k q : ℕ} (hq : 2 ≤ q) {ι : Fin k → Type*} [∀ j, DecidableEq (ι j)]
    (R : Finset (∀ j, ι j)) (w : ∀ j, ι j) (hwR : w ∈ R)
    (A : ∀ j, Finset (ι j)) (hwA : ∀ j, w j ∉ A j) :
    ∃ b : Fin k → Bool,
      ¬ (q ∣ (R.filter (fun x => ∀ j, x j ∈ Paper12.FineGrainedBarrier.cornerTuple w A b j)).card) :=
  Paper12.FineGrainedBarrier.hypercube_exists_nondivisible_corner hq R w hwR A hwA

example {k q : ℕ} (hq : 2 ≤ q)
    {ι : Fin k → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (R : Finset (∀ j, ι j)) (hR : R.Nonempty) :
    ∏ j : Fin k, 2 ^ (Fintype.card (ι j)) ≤
      2 ^ k *
        (Finset.univ.filter (fun S : ∀ j, Finset (ι j) =>
          ¬ (q ∣ (R.filter (fun x => ∀ j, x j ∈ S j)).card))).card :=
  Paper12.FineGrainedBarrier.hypercube_mod_q_isolation_count hq R hR

example {k q : ℕ} {ι : Fin k → Type*} [∀ j, DecidableEq (ι j)]
    (S : ∀ j, Finset (ι j)) :
    q ∣ ((∅ : Finset (∀ j, ι j)).filter (fun (x : ∀ j, ι j) => ∀ j, x j ∈ S j)).card :=
  Paper12.FineGrainedBarrier.mod_q_count_empty S

example {k ℓ : ℕ} (x : Fin k → Fin ℓ → Bool) :
    (∀ r : Fin ℓ, ¬ (∀ j : Fin k, x j r = true)) ↔
      (∀ r : Fin ℓ, (∏ j : Fin k, if x j r then (1 : ℕ) else 0) = 0) :=
  Paper12.FineGrainedBarrier.kOV_predicate_iff x

example (ℓ W : ℕ) (hℓ : 1 ≤ ℓ) (hW : ℓ ≤ W) (x : ℤ)
    (hlo : -((2 : ℤ) ^ (ℓ - 1)) ≤ x) (hhi : x < (2 : ℤ) ^ (ℓ - 1)) :
    0 ≤ Paper12.FineGrainedBarrier.signExtendW ℓ W x ∧
      Paper12.FineGrainedBarrier.signExtendW ℓ W x < (2 : ℤ) ^ W ∧
      Paper12.FineGrainedBarrier.signExtendW ℓ W x ≡ x [ZMOD (2 : ℤ) ^ W] :=
  Paper12.FineGrainedBarrier.twos_complement_sign_extend_mod ℓ W hℓ hW x hlo hhi

example (k ℓ W : ℕ) (hℓ : 1 ≤ ℓ) (hW : ℓ ≤ W)
    (hover : (k : ℤ) * (2 : ℤ) ^ (ℓ - 1) < (2 : ℤ) ^ W)
    (x : Fin k → ℤ)
    (hlo : ∀ j, -((2 : ℤ) ^ (ℓ - 1)) ≤ x j)
    (hhi : ∀ j, x j < (2 : ℤ) ^ (ℓ - 1)) :
    (∑ j : Fin k, Paper12.FineGrainedBarrier.signExtendW ℓ W (x j)) % (2 : ℤ) ^ W = 0 ↔
      (∑ j : Fin k, x j) = 0 :=
  Paper12.FineGrainedBarrier.twos_complement_k_sum_exact k ℓ W hℓ hW hover x hlo hhi

example (α : ℝ) (hα : 1 ≤ α) :
    2 ≤ Nat.floor α + 1 ∧ α < ((Nat.floor α + 1 : ℕ) : ℝ) :=
  Paper12.FineGrainedBarrier.kov_barrier_exponent_strict α hα

example (α : ℝ) (hα : 1 ≤ α) :
    let k := 2 * Nat.floor α + 1
    3 ≤ k ∧ α < (((k + 1) / 2 : ℕ) : ℝ) :=
  Paper12.FineGrainedBarrier.ksum_barrier_exponent_strict α hα

end SignatureStability

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `Paper12.AlgebraicTwistLock,
    `Paper12.CoveringAndBufferSearch,
    `Paper12.CauchySNFAndCrossover,
    `Paper12.FineGrainedBarrier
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
  if modules != 4 then
    throwError "Expected 4 target module(s), found {modules}"
  if theorems != 212 then
    throwError "Expected exactly 212 audited theorem declarations in Paper 12, found {theorems}"
  logInfo m!"[OK] Paper 12: audited {theorems} theorem declarations across {modules} module(s) with 16 typed signature guards: 0 nonstandard axioms, 0 sorryAx."
