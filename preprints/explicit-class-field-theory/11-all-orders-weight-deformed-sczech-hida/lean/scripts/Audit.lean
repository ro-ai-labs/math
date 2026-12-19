import Paper11
import Lean.Util.CollectAxioms

/-! Strict kernel axiom, named-theorem inventory, and typed signature-stability audit
for Paper 11 (`Paper11.AllOrdersHidaCohomology` and `Paper11.DeltaPeriodCertificates`).
Rejects any nonstandard axiom (including `Lean.ofReduceBool` / `native_decide`),
`sorryAx`, or project-declared axiom across both Paper 11 proof modules. -/

def expectedPaper11Theorems : List Lean.Name := [
  -- AllOrdersHidaCohomology (31)
  `Paper11.pow_ge_mul,
  `Paper11.multiplicity_le_div_prime,
  `Paper11.legendre_factorial_rec,
  `Paper11.legendre_mul_multiplicity_factorial_le,
  `Paper11.vp_factorial_le_sub_one,
  `Paper11.divided_power_weight_subadditive,
  `Paper11.sub_div_prime_mono,
  `Paper11.staircase_depths_certified,
  `Paper11.automorphy_factor_composition_identity,
  `Paper11.AllOrdersTwist.T_zero_elem,
  `Paper11.AllOrdersTwist.T_neg,
  `Paper11.AllOrdersTwist.T_sum,
  `Paper11.allOrders_elliptic_seed_inv,
  `Paper11.allOrders_elliptic_order2_lift,
  `Paper11.allOrders_elliptic_order_d_seed_inv,
  `Paper11.allOrders_elliptic_order_d_lift,
  `Paper11.coboundary_V_fil_contraction_all_k,
  `Paper11.coboundary_V_sq_Vk_contraction,
  `Paper11.coboundary_V_iterated_torsion_kill,
  `Paper11.coboundary_one_step_Up_kills_all_torsion,
  `Paper11.eisenstein_stabilization_eigenvalue_identity,
  `Paper11.T_invariants_zero,
  `Paper11.ordinary_control_Up_ker_contraction,
  `Paper11.gamma0_11_generators_valid,
  `Paper11.gamma0_11_U11_derived_from_SL2Z,
  `Paper11.gamma0_11_T2_T3_eps_derived_from_SL2Z,
  `Paper11.gamma0_2p_U2_derived_from_SL2Z,
  `Paper11.concrete_hecke_spectral_identities,
  `Paper11.two_way_idempotent_splitting,
  `Paper11.three_way_idempotent_splitting,
  `Paper11.second_order_eisenstein_cuspidal_coupling,
  `Paper11.second_order_coupling_gamma0_14_mod343_witness,
  -- DeltaPeriodCertificates (11)
  `Paper11.rDeltaOdd_eichler_shimura,
  `Paper11.rDeltaEven_eichler_shimura,
  `Paper11.e010Period_eichler_shimura,
  `Paper11.zagier_T2_e010_eigenvalue_2049,
  `Paper11.zagier_T2_rDeltaOdd_eigenvalue_neg24,
  `Paper11.zagier_T2_rDeltaEven_eigenvalue_neg24,
  `Paper11.ramanujan_691_from_T2_interior_even,
  `Paper11.delta_period_zeros_and_intercept,
  `Paper11.delta_periods_in_polynomial_Q,
  `Paper11.classical_E14a1_specializations_congruences,
  `Paper11.classical_E11a1_Delta_E10Delta_certificates
]

/-! Typed signature-stability guards across both Paper 11 modules (20 guards). -/
section SignatureStability

example (p i j : ℕ) (hp : p.Prime) :
    multiplicity p (Nat.factorial i) + multiplicity p (Nat.factorial j) ≤
      multiplicity p (Nat.factorial (i + j)) ∧
    (i + j) - multiplicity p (Nat.factorial (i + j)) ≤
      (i - multiplicity p (Nat.factorial i)) + (j - multiplicity p (Nat.factorial j)) :=
  Paper11.divided_power_weight_subadditive p i j hp

example (p r : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r) :
    multiplicity p (Nat.factorial r) ≤ r - 1 ∧ 2 * multiplicity p (Nat.factorial r) + 1 ≤ r :=
  Paper11.vp_factorial_le_sub_one p r hp hp3 hr

example {R : Type*} [CommRing R] (a₁ b₁ c₁ d₁ a₂ c₂ z : R) :
    (a₁ * a₂ + b₁ * c₂) + (c₁ * a₂ + d₁ * c₂) * z =
      a₂ * (a₁ + c₁ * z) + c₂ * (b₁ + d₁ * z) :=
  Paper11.automorphy_factor_composition_identity a₁ b₁ c₁ d₁ a₂ c₂ z

example {G M : Type*} [Monoid G] [AddCommGroup M]
    (TW : Paper11.AllOrdersTwist G M) (E : G) (d : ℕ) (hd : 1 ≤ d) (hEd : E ^ d = 1)
    (r : ℕ) (hr : 1 ≤ r) (m : ℕ → M)
    (hprev : ∀ s : ℕ, s < r →
      ∑ k ∈ Finset.range d, ∑ j ∈ Finset.range (s + 1), TW.T j (m (s - j)) (E ^ k) = 0) :
    let η := ∑ k ∈ Finset.range d, ∑ j ∈ Finset.Ico 1 (r + 1), TW.T j (m (r - j)) (E ^ k)
    TW.T 0 η E = η :=
  Paper11.allOrders_elliptic_order_d_seed_inv TW E d hd hEd r hr m hprev

example {G M : Type*} [Monoid G] [AddCommGroup M]
    (TW : Paper11.AllOrdersTwist G M) (E : G) (d : ℕ) (hd : 1 ≤ d) (hEd : E ^ d = 1)
    (r : ℕ) (hr : 1 ≤ r) (m : ℕ → M)
    (hprev : ∀ s : ℕ, s < r →
      ∑ k ∈ Finset.range d, ∑ j ∈ Finset.range (s + 1), TW.T j (m (s - j)) (E ^ k) = 0)
    (hmr : d • m r = -(∑ k ∈ Finset.range d, ∑ j ∈ Finset.Ico 1 (r + 1), TW.T j (m (r - j)) (E ^ k))) :
    d • (∑ k ∈ Finset.range d, ∑ j ∈ Finset.range (r + 1), TW.T j (m (r - j)) (E ^ k)) = 0 :=
  Paper11.allOrders_elliptic_order_d_lift TW E d hd hEd r hr m hprev hmr

example (p k : ℕ) (ν : ℕ → ℤ)
    (hfil : ∀ i : ℕ, i < k → (p : ℤ) ^ (k - i) ∣ ν i) :
    ∀ j : ℕ, j < k + 1 →
      (p : ℤ) ^ (k + 1 - j) ∣
        ∑ b ∈ Finset.range p,
          ∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℤ) * (b : ℤ) ^ (j - i) * (p : ℤ) ^ i * ν i :=
  Paper11.coboundary_V_fil_contraction_all_k p k ν hfil

example (p : ℕ) :
    let V : (ℕ → ℤ) → (ℕ → ℤ) := fun μ j =>
      ∑ b ∈ Finset.range p,
        ∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℤ) * (b : ℤ) ^ (j - i) * (p : ℤ) ^ i * μ i
    ∀ (m : ℕ) (ν : ℕ → ℤ) (j : ℕ), (p : ℤ) ^ m ∣ (V^[2 * m] ν) j :=
  Paper11.coboundary_V_iterated_torsion_kill p

example (p d m N : ℕ) (hp : p.Prime) (hd : 1 ≤ d) (hNp : Nat.Coprime p N)
    (ν : ℕ → ℤ)
    (hT : ∀ k : ℕ, k ≤ d →
      (p : ℤ) ^ m ∣ (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℤ) * ν i) - ν k)
    (hL : (p : ℤ) ^ m ∣ (N : ℤ) * (p : ℤ) * ν d) :
    (∀ r : ℕ, r ≤ d → (p : ℤ) ^ m ∣ (p : ℤ) ^ r * ν r) ∧
    (∀ (b : ℤ) (j : ℕ), j ≤ d →
      (p : ℤ) ^ m ∣
        ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℤ) * b ^ (j - r) * (p : ℤ) ^ r * ν r) ∧
    (∀ j : ℕ, j ≤ d →
      (p : ℤ) ^ m ∣
        ∑ b ∈ Finset.range p,
          ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℤ) * (b : ℤ) ^ (j - r) * (p : ℤ) ^ r * ν r) :=
  Paper11.coboundary_one_step_Up_kills_all_torsion p d m N hp hd hNp ν hT hL

example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Tq Uq Vq : M →ₗ[R] M) (c : R) (f : M)
    (hT : ∀ x, Tq x = Uq x + c • Vq x)
    (hUV : ∀ x, Uq (Vq x) = x)
    (heig : Tq f = (1 + c) • f) :
    Uq (f - Vq f) = c • (f - Vq f) ∧
    Uq (f - c • Vq f) = f - c • Vq f :=
  Paper11.eisenstein_stabilization_eigenvalue_identity Tq Uq Vq c f hT hUV heig

example {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (μ : ℕ → R)
    (hT : ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), (Nat.choose j i : R) * μ i = μ j) :
    ∀ j : ℕ, μ j = 0 :=
  Paper11.T_invariants_zero μ hT

example (p k : ℕ) (hk : 2 ≤ k) (b : ℤ) (δ : ℕ → ℤ)
    (hker : ∀ i : ℕ, i ≤ k - 2 → δ i = 0) :
    ∀ j : ℕ, (p : ℤ) ^ (k - 1) ∣
      ∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℤ) * b ^ (j - i) * (p : ℤ) ^ i * δ i :=
  Paper11.ordinary_control_Up_ker_contraction p k hk b δ hker

example {Λ M : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (H : M →ₗ[Λ] M) (a b u : Λ) (hu : u * (a - b) = 1)
    (hpoly : ∀ m : M, H (H m) - (a + b) • H m + (a * b) • m = 0) :
    let eA : M →ₗ[Λ] M := u • (H - b • LinearMap.id)
    let eB : M →ₗ[Λ] M := (-u) • (H - a • LinearMap.id)
    (∀ m, eA m + eB m = m) ∧ (∀ m, H (eA m) = a • eA m) ∧ (∀ m, H (eB m) = b • eB m) ∧
    (∀ m, eA (eA m) = eA m) ∧ (∀ m, eB (eB m) = eB m) ∧ (∀ m, eA (eB m) = 0) :=
  Paper11.two_way_idempotent_splitting H a b u hu hpoly

example {Λ M : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (H : M →ₗ[Λ] M) (a b c uab uac ubc : Λ)
    (hab : uab * (a - b) = 1) (hac : uac * (a - c) = 1) (hbc : ubc * (b - c) = 1)
    (hpoly : ∀ m : M,
      (H - a • (LinearMap.id : M →ₗ[Λ] M))
        ((H - b • (LinearMap.id : M →ₗ[Λ] M))
          ((H - c • (LinearMap.id : M →ₗ[Λ] M)) m)) = 0) :
    let eA : M →ₗ[Λ] M := (uab * uac) • ((H - b • LinearMap.id).comp (H - c • LinearMap.id))
    let eB : M →ₗ[Λ] M := (-uab * ubc) • ((H - a • LinearMap.id).comp (H - c • LinearMap.id))
    let eC : M →ₗ[Λ] M := (uac * ubc) • ((H - a • LinearMap.id).comp (H - b • LinearMap.id))
    (∀ m, eA m + eB m + eC m = m) ∧
    (∀ m, H (eA m) = a • eA m) ∧ (∀ m, H (eB m) = b • eB m) ∧ (∀ m, H (eC m) = c • eC m) ∧
    (∀ m, eA (eA m) = eA m) ∧ (∀ m, eB (eB m) = eB m) ∧ (∀ m, eC (eC m) = eC m) ∧
    (∀ m, eA (eB m) = 0) ∧ (∀ m, eA (eC m) = 0) ∧ (∀ m, eB (eA m) = 0) ∧
    (∀ m, eB (eC m) = 0) ∧ (∀ m, eC (eA m) = 0) ∧ (∀ m, eC (eB m) = 0) :=
  Paper11.three_way_idempotent_splitting H a b c uab uac ubc hab hac hbc hpoly

example {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (U2 : V →ₗ[R] V) (φE φM φP vPure B obs2 : V) (cM cP c2 log2 L7 : R)
    (hE : U2 φE = (2 : R) • φE) (hM : U2 φM = (-1 : R) • φM) (hP : U2 φP = (-1 : R) • φP)
    (hpure : U2 vPure - (2 : R) • vPure + B = (2 * log2) • φE)
    (hobs2 : (2 : R) • obs2 = (-L7) • (cM • φM + cP • φP)) :
    let v1 := vPure + cM • φM + cP • φP + c2 • φE
    (6 : R) • obs2 = L7 • (U2 v1 - (2 : R) • v1 + B - (2 * log2) • φE) :=
  Paper11.second_order_eisenstein_cuspidal_coupling U2 φE φM φP vPure B obs2 cM cP c2 log2 L7
    hE hM hP hpure hobs2

example {R : Type*} [CommRing R] [Algebra ℚ R] (X : R) :
    Paper11.eval10 Paper11.rDeltaOdd X + Paper11.act10 Paper11.rDeltaOdd 0 (-1) 1 0 X = 0 ∧
    Paper11.eval10 Paper11.rDeltaOdd X + Paper11.act10 Paper11.rDeltaOdd 0 (-1) 1 (-1) X +
      Paper11.act10 Paper11.rDeltaOdd (-1) 1 (-1) 0 X = 0 :=
  Paper11.rDeltaOdd_eichler_shimura X

example {R : Type*} [CommRing R] [Algebra ℚ R] (X : R) :
    Paper11.eval10 Paper11.rDeltaEven X + Paper11.act10 Paper11.rDeltaEven 0 (-1) 1 0 X = 0 ∧
    Paper11.eval10 Paper11.rDeltaEven X + Paper11.act10 Paper11.rDeltaEven 0 (-1) 1 (-1) X +
      Paper11.act10 Paper11.rDeltaEven (-1) 1 (-1) 0 X = 0 :=
  Paper11.rDeltaEven_eichler_shimura X

example {R : Type*} [CommRing R] [Algebra ℚ R] (X : R) :
    Paper11.zagierT2 Paper11.rDeltaOdd X = algebraMap ℚ R (-24) * Paper11.eval10 Paper11.rDeltaOdd X :=
  Paper11.zagier_T2_rDeltaOdd_eigenvalue_neg24 X

example {R : Type*} [CommRing R] [Algebra ℚ R] (X : R) :
    Paper11.zagierT2 Paper11.rDeltaEven X = algebraMap ℚ R (-24) * Paper11.eval10 Paper11.rDeltaEven X :=
  Paper11.zagier_T2_rDeltaEven_eigenvalue_neg24 X

example {R : Type*} [CommRing R] [Algebra ℚ R] (X : R) :
    Paper11.zagierT2 Paper11.qDeltaEvenInterior X +
      algebraMap ℚ R 24 * Paper11.eval10 Paper11.qDeltaEvenInterior X =
      algebraMap ℚ R (-108) * Paper11.eval10 Paper11.e010Period X ∧
    (2049 + 24 : ℤ) = 3 * 691 ∧
    ((108 : ℚ) / 2073 = 36 / 691) :=
  Paper11.ramanujan_691_from_T2_interior_even X

example :
    Paper11.zagierT2 Paper11.rDeltaOdd (Polynomial.X : Polynomial ℚ) =
      algebraMap ℚ (Polynomial ℚ) (-24) * Paper11.eval10 Paper11.rDeltaOdd (Polynomial.X : Polynomial ℚ) ∧
    Paper11.zagierT2 Paper11.rDeltaEven (Polynomial.X : Polynomial ℚ) =
      algebraMap ℚ (Polynomial ℚ) (-24) * Paper11.eval10 Paper11.rDeltaEven (Polynomial.X : Polynomial ℚ) ∧
    Paper11.zagierT2 Paper11.e010Period (Polynomial.X : Polynomial ℚ) =
      algebraMap ℚ (Polynomial ℚ) 2049 * Paper11.eval10 Paper11.e010Period (Polynomial.X : Polynomial ℚ) :=
  Paper11.delta_periods_in_polynomial_Q

example :
    (534612 : ℤ) % 11 = 1 ∧ ((-24 : ℤ) - (-2)) % 11 = 0 ∧ ((252 : ℤ) - (-1)) % 11 = 0 ∧
    ((-94724929188 : ℤ) - 1) % 11 = 0 ∧ ((-288 : ℤ) - (-2)) % 11 = 0 ∧
    ((-128844 : ℤ) - (-1)) % 11 = 0 ∧
    ((-24 : ℤ) - (1 + 2 ^ 11)) % 691 = 0 ∧
    ((252 : ℤ) - (1 + 3 ^ 11)) % 691 = 0 ∧
    ((534612 : ℤ) - (1 + 11 ^ 11)) % 691 = 0 ∧
    (let u : ℤ := 534612 + 32 * (11 : ℤ) ^ 11
     (u ^ 2 - 534612 * u + (11 : ℤ) ^ 11) % (11 : ℤ) ^ 13 = 0 ∧
     u % 11 = 1) :=
  Paper11.classical_E11a1_Delta_E10Delta_certificates

end SignatureStability

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `Paper11.AllOrdersHidaCohomology,
    `Paper11.DeltaPeriodCertificates
  ]
  if expectedPaper11Theorems.eraseDups.length != expectedPaper11Theorems.length then
    throwError "AUDIT FAILURE: duplicate entries in expectedPaper11Theorems"
  if expectedPaper11Theorems.length != 43 then
    throwError "AUDIT FAILURE: expected 43 explicit named theorems, got {expectedPaper11Theorems.length}"
  for decl in expectedPaper11Theorems do
    unless (env.find? decl).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: declaration {decl} is missing or is not a theorem"
    let deps ← collectAxioms decl
    let unexpected := deps.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "AUDIT FAILURE: {decl} depends on nonstandard axioms: {unexpected}"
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
  if theorems != 182 then
    throwError "Expected exact audited theorem count in Paper 11, found {theorems}"
  logInfo m!"[OK] Paper 11: {expectedPaper11Theorems.length}/43 explicit named theorems, 21 typed signature guards, and {theorems} kernel-audited declarations across {modules} module(s): 0 nonstandard axioms, 0 sorryAx."
