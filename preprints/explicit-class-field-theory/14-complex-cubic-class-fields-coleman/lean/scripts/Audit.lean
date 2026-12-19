import Lean
import Paper14

open Lean

/-- Local axiom and signature-stability audit across all declarations in `Paper14`.
    Fails elaboration with a hard error if any expected theorem is missing, is not a
    theorem, or if any declaration in the imported `Paper14` modules introduces a local
    axiom or depends on `sorryAx`, `Lean.ofReduceBool`, or any axiom outside
    `{propext, Classical.choice, Quot.sound}`. -/
def expectedTheorems : List Name := [
  `Paper14.phaseFree_sum,
  `Paper14.phaseFree_prod,
  `Paper14.phaseFree_quadratic,
  `Paper14.phaseFree_discriminant,
  `Paper14.quadratic_no_root_of_nonsquare_disc,
  `Paper14.monic_quadratic_unique,
  `Paper14.cubic_trace_of_S,
  `Paper14.cubic_trace_inversion,
  `Paper14.cubic_linear_coeff_B,
  `Paper14.antiUnit_pell_norm,
  `Paper14.antiUnit_trace,
  `Paper14.antiUnit_square_trace,
  `Paper14.antiUnit_square_norm,
  `Paper14.phaseFree_disc_norm_relation,
  `Paper14.balanced_recognition_identity,
  `Paper14.balanced_recover_S,
  `Paper14.selective_ramification_square_iff,
  `Paper14.odd_degree_preserves_nonsquare,
  `Paper14.cocycle_one,
  `Paper14.cocycle_inv,
  `Paper14.coboundary_unique_of_neg_one,
  `Paper14.two_smul_cocycle_eq_coboundary,
  `Paper14.cocycle_is_coboundary_qvec,
  `Paper14.s_arithmetic_cocycle_vanishes,
  `Paper14.descent_at_projection,
  `Paper14.primitive_proj_compatible,
  `Paper14.tateOrderComplexCubic_eq_one_iff,
  `Paper14.tateOrderComplexCubic_ge_two_of_split,
  `Paper14.eq_one_of_sq_eq_one_of_odd_order,
  `Paper14.odd_pow_kills_two_torsion,
  `Paper14.anti_invariant_mem_norm_image,
  `Paper14.anti_invariant_coleman_step,
  `Paper14.infinite_anti_invariant_tower,
  `Paper14.three_complex_cubic_discriminants,
  `Paper14.d31_exact_roots_mod3,
  `Paper14.mod3_splitting_certificates,
  `Paper14.d31_q11_base_unit,
  `Paper14.d31_four_quadratic_twists,
  `Paper14.d23_inert3_base_units,
  `Paper14.d44_inert3_q43_base_unit,
  `Paper14.base_sextic_palindromic_identities,
  `Paper14.d31_deg18_pell_and_exact_norm,
  `Paper14.d23_inert3_deg18_pell_and_exact_norm,
  `Paper14.d31_deg54_pell_identity,
  `Paper14.d23_inert3_deg54_pell_identity,
  `Paper14.d31_deg54_exact_norm_to_deg18,
  `Paper14.d23_inert3_deg54_exact_norm_to_deg18,
  `Paper14.check_sigma3_matrix,
  `Paper14.d31_coleman_jet_and_kummer_class,
  `Paper14.d23_inert3_coleman_jet_compat,
  `Paper14.two_prime_bezout_mod27,
  `Paper14.all_layers_two_prime_bezout,
  `Paper14.thirteen_pow_three_pow_coprime,
  `Paper14.finrank_ker_pow_succ_le,
  `Paper14.finrank_ker_pow_le_mul,
  `Paper14.finrank_ker_pow_eq,
  `Paper14.single_jordan_block_nonvanishing,
  `Paper14.pgroup_trivial_of_unique_fixed_point,
  `Paper14.d23_q59_split3_base_unit,
  `Paper14.insertNat_perm,
  `Paper14.insSort_perm,
  `Paper14.pairwise_lt_of_isStrictAsc,
  `Paper14.nodup_of_sorted_strictAsc,
  `Paper14.d31_deg162_unconditional_certificate_mod9397,
  `Paper14.d31_complementary_roots
]

def allowedAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

/-! Typed statement-stability guards for 20 key conclusions across all 8 modules
    (prevents silent replacement by `True`). -/
section SignatureStability

-- Module 1: PhaseFreeTrace (4 guards)
example {K : Type*} [Field K] {z w : K} (hz : z ≠ 0) (hw : w ≠ 0) :
    (z * w + (z * w)⁻¹) ^ 2 - ((z + z⁻¹) * (w + w⁻¹)) * (z * w + (z * w)⁻¹) +
      ((z + z⁻¹) ^ 2 + (w + w⁻¹) ^ 2 - 4) = 0 :=
  Paper14.phaseFree_quadratic hz hw

example {R : Type*} [CommRing R] {T₁ T₂ b₁ b₂ δ₁ δ₂ : R}
    (h1 : T₁ ^ 2 - δ₁ * b₁ ^ 2 = 4) (h2 : T₂ ^ 2 - δ₂ * b₂ ^ 2 = 4) :
    4 * (T₁ ^ 2 + T₂ ^ 2 - 4) = (T₁ * T₂) ^ 2 - (δ₁ * δ₂) * (b₁ * b₂) ^ 2 :=
  Paper14.balanced_recover_S h1 h2

example {K : Type*} [Field K] {δ N : K} (hδ : δ ≠ 0) (hN : N ≠ 0) :
    (∃ s : K, s ^ 2 = N / δ) ↔ (∃ t : K, δ = N * t ^ 2) :=
  Paper14.selective_ramification_square_iff hδ hN

example {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hodd : Odd (Module.finrank K E)) {d : K} (hns : ∀ s : K, s ^ 2 ≠ d) :
    ∀ x : E, x ^ 2 ≠ algebraMap K E d :=
  Paper14.odd_degree_preserves_nonsquare hodd hns

-- Module 2: PropertyTObstruction (3 guards)
example {G M V : Type*} [Group G] [AddCommGroup M] [AddCommGroup V]
    {act : G → M → M} (hact : Paper14.LeftActionProps G M act)
    {f : G → M} (hf : Paper14.IsOneCocycle act f)
    (Δ : Set G) (hΔ : ∀ γ ∈ Δ, f γ = 0)
    (π : M →+ V) (hinj : ∀ v : V, v + v = 0 → v = 0)
    (g : G) (hw : ∃ γ ∈ Δ, g⁻¹ * γ * g ∈ Δ ∧ ∀ x, π (act γ x) = -π x) :
    π (f g) = 0 :=
  Paper14.descent_at_projection hact hf Δ hΔ π hinj g hw

example (isEvenReal : Bool) {s : ℕ} (hs : 1 ≤ s) :
    2 ≤ Paper14.tateOrderComplexCubic isEvenReal s :=
  Paper14.tateOrderComplexCubic_ge_two_of_split isEvenReal hs

example (isEvenReal : Bool) (s : ℕ) :
    Paper14.tateOrderComplexCubic isEvenReal s = 1 ↔ isEvenReal = false ∧ s = 0 :=
  Paper14.tateOrderComplexCubic_eq_one_iff isEvenReal s

-- Module 3: LocalColemanExistence (3 guards)
example {M' M Q : Type*} [CommGroup M'] [CommGroup M] [Group Q]
    (Nm : M' →* M) (π : M →* Q)
    (hker : ∀ x : M, π x = 1 ↔ ∃ y : M', Nm y = x)
    {p : ℕ} (hp_odd : p % 2 = 1) (hp_exp : ∀ q : Q, q ^ p = 1)
    (c : M →* M) (hc_triv : ∀ x : M, π (c x) = π x)
    {x : M} (hanti : c x = x⁻¹) :
    ∃ y : M', Nm y = x :=
  Paper14.anti_invariant_mem_norm_image Nm π hker hp_odd hp_exp c hc_triv hanti

example {M' M : Type*} [CommGroup M'] [CommGroup M]
    (Nm : M' →* M) (c' : M' →* M') (c : M →* M)
    (hc'_inv : ∀ z : M', c' (c' z) = z)
    (hcomm : ∀ z : M', Nm (c' z) = c (Nm z))
    (hsq_M : ∀ a b : M, a ^ 2 = b ^ 2 → a = b)
    (hsq_M' : ∀ a b : M', a ^ 2 = b ^ 2 → a = b)
    {x : M} (hanti : c x = x⁻¹)
    {y s : M'} (hy : Nm y = x) (hs : s ^ 2 = y * (c' y)⁻¹) :
    Nm s = x ∧ c' s = s⁻¹ :=
  Paper14.anti_invariant_coleman_step Nm c' c hc'_inv hcomm hsq_M hsq_M' hanti hy hs

example (U : ℕ → Type*) [∀ n, CommGroup (U n)]
    (Nm : ∀ n, U (n + 1) →* U n) (c : ∀ n, U n →* U n)
    (hstep : ∀ n (x : U n), c n x = x⁻¹ → ∃ y : U (n + 1), Nm n y = x ∧ c (n + 1) y = y⁻¹)
    (x₀ : U 0) (hx₀ : c 0 x₀ = x₀⁻¹) :
    ∃ seq : ∀ n, U n, seq 0 = x₀ ∧ ∀ n, Nm n (seq (n + 1)) = seq n ∧ c n (seq n) = (seq n)⁻¹ :=
  Paper14.infinite_anti_invariant_tower U Nm c hstep x₀ hx₀

-- Module 4: GlobalFreenessAndBezout (5 guards, including both new all-layers theorems)
example {R : Type*} [CommRing R] (p q u v X : R) {m : ℕ} (hm : Odd m) (hXm : X ^ m = 1)
    (hbez : u * (p ^ m + 1) + v * (q - 1) = 2) :
    (-u * ∑ k ∈ Finset.range m, p ^ (m - 1 - k) * (-X) ^ k) * (-p - X) + (-v) * (1 - q) = 2 :=
  Paper14.all_layers_two_prime_bezout p q u v X hm hXm hbez

example (n : ℕ) :
    (13 : ZMod 4) ^ (3 ^ n) = 1 ∧
    (13 : ZMod 3) ^ (3 ^ n) = 1 ∧
    (13 : ZMod 11) ^ (3 ^ n) + 1 ≠ 0 ∧
    (13 : ZMod 31) ^ (3 ^ n) + 1 ≠ 0 :=
  Paper14.thirteen_pow_three_pow_coprime n

example {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (N : V →ₗ[k] V) {m : ℕ} (hdim : Module.finrank k V = m) (hnil : N ^ m = 0)
    (hker1 : Module.finrank k (LinearMap.ker N) = 1) {j : ℕ} (hj : j ≤ m) :
    Module.finrank k (LinearMap.ker (N ^ j)) = j :=
  Paper14.finrank_ker_pow_eq N hdim hnil hker1 hj

example {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (N : V →ₗ[k] V) {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank k V = m)
    (hker1 : Module.finrank k (LinearMap.ker N) = 1) :
    N ^ (m - 1) ≠ 0 :=
  Paper14.single_jordan_block_nonvanishing N hm hdim hker1

example {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [MulAction G A] {p : ℕ} [Fact p.Prime] [Fintype (MulAction.fixedPoints G A)]
    (hG : IsPGroup p G) (hA_pow : ∃ r : ℕ, Fintype.card A = p ^ r)
    (hfix : Fintype.card (MulAction.fixedPoints G A) = 1) :
    Fintype.card A = 1 :=
  Paper14.pgroup_trivial_of_unique_fixed_point hG hA_pow hfix

-- Module 5: ExactCertificates (1 guard)
example {R : Type*} [CommRing R] (u θ : R) :
    (u ^ 2 - (θ + θ ^ 2) * u + 1 = 0 → θ ^ 3 + θ - 1 = 0 →
      u ^ 6 + 2 * u ^ 5 + 2 * u ^ 4 + u ^ 3 + 2 * u ^ 2 + 2 * u + 1 = 0) ∧
    (u ^ 2 - θ ^ 2 * u + 1 = 0 → θ ^ 3 - θ - 1 = 0 →
      u ^ 6 - 2 * u ^ 5 + 4 * u ^ 4 - 5 * u ^ 3 + 4 * u ^ 2 - 2 * u + 1 = 0) :=
  Paper14.base_sextic_palindromic_identities u θ

-- Module 6: TowerCertificates (1 guard)
example : Paper14.sigma3Test 1 = true ∧ Paper14.sigma3Test (-1) = true :=
  Paper14.check_sigma3_matrix

-- Module 7: ColemanJets (1 guard)
example : Paper14.evalD31SigmaA1Mod3 =
    Paper14.f9PolyMulTrunc 3 [(1, 0), (0, 0), (0, 1)]
      (Paper14.evalD31JetMod3 3 [(20, -13, -22), (-1, 0, 3), (-7, 5, 7)]
        [(4, -19, 17), (0, 2, -3), (-2, 7, -6)]) :=
  Paper14.d31_coleman_jet_and_kummer_class.2.2.2

-- Module 8: Deg162Certificate (2 guards)
example (l : List Nat) (h : Paper14.isStrictAsc (Paper14.insSort l) = true) : l.Nodup :=
  Paper14.nodup_of_sorted_strictAsc l h

example : Nat.Prime 9397 ∧
    Paper14.all162ResiduesMod9397.length = 162 ∧
    Paper14.all162ResiduesMod9397.Nodup :=
  let h := Paper14.d31_deg162_unconditional_certificate_mod9397
  ⟨h.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

end SignatureStability

#eval show MetaM Unit from do
  let env ← getEnv
  if expectedTheorems.eraseDups.length != expectedTheorems.length then
    throwError "AUDIT FAILURE: duplicate theorem names in expectedTheorems"
  if expectedTheorems.length != 65 then
    throwError "AUDIT FAILURE: expected 65 explicit theorem statements, got {expectedTheorems.length}"
  let mut checked := 0
  for decl in expectedTheorems do
    unless (env.find? decl).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: declaration {decl} is missing or is not a theorem"
    let axioms ← collectAxioms decl
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError "AUDIT FAILURE: {decl} depends on disallowed axiom {ax}"
    checked := checked + 1
  let mut totalThms : Nat := 0
  let mut totalDecls : Nat := 0
  for (n, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if modName.getRoot == `Paper14 then
      totalDecls := totalDecls + 1
      if let .axiomInfo _ := info then
        throwError "AUDIT FAILURE: unapproved local axiom {n} in {modName}"
      if let .thmInfo _ := info then
        if n.getRoot == `Paper14 then totalThms := totalThms + 1
      let axs ← collectAxioms n
      for ax in axs do
        if !allowedAxioms.contains ax then
          throwError "AUDIT FAILURE: declaration {n} in {modName} uses disallowed axiom {ax}"
  unless totalThms == 140 && totalDecls == 310 do
    throwError "AUDIT FAILURE: unexpected Paper14 inventory: {totalThms} namespace theorems, {totalDecls} imported declarations (expected 140 and 310)"
  IO.println s!"AUDIT PASS: {checked}/{checked} explicit named theorems verified (20 typed signature guards). {totalThms} namespace theorem declarations and {totalDecls} imported Paper14 declarations checked. No axioms outside [propext, Classical.choice, Quot.sound]."
