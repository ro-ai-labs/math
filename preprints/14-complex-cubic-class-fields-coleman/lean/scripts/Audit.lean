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

/-! Typed statement-stability guards for key conclusions (prevents silent replacement by `True`). -/
section SignatureStability

example {K : Type*} [Field K] {z w : K} (hz : z ≠ 0) (hw : w ≠ 0) :
    (z * w + (z * w)⁻¹) ^ 2 - ((z + z⁻¹) * (w + w⁻¹)) * (z * w + (z * w)⁻¹) +
      ((z + z⁻¹) ^ 2 + (w + w⁻¹) ^ 2 - 4) = 0 :=
  Paper14.phaseFree_quadratic hz hw

example {G M V : Type*} [Group G] [AddCommGroup M] [AddCommGroup V]
    {act : G → M → M} (hact : Paper14.LeftActionProps G M act)
    {f : G → M} (hf : Paper14.IsOneCocycle act f)
    (Δ : Set G) (hΔ : ∀ γ ∈ Δ, f γ = 0)
    (π : M →+ V) (hinj : ∀ v : V, v + v = 0 → v = 0)
    (g : G) (hw : ∃ γ ∈ Δ, g⁻¹ * γ * g ∈ Δ ∧ ∀ x, π (act γ x) = -π x) :
    π (f g) = 0 :=
  Paper14.descent_at_projection hact hf Δ hΔ π hinj g hw

example {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (N : V →ₗ[k] V) {m : ℕ} (hdim : Module.finrank k V = m) (hnil : N ^ m = 0)
    (hker1 : Module.finrank k (LinearMap.ker N) = 1) {j : ℕ} (hj : j ≤ m) :
    Module.finrank k (LinearMap.ker (N ^ j)) = j :=
  Paper14.finrank_ker_pow_eq N hdim hnil hker1 hj

example : Nat.Prime 9397 ∧
    Paper14.all162ResiduesMod9397.length = 162 ∧
    Paper14.all162ResiduesMod9397.Nodup :=
  let h := Paper14.d31_deg162_unconditional_certificate_mod9397
  ⟨h.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

example : Paper14.sigma3Test 1 = true ∧ Paper14.sigma3Test (-1) = true :=
  Paper14.check_sigma3_matrix

end SignatureStability

#eval show MetaM Unit from do
  let env ← getEnv
  if expectedTheorems.eraseDups.length != expectedTheorems.length then
    throwError "AUDIT FAILURE: duplicate theorem names in expectedTheorems"
  if expectedTheorems.length != 63 then
    throwError "AUDIT FAILURE: expected 63 explicit theorem statements, got {expectedTheorems.length}"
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
  unless totalThms == 138 && totalDecls == 306 do
    throwError "AUDIT FAILURE: unexpected Paper14 inventory: {totalThms} namespace theorems, {totalDecls} imported declarations (expected 138 and 306)"
  IO.println s!"AUDIT PASS: {checked}/{checked} explicit named theorems verified. {totalThms} namespace theorem declarations and {totalDecls} imported Paper14 declarations checked. No axioms outside [propext, Classical.choice, Quot.sound]."
