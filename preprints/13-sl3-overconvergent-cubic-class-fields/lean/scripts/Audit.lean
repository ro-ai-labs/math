import Lean
import Paper13

open Lean

/-- Automated CI axiom audit across all 44 declarations in `Paper13`.
    Fails elaboration with a hard error if any declaration depends on `sorryAx`
    or any axiom outside `{propext, Classical.choice, Quot.sound}`. -/
def expectedTheorems : List Name := [
  `Paper13.traceCorrection_self,
  `Paper13.traceCorrection_skew,
  `Paper13.regularizedIntegral_self,
  `Paper13.regularizedIntegral_skew,
  `Paper13.regularizedIntegral_coboundary_invariance,
  `Paper13.torusRegularized_add_left,
  `Paper13.torusRegularized_add_right,
  `Paper13.torusRegularized_neg_left,
  `Paper13.torusRegularized_neg_right,
  `Paper13.torusRegularized_zero_left,
  `Paper13.torusRegularized_zero_right,
  `Paper13.torusRegularized_nsmul_left,
  `Paper13.torusRegularized_zsmul_left,
  `Paper13.torusRegularized_nsmul_right,
  `Paper13.torusRegularized_zsmul_right,
  `Paper13.torusRegularized_matrix_change,
  `Paper13.cubic_signature_classification,
  `Paper13.totally_real_cubic_rank_one_iff,
  `Paper13.complex_cubic_obstruction,
  `Paper13.cubic_rank_one_forces_totally_real_and_odd,
  `Paper13.totally_odd_square_is_totally_even,
  `Paper13.totally_odd_sign_product,
  `Paper13.cross3_dot_linear_combo,
  `Paper13.cross3_self,
  `Paper13.cross3_collinear_mod,
  `Paper13.int_cross3_collinear_dvd,
  `Paper13.quadratic_norm_check,
  `Paper13.frobenius_trace_zero_inversion,
  `Paper13.palindromic_quadratic_root,
  `Paper13.palindromic_quartic_elimination,
  `Paper13.palindromic_quartic_symmetry,
  `Paper13.Gauss.mul_comm,
  `Paper13.Gauss.mul_assoc,
  `Paper13.Gauss.norm_mul,
  `Paper13.Gauss.mul_conj,
  `Paper13.Gauss.conformal_linear_factorization,
  `Paper13.Gauss.conformal_antilinear_factorization,
  `Paper13.Gauss.level13_gaussian_factorizations,
  `Paper13.chi4Mod13_mul,
  `Paper13.chi4Mod13_key_values,
  `Paper13.all_seven_cubic_fields_are_3_inert,
  `Paper13.all_cubic_discriminants,
  `Paper13.all_level_roots_verified,
  `Paper13.d229_exact_sum_of_squares_identity
]

def allowedAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

#eval show MetaM Unit from do
  let env ← getEnv
  if expectedTheorems.eraseDups.length != expectedTheorems.length then
    throwError "AUDIT FAILURE: duplicate theorem names in expectedTheorems"
  let mut checked := 0
  for decl in expectedTheorems do
    if !env.contains decl then
      throwError "AUDIT FAILURE: declaration {decl} does not exist in environment"
    let axioms ← collectAxioms decl
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError "AUDIT FAILURE: {decl} depends on disallowed axiom {ax}"
    checked := checked + 1
  -- Coverage check: audit EVERY theorem (including generated lemmas) in namespace Paper13
  let mut totalThms := 0
  for (n, info) in env.constants.map₁.toList do
    if n.getRoot == `Paper13 then
      if let ConstantInfo.thmInfo _ := info then
        let axioms ← collectAxioms n
        for ax in axioms do
          if !allowedAxioms.contains ax then
            throwError "AUDIT FAILURE: theorem {n} in Paper13 depends on disallowed axiom {ax}"
        totalThms := totalThms + 1
  IO.println s!"AUDIT PASS: all {checked}/44 named theorems exist and are unique; all {totalThms} total theorems in namespace Paper13 depend strictly on subsets of {allowedAxioms}."
