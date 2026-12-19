import Lean
import Paper13

open Lean

/-! ### Typed Signature-Stability Guards (25 headline theorems across all 4 modules) -/

section SignatureGuards

-- Module 1: Paper13.TraceRegularization (all 10 cellular cohomological theorems + 3 abstract guards)
example {R : Type*} [CommRing R] (Φ : R → R → R) (w h L : R → R) (c u₁ u₂ : R) :
    Paper13.regularizedIntegral
      (fun x y => Φ x y + c * (h x * L y - h y * L x))
      (fun x => w x - c * h x) L u₁ u₂ =
    Paper13.regularizedIntegral Φ w L u₁ u₂ :=
  Paper13.regularizedIntegral_coboundary_invariance Φ w h L c u₁ u₂

example {R G : Type*} [CommRing R] [AddCommGroup G]
    (Φ : G → G → R) (w L : G →+ R)
    (h_self : ∀ x, Φ x x = 0) (h_skew : ∀ x y, Φ y x = -Φ x y)
    (h_zeroL : ∀ y, Φ 0 y = 0) (h_zeroR : ∀ x, Φ x 0 = 0)
    (h_addL : ∀ x y z, Φ (x + y) z = Φ x z + Φ y z)
    (h_addR : ∀ x y z, Φ x (y + z) = Φ x y + Φ x z)
    (h_negL : ∀ x y, Φ (-x) y = -Φ x y) (h_negR : ∀ x y, Φ x (-y) = -Φ x y)
    (a b c d : ℤ) (u₁ u₂ : G) :
    Paper13.torusRegularized Φ w L (a • u₁ + b • u₂) (c • u₁ + d • u₂) =
      ((a * d - b * c : ℤ) : R) * Paper13.torusRegularized Φ w L u₁ u₂ :=
  Paper13.torusRegularized_matrix_change Φ w L h_self h_skew h_zeroL h_zeroR
    h_addL h_addR h_negL h_negR a b c d u₁ u₂

example {R T C0 C1 C2 C3 : Type*} [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]
    (D : Paper13.CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F F' : C2) (B₃ : C3)
    (hF : F' = F + D.d3 B₃) :
    Paper13.cellularPairing D g₁ g₂ P₁ P₂ F' = Paper13.cellularPairing D g₁ g₂ P₁ P₂ F :=
  Paper13.cellularPairing_filling_invariant D g₁ g₂ P₁ P₂ F F' B₃ hF

example {R T C0 C1 C2 C3 : Type*} [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]
    (D : Paper13.CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F B₁ : C2)
    (hbdry : D.d2 F = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂)) :
    let P₁' := P₁ + D.d2 B₁
    let F' := F + B₁ - D.act2 g₂ B₁
    D.d2 F' = (P₁' - D.act1 g₂ P₁') + (D.act1 g₁ P₂ - P₂) ∧
    Paper13.cellularPairing D g₁ g₂ P₁' P₂ F' = Paper13.cellularPairing D g₁ g₂ P₁ P₂ F :=
  Paper13.cellularPairing_path1_invariant D g₁ g₂ P₁ P₂ F B₁ hbdry

example {R T C0 C1 C2 C3 : Type*} [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]
    (D : Paper13.CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F B₂ : C2)
    (hbdry : D.d2 F = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂)) :
    let P₂' := P₂ + D.d2 B₂
    let F' := F + D.act2 g₁ B₂ - B₂
    D.d2 F' = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂' - P₂') ∧
    Paper13.cellularPairing D g₁ g₂ P₁ P₂' F' = Paper13.cellularPairing D g₁ g₂ P₁ P₂ F :=
  Paper13.cellularPairing_path2_invariant D g₁ g₂ P₁ P₂ F B₂ hbdry

example {R T C0 C1 C2 C3 : Type*} [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]
    (D : Paper13.CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ Q : C1) (F : C2) :
    let P₁' := P₁ + (D.act1 g₁ Q - Q)
    let P₂' := P₂ + (D.act1 g₂ Q - Q)
    (P₁' - D.act1 g₂ P₁') + (D.act1 g₁ P₂' - P₂') =
      (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂) ∧
    Paper13.cellularPairing D g₁ g₂ P₁' P₂' F = Paper13.cellularPairing D g₁ g₂ P₁ P₂ F :=
  Paper13.cellularPairing_basepoint_invariant D g₁ g₂ P₁ P₂ Q F

example {R T C0 C1 C2 C3 : Type*} [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]
    (D : Paper13.CellularTorusData R T C0 C1 C2 C3)
    (c : C0 →+ R) (hc : ∀ g x, c (D.act0 g x) = c x)
    (g₁ g₂ : T) (x₀ : C0) (P₁ P₂ : C1) (F : C2)
    (hP₁ : D.d1 P₁ = D.act0 g₁ x₀ - x₀)
    (hP₂ : D.d1 P₂ = D.act0 g₂ x₀ - x₀) :
    c (D.d1 P₁) = 0 ∧
    c (D.d1 P₂) = 0 ∧
    D.A F + (D.w P₁ + c (D.d1 P₁)) * D.L g₂ - (D.w P₂ + c (D.d1 P₂)) * D.L g₁ =
      Paper13.cellularPairing D g₁ g₂ P₁ P₂ F :=
  Paper13.cellularPairing_cocycle_shift_invariant D c hc g₁ g₂ x₀ P₁ P₂ F hP₁ hP₂

example {R T C0 C1 C2 C3 : Type*} [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]
    (D : Paper13.CellularTorusData R T C0 C1 C2 C3)
    (B b : C1 →+ R) (hB : ∀ g p, B (D.act1 g p) = B p + D.L g * b p)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F : C2)
    (hbdry : D.d2 F = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂)) :
    (D.A F + B (D.d2 F)) + (D.w P₁ + b P₁) * D.L g₂ - (D.w P₂ + b P₂) * D.L g₁ =
      Paper13.cellularPairing D g₁ g₂ P₁ P₂ F :=
  Paper13.cellularPairing_gauge_invariant D B b hB g₁ g₂ P₁ P₂ F hbdry

example {R T C0 C1 C2 C3 : Type*} [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]
    (D : Paper13.CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F : C2)
    (hbdry : D.d2 F = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂)) :
    D.M F = 0 :=
  Paper13.cellularPairing_torus_mass_zero D g₁ g₂ P₁ P₂ F hbdry

example {R T C0 C1 C2 C3 : Type*} [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]
    (D : Paper13.CellularTorusData R T C0 C1 C2 C3) (g : T) (P : C1) :
    Paper13.cellularPairing D g g P P 0 = 0 :=
  Paper13.cellularPairing_self D g P

example {R T C0 C1 C2 C3 : Type*} [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]
    (D : Paper13.CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F : C2)
    (hbdry : D.d2 F = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂)) :
    D.d2 (-F) = (P₂ - D.act1 g₁ P₂) + (D.act1 g₂ P₁ - P₁) ∧
    Paper13.cellularPairing D g₂ g₁ P₂ P₁ (-F) = -Paper13.cellularPairing D g₁ g₂ P₁ P₂ F :=
  Paper13.cellularPairing_skew D g₁ g₂ P₁ P₂ F hbdry

example {R T C0 C1 C2 C3 : Type*} [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]
    (D : Paper13.CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ g₃ : T) (P₁ P₂ P₃ : C1) (F₁₂ F₁₃ : C2)
    (hbdry12 : D.d2 F₁₂ = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂))
    (hbdry13 : D.d2 F₁₃ = (P₁ - D.act1 g₃ P₁) + (D.act1 g₁ P₃ - P₃)) :
    let P₂₃ := P₂ + D.act1 g₂ P₃
    let F₁₂₃ := F₁₂ + D.act2 g₂ F₁₃
    D.d2 F₁₂₃ = (P₁ - D.act1 (g₂ * g₃) P₁) + (D.act1 g₁ P₂₃ - P₂₃) ∧
    Paper13.cellularPairing D g₁ (g₂ * g₃) P₁ P₂₃ F₁₂₃ =
      Paper13.cellularPairing D g₁ g₂ P₁ P₂ F₁₂ + Paper13.cellularPairing D g₁ g₃ P₁ P₃ F₁₃ :=
  Paper13.cellularPairing_add_right D g₁ g₂ g₃ P₁ P₂ P₃ F₁₂ F₁₃ hbdry12 hbdry13

-- Module 2: Paper13.ComplexCubicObstruction (3 headline guards)
example (sig : Paper13.Signature) (hdeg : sig.degree = 3) :
    (sig.r1 = 3 ∧ sig.r2 = 0) ∨ (sig.r1 = 1 ∧ sig.r2 = 1) :=
  Paper13.cubic_signature_classification sig hdeg

example (r1_even s_split : ℕ) (hsplit : 1 ≤ s_split) :
    2 ≤ Paper13.starkVanishingOrder ⟨1, 1⟩ r1_even s_split :=
  Paper13.complex_cubic_obstruction r1_even s_split hsplit

example (sig : Paper13.Signature) (hdeg : sig.degree = 3)
    (r1_even s_split : ℕ) (hsplit : 1 ≤ s_split)
    (hord : Paper13.starkVanishingOrder sig r1_even s_split = 1) :
    sig.r1 = 3 ∧ sig.r2 = 0 ∧ r1_even = 0 ∧ s_split = 1 :=
  Paper13.cubic_rank_one_forces_totally_real_and_odd sig hdeg r1_even s_split hsplit hord

-- Module 3: Paper13.CrossProductSynthesis (5 headline guards)
example {R : Type*} [CommRing R] (w w_inv : R × R × R) (a b : R) :
    Paper13.dot3 (Paper13.cross3 w w_inv) (Paper13.add3 (Paper13.smul3 a w) (Paper13.smul3 b w_inv)) = 0 :=
  Paper13.cross3_dot_linear_combo w w_inv a b

example (w w_inv : ℤ × ℤ × ℤ) (M k c₂ : ℤ) :
    let T := Paper13.add3 (Paper13.smul3 (M * k) w) (Paper13.smul3 c₂ w_inv)
    let C := Paper13.cross3 T w_inv
    M ∣ C.1 ∧ M ∣ C.2.1 ∧ M ∣ C.2.2 :=
  Paper13.int_cross3_collinear_dvd w w_inv M k c₂

example {R : Type*} [CommRing R] (σ : R →+* R) (hσ3 : ∀ x, σ (σ (σ x)) = x) (L : R) :
    let X := L - σ L
    let TrL := L + σ L + σ (σ L)
    (X + σ X + σ (σ X) = 0) ∧
    (2 * X + σ X = 3 * L - TrL) ∧
    (σ TrL = TrL) :=
  Paper13.frobenius_trace_zero_inversion σ hσ3 L

example {R : Type*} [CommRing R] (d A B s δ Y : R) (hs : s ^ 2 = δ) :
    (d * Y ^ 2 - (A + B * s) * Y + d) * (d * Y ^ 2 - (A - B * s) * Y + d) =
      d ^ 2 * (Y ^ 4 + 1) - 2 * d * A * (Y ^ 3 + Y) + (A ^ 2 - B ^ 2 * δ + 2 * d ^ 2) * Y ^ 2 :=
  Paper13.palindromic_quartic_elimination d A B s δ Y hs

example {R : Type*} [CommRing R] (d A B δ Y Y_inv : R) (hY : Y * Y_inv = 1) :
    let Q4 (Z : R) :=
      d ^ 2 * (Z ^ 4 + 1) - 2 * d * A * (Z ^ 3 + Z) + (A ^ 2 - B ^ 2 * δ + 2 * d ^ 2) * Z ^ 2
    Y ^ 4 * Q4 Y_inv = Q4 Y :=
  Paper13.palindromic_quartic_symmetry d A B δ Y Y_inv hY

-- Module 4: Paper13.QuarticConformalAndGaussian (5 headline guards)
example {R : Type*} [CommRing R] (A B C D L₁ L₂ : R) (h1 : A = D) (h2 : B = -C) :
    (⟨A * L₁ + B * L₂, C * L₁ + D * L₂⟩ : Paper13.Gauss R) =
      Paper13.Gauss.mul ⟨A, -B⟩ ⟨L₁, L₂⟩ :=
  Paper13.Gauss.conformal_linear_factorization A B C D L₁ L₂ h1 h2

example {R : Type*} [CommRing R] (A B C D L₁ L₂ : R) (h1 : A = -D) (h2 : B = C) :
    (⟨A * L₁ + B * L₂, C * L₁ + D * L₂⟩ : Paper13.Gauss R) =
      Paper13.Gauss.mul ⟨A, B⟩ ⟨L₁, -L₂⟩ :=
  Paper13.Gauss.conformal_antilinear_factorization A B C D L₁ L₂ h1 h2

example : ∀ a b : ZMod 13,
    Paper13.chi4Mod13 (a * b) = Paper13.Gauss.mul (Paper13.chi4Mod13 a) (Paper13.chi4Mod13 b) :=
  Paper13.chi4Mod13_mul

example : Paper13.hasNoRootMod3 (-2) (-4) 1 ∧ Paper13.hasNoRootMod3 (-3) (-7) (-2) ∧
    Paper13.hasNoRootMod3 (-3) (-7) (-1) ∧ Paper13.hasNoRootMod3 (-3) (-4) 4 ∧
    Paper13.hasNoRootMod3 (-1) (-14) 1 ∧ Paper13.hasNoRootMod3 (-3) (-13) 2 ∧
    Paper13.hasNoRootMod3 (-5) (-11) 2 ∧ Paper13.hasNoRootMod3 (-4) 0 1 :=
  Paper13.all_seven_cubic_fields_are_3_inert

example (y : ℤ) : (2 - 2 * y) ^ 2 + 1 ^ 2 = 5 - 8 * y + 4 * y ^ 2 :=
  Paper13.d229_exact_sum_of_squares_identity y

end SignatureGuards

/-- Automated CI axiom audit across all 54 declarations in `Paper13`.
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
  `Paper13.cellularPairing_filling_invariant,
  `Paper13.cellularPairing_path1_invariant,
  `Paper13.cellularPairing_path2_invariant,
  `Paper13.cellularPairing_basepoint_invariant,
  `Paper13.cellularPairing_cocycle_shift_invariant,
  `Paper13.cellularPairing_gauge_invariant,
  `Paper13.cellularPairing_torus_mass_zero,
  `Paper13.cellularPairing_self,
  `Paper13.cellularPairing_skew,
  `Paper13.cellularPairing_add_right,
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
  IO.println s!"AUDIT PASS: all {checked}/54 named theorems exist and are unique (25 typed signature guards); all {totalThms} total theorems in namespace Paper13 depend strictly on subsets of {allowedAxioms}."
