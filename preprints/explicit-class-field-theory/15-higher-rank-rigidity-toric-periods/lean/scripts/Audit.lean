import Lean
import Paper15

open Lean

/-- Local axiom, inventory, and signature-stability audit across all declarations in `Paper15`.
    Fails elaboration with a hard error if any expected theorem is missing, is not a
    theorem, or if any declaration in the imported `Paper15` modules introduces a local
    axiom or depends on `sorryAx`, `Lean.ofReduceBool`, or any axiom outside
    `{propext, Classical.choice, Quot.sound}`. -/
def expectedTheorems : List Name := [
  -- CompactCocycleAndDescent (11)
  `Paper15.act_zero,
  `Paper15.act_neg,
  `Paper15.act_sub,
  `Paper15.cocycle_one,
  `Paper15.cocycle_inv,
  `Paper15.central_scalar_coboundary,
  `Paper15.central_scalar_coboundary_unique,
  `Paper15.s_arithmetic_descent_of_central_scalar,
  `Paper15.compatible_family_vanishes,
  `Paper15.finite_group_cocycle_coboundary,
  `Paper15.finite_group_hom_zero,
  -- FiniteSupportDivisors (8)
  `Paper15.twistedFinsuppAct_apply,
  `Paper15.twistedFinsuppAct_props,
  `Paper15.mem_support_twistedFinsuppAct,
  `Paper15.finsupp_invariant_zero_of_infinite_orbits,
  `Paper15.finsupp_coboundary_unique,
  `Paper15.finsupp_s_arithmetic_descent,
  `Paper15.restrictToInv_cocycle,
  `Paper15.infinite_orbit_of_free_z_action,
  -- ExceptionalUnit (13)
  `Paper15.exceptional_z_mul_conj,
  `Paper15.exceptional_z_add_conj,
  `Paper15.exceptional_z_quadratic,
  `Paper15.exceptional_discriminant,
  `Paper15.exceptional_w_mul_conj,
  `Paper15.exceptional_a_mul_z_eq_w_sq,
  `Paper15.odd_power_trace_divides,
  `Paper15.exceptional_z_eq_ratio_and_sq,
  `Paper15.unit_disc_eq_norm_mul_trace_sub_two,
  `Paper15.trace_sq_div_norm_eq,
  `Paper15.cubicNorm_four_sub_mod4,
  `Paper15.even_card_of_free_involution,
  `Paper15.odd_card_of_unique_involution_fixed_point,
  -- UniformPrimitivity (9)
  `Paper15.primitivity_poly_shift_eq,
  `Paper15.primitivity_poly_pos,
  `Paper15.primitivity_cube_ineq,
  `Paper15.primitivity_all_odd_powers_ineq,
  `Paper15.primitivity_upper_lt_78,
  `Paper15.primitivity_upper_lt_78_of_le,
  `Paper15.uniform_primitivity_contradiction,
  `Paper15.primitivity_R_lt_7,
  `Paper15.primitivity_exp_cap_m_le_7,
  -- TorusCupProduct (9)
  `Paper15.leftCocycleOfMultiplier_isCocycle,
  `Paper15.leftCocycleOfMultiplier_section_change,
  `Paper15.torusCupPairing_eq_det,
  `Paper15.torusCupPairing_coboundary_invariant,
  `Paper15.torusCupPairing_antisymmetric,
  `Paper15.torusCupPairing_exceptional_unit,
  `Paper15.sl3GenG_mul_sl3GenH_comm,
  `Paper15.sl3_torus_generators_det_one,
  `Paper15.sl3_torus_simultaneous_eigenvector,
  -- ChebyshevFrobenius (10)
  `Paper15.phi3_conjugation,
  `Paper15.phi3_disc_cov,
  `Paper15.phi5_disc_cov,
  `Paper15.phi3_psi3_ode_identity,
  `Paper15.phi5_psi5_ode_identity,
  `Paper15.phi3_frobenius_poly_mod3,
  `Paper15.phi5_frobenius_poly_mod5,
  `Paper15.phi3_psi3_laurent,
  `Paper15.phi5_psi5_laurent,
  `Paper15.frobenius_ode_pullback,
  -- ArithmeticCertificates (9)
  `Paper15.base_cubic_discriminants_and_d59_norm2,
  `Paper15.d23_eight_exceptional_members,
  `Paper15.d31_d44_d59_exceptional_members_and_q6679,
  `Paper15.exceptional_conductors_prime,
  `Paper15.primitivity_ten_small_candidates_norms,
  `Paper15.d31_q11_j7_cubed_control,
  `Paper15.all_split_prime_class_number_1_witnesses,
  `Paper15.first_layer_tower_obstruction_norms,
  `Paper15.split_prime_s_unit_matrix,
  -- PeriodCertificates (4)
  `Paper15.d23_beta13_and_beta24_isometry_bases,
  `Paper15.d23_q59_and_q107_p3_period_certificates,
  `Paper15.d23_q107_sl3_cup_product_mod81,
  `Paper15.d23_q107_p5_period_certificate,
  -- IntegralRigidityAndTower (10)
  `Paper15.central_scalar_integral_annihilation,
  `Paper15.central_scalar_integral_coboundary_of_isUnit,
  `Paper15.central_scalar_integral_uniqueness,
  `Paper15.finite_congruence_kernel_vanishes,
  `Paper15.eisenstein_tower_divisor_identity,
  `Paper15.eisenstein_primitive_generator_tower_identity,
  `Paper15.eisenstein_tower_cores_compatible,
  `Paper15.eisenstein_level_one_mass_zero,
  `Paper15.eisenstein_primitive_cusp_period_nonzero,
  `Paper15.eisenstein_cusp_period_nonzero
]

def allowedAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

/-! Typed statement-stability guards across all nine modules. -/
section SignatureStability

example {G E M : Type*} [Group G] [Field E] [AddCommGroup M] [Module E M]
    {act : G → M → M} (hlin : ∀ (g : G) (a : E) (x : M), act g (a • x) = a • act g x)
    {f : G → M} (hf : Paper15.IsOneCocycle act f)
    {c : G} (hcent : ∀ g : G, g * c = c * g)
    {ζ : E} (hζ : ζ ≠ 1) (hc : ∀ x : M, act c x = ζ • x) :
    ∀ g : G, f g = act g ((ζ - 1)⁻¹ • f c) - (ζ - 1)⁻¹ • f c :=
  Paper15.central_scalar_coboundary hlin hf hcent hζ hc

example {G E M V : Type*} [Group G] [Field E]
    [AddCommGroup M] [Module E M] [AddCommGroup V] [Module E V]
    {act : G → M → M} (hact : Paper15.LeftActionProps G M act)
    {f : G → M} (hf : Paper15.IsOneCocycle act f)
    (Δ : Set G) (hΔ : ∀ γ ∈ Δ, f γ = 0)
    (π : M →ₗ[E] V) {ζ : E} (hζ : ζ ≠ 1)
    (g : G) (hw : ∃ γ ∈ Δ, g⁻¹ * γ * g ∈ Δ ∧ ∀ x : M, π (act γ x) = ζ • π x) :
    π (f g) = 0 :=
  Paper15.s_arithmetic_descent_of_central_scalar hact hf Δ hΔ π hζ g hw

example {G X E : Type*} [Group G] [MulAction G X] [CommRing E]
    (η : G →* Eˣ)
    {f : G → (X →₀ E)} (hf : Paper15.IsOneCocycle (Paper15.twistedFinsuppAct η) f)
    (Δ : Subgroup G) (hΔ : ∀ γ ∈ Δ, f γ = 0)
    (g : G)
    (hinf : ∀ x : X, (Set.range (fun γ : ↥(Δ ⊓ Δ.map (MulAut.conj g)) => (γ : G) • x)).Infinite) :
    f g = 0 :=
  Paper15.finsupp_s_arithmetic_descent η hf Δ hΔ g hinf

example {q t : ℝ} {m : ℕ}
    (hq : 78 ≤ q) (ht : 1 < t) (hm : 3 ≤ m)
    (hupper : q ≤ 4 * (t + t⁻¹ + 2) ^ 2)
    (hlower : (15 : ℝ) / 8 ≤ t → 4 * (t ^ m - 2 - t⁻¹ ^ m) ^ 2 - 1 ≤ q) :
    False :=
  Paper15.uniform_primitivity_contradiction hq ht hm hupper hlower

example {t : ℝ} {m : ℕ} (ht : (13 : ℝ) / 10 < t) (hRm : t ^ m < 7) : m ≤ 7 :=
  Paper15.primitivity_exp_cap_m_le_7 ht hRm

example {G X L : Type*} [Group G] [MulAction G X] [CommRing L]
    {μ : G → X → L} (hμ : Paper15.IsAdditiveProjMultiplier μ) :
    Paper15.IsLeftActionCocycle (Paper15.leftCocycleOfMultiplier μ) :=
  Paper15.leftCocycleOfMultiplier_isCocycle hμ

example {G X L : Type*} [Group G] [MulAction G X] [CommRing L]
    (Jplus Jminus : G → X → L) {g h : G} {xp xm : X}
    (hg : g • xm = xm) (hh : h • xm = xm) :
    Paper15.torusCupPairing Jplus Jminus g h xp xm =
      Jplus g xp * Jminus h xm - Jplus h xp * Jminus g xm :=
  Paper15.torusCupPairing_eq_det Jplus Jminus hg hh

example {C : Type*} [Fintype C] [DecidableEq C]
    (σ : C → C) (hinv : ∀ x, σ (σ x) = x) (e : C)
    (hfix : ∀ x, σ x = x ↔ x = e) :
    Odd (Fintype.card C) :=
  Paper15.odd_card_of_unique_involution_fixed_point σ hinv e hfix

example : Paper15.phi3 (Polynomial.X : Polynomial (ZMod 3)) = Polynomial.X ^ 3 :=
  Paper15.phi3_frobenius_poly_mod3

example {K : Type*} [Field K] {X Φ Ψ dΦ dΨ G dG p : K} (hp : p ≠ 0)
    (hcov : Φ * (Φ - 4) = Ψ ^ 2 * (X * (X - 4)))
    (hdΦ : dΦ = p * Ψ)
    (hbal : X * (X - 4) * dΨ + (X - 2) * Ψ = p * (Φ - 2))
    (hode : Φ * (Φ - 4) * dG + (Φ - 2) * G = 1) :
    X * (X - 4) * ((dΨ * G + Ψ * dG * dΦ) / p) + (X - 2) * (Ψ * G / p) = 1 :=
  Paper15.frobenius_ode_pullback hp hcov hdΦ hbal hode

example (a0 a1 a2 f0 f1 f2 : ℤ) :
    4 ∣ (Paper15.cubicNorm (4 - a0) (-a1) (-a2) f0 f1 f2 +
      Paper15.cubicNorm a0 a1 a2 f0 f1 f2) :=
  Paper15.cubicNorm_four_sub_mod4 a0 a1 a2 f0 f1 f2

example :
    Paper15.primitivityCandidateNorms 4 2 = (-107, 16, 16, 729) ∧
    Paper15.primitivityCandidateNorms 6 10 = (-211, 4, 256, 1681) ∧
    Paper15.primitivityCandidateNorms 3 (-1) = (-176, 16, 361, 19321) ∧
    Paper15.primitivityCandidateNorms 4 3 = (-31, 1, 81, 169) ∧
    Paper15.primitivityCandidateNorms 5 7 = (-44, 4, 121, 169) ∧
    Paper15.primitivityCandidateNorms 3 1 = (-76, 4, 841, 1681) ∧
    Paper15.primitivityCandidateNorms 4 5 = (-23, 25, 121, 729) ∧
    Paper15.primitivityCandidateNorms 3 2 = (-23, 25, 361, 64) ∧
    Paper15.primitivityCandidateNorms 4 6 = (-139, 64, 1296, 19321) ∧
    Paper15.primitivityCandidateNorms 3 4 = (-31, 121, 961, 10816) :=
  Paper15.primitivity_ten_small_candidates_norms

example :
    Paper15.checkExceptionalMember 1 0 (-3) 11 9 = true ∧
    Paper15.checkExceptionalMember 1 0 (-1) 47 12 = true ∧
    Paper15.checkExceptionalMember 1 0 1 67 4 = true ∧
    Paper15.checkExceptionalMember 1 0 5 167 144 = true ∧
    Paper15.checkExceptionalMember (-1) (-1) 1 43 4 = true ∧
    Paper15.checkExceptionalMember (-1) (-1) (-1) 83 21 = true ∧
    Paper15.checkExceptionalMember (-1) (-1) (-5) 163 100 = true ∧
    Paper15.checkExceptionalMember 2 0 (-1) 31 8 = true ∧
    Paper15.checkExceptionalMember 2 0 1 71 4 = true ∧
    Paper15.checkExceptionalMember 1 0 19 6679 5991 = true :=
  Paper15.d31_d44_d59_exceptional_members_and_q6679

example :
    Paper15.checkSplitWitness (-1) 0 1 (0, -1, 0) 5 1 3 5 = true ∧
    Paper15.checkSplitWitness (-1) 0 (-7) (-1, 0, 1) 5 1 3 5 = true ∧
    Paper15.checkSplitWitness (-1) 0 (-7) (-1, -1, 2) 7 1 2 7 = true ∧
    Paper15.checkSplitWitness (-1) 0 (-11) (0, 0, 1) 2 3 0 8 = true ∧
    Paper15.checkSplitWitness (-1) 0 (-11) (-1, 0, 1) 5 1 3 5 = true ∧
    Paper15.checkSplitWitness (-1) 0 (-9) (-1, 0, 1) 2 3 0 8 = true ∧
    Paper15.checkSplitWitness (-1) 0 (-15) (-2, 1, 1) 2 3 0 8 = true ∧
    Paper15.checkSplitWitness (-1) 0 (-15) (-1, 0, 1) 5 1 3 5 = true ∧
    Paper15.checkSplitWitness 1 0 5 (0, 1, 0) 2 3 0 8 = true ∧
    Paper15.checkSplitWitness (-1) (-1) 1 (0, -1, -1) 7 1 4 7 = true ∧
    Paper15.checkSplitWitness (-1) (-1) (-1) (-1, -2, -2) 11 1 2 11 = true ∧
    Paper15.checkSplitWitness (-1) (-1) (-5) (-1, 1, 0) 7 1 4 7 = true ∧
    Paper15.checkSplitWitness (-1) (-1) (-5) (-2, -2, 2) 11 1 4 11 = true ∧
    Paper15.checkSplitWitness (-1) (-1) (-5) (-1, -1, 1) 13 1 6 13 = true ∧
    Paper15.checkSplitWitness (-1) (-1) (-5) (1, 2, -1) 17 1 3 17 = true ∧
    Paper15.checkSplitWitness 2 0 1 (0, -1, -1) 13 1 2 13 = true :=
  Paper15.all_split_prime_class_number_1_witnesses

example :
    Paper15.mPow23Opt (0, 1, 0) 13 9 = some (7, 3, 0) ∧
    Paper15.mPow23Opt (0, 1, 0) 13 3 = some (1, 0, 0) ∧
    Paper15.mPow23Opt (0, 1, 0) 1 3 ≠ some (1, 0, 0) ∧
    Paper15.mPow23Opt (0, 1, 0) 24 25 = some (1, 15, 0) ∧
    Paper15.mPow23Opt (0, 1, 0) 24 5 = some (1, 0, 0) ∧
    Paper15.mPow23Opt (0, 1, 0) 8 5 = some (2, 3, 2) ∧
    Paper15.mPow23Opt (0, 1, 0) 12 5 = some (0, 4, 2) ∧
    Paper15.mPow23Opt (0, 1, 0) 1 5 ≠ some (1, 0, 0) :=
  Paper15.d23_beta13_and_beta24_isometry_bases

example {G X L : Type*} [Group G] [MulAction G X] [CommRing L]
    (J : G → X → L) {g h : G} {xp xm : X} {lW lWc lEps : L}
    (hgm : g • xm = xm) (hhm : h • xm = xm)
    (h1 : J g xp = lW) (h2 : J g xm = lWc)
    (h3 : J h xp = lEps) (h4 : J h xm = lEps) :
    Paper15.torusCupPairing J J g h xp xm = (lW - lWc) * lEps :=
  Paper15.torusCupPairing_exceptional_unit J hgm hhm h1 h2 h3 h4

example :
    let t23 : Paper15.E1Elem := ((13, 19, -23), (-75, -57, 86), (-44, -38, 54))
    let t31 : Paper15.E1Elem := ((20, -13, -22), (-1, 0, 3), (-7, 5, 7))
    let addC (v : Paper15.E1Elem) (c : ℤ) : Paper15.E1Elem := ((v.1.1 + c, v.1.2.1, v.1.2.2), v.2.1, v.2.2)
    let subFrom2 (v : Paper15.E1Elem) : Paper15.E1Elem := ((2 - v.1.1, -v.1.2.1, -v.1.2.2),
      Paper15.cScale (-1) v.2.1, Paper15.cScale (-1) v.2.2)
    let u23 : Paper15.E1Elem := addC (Paper15.e1Mul t23 t23 (-1)) (-2)
    let u31 : Paper15.E1Elem := addC (Paper15.e1Mul t31 t31 1) (-2)
    Paper15.e1NormChecked t23 (-1) = some 4448252152 ∧
    Paper15.e1NormChecked (addC t23 2) (-1) = some 2534464 ∧
    Paper15.e1NormChecked (subFrom2 t23) (-1) = some 95735836864 ∧
    Paper15.e1NormChecked (addC u23 2) (-1) = some 19786947207772631104 ∧
    Paper15.e1NormChecked (subFrom2 u23) (-1) = some 242639032041680896 ∧
    Paper15.e1NormChecked t31 1 = some 1399357 ∧
    Paper15.e1NormChecked (addC t31 2) 1 = some 39275289 ∧
    Paper15.e1NormChecked (subFrom2 t31) 1 = some 1822139 ∧
    Paper15.e1NormChecked (addC u31 2) 1 = some 1958200013449 ∧
    Paper15.e1NormChecked (subFrom2 u31) 1 = some 71565035823171 :=
  Paper15.first_layer_tower_obstruction_norms

example :
    let m8 : Nat := 6561
    let inv2_8 : Nat := 3281
    let A59 : Paper15.MTriple := (0, 1, 0)
    let D59 : Paper15.MTriple := Paper15.mMul23 A59 (Paper15.mSub A59 (4, 0, 0) m8) m8
    let Y59 : Paper15.MTriple := (5276, 5015, 1160)
    let G59 : Paper15.MTriple := (1689, 3294, 5934)
    let Z59 : Paper15.MTriple × Paper15.MTriple :=
      (Paper15.mScale inv2_8 (Paper15.mSub A59 (2, 0, 0) m8) m8, (inv2_8, 0, 0))
    let pow59 := Paper15.qPow23Opt Z59 (728 * 81) D59 m8
    let A107 : Paper15.MTriple := Paper15.toMod (Paper15.cPowUnit (-7) (-1) 0) m8
    let D107 : Paper15.MTriple := Paper15.mMul23 A107 (Paper15.mSub A107 (4, 0, 0) m8) m8
    let Y107 : Paper15.MTriple := (2572, 4092, 3427)
    let G107 : Paper15.MTriple := (4395, 5424, 1725)
    let Z107 : Paper15.MTriple × Paper15.MTriple :=
      (Paper15.mScale inv2_8 (Paper15.mSub A107 (2, 0, 0) m8) m8, (inv2_8, 0, 0))
    let pow107 := Paper15.qPow23Opt Z107 (728 * 81) D107 m8
    Paper15.mMul23 Y59 Y59 m8 = D59 ∧
    Paper15.mMul23 Y59 G59 m8 = (2178, 942, 2517) ∧
    pow59 = some ((1, 0, 0), Paper15.mScale ((728 * 81) % m8) G59 m8) ∧
    Paper15.mMul23 Y107 Y107 m8 = D107 ∧
    Paper15.mMul23 Y107 G107 m8 = (5697, 2394, 4893) ∧
    pow107 = some ((1, 0, 0), Paper15.mScale ((728 * 81) % m8) G107 m8) :=
  Paper15.d23_q59_and_q107_p3_period_certificates

example :
    let m8 : Nat := 6561
    let m4 : Nat := 81
    let inv2_8 : Nat := 3281
    let inv26_m4 : Nat := 53
    let A : Paper15.MTriple := Paper15.toMod (Paper15.cPowUnit (-7) (-1) 0) m8
    let Y : Paper15.MTriple := (2572, 4092, 3427)
    let G : Paper15.MTriple := (4395, 5424, 1725)
    let Wp : Paper15.MTriple := Paper15.mScale inv2_8 (Paper15.mAdd A Y m8) m8
    let Wm : Paper15.MTriple := Paper15.mScale inv2_8 (Paper15.mSub A Y m8) m8
    let eps : Paper15.MTriple := (0, 1, 0)
    let log3_m4_opt (u : Paper15.MTriple) : Option Paper15.MTriple :=
      match Paper15.mPow23Opt u (26 * 81) m8 with
      | none => none
      | some r =>
        let r0 := (r.1 + m8 - 1) % m8
        if r0 % 81 == 0 && r.2.1 % 81 == 0 && r.2.2 % 81 == 0 then
          some (Paper15.mScale inv26_m4 (r0 / 81, r.2.1 / 81, r.2.2 / 81) m4)
        else
          none
    let YG8 := Paper15.mMul23 Y G m8
    let YG4 : Paper15.MTriple := (YG8.1 % m4, YG8.2.1 % m4, YG8.2.2 % m4)
    (26 * inv26_m4) % m4 = 1 ∧
    Paper15.mMul23 Wp Wm m8 = A ∧
    (match log3_m4_opt Wp, log3_m4_opt Wm, log3_m4_opt eps with
     | some lWp, some lWm, some leps =>
       let cup := Paper15.mSub (Paper15.mMul23 lWp leps m4) (Paper15.mMul23 leps lWm m4) m4
       let rhs := Paper15.mMul23 leps YG4 m4
       (cup == rhs) && (cup == (45, 18, 63))
     | _, _, _ => false) = true :=
  Paper15.d23_q107_sl3_cup_product_mod81

example :
    let m6 : Nat := 15625
    let inv2_6 : Nat := 7813
    let A : Paper15.MTriple := Paper15.toMod (Paper15.cPowUnit (-7) (-1) 0) m6
    let D : Paper15.MTriple := Paper15.mMul23 A (Paper15.mSub A (4, 0, 0) m6) m6
    let G5 : Paper15.MTriple := (245, 450, 395)
    let Z : Paper15.MTriple × Paper15.MTriple :=
      (Paper15.mScale inv2_6 (Paper15.mSub A (2, 0, 0) m6) m6, (inv2_6, 0, 0))
    ((Paper15.qPow23Opt Z 624 D m6).bind (fun Z624 => Paper15.qPow23Opt Z624 125 D m6)) =
      some ((1, 0, 0), Paper15.mScale ((624 * 125) % m6) G5 m6) :=
  Paper15.d23_q107_p5_period_certificate

example {G R M : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    {act : G → M → M} {f : G → M} (hf : Paper15.IsOneCocycle act f)
    {c : G} (hcent : ∀ g : G, g * c = c * g) {ζ : R} (hc : ∀ x : M, act c x = ζ • x) (g : G) :
    (ζ - 1) • f g = act g (f c) - f c :=
  Paper15.central_scalar_integral_annihilation hf hcent hc g

example {G R M : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    {act : G → M → M} (hlin : ∀ (g : G) (a : R) (x : M), act g (a • x) = a • act g x)
    {f : G → M} (hf : Paper15.IsOneCocycle act f)
    {c : G} (hcent : ∀ g : G, g * c = c * g) {ζ : R} (hu : IsUnit (ζ - 1))
    (hc : ∀ x : M, act c x = ζ • x) :
    Paper15.IsCoboundary act f :=
  Paper15.central_scalar_integral_coboundary_of_isUnit hlin hf hcent hu hc

example {G R M : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    [NoZeroSMulDivisors R M] {act : G → M → M} {c : G} {ζ : R} (hζ : ζ ≠ 1)
    (hc : ∀ x : M, act c x = ζ • x) {b₁ b₂ : M}
    (h : ∀ g : G, act g b₁ - b₁ = act g b₂ - b₂) : b₁ = b₂ :=
  Paper15.central_scalar_integral_uniqueness hζ hc h

example {G W : Type*} [Group G] [AddCommGroup W] {act : G → W → W}
    (hact : Paper15.LeftActionProps G W act)
    (htf : ∀ (n : ℕ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    {f : G → W} (hf : Paper15.IsOneCocycle act f)
    {C : Subgroup G} [Fintype C] (htriv : ∀ c ∈ C, ∀ w : W, act c w = w) (c : C) :
    f c = 0 :=
  Paper15.finite_congruence_kernel_vanishes hact htf hf htriv c

open Classical in
example (d p n : ℕ) [Fact (Nat.Prime p)] (hn : 1 ≤ n)
    (x0 : ZMod (p ^ (n + 1))) (xt : Fin (d - 1) → ZMod (p ^ (n + 1))) :
    ((Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
      Paper15.inLineSubgroup d p n (n + 1) x0 (Paper15.cosetTailAct d p n a x0 xt))).card : ℤ) =
    (p ^ (d - 1) : ℤ) * (if Paper15.inLineSubgroup d p n n x0 xt then 1 else 0) +
      (if Paper15.inPullbackLine d p n n x0 xt then 1 else 0) -
      (if Paper15.inPullbackLine d p n (n - 1) x0 xt then 1 else 0) :=
  Paper15.eisenstein_tower_divisor_identity d p n hn x0 xt

open Classical in
example (d p n : ℕ) [Fact (Nat.Prime p)] (hn : 1 ≤ n)
    (x0 : ZMod (p ^ (n + 1))) (xt : Fin (d - 1) → ZMod (p ^ (n + 1))) :
    ((Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
      Paper15.inLineSubgroup d p n (n + 1) x0 (Paper15.cosetTailAct d p n a x0 xt) ∧
        ¬ Paper15.inLineSubgroup d p n n x0 (Paper15.cosetTailAct d p n a x0 xt))).card : ℤ) =
    (if Paper15.inPullbackLine d p n n x0 xt ∧ ¬ Paper15.inPullbackLine d p n (n - 1) x0 xt then 1 else 0) :=
  Paper15.eisenstein_primitive_generator_tower_identity d p n hn x0 xt

example {M : Type*} [AddCommGroup M] (cores : M →+ M) (q : ℤ)
    (E_prev E_curr E_next : M)
    (hnext : cores E_next = q • E_curr + (E_curr - E_prev))
    (hcurr : cores E_curr = q • E_curr) :
    cores (E_next - E_curr) = E_curr - E_prev :=
  Paper15.eisenstein_tower_cores_compatible cores q E_prev E_curr E_next hnext hcurr

example {M : Type*} [AddCommGroup M] (cores₁ : M →+ M) (m : ℤ) (E₀ E₁ : M)
    (hE₁ : cores₁ E₁ = m • E₀ + E₀) (hE₀ : cores₁ E₀ = (m + 1) • E₀) :
    cores₁ (E₁ - E₀) = 0 :=
  Paper15.eisenstein_level_one_mass_zero cores₁ m E₀ E₁ hE₁ hE₀

example {F : Type*} [Field F] [CharZero F] {d p : ℕ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    {B : F} (hB : B ≠ 0) :
    (((p - 1 : ℕ) : F) / (d : F)) * B ≠ 0 :=
  Paper15.eisenstein_primitive_cusp_period_nonzero hd hp hB

example {F : Type*} [Field F] [CharZero F] {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p)
    {perE0 perE1 perB1 : F} (hE1 : perE1 = perB1)
    (hE0 : perE0 = ((p ^ (d - 1) : ℕ) : F) * perB1) (hB1 : perB1 ≠ 0) :
    perE1 - perE0 = (1 - ((p ^ (d - 1) : ℕ) : F)) * perB1 ∧ perE1 - perE0 ≠ 0 :=
  Paper15.eisenstein_cusp_period_nonzero hd hp hE1 hE0 hB1

end SignatureStability

#eval show MetaM Unit from do
  let env ← getEnv
  if expectedTheorems.eraseDups.length != expectedTheorems.length then
    throwError "AUDIT FAILURE: duplicate theorem names in expectedTheorems"
  if expectedTheorems.length != 83 then
    throwError "AUDIT FAILURE: expected 83 explicit theorem statements, got {expectedTheorems.length}"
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
    if modName.getRoot == `Paper15 then
      totalDecls := totalDecls + 1
      if let .axiomInfo _ := info then
        throwError "AUDIT FAILURE: unapproved local axiom {n} in {modName}"
      if let .thmInfo _ := info then
        if n.getRoot == `Paper15 then totalThms := totalThms + 1
      let axs ← collectAxioms n
      for ax in axs do
        if !allowedAxioms.contains ax then
          throwError "AUDIT FAILURE: declaration {n} in {modName} uses disallowed axiom {ax}"
  unless totalThms == 145 && totalDecls == 226 do
    throwError "AUDIT FAILURE: unexpected Paper15 inventory: {totalThms} namespace theorems, {totalDecls} imported declarations (expected 145 and 226)"
  IO.println s!"AUDIT PASS: {checked}/{checked} explicit named theorems verified. {totalThms} namespace theorem declarations and {totalDecls} imported Paper15 declarations checked. No axioms outside [propext, Classical.choice, Quot.sound]."
