import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic
import Paper9.GrossStarkCertificates

/-!
# Paper 10, Module 2: Pure-Kernel Certificates for All 8 Non-Torsion Odd-Genus
# Gross–Stark `p`-Units, Full Narrow Hilbert Class Field Completion for `D = 777`,
# Unprojected Factorization, and the Brand-New Complementary `D_16` Unit at `D = 905`

Proves inside the pure Lean 4.36.0 kernel (`0` sorry, `0` nonstandard axioms, zero `native_decide`):
1. **Universal Quadratic Primitive `p`-Unit Theorem (`primitive_palindromic_quadratic_infinite_order`):**
   For EVERY primitive palindromic quadratic `Q(X) = a X^2 + b X + a ∈ ℤ[X]` with `a > 1`
   and `b^2 < 4 a^2`, proves unconditionally inside Lean 4 that `Q` is irreducible over `ℚ`
   and that NO root `w` of `Q` in ANY field `L` over `ℚ` can be a root of unity (`∀ m ≠ 0, w^m ≠ 1`),
   reusing `Paper9.primitive_poly_lc_gt_one_no_root_of_unity`.
2. **All 8 Non-Torsion Odd-Genus Gross–Stark `p`-Units Across All 6 Genus Fields:**
   - `p = 5, D = 473 = (-11)(-43)`:  `5 X^2 - X + 5 = 0`, `disc = -11 · 3^2`
   - `p = 5, D = 777 = (-259)(-3)`:  `25 X^2 - 13 X + 25 = 0`, `disc = -259 · 3^2`
   - `p = 5, D = 777 = (-111)(-7)`:  `625 X^2 + 1102 X + 625 = 0`, `disc = -111 · 56^2`
   - `p = 5, D = 817 = (-19)(-43)`:  `5 X^2 + 9 X + 5 = 0`, `disc = -19 · 1^2`
   - `p = 5, D = 897 = (-299)(-3)`:  `625 X^2 - 613 X + 625 = 0`, `disc = -299 · 63^2`
   - `p = 5, D = 897 = (-39)(-23)`:  `25 X^2 + 2 X + 25 = 0`, `disc = -39 · 8^2`
   - `p = 5, D = 993 = (-331)(-3)`:  `125 X^2 - 81 X + 125 = 0`, `disc = -331 · 13^2`
   - `p = 7, D = 321 = (-3)(-107)`:  `7 X^2 + 13 X + 7 = 0`, `disc = -3 · 3^2`
   For every unit, proves primitivity, `ℚ`-irreducibility, infinite multiplicative order,
   exact discriminant factorization `b^2 - 4 a^2 = d_split · m^2`, signed genus factorization
   `d_split · d_inert = D` (`≡ 1 mod 4`), exact `p`-power leading coefficient, and exact
   `ZMod p` split/inert Legendre certificates (`∃ x, x^2 = d_split` and `∀ x, x^2 ≠ d_inert`).
3. **Algebraic Radical Inputs for `H_{777}^+` Completion (`D777_genus_completion_identities`):**
   Certifies the exact radical identities over arbitrary characteristic-zero fields (`(s21 * s37)^2 = 777`,
   `((s21 * s37) * sm3 / 3)^2 = -259`, `(s37 * sm3)^2 = -111`, `(s21 * sm3 / 3)^2 = -7`) serving as the
   pure-kernel arithmetic input to the conventional Galois/ramification proof of Theorem 4.3
   (`H_{777}^+ = K(w, η_{-259}) = K(w, η_{-111})`, `Gal(H_{777}^+/ℚ) ≅ D_8 × C_2`).
4. **Universal Unprojected Reconstruction Identity (`unprojected_unit_square_factorization`):**
   Proves `u^2 = (u / ū) · (u · ū)` and exact valuation splitting `v(u · ū) = 2 v(u)`
   when `v(ū) = v(u)`.
5. **Brand-New Complementary `D_16` Unit Certificate for `D = 905` (`P_comp(t) = 27t^4 - 18t^3 - 36t^2 + 13t - 1`):**
   Certifies the lower-height (`lc = 3^3 = 27`) complementary degree-8 palindromic `3`-unit
   `Q_comp(w) = 27w^8 - 18w^7 + 72w^6 - 41w^5 + 89w^4 - 41w^3 + 72w^2 - 18w + 27`:
   exact palindromic reciprocity, exact `ℚ[√181]` splitting recovering Paper 09's `β_0 = 27 - 2√181`,
   exact sign-change witnesses placing all 4 roots of `P_comp` strictly in `(-2, 2)`, and exact
   mod-2 Rabin irreducibility arithmetic witnesses for both `P_comp` and `Q_comp`.
-/

namespace Paper10

open Polynomial Paper9

/-! ## 1. Universal Quadratic Primitive `p`-Unit Irreducibility & Infinite-Order Theorem -/

/-- Palindromic integer quadratic `Q_{a,b}(X) = a X^2 + b X + a ∈ ℤ[X]`. -/
noncomputable def palQuad (a b : ℤ) : ℤ[X] :=
  C a * X ^ 2 + C b * X + C a

lemma palQuad_coeff_0 (a b : ℤ) : (palQuad a b).coeff 0 = a := by
  simp [palQuad, coeff_X_pow]

lemma palQuad_coeff_1 (a b : ℤ) : (palQuad a b).coeff 1 = b := by
  simp only [palQuad, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

lemma palQuad_coeff_2 (a b : ℤ) : (palQuad a b).coeff 2 = a := by
  simp only [palQuad, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

lemma palQuad_natDegree (a b : ℤ) (ha : a ≠ 0) : (palQuad a b).natDegree = 2 := by
  unfold palQuad
  have h1 : (C a * X ^ 2 + C b * X).natDegree = 2 := by
    have hdeg1 : (C b * X).natDegree < (C a * X ^ 2).natDegree := by
      rw [natDegree_C_mul_X_pow 2 a ha]
      by_cases hb : b = 0
      · simp [hb]
      · rw [show (X : ℤ[X]) = X ^ 1 by simp, natDegree_C_mul_X_pow 1 b hb]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt hdeg1, natDegree_C_mul_X_pow 2 a ha]
  have h2 : (C a).natDegree < (C a * X ^ 2 + C b * X).natDegree := by
    rw [h1, natDegree_C]; omega
  rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]

lemma palQuad_leadingCoeff (a b : ℤ) (ha : a ≠ 0) : (palQuad a b).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, palQuad_natDegree a b ha, palQuad_coeff_2]

lemma palQuad_isPrimitive (a b : ℤ) (hcop : IsCoprime a b) : (palQuad a b).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have h0 : r ∣ a := by
    rcases hr with ⟨q, hq⟩
    refine ⟨q.coeff 0, ?_⟩
    have := congrArg (fun f : ℤ[X] => f.coeff 0) hq
    simpa [palQuad_coeff_0, coeff_C_mul] using this
  have h1 : r ∣ b := by
    rcases hr with ⟨q, hq⟩
    refine ⟨q.coeff 1, ?_⟩
    have := congrArg (fun f : ℤ[X] => f.coeff 1) hq
    simpa [palQuad_coeff_1, coeff_C_mul] using this
  rcases hcop with ⟨u, v, huv⟩
  rcases h0 with ⟨q0, hq0⟩
  rcases h1 with ⟨q1, hq1⟩
  refine isUnit_iff_exists_inv.mpr ⟨u * q0 + v * q1, ?_⟩
  calc
    r * (u * q0 + v * q1) = u * (r * q0) + v * (r * q1) := by ring
    _ = u * a + v * b := by rw [← hq0, ← hq1]
    _ = 1 := huv

lemma palQuad_map_Q_natDegree (a b : ℤ) (ha : a ≠ 0) :
    ((palQuad a b).map (algebraMap ℤ ℚ)).natDegree = 2 := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hmap : (palQuad a b).map (algebraMap ℤ ℚ) =
      C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (a : ℚ) := by
    simp [palQuad, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  rw [hmap]
  have h1 : (C (a : ℚ) * X ^ 2 + C (b : ℚ) * X).natDegree = 2 := by
    have hdeg1 : (C (b : ℚ) * X).natDegree < (C (a : ℚ) * X ^ 2).natDegree := by
      rw [natDegree_C_mul_X_pow 2 (a : ℚ) haQ]
      by_cases hb : (b : ℚ) = 0
      · simp [hb]
      · rw [show (X : ℚ[X]) = X ^ 1 by simp, natDegree_C_mul_X_pow 1 (b : ℚ) hb]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt hdeg1, natDegree_C_mul_X_pow 2 (a : ℚ) haQ]
  have h2 : (C (a : ℚ)).natDegree < (C (a : ℚ) * X ^ 2 + C (b : ℚ) * X).natDegree := by
    rw [h1, natDegree_C]; omega
  rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]

lemma palQuad_map_Q_no_root (a b : ℤ) (ha : 0 < a) (hdisc : b ^ 2 < 4 * a ^ 2) (r : ℚ) :
    ((palQuad a b).map (algebraMap ℤ ℚ)).eval r ≠ 0 := by
  have hmap : ((palQuad a b).map (algebraMap ℤ ℚ)).eval r =
      (a : ℚ) * r ^ 2 + (b : ℚ) * r + (a : ℚ) := by
    simp [palQuad, eval_add, eval_mul, eval_pow, eval_X]
  rw [hmap]
  have haQ : (0 : ℚ) < (a : ℚ) := Int.cast_pos.mpr ha
  have hdiscQ : (b : ℚ) ^ 2 < 4 * (a : ℚ) ^ 2 := by exact_mod_cast hdisc
  have hpos : 0 < 4 * (a : ℚ) * ((a : ℚ) * r ^ 2 + (b : ℚ) * r + (a : ℚ)) := by
    have hid : 4 * (a : ℚ) * ((a : ℚ) * r ^ 2 + (b : ℚ) * r + (a : ℚ)) =
        (2 * (a : ℚ) * r + (b : ℚ)) ^ 2 + (4 * (a : ℚ) ^ 2 - (b : ℚ) ^ 2) := by ring
    rw [hid]
    have hsq : 0 ≤ (2 * (a : ℚ) * r + (b : ℚ)) ^ 2 := sq_nonneg _
    linarith
  intro h0
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **THEOREM (Unconditional `ℚ`-Irreducibility of Negative-Discriminant Palindromic Quadratics):** -/
theorem palQuad_map_Q_irreducible (a b : ℤ) (ha : 0 < a) (hdisc : b ^ 2 < 4 * a ^ 2) :
    Irreducible ((palQuad a b).map (algebraMap ℤ ℚ)) := by
  let Q := (palQuad a b).map (algebraMap ℤ ℚ)
  have hdeg : Q.natDegree = 2 := palQuad_map_Q_natDegree a b (ne_of_gt ha)
  have hne : Q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [h0] at hdeg
    exact absurd hdeg (by decide)
  · intro f g hfg
    have hf0 : f ≠ 0 := by intro h; rw [h, zero_mul] at hfg; exact hne hfg
    have hg0 : g ≠ 0 := by intro h; rw [h, mul_zero] at hfg; exact hne hfg
    have hdsum : f.natDegree + g.natDegree = 2 := by
      rw [← natDegree_mul hf0 hg0, ← hfg, hdeg]
    by_cases hf : f.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hf0, hf]; rfl)
    · by_cases hg : g.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg0, hg]; rfl)
      · exfalso
        have hf1 : f.natDegree = 1 := by omega
        have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
        have hf_eq : f = C f.leadingCoeff * X + C (f.coeff 0) := by
          ext n
          match n with
          | 0 => simp
          | 1 =>
            have : f.coeff 1 = f.leadingCoeff := by rw [Polynomial.leadingCoeff, hf1]
            simp [this]
          | n + 2 =>
            have hlt : f.natDegree < n + 2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        let r : ℚ := -(f.coeff 0) / f.leadingCoeff
        have hfr : f.eval r = 0 := by
          rw [hf_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          field_simp [hlc]
          ring
        have hQr : ((palQuad a b).map (algebraMap ℤ ℚ)).eval r = 0 := by
          rw [hfg, eval_mul, hfr, zero_mul]
        exact palQuad_map_Q_no_root a b ha hdisc r hQr

/-- **THEOREM (Universal Infinite Multiplicative Order for All Primitive Negative-Discriminant
Palindromic Quadratic `p`-Units):**
Combines `palQuad_isPrimitive`, `palQuad_map_Q_irreducible`, and Paper 09's Gauss-Lemma theorem
`Paper9.primitive_poly_lc_gt_one_no_root_of_unity`. -/
theorem primitive_palindromic_quadratic_infinite_order
    {L : Type*} [Field L] [Algebra ℚ L]
    (a b : ℤ) (ha : 1 < a) (hcop : IsCoprime a b) (hdisc : b ^ 2 < 4 * a ^ 2)
    (w : L) (hroot : aeval w ((palQuad a b).map (algebraMap ℤ ℚ)) = 0) :
    ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 :=
  primitive_poly_lc_gt_one_no_root_of_unity
    (palQuad a b)
    (palQuad_isPrimitive a b hcop)
    (palQuad_map_Q_irreducible a b (by omega) hdisc)
    (by rw [palQuad_leadingCoeff a b (by omega)]; exact ha)
    w hroot

/-! ## 2. All 8 Certified Non-Torsion Odd-Genus Gross–Stark `p`-Units -/

/-- Exact arithmetic certificate record for a non-torsion odd-genus Gross–Stark `p`-unit
`a X^2 + b X + a = 0` inside `ℚ(√d_split)` attached to `D = d_split · d_inert`. -/
structure GenusUnitSpec where
  p : ℕ
  D : ℤ
  d_split : ℤ
  d_inert : ℤ
  a : ℤ
  b : ℤ
  k_pow : ℕ
  m_disc : ℤ

def genus_p5_D473_m11 : GenusUnitSpec := ⟨5, 473, -11, -43, 5, -1, 1, 3⟩
def genus_p5_D777_m259 : GenusUnitSpec := ⟨5, 777, -259, -3, 25, -13, 2, 3⟩
def genus_p5_D777_m111 : GenusUnitSpec := ⟨5, 777, -111, -7, 625, 1102, 4, 56⟩
def genus_p5_D817_m19 : GenusUnitSpec := ⟨5, 817, -19, -43, 5, 9, 1, 1⟩
def genus_p5_D897_m299 : GenusUnitSpec := ⟨5, 897, -299, -3, 625, -613, 4, 63⟩
def genus_p5_D897_m39 : GenusUnitSpec := ⟨5, 897, -39, -23, 25, 2, 2, 8⟩
def genus_p5_D993_m331 : GenusUnitSpec := ⟨5, 993, -331, -3, 125, -81, 3, 13⟩
def genus_p7_D321_m3 : GenusUnitSpec := ⟨7, 321, -3, -107, 7, 13, 1, 3⟩

/-- All 8 non-torsion genus `p`-unit arithmetic identities:
`a = p^k`, `a > 1`, `gcd(a, b) = 1`, `b^2 - 4 a^2 = d_split * m^2 < 0`, `d_split * d_inert = D`,
and `d_split ≡ d_inert ≡ 1 (mod 4)`. -/
def GenusUnitArithValid (s : GenusUnitSpec) : Prop :=
  s.a = (s.p : ℤ) ^ s.k_pow ∧
  1 < s.a ∧
  Int.gcd s.a s.b = 1 ∧
  s.b ^ 2 - 4 * s.a ^ 2 = s.d_split * s.m_disc ^ 2 ∧
  s.b ^ 2 < 4 * s.a ^ 2 ∧
  s.d_split * s.d_inert = s.D ∧
  s.d_split % 4 = 1 ∧
  s.d_inert % 4 = 1

theorem all_8_genus_units_arith_valid :
    GenusUnitArithValid genus_p5_D473_m11 ∧
    GenusUnitArithValid genus_p5_D777_m259 ∧
    GenusUnitArithValid genus_p5_D777_m111 ∧
    GenusUnitArithValid genus_p5_D817_m19 ∧
    GenusUnitArithValid genus_p5_D897_m299 ∧
    GenusUnitArithValid genus_p5_D897_m39 ∧
    GenusUnitArithValid genus_p5_D993_m331 ∧
    GenusUnitArithValid genus_p7_D321_m3 := by
  unfold GenusUnitArithValid
    genus_p5_D473_m11 genus_p5_D777_m259 genus_p5_D777_m111 genus_p5_D817_m19
    genus_p5_D897_m299 genus_p5_D897_m39 genus_p5_D993_m331 genus_p7_D321_m3
  decide

/-- Exact `ZMod p` split/inert Legendre certificates for ALL 8 odd quadratic genus characters:
`p` splits in `ℚ(√d_split)` (`∃ x, x^2 = d_split` in `ZMod p`, `d_split ≠ 0`) and is inert in
`ℚ(√d_inert)` (`∀ x, x^2 ≠ d_inert` in `ZMod p`). -/
theorem all_8_genus_units_split_inert_mod_p :
    ((∃ x : ZMod 5, x ^ 2 = (-11 : ℤ)) ∧ ∀ x : ZMod 5, x ^ 2 ≠ (-43 : ℤ)) ∧
    ((∃ x : ZMod 5, x ^ 2 = (-259 : ℤ)) ∧ ∀ x : ZMod 5, x ^ 2 ≠ (-3 : ℤ)) ∧
    ((∃ x : ZMod 5, x ^ 2 = (-111 : ℤ)) ∧ ∀ x : ZMod 5, x ^ 2 ≠ (-7 : ℤ)) ∧
    ((∃ x : ZMod 5, x ^ 2 = (-19 : ℤ)) ∧ ∀ x : ZMod 5, x ^ 2 ≠ (-43 : ℤ)) ∧
    ((∃ x : ZMod 5, x ^ 2 = (-299 : ℤ)) ∧ ∀ x : ZMod 5, x ^ 2 ≠ (-3 : ℤ)) ∧
    ((∃ x : ZMod 5, x ^ 2 = (-39 : ℤ)) ∧ ∀ x : ZMod 5, x ^ 2 ≠ (-23 : ℤ)) ∧
    ((∃ x : ZMod 5, x ^ 2 = (-331 : ℤ)) ∧ ∀ x : ZMod 5, x ^ 2 ≠ (-3 : ℤ)) ∧
    ((∃ x : ZMod 7, x ^ 2 = (-3 : ℤ)) ∧ ∀ x : ZMod 7, x ^ 2 ≠ (-107 : ℤ)) := by
  decide

lemma isCoprime_of_int_gcd_eq_one {a b : ℤ} (h : Int.gcd a b = 1) : IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  exact h

/-- **COROLLARY (Unconditional `ℚ`-Irreducibility & Infinite Multiplicative Order of ALL 8
Non-Torsion Genus `p`-Units):** -/
theorem genus_p5_D473_m11_infinite_order {L : Type*} [Field L] [Algebra ℚ L]
    (w : L) (hroot : aeval w ((palQuad 5 (-1)).map (algebraMap ℤ ℚ)) = 0) :
    ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 :=
  primitive_palindromic_quadratic_infinite_order 5 (-1) (by omega)
    (isCoprime_of_int_gcd_eq_one (by decide)) (by omega) w hroot

theorem genus_p5_D777_m259_infinite_order {L : Type*} [Field L] [Algebra ℚ L]
    (w : L) (hroot : aeval w ((palQuad 25 (-13)).map (algebraMap ℤ ℚ)) = 0) :
    ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 :=
  primitive_palindromic_quadratic_infinite_order 25 (-13) (by omega)
    (isCoprime_of_int_gcd_eq_one (by decide)) (by omega) w hroot

theorem genus_p5_D777_m111_infinite_order {L : Type*} [Field L] [Algebra ℚ L]
    (w : L) (hroot : aeval w ((palQuad 625 1102).map (algebraMap ℤ ℚ)) = 0) :
    ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 :=
  primitive_palindromic_quadratic_infinite_order 625 1102 (by omega)
    (isCoprime_of_int_gcd_eq_one (by decide)) (by omega) w hroot

theorem genus_p5_D817_m19_infinite_order {L : Type*} [Field L] [Algebra ℚ L]
    (w : L) (hroot : aeval w ((palQuad 5 9).map (algebraMap ℤ ℚ)) = 0) :
    ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 :=
  primitive_palindromic_quadratic_infinite_order 5 9 (by omega)
    (isCoprime_of_int_gcd_eq_one (by decide)) (by omega) w hroot

theorem genus_p5_D897_m299_infinite_order {L : Type*} [Field L] [Algebra ℚ L]
    (w : L) (hroot : aeval w ((palQuad 625 (-613)).map (algebraMap ℤ ℚ)) = 0) :
    ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 :=
  primitive_palindromic_quadratic_infinite_order 625 (-613) (by omega)
    (isCoprime_of_int_gcd_eq_one (by decide)) (by omega) w hroot

theorem genus_p5_D897_m39_infinite_order {L : Type*} [Field L] [Algebra ℚ L]
    (w : L) (hroot : aeval w ((palQuad 25 2).map (algebraMap ℤ ℚ)) = 0) :
    ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 :=
  primitive_palindromic_quadratic_infinite_order 25 2 (by omega)
    (isCoprime_of_int_gcd_eq_one (by decide)) (by omega) w hroot

theorem genus_p5_D993_m331_infinite_order {L : Type*} [Field L] [Algebra ℚ L]
    (w : L) (hroot : aeval w ((palQuad 125 (-81)).map (algebraMap ℤ ℚ)) = 0) :
    ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 :=
  primitive_palindromic_quadratic_infinite_order 125 (-81) (by omega)
    (isCoprime_of_int_gcd_eq_one (by decide)) (by omega) w hroot

theorem genus_p7_D321_m3_infinite_order {L : Type*} [Field L] [Algebra ℚ L]
    (w : L) (hroot : aeval w ((palQuad 7 13).map (algebraMap ℤ ℚ)) = 0) :
    ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 :=
  primitive_palindromic_quadratic_infinite_order 7 13 (by omega)
    (isCoprime_of_int_gcd_eq_one (by decide)) (by omega) w hroot

/-! ## 3. Full Narrow Hilbert Class Field Completion for `D = 777` & Unprojected Factorization -/

/-- **THEOREM (Radical Identities Supporting the `H_{777}^+` Completion Proof):**
Certifies over any characteristic-zero field `K` that elements `s21, s37, sm3` with
`s21^2 = 21`, `s37^2 = 37`, `sm3^2 = -3` produce square roots of `777`, `-259`, `-111`, and `-7`.
This serves as the pure-kernel algebraic input to the conventional Galois-theoretic and
ramification argument of Theorem 4.3 proving `K(w, η_{-259}) = K(w, η_{-111}) = H_{777}^+`. -/
theorem D777_genus_completion_identities {K : Type*} [Field K] [CharZero K]
    (s21 s37 sm3 : K) (h21 : s21 ^ 2 = 21) (h37 : s37 ^ 2 = 37) (hm3 : sm3 ^ 2 = -3) :
    (s21 * s37) ^ 2 = 777 ∧
    ((s21 * s37) * sm3 / 3) ^ 2 = -259 ∧
    (s37 * sm3) ^ 2 = -111 ∧
    (s21 * sm3 / 3) ^ 2 = -7 := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (s21 * s37) ^ 2 = s21 ^ 2 * s37 ^ 2 := by ring
      _ = 21 * 37 := by rw [h21, h37]
      _ = 777 := by norm_num
  · field_simp [h3]
    rw [h21, h37, hm3]
    norm_num
  · calc (s37 * sm3) ^ 2 = s37 ^ 2 * sm3 ^ 2 := by ring
      _ = 37 * (-3) := by rw [h37, hm3]
      _ = -111 := by norm_num
  · field_simp [h3]
    rw [h21, hm3]
    norm_num

/-- **THEOREM (Universal Unprojected Gross–Stark Reconstruction Identity):**
In any field `K`, for any nonzero elements `u, u_bar`, the `(1 - Frob_p)` quotient `u_proj = u / u_bar`
and the `(1 + Frob_p)` norm `N_GS = u * u_bar` reconstruct `u^2 = u_proj * N_GS` identically,
and on valuations `v(u_proj) = v(u) - v(u_bar)` and `v(N_GS) = v(u) + v(u_bar)` sum to `2 v(u)`. -/
theorem unprojected_unit_square_factorization {K : Type*} [Field K]
    (u u_bar : K) (hb : u_bar ≠ 0) :
    (u / u_bar) * (u * u_bar) = u ^ 2 := by
  field_simp [hb]

theorem unprojected_valuation_splitting (v_u v_ubar : ℚ) :
    (v_u - v_ubar) + (v_u + v_ubar) = 2 * v_u ∧
    (v_u = v_ubar → v_u - v_ubar = 0 ∧ v_u + v_ubar = 2 * v_u) := by
  refine ⟨by ring, fun h => ⟨by linarith, by linarith⟩⟩

/-! ## 4. Brand-New Complementary `D_16` Unit Certificate for `D = 905` (`lc = 27`) -/

/-- Exact palindromic reciprocity `w^4 * P_comp(w + w⁻¹) = Q_comp(w)` for the brand-new
lower-height (`lc = 3^3 = 27`) complementary `D_16` unit at `D = 905`, `p = 3`:
`P_comp(t) = 27 t^4 - 18 t^3 - 36 t^2 + 13 t - 1`,
`Q_comp(w) = 27 w^8 - 18 w^7 + 72 w^6 - 41 w^5 + 89 w^4 - 41 w^3 + 72 w^2 - 18 w + 27`. -/
theorem D905_comp_palindromic_identity {K : Type*} [Field K] (w : K) (hw : w ≠ 0) :
    w ^ 4 * (27 * (w + w⁻¹) ^ 4 - 18 * (w + w⁻¹) ^ 3 - 36 * (w + w⁻¹) ^ 2 + 13 * (w + w⁻¹) - 1) =
      27 * w ^ 8 - 18 * w ^ 7 + 72 * w ^ 6 - 41 * w ^ 5 + 89 * w ^ 4 -
        41 * w ^ 3 + 72 * w ^ 2 - 18 * w + 27 := by
  have h := palindromic_deg4_eval (27 : K) (-18) (-36) 13 (-1) w hw
  calc
    w ^ 4 * (27 * (w + w⁻¹) ^ 4 - 18 * (w + w⁻¹) ^ 3 - 36 * (w + w⁻¹) ^ 2 + 13 * (w + w⁻¹) - 1)
        = w ^ 4 * (27 * (w + w⁻¹) ^ 4 + (-18) * (w + w⁻¹) ^ 3 + (-36) * (w + w⁻¹) ^ 2 +
            13 * (w + w⁻¹) + (-1)) := by ring
    _ = 27 * w ^ 8 - 18 * w ^ 7 + 72 * w ^ 6 - 41 * w ^ 5 + 89 * w ^ 4 -
          41 * w ^ 3 + 72 * w ^ 2 - 18 * w + 27 := by rw [h]; ring

/-- Exact splitting of `P_comp(t) = 27 t^4 - 18 t^3 - 36 t^2 + 13 t - 1` over ANY commutative
ring `R` containing a square root `s` of `181` (e.g. `ℚ(√181)` or `ℂ`), recovering the exact
same reduced quadratic discriminant `β_0 = 27 - 2 √181` (norm `5`) as Paper 09's `D = 905`
quartic. -/
theorem D905_comp_quartic_splitting {R : Type*} [CommRing R] (t s : R) (hs : s ^ 2 = 181) :
    (18 * t ^ 2 - 6 * t - 13 + s) * (18 * t ^ 2 - 6 * t - 13 - s) =
      12 * (27 * t ^ 4 - 18 * t ^ 3 - 36 * t ^ 2 + 13 * t - 1) ∧
    (-6 : R) ^ 2 - 4 * 18 * (-13 + s) = 36 * (27 - 2 * s) ∧
    (27 - 2 * s) * (27 + 2 * s) = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      (18 * t ^ 2 - 6 * t - 13 + s) * (18 * t ^ 2 - 6 * t - 13 - s)
          = (18 * t ^ 2 - 6 * t - 13) ^ 2 - s ^ 2 := by ring
      _ = (18 * t ^ 2 - 6 * t - 13) ^ 2 - 181 := by rw [hs]
      _ = 12 * (27 * t ^ 4 - 18 * t ^ 3 - 36 * t ^ 2 + 13 * t - 1) := by ring
  · ring
  · calc
      (27 - 2 * s) * (27 + 2 * s) = 729 - 4 * s ^ 2 := by ring
      _ = 729 - 4 * 181 := by rw [hs]
      _ = 5 := by norm_num

/-- **THEOREM (Exact Square-Class Coincidence Supporting the `D = 905` Complementary `D_16` Proof):**
Over ANY field `K` of characteristic `0` containing `s` (`s^2 = 181`) and `u` (`u^2 = 27 - 2 s`),
setting `t_c := (1 + u) / 6` and `t_o := (8 - s + (88 + 7 s) u) / 54` gives exact roots of
Paper 10's `P_comp` and Paper 09's `P_905` respectively, together with the non-degenerate
square-class identity `t_c^2 - 4 = 5 * ((u^3 - 5 u^2 - 29 u + 235) / 450)^2 * (t_o^2 - 4)`
with explicit nonzero cofactor `(u^3 - 5 u^2 - 29 u + 235) ≠ 0` (since its product with
`u^3 - 13 u^2 + 115 u + 935` equals `218700 ≠ 0`). This serves as the pure-kernel arithmetic
input to the conventional field-equality proof of Theorem 4.4(2) (`K(w_comp) = K(w_905) = H_{905}^+`). -/
theorem D905_comp_square_class_coincidence {K : Type*} [Field K] [CharZero K]
    (s u : K) (hs : s ^ 2 = 181) (hu : u ^ 2 = 27 - 2 * s) :
    let t_comp : K := (1 + u) / 6
    let t_old : K := (8 - s + (88 + 7 * s) * u) / 54
    let fac : K := u ^ 3 - 5 * u ^ 2 - 29 * u + 235
    (27 * t_comp ^ 4 - 18 * t_comp ^ 3 - 36 * t_comp ^ 2 + 13 * t_comp - 1 = 0) ∧
    (243 * t_old ^ 4 - 144 * t_old ^ 3 - 426 * t_old ^ 2 + 175 * t_old + 139 = 0) ∧
    (t_comp ^ 2 - 4 = 5 * (fac / 450) ^ 2 * (t_old ^ 2 - 4)) ∧
    (fac ≠ 0) := by
  intro t_comp t_old fac
  have hs_u : s = (27 - u ^ 2) / 2 := by
    have : 2 * s = 27 - u ^ 2 := by linear_combination hu
    linear_combination (1 / 2 : K) * this
  have hmin : u ^ 4 - 54 * u ^ 2 + 5 = 0 := by
    linear_combination (u ^ 2 - 27 - 2 * s) * hu + 4 * hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [t_comp]
    linear_combination (1 / 48 : K) * hmin
  · dsimp only [t_old]
    rw [hs_u]
    linear_combination
      ((2401 / 559872 : K) * u ^ 8 - (343 / 139968 : K) * u ^ 7
        - (23177 / 34992 : K) * u ^ 6 + (44387 / 139968 : K) * u ^ 5
        + (9542341 / 279936 : K) * u ^ 4 - (1846865 / 139968 : K) * u ^ 3
        - (40942565 / 69984 : K) * u ^ 2 + (24245125 / 139968 : K) * u
        + (4364575 / 186624 : K)) * hmin
  · dsimp only [t_comp, t_old, fac]
    rw [hs_u]
    linear_combination
      ((-49 / 472392000 : K) * u ^ 8 + (7 / 6561000 : K) * u ^ 7
        + (197 / 23619600 : K) * u ^ 6 - (347 / 2624400 : K) * u ^ 5
        + (257 / 26244000 : K) * u ^ 4 + (4381 / 820125 : K) * u ^ 3
        - (417883 / 29524500 : K) * u ^ 2 - (182857 / 2624400 : K) * u
        + (1109519 / 3779136 : K)) * hmin
  · dsimp only [fac]
    intro hfac
    have hinv : (u ^ 3 - 5 * u ^ 2 - 29 * u + 235) * (u ^ 3 - 13 * u ^ 2 + 115 * u + 935) = 218700 := by
      linear_combination (u ^ 2 - 18 * u + 205) * hmin
    rw [hfac, zero_mul] at hinv
    norm_num at hinv

/-- Exact sign-change witnesses proving ALL 4 roots of `P_comp(t) = 27 t^4 - 18 t^3 - 36 t^2 + 13 t - 1`
are real and lie strictly in `(-2, 2)` (hence every archimedean conjugate of `w_comp` has `|ι(w_comp)| = 1`!):
evaluates strictly `+ / - / + / - / +` at `t ∈ {-2, -1/2, 1/5, 1, 2}`. -/
theorem D905_comp_four_roots_in_minus2_2 :
    let P : ℚ → ℚ := fun t => 27 * t ^ 4 - 18 * t ^ 3 - 36 * t ^ 2 + 13 * t - 1
    P (-2) > 0 ∧ P (-1 / 2) < 0 ∧ P (1 / 5) > 0 ∧ P 1 < 0 ∧ P 2 > 0 := by
  norm_num

set_option maxRecDepth 8000 in
/-- Exact primitivity, `lc = Q(0) = 3^3 > 1`, and mod-2 Rabin irreducibility witnesses
(over `𝔽_2[X]`: `X^(2^4) ≡ X (mod P_comp)`, `gcd(X^(2^2) - X, P_comp) = 1`;
`X^(2^8) ≡ X (mod Q_comp)`, `gcd(X^(2^4) - X, Q_comp) = 1`) for the brand-new `D = 905`
complementary `D_16` unit `P_comp` and `Q_comp`. -/
theorem D905_comp_primitivity_and_rabin_mod2 :
    let P_list : List ℤ := [27, -18, -36, 13, -1]
    let Q_list : List ℤ := [27, -18, 72, -41, 89, -41, 72, -18, 27]
    Paper9.listGcdInt P_list = 1 ∧
    Paper9.listGcdInt Q_list = 1 ∧
    Paper9.palindromicExpand P_list = Q_list ∧
    (27 : ℤ) = 3 ^ 3 ∧
    Paper9.rabinCheckModQ P_list 2 = true ∧
    Paper9.rabinCheckModQ Q_list 2 = true := by
  decide

end Paper10
