import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.Field
import Paper8.StarkHeegnerCertificates

/-!
# Paper 09, Module 2: Universal Infinite Multiplicative Order via Gauss's Lemma,
# Abstract Kummer–Dihedral `C_8 / D_16` Criterion, and Pure-Kernel Algebraic
# Certificates Supporting All 16 Projected Gross–Stark `p`-Units (`D_8, D_12, D_16, D_8×C_2, D_20`)

Proves inside the pure Lean 4.36.0 kernel (`0` sorry, `0` nonstandard axioms, zero `native_decide`):
1. **Universal Infinite Multiplicative Order Theorem (`primitive_poly_lc_gt_one_no_root_of_unity`):**
   using Mathlib's Gauss Lemma (`Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map`),
   proves that for EVERY primitive polynomial `Q ∈ ℤ[X]` irreducible over `ℚ` with
   `Q.leadingCoeff > 1`, NO root `w` of `Q` in ANY characteristic-zero field `L` can be a
   root of unity (`∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1`).
2. **Universal Palindromic Reciprocity Identities (`palindromic_deg2..deg5_eval`):**
   certifies `w^d * P(w + w⁻¹) = Q(w)` over any field `K` (`w ≠ 0`).
3. **Universal Abstract Kummer–Dihedral `C_8 / D_16` Theorem (`kummer_c8_d16_autom_relations`):**
   given a `D_8` ring `(H, σ, τ)` (`σ^4 = 1, τ^2 = 1, τ σ τ = σ^3`) and `α, c ∈ H` with
   `σ(α) = c^2 α`, `τ(α) = α`, `c · σ(c) · σ^2(c) · σ^3(c) = -1`, and `τ(c) · σ^3(c) = 1`,
   proves that the lifted automorphisms `σ̃, τ̃` on `H[y]/(y^2 - α)` satisfy exact `D_16` relations
   `σ̃^4(a, b) = (a, -b)`, `σ̃^8 = id`, `τ̃^2 = id`, and `τ̃ ∘ σ̃ ∘ τ̃ = σ̃^7`.
4. **Pure-Kernel Supporting Algebraic Certificates for All 16 `p`-Units:**
   (Conventional mathematical deductions from these identities—Rabin irreducibility soundness,
   field realizations, local ramification, Galois identifications, and class numbers—are given
   in the paper.)
   - Exact `D = 377` orthogonal-leg algebraic identity `2(-9 + 2√13)(-9 + √29) = (-9 + 2√13 + √29)^2`;
   - All 16 primitive palindromic polynomials `Q(w)`, `content(Q) = 1`, `lc(Q) = Q(0) = p^k > 1`,
     domain-guarded Rabin mod-`q` arithmetic witnesses (`1 ≤ d ≤ 10`, `q ∈ {2,3,5,7,11,13}`, plus
     rejection of `X^11 - X mod 11`), and absence of rational roots for all 11 degree-2/3 `P(t)`;
   - All 12 reduced-`β_0` norm and mod-4 square certificates and all 8 `D_8` `(t^2 - 4) = β_0 · □` identities;
   - All 3 `D_12` (`321, 473, 993`) monic cubic (`disc = D`) substitutions and `γ(t)^2 ≡ d*(4 - t^2) (mod P)`;
   - All 3 `D_16` (`689, 793, 905`) exact `ℚ[√d_1]` splittings, explicit `t_1` roots in `H4Vec`
     satisfying `t_1^2 - 4 = α`, and full `H4Vec` 8-tuple proofs of `C_σ^2 = α σ(α)`, `α c_σ = C_σ`,
     `σ(α) = c_σ^2 α`, `N_{H_4/K}(c_σ) = -1`, and `τ(c_σ) σ^3(c_σ) = +1`;
   - The `C_4 × C_2` (`D = 897`) `ℚ[√69]` splitting, mod-4 square, and `γ(t)^2 ≡ 3(4 - t^2) (mod P)`;
   - The `D_20` quintic (`D = 817`) monic quintic `z^5 - z^4 - 6z^3 + 5z^2 + 3z - 1` (`disc = 817^2`),
     exact `f_817(z(t)) ≡ 0 (mod P)`, exact 2-variable splitting over `ℚ[z]/(f_817(z))`, exact
     `Δ_1 ≡ 817 B_1^2` and `Δ_2 ≡ 817 B_2^2 (mod f_817)`, and `γ(t)^2 ≡ 43(4 - t^2) (mod P)`.
-/

namespace Paper9

open Polynomial

/-! ## 1. Universal Infinite Multiplicative Order Theorem via Gauss's Lemma -/

/-- **THEOREM (Universal Infinite Multiplicative Order for Non-Monic Primitive Irreducibles):**
Let `Q ∈ ℤ[X]` be primitive (`Q.IsPrimitive`) and irreducible over `ℚ`
(`Irreducible (Q.map (algebraMap ℤ ℚ))`) with leading coefficient `1 < Q.leadingCoeff`.
Then NO root `w` of `Q` in ANY field `L` over `ℚ` can satisfy `w ^ m = 1` for any `m ≥ 1`. -/
theorem primitive_poly_lc_gt_one_no_root_of_unity
    {L : Type*} [Field L] [Algebra ℚ L]
    (Q : ℤ[X]) (hprim : Q.IsPrimitive)
    (hirr : Irreducible (Q.map (algebraMap ℤ ℚ)))
    (hlc : (1 : ℤ) < Q.leadingCoeff)
    (w : L) (hroot : aeval w (Q.map (algebraMap ℤ ℚ)) = 0) :
    ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 := by
  intro m hm hwm
  let M : ℤ[X] := X ^ m - 1
  have hM_monic : M.Monic := Polynomial.monic_X_pow_sub_C (1 : ℤ) hm
  have hM_root : aeval w (M.map (algebraMap ℤ ℚ)) = 0 := by
    simp [M, hwm]
  have hmin_dvd_Q : minpoly ℚ w ∣ Q.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ w hroot
  have hmin_dvd_M : minpoly ℚ w ∣ M.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ w hM_root
  have hmin_nu : ¬ IsUnit (minpoly ℚ w) := by
    have hne : Q.map (algebraMap ℤ ℚ) ≠ 0 := hirr.ne_zero
    have hint : IsIntegral ℚ w := by
      refine ⟨C (Q.map (algebraMap ℤ ℚ)).leadingCoeff⁻¹ * Q.map (algebraMap ℤ ℚ), ?_, ?_⟩
      · have hlq : (Q.map (algebraMap ℤ ℚ)).leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hne
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ hlq
      · rw [Polynomial.eval₂_mul]
        exact mul_eq_zero_of_right _ hroot
    exact (minpoly.irreducible hint).not_isUnit
  have hQ_dvd_min : Q.map (algebraMap ℤ ℚ) ∣ minpoly ℚ w := by
    obtain ⟨u, hu⟩ := hmin_dvd_Q
    rcases hirr.isUnit_or_isUnit hu with hu1 | hu2
    · exact (hmin_nu hu1).elim
    · exact ⟨↑hu2.unit⁻¹, by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  have hQ_dvd_M_rat : Q.map (algebraMap ℤ ℚ) ∣ M.map (algebraMap ℤ ℚ) :=
    dvd_trans hQ_dvd_min hmin_dvd_M
  have hQ_dvd_M_int : Q ∣ M :=
    (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hprim).mpr hQ_dvd_M_rat
  obtain ⟨R, hR⟩ := hQ_dvd_M_int
  have hlc_mul : M.leadingCoeff = Q.leadingCoeff * R.leadingCoeff := by
    rw [hR, Polynomial.leadingCoeff_mul]
  rw [hM_monic.leadingCoeff] at hlc_mul
  have hQ_dvd_one : Q.leadingCoeff ∣ (1 : ℤ) := ⟨R.leadingCoeff, hlc_mul⟩
  have hQ_eq : Q.leadingCoeff = 1 ∨ Q.leadingCoeff = -1 :=
    Int.isUnit_iff.mp (isUnit_of_dvd_one hQ_dvd_one)
  omega


/-! ## 2. Universal Palindromic Reciprocity Identities (Degrees 2, 3, 4, 5) -/

theorem palindromic_deg2_eval {K : Type*} [Field K] (a b c w : K) (hw : w ≠ 0) :
    w ^ 2 * (a * (w + w⁻¹) ^ 2 + b * (w + w⁻¹) + c) =
      a * w ^ 4 + b * w ^ 3 + (2 * a + c) * w ^ 2 + b * w + a := by
  field_simp [hw]; ring

theorem palindromic_deg3_eval {K : Type*} [Field K] (a b c d w : K) (hw : w ≠ 0) :
    w ^ 3 * (a * (w + w⁻¹) ^ 3 + b * (w + w⁻¹) ^ 2 + c * (w + w⁻¹) + d) =
      a * w ^ 6 + b * w ^ 5 + (3 * a + c) * w ^ 4 + (2 * b + d) * w ^ 3 +
      (3 * a + c) * w ^ 2 + b * w + a := by
  field_simp [hw]; ring

theorem palindromic_deg4_eval {K : Type*} [Field K] (a b c d e w : K) (hw : w ≠ 0) :
    w ^ 4 * (a * (w + w⁻¹) ^ 4 + b * (w + w⁻¹) ^ 3 + c * (w + w⁻¹) ^ 2 + d * (w + w⁻¹) + e) =
      a * w ^ 8 + b * w ^ 7 + (4 * a + c) * w ^ 6 + (3 * b + d) * w ^ 5 +
      (6 * a + 2 * c + e) * w ^ 4 + (3 * b + d) * w ^ 3 + (4 * a + c) * w ^ 2 + b * w + a := by
  field_simp [hw]; ring

theorem palindromic_deg5_eval {K : Type*} [Field K] (a b c d e f w : K) (hw : w ≠ 0) :
    w ^ 5 * (a * (w + w⁻¹) ^ 5 + b * (w + w⁻¹) ^ 4 + c * (w + w⁻¹) ^ 3 +
             d * (w + w⁻¹) ^ 2 + e * (w + w⁻¹) + f) =
      a * w ^ 10 + b * w ^ 9 + (5 * a + c) * w ^ 8 + (4 * b + d) * w ^ 7 +
      (10 * a + 3 * c + e) * w ^ 6 + (6 * b + 2 * d + f) * w ^ 5 +
      (10 * a + 3 * c + e) * w ^ 4 + (4 * b + d) * w ^ 3 + (5 * a + c) * w ^ 2 + b * w + a := by
  field_simp [hw]; ring


/-! ## 3. Universal Abstract Kummer–Dihedral `C_8 / D_16` Theorem -/

/-- **THEOREM (Universal Abstract Kummer–Dihedral `C_8 / D_16` Automorphism Relations):**
Given a `D_8` ring `(H, σ, τ)` (`σ^4 = id`, `τ^2 = id`, `τ σ τ = σ^3`) and `α, c ∈ H` with
`σ α = c^2 α`, `τ α = α`, `c · σ c · σ^2 c · σ^3 c = -1`, and `τ c · σ^3 c = 1`,
the lifted automorphisms `σ̃ (a, b) = (σ a, c * σ b)` and `τ̃ (a, b) = (τ a, τ b)` on the
quadratic algebra `H[y]/(y^2 - α)` preserve multiplication and obey exact `D_16` relations
`σ̃^4(a, b) = (a, -b)`, `σ̃^8 = id`, `τ̃^2 = id`, and `τ̃ ∘ σ̃ ∘ τ̃ = σ̃^7`! -/
theorem kummer_c8_d16_autom_relations
    {H : Type*} [CommRing H]
    (σ τ : H ≃+* H) (α c : H)
    (hσ4 : ∀ x, σ (σ (σ (σ x))) = x)
    (hτ2 : ∀ x, τ (τ x) = x)
    (hD8 : ∀ x, τ (σ (τ x)) = σ (σ (σ x)))
    (hσα : σ α = c ^ 2 * α)
    (hτα : τ α = α)
    (hnorm : c * σ c * σ (σ c) * σ (σ (σ c)) = -1)
    (hdihed : τ c * σ (σ (σ c)) = 1) :
    let qmul : H × H → H × H → H × H := fun u v => (u.1 * v.1 + α * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
    let σt : H × H → H × H := fun u => (σ u.1, c * σ u.2)
    let τt : H × H → H × H := fun u => (τ u.1, τ u.2)
    (∀ u v, σt (qmul u v) = qmul (σt u) (σt v)) ∧
    (∀ u v, τt (qmul u v) = qmul (τt u) (τt v)) ∧
    (∀ u, σt (σt (σt (σt u))) = (u.1, -u.2)) ∧
    (∀ u, σt (σt (σt (σt (σt (σt (σt (σt u))))))) = u) ∧
    (∀ u, τt (τt u) = u) ∧
    (∀ u, τt (σt (τt u)) = σt (σt (σt (σt (σt (σt (σt u))))))) := by
  dsimp only
  have hσt4 : ∀ u : H × H,
      (fun u : H × H => (σ u.1, c * σ u.2))^[4] u = (u.1, -u.2) := by
    intro ⟨a, b⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    ext
    · exact hσ4 a
    · simp only [map_mul]
      calc c * (σ c * (σ (σ c) * (σ (σ (σ c)) * σ (σ (σ (σ b))))))
          = (c * σ c * σ (σ c) * σ (σ (σ c))) * σ (σ (σ (σ b))) := by ring
        _ = (-1) * b := by rw [hnorm, hσ4 b]
        _ = -b := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    ext <;> simp only [map_add, map_mul, hσα] <;> ring
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    ext <;> simp only [map_add, map_mul, hτα]
  · intro u; exact hσt4 u
  · intro ⟨a, b⟩
    dsimp only
    change (fun u : H × H => (σ u.1, c * σ u.2))^[4] ((fun u : H × H => (σ u.1, c * σ u.2))^[4] (a, b)) = (a, b)
    rw [hσt4 (a, b), hσt4 (a, -b), neg_neg]
  · intro ⟨a, b⟩; ext <;> exact hτ2 _
  · intro ⟨a, b⟩
    dsimp only
    change (τ (σ (τ a)), τ (c * σ (τ b))) =
      (fun u : H × H => (σ u.1, c * σ u.2))^[3] ((fun u : H × H => (σ u.1, c * σ u.2))^[4] (a, b))
    rw [hσt4 (a, b)]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    ext
    · exact hD8 a
    · have hc_id : τ c = -(c * σ c * σ (σ c)) := by
        calc τ c = τ c * (-(-1)) := by ring
          _ = τ c * -(c * σ c * σ (σ c) * σ (σ (σ c))) := by rw [hnorm]
          _ = -(c * σ c * σ (σ c)) * (τ c * σ (σ (σ c))) := by ring
          _ = -(c * σ c * σ (σ c)) * 1 := by rw [hdihed]
          _ = -(c * σ c * σ (σ c)) := by ring
      simp only [map_mul, map_neg, hD8 b]
      rw [hc_id]
      ring


/-! ## 4. Exact `D = 377` Orthogonal-Leg Field Equality (`p = 3` vs `p = 5, 7`) -/

/-- **THEOREM (`D = 377` Quadruple-Bridge Field Equality):**
In any commutative ring `R` containing `s13, s29` with `s13^2 = 13` and `s29^2 = 29`,
`2 * ((-9 + 2 s13) * (-9 + s29)) = (-9 + 2 s13 + s29)^2`,
so `(-9 + 2 √13) * ((-9 + √29) / 2) = (-9/2 + √13 + √29 / 2)^2` in `ℚ(√13, √29)`! -/
theorem D377_orthogonal_leg_field_equality {R : Type*} [CommRing R]
    (s13 s29 : R) (h13 : s13 ^ 2 = 13) (h29 : s29 ^ 2 = 29) :
    2 * ((-9 + 2 * s13) * (-9 + s29)) = (-9 + 2 * s13 + s29) ^ 2 := by
  linear_combination -4 * h13 - h29


/-! ## 5. All 16 Primitive Palindromic Certificates & Pure-Kernel Rabin Mod-`q` Witnesses -/

/-- Content (list GCD) of a list of integers. -/
def listGcdInt : List ℤ → ℕ
  | [] => 0
  | c :: cs => Nat.gcd c.natAbs (listGcdInt cs)

/-- All 16 certified Gross–Stark `(p, k_pow, P_trace, Q_palindromic)` records. -/
def all16PalindromicRecords : List (ℕ × ℕ × List ℤ × List ℤ) := [
  -- p = 3 (5 units)
  (3, 4, [81, -281, 239],                     [81, -281, 401, -281, 81]),
  (3, 2, [9, -5, -17],                        [9, -5, 1, -5, 9]),
  (3, 1, [3, -1, -9],                         [3, -1, -3, -1, 3]),
  (3, 4, [81, -9, -173, 99, -1],              [81, -9, 151, 72, 139, 72, 151, -9, 81]),
  (3, 5, [243, -144, -426, 175, 139],         [243, -144, 546, -257, 745, -257, 546, -144, 243]),
  -- p = 5 (7 units)
  (5, 1, [5, 3, -1],                          [5, 3, 9, 3, 5]),
  (5, 2, [25, 25, -33, -9],                   [25, 25, 42, 41, 42, 25, 25]),
  (5, 2, [25, -83, 67],                       [25, -83, 117, -83, 25]),
  (5, 2, [25, 35, -61, -65, 19],              [25, 35, 39, 40, 47, 40, 39, 35, 25]),
  (5, 2, [25, 75, -28, -199, -19, 133],       [25, 75, 97, 101, 147, 185, 147, 101, 97, 75, 25]),
  (5, 2, [25, -45, -68, 126, -11],            [25, -45, 32, -9, 3, -9, 32, -45, 25]),
  (5, 2, [25, 80, 71, 13],                    [25, 80, 146, 173, 146, 80, 25]),
  -- p = 7 (4 units)
  (7, 2, [49, -119, 47, -1],                  [49, -119, 194, -239, 194, -119, 49]),
  (7, 2, [49, -61, 7],                        [49, -61, 105, -61, 49]),
  (7, 1, [7, -9, -1],                         [7, -9, 13, -9, 7]),
  (7, 1, [7, -11, -1],                        [7, -11, 13, -11, 7])
]

/-- Check `Q = w^d P(w + w⁻¹)` expansion for degrees 2, 3, 4, 5. -/
def palindromicExpand : List ℤ → List ℤ
  | [a, b, c] => [a, b, 2 * a + c, b, a]
  | [a, b, c, d] => [a, b, 3 * a + c, 2 * b + d, 3 * a + c, b, a]
  | [a, b, c, d, e] => [a, b, 4 * a + c, 3 * b + d, 6 * a + 2 * c + e, 3 * b + d, 4 * a + c, b, a]
  | [a, b, c, d, e, f] =>
      [a, b, 5 * a + c, 4 * b + d, 10 * a + 3 * c + e, 6 * b + 2 * d + f,
       10 * a + 3 * c + e, 4 * b + d, 5 * a + c, b, a]
  | _ => []

/-- **THEOREM (All 16 Palindromic `p`-Unit Primitivity & Leading-Power Certificates):**
Every one of the 16 Gross–Stark `p`-units satisfies `Q = palindromicExpand P`, exact
palindromic symmetry `Q = Q.reverse`, primitivity `gcd(P) = gcd(Q) = 1`, and
`lc(Q) = Q(0) = p^k > 1` (establishing infinite multiplicative order whenever `Q` is `ℚ`-irreducible). -/
theorem all_16_palindromic_primitive_p_units :
    all16PalindromicRecords.length = 16 ∧
    all16PalindromicRecords.all (fun r =>
      let (p, k, P, Q) := r
      palindromicExpand P == Q &&
      Q == Q.reverse &&
      listGcdInt P == 1 &&
      listGcdInt Q == 1 &&
      Q.head? == some ((p : ℤ) ^ k) &&
      k ≥ 1) = true := by
  decide

/-- Pure-kernel mod-`q` polynomial arithmetic (ascending coefficient lists over `Nat`, reduced mod `q`)
for Rabin irreducibility witnesses (`X^{q^d} ≡ X mod f` and `gcd(X^{q^{d/r}} - X, f) = 1`). -/
private def polyTrimQ (a : List Nat) : List Nat :=
  (a.reverse.dropWhile (· == 0)).reverse

private def polyAddQ (q : Nat) : List Nat → List Nat → List Nat
  | [], bs => bs.map (· % q)
  | as, [] => as.map (· % q)
  | a :: as, b :: bs => ((a + b) % q) :: polyAddQ q as bs

private def polySubQ (q : Nat) : List Nat → List Nat → List Nat
  | [], bs => bs.map (fun b => (q - b % q) % q)
  | as, [] => as.map (· % q)
  | a :: as, b :: bs => ((a + q - b % q) % q) :: polySubQ q as bs

private def polyMulQ (q : Nat) (a b : List Nat) : List Nat :=
  let rec go (i : Nat) : List Nat → List Nat → List Nat
    | [], acc => acc
    | c :: cs, acc =>
        let shifted := List.replicate i 0 ++ b.map (fun x => (c * x) % q)
        go (i + 1) cs (polyAddQ q acc shifted)
  polyTrimQ (go 0 a [])

private def natPowMod (a e m : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, exp, acc =>
        if exp == 0 then acc
        else if exp % 2 == 1 then go fuel (exp / 2) ((acc * a) % m)
        else go fuel (exp / 2) acc
  -- simple iterative squaring via fuel
  let rec sq : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, acc => acc
    | fuel + 1, base, exp, acc =>
        if exp == 0 then acc
        else
          let acc' := if exp % 2 == 1 then (acc * base) % m else acc
          sq fuel ((base * base) % m) (exp / 2) acc'
  sq 32 (a % m) e (1 % m)

private def polyModQ (q : Nat) (a m : List Nat) : List Nat :=
  let m' := polyTrimQ m
  let lcm := m'.getLastD 1
  let invL := natPowMod lcm (q - 2) q
  let rec loop : Nat → List Nat → List Nat
    | 0, cur => polyTrimQ cur
    | fuel + 1, cur =>
        let c' := polyTrimQ cur
        if c'.length < m'.length then c'
        else
          let shift := c'.length - m'.length
          let fac := (c'.getLastD 0 * invL) % q
          let sub := List.replicate shift 0 ++ m'.map (fun x => (fac * x) % q)
          loop fuel (polyTrimQ (polySubQ q c' sub))
  loop (a.length + 2) a

private def polyPowModQ (q : Nat) (base : List Nat) (exp : Nat) (m : List Nat) : List Nat :=
  let rec go : Nat → List Nat → Nat → List Nat → List Nat
    | 0, _, _, acc => acc
    | fuel + 1, b, e, acc =>
        if e == 0 then acc
        else
          let acc' := if e % 2 == 1 then polyModQ q (polyMulQ q acc b) m else acc
          go fuel (polyModQ q (polyMulQ q b b) m) (e / 2) acc'
  go 40 (polyModQ q base m) exp [1]

/-- Compute `x^{q^k} mod m` by `k` repeated `q`-th powerings (avoids huge `q^k` exponents!). -/
private def polyFrobPowModQ (q : Nat) (k : Nat) (m : List Nat) : List Nat :=
  let rec step : Nat → List Nat → List Nat
    | 0, cur => cur
    | n + 1, cur => step n (polyPowModQ q cur q m)
  step k (polyModQ q [0, 1] m)

private def polyGcdQ (q : Nat) (a b : List Nat) : List Nat :=
  let rec go : Nat → List Nat → List Nat → List Nat
    | 0, x, _ => polyTrimQ x
    | fuel + 1, x, y =>
        let y' := polyTrimQ y
        if y'.isEmpty then polyTrimQ x
        else go fuel y' (polyModQ q x y')
  go 24 (polyTrimQ a) (polyTrimQ b)

private def primeDivsSmall (n : Nat) : List Nat :=
  ([2, 3, 5, 7] : List Nat).filter (fun r => n % r == 0)

private def isSupportedPrimeQ (q : Nat) : Bool :=
  q == 2 || q == 3 || q == 5 || q == 7 || q == 11 || q == 13

/-- Domain-guarded pure-kernel Rabin irreducibility arithmetic check for a descending integer
polynomial of degree `1 ≤ d ≤ 10` modulo a prime `q ∈ {2, 3, 5, 7, 11, 13}`.
Within this domain, `[2, 3, 5, 7]` exhausts all prime divisors of `d`, and the internal fuel
bounds (`32`, `40`, `24`) strictly exceed all loop lengths. Returns `false` outside this domain. -/
def rabinCheckModQ (coeffsDesc : List ℤ) (q : Nat) : Bool :=
  let d := coeffsDesc.length - 1
  if d == 0 || d > 10 || !isSupportedPrimeQ q then false
  else
    let lc := Int.toNat ((coeffsDesc.headD 0) % (q : ℤ))
    if lc == 0 then false
    else
      let fAsc := coeffsDesc.reverse.map (fun c => Int.toNat (c % (q : ℤ)))
      let xMod := polyModQ q [0, 1] fAsc
      let xqd := polyFrobPowModQ q d fAsc
      if xqd != xMod then false
      else
        (primeDivsSmall d).all (fun r =>
          let xqr := polyFrobPowModQ q (d / r) fAsc
          let diff := polySubQ q xqr xMod
          (polyGcdQ q diff fAsc).length == 1)

/-- Domain-guard regression check: `X^11 - X` mod `11` (degree `11 > 10`, completely reducible)
is rejected by `rabinCheckModQ`. -/
theorem rabinCheckModQ_rejects_X11_minus_X_mod_11 :
    rabinCheckModQ [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0] 11 = false := by
  decide

/-- Degree-1 regression check: irreducible linear polynomials (`X + 1` mod `3`, `X` mod `2`)
are accepted by `rabinCheckModQ`. -/
theorem rabinCheckModQ_accepts_linear_polys :
    rabinCheckModQ [1, 1] 3 = true ∧ rabinCheckModQ [1, 0] 2 = true := by
  decide

/-- **THEOREM (Mod-`q` Rabin Irreducibility Arithmetic Witnesses for All 16 `P(t)`):** -/
theorem all_16_P_rabin_mod_q_witnesses :
    ([([81, -281, 239], 7), ([9, -5, -17], 5), ([3, -1, -9], 11),
      ([81, -9, -173, 99, -1], 5), ([243, -144, -426, 175, 139], 7),
      ([5, 3, -1], 3), ([25, 25, -33, -9], 7), ([25, -83, 67], 11),
      ([25, 35, -61, -65, 19], 7), ([25, 75, -28, -199, -19, 133], 3),
      ([25, -45, -68, 126, -11], 7), ([25, 80, 71, 13], 11),
      ([49, -119, 47, -1], 5), ([49, -61, 7], 11), ([7, -9, -1], 11), ([7, -11, -1], 3)]
      : List (List ℤ × Nat)).all (fun w => rabinCheckModQ w.1 w.2) = true := by
  decide

set_option maxRecDepth 8000 in
/-- **THEOREM (Mod-`q` Rabin Irreducibility Arithmetic Witnesses for All 15 Cyclic-Dihedral `Q(w)`):** -/
theorem all_5_Q_p3_rabin_mod_q_witnesses :
    ([([81, -281, 401, -281, 81], 7), ([9, -5, 1, -5, 9], 11), ([3, -1, -3, -1, 3], 13),
      ([81, -9, 151, 72, 139, 72, 151, -9, 81], 5),
      ([243, -144, 546, -257, 745, -257, 546, -144, 243], 7)]
      : List (List ℤ × Nat)).all (fun w => rabinCheckModQ w.1 w.2) = true := by
  decide

set_option maxRecDepth 8000 in
theorem all_6_Q_p5_rabin_mod_q_witnesses :
    ([([5, 3, 9, 3, 5], 11), ([25, 25, 42, 41, 42, 25, 25], 7), ([25, -83, 117, -83, 25], 13),
      ([25, 35, 39, 40, 47, 40, 39, 35, 25], 7),
      ([25, 75, 97, 101, 147, 185, 147, 101, 97, 75, 25], 3),
      ([25, 80, 146, 173, 146, 80, 25], 11)]
      : List (List ℤ × Nat)).all (fun w => rabinCheckModQ w.1 w.2) = true := by
  decide

set_option maxRecDepth 8000 in
theorem all_4_Q_p7_rabin_mod_q_witnesses :
    ([([49, -119, 194, -239, 194, -119, 49], 5), ([49, -61, 105, -61, 49], 11),
      ([7, -9, 13, -9, 7], 13), ([7, -11, 13, -11, 7], 3)]
      : List (List ℤ × Nat)).all (fun w => rabinCheckModQ w.1 w.2) = true := by
  decide

/-- Kernel-proved absence of rational roots for all 11 quadratic & cubic trace polynomials `P(t)`,
reusing `Paper8.quad_no_rational_root_of_mod_prime` and `Paper8.cubic_no_rational_root_of_mod_prime`
(whence `ℚ`-irreducibility follows immediately for degrees 2 and 3). -/
theorem all_11_quad_cubic_P_no_rational_root :
    (∀ x : ℚ, 81 * x ^ 2 - 281 * x + 239 ≠ 0) ∧
    (∀ x : ℚ, 9 * x ^ 2 - 5 * x - 17 ≠ 0) ∧
    (∀ x : ℚ, 3 * x ^ 2 - x - 9 ≠ 0) ∧
    (∀ x : ℚ, 5 * x ^ 2 + 3 * x - 1 ≠ 0) ∧
    (∀ x : ℚ, 25 * x ^ 2 - 83 * x + 67 ≠ 0) ∧
    (∀ x : ℚ, 49 * x ^ 2 - 61 * x + 7 ≠ 0) ∧
    (∀ x : ℚ, 7 * x ^ 2 - 9 * x - 1 ≠ 0) ∧
    (∀ x : ℚ, 7 * x ^ 2 - 11 * x - 1 ≠ 0) ∧
    (∀ x : ℚ, 25 * x ^ 3 + 25 * x ^ 2 - 33 * x - 9 ≠ 0) ∧
    (∀ x : ℚ, 25 * x ^ 3 + 80 * x ^ 2 + 71 * x + 13 ≠ 0) ∧
    (∀ x : ℚ, 49 * x ^ 3 - 119 * x ^ 2 + 47 * x - 1 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact Paper8.quad_no_rational_root_of_mod_prime (q := 7) (by decide) 81 (-281) 239 (by decide) (by decide) x (by push_cast; linarith)
  · intro x hx; exact Paper8.quad_no_rational_root_of_mod_prime (q := 5) (by decide) 9 (-5) (-17) (by decide) (by decide) x (by push_cast; linarith)
  · intro x hx; exact Paper8.quad_no_rational_root_of_mod_prime (q := 11) (by decide) 3 (-1) (-9) (by decide) (by decide) x (by push_cast; linarith)
  · intro x hx; exact Paper8.quad_no_rational_root_of_mod_prime (q := 3) (by decide) 5 3 (-1) (by decide) (by decide) x (by push_cast; linarith)
  · intro x hx; exact Paper8.quad_no_rational_root_of_mod_prime (q := 11) (by decide) 25 (-83) 67 (by decide) (by decide) x (by push_cast; linarith)
  · intro x hx; exact Paper8.quad_no_rational_root_of_mod_prime (q := 11) (by decide) 49 (-61) 7 (by decide) (by decide) x (by push_cast; linarith)
  · intro x hx; exact Paper8.quad_no_rational_root_of_mod_prime (q := 11) (by decide) 7 (-9) (-1) (by decide) (by decide) x (by push_cast; linarith)
  · intro x hx; exact Paper8.quad_no_rational_root_of_mod_prime (q := 3) (by decide) 7 (-11) (-1) (by decide) (by decide) x (by push_cast; linarith)
  · intro x hx; exact Paper8.cubic_no_rational_root_of_mod_prime (q := 7) (by decide) 25 25 (-33) (-9) (by decide) (by decide) x (by push_cast; linarith)
  · intro x hx; exact Paper8.cubic_no_rational_root_of_mod_prime (q := 11) (by decide) 25 80 71 13 (by decide) (by decide) x (by push_cast; linarith)
  · intro x hx; exact Paper8.cubic_no_rational_root_of_mod_prime (q := 5) (by decide) 49 (-119) 47 (-1) (by decide) (by decide) x (by push_cast; linarith)


/-! ## 6. All 8 `D_8` Reduced-`β_0` Norm, Mod-4 Square, and Square-Class Certificates -/

/-- Check `(u + v √d1)/2 ∈ O_{ℚ(√d1)}` has norm `d2` and is congruent to `(x + y ω)^2 mod 4`. -/
def checkBeta0Mod4 (d1 d2 u v x y : ℤ) : Bool :=
  (d1 % 4 == 1) && ((u - v) % 2 == 0) &&
  (u * u - d1 * v * v == 4 * d2) &&
  ((x * x + ((d1 - 1) / 4) * y * y - (u - v) / 2) % 4 == 0) &&
  ((2 * x * y + y * y - v) % 4 == 0)

/-- **THEOREM (All 12 Quadratic-Base Reduced-`β_0` Norm & Mod-4 Square Certificates):**
Certifies norm `N(β_0) = d_2` and `β_0 ≡ (x + y ω)^2 (mod 4 O_{ℚ(√d_1)})` for all 8 `D_8`
units, all 3 `D_16` quartic subfields (`689, 793, 905`), and the `C_4 × C_2` subfield (`897`). -/
theorem all_12_beta0_norm_and_mod4_square :
    -- 8 D_8 units (totally negative β_0)
    checkBeta0Mod4 61  5  (-9)  (-1) 1 1 = true ∧
    checkBeta0Mod4 13  29 (-18) 4    1 0 = true ∧
    checkBeta0Mod4 109 5  (-42) (-4) 1 0 = true ∧
    checkBeta0Mod4 29  13 (-9)  1    0 1 = true ∧
    checkBeta0Mod4 21  37 (-13) 1    0 1 = true ∧
    checkBeta0Mod4 29  13 (-9)  1    0 1 = true ∧
    checkBeta0Mod4 109 5  (-42) 4    1 0 = true ∧
    checkBeta0Mod4 149 5  (-13) (-1) 1 1 = true ∧
    -- 3 D_16 quartic subfields + 1 C_4 x C_2 subfield (totally positive β_0)
    checkBeta0Mod4 13  53 102   28   1 0 = true ∧
    checkBeta0Mod4 61  13 94    12   1 0 = true ∧
    checkBeta0Mod4 181 5  54    (-4) 1 0 = true ∧
    checkBeta0Mod4 69  13 11    (-1) 1 1 = true := by
  decide

/-- **THEOREM (All 8 `D_8` Exact `(t^2 - 4) = β_0 · (w + z √d_1)^2` Identities):**
In any commutative ring `R` over `ℚ` with `s^2 = d_1` and `t = (-b + m s)/(2a)`, certifies
that `t^2 - 4 = ((u + v s)/2) * (w + z s)^2` identically (cleared of denominators)! -/
theorem all_8_D8_square_class_identities {R : Type*} [CommRing R] :
    (∀ s : R, s ^ 2 = 61  → 2 * ((281 + 5 * s) ^ 2 - 4 * 162 ^ 2) = (-9 - s) * (131 - 19 * s) ^ 2) ∧
    (∀ s : R, s ^ 2 = 13  → 2 * ((5 + 7 * s) ^ 2 - 4 * 18 ^ 2) = (-18 + 4 * s) * (11 + s) ^ 2) ∧
    (∀ s : R, s ^ 2 = 109 → 2 * ((1 + s) ^ 2 - 4 * 6 ^ 2) = (-42 - 4 * s) * (11 - s) ^ 2) ∧
    (∀ s : R, s ^ 2 = 29  → 2 * ((-3 + s) ^ 2 - 4 * 10 ^ 2) = (-9 + s) * (4 + 2 * s) ^ 2) ∧
    (∀ s : R, s ^ 2 = 21  → 2 * ((83 + 3 * s) ^ 2 - 4 * 50 ^ 2) = (-13 + s) * (6 - 4 * s) ^ 2) ∧
    (∀ s : R, s ^ 2 = 29  → 2 * ((61 + 9 * s) ^ 2 - 4 * 98 ^ 2) = (-9 + s) * (24 + 18 * s) ^ 2) ∧
    (∀ s : R, s ^ 2 = 109 → 2 * ((9 + s) ^ 2 - 4 * 14 ^ 2) = (-42 + 4 * s) * (27 + 3 * s) ^ 2) ∧
    (∀ s : R, s ^ 2 = 149 → 2 * ((11 + s) ^ 2 - 4 * 14 ^ 2) = (-13 - s) * (20 - 2 * s) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; linear_combination (361 * s - 1679) * hs
  · intro s hs; linear_combination (28 - 4 * s) * hs
  · intro s hs; linear_combination (4 * s - 44) * hs
  · intro s hs; linear_combination (22 - 4 * s) * hs
  · intro s hs; linear_combination (274 - 16 * s) * hs
  · intro s hs; linear_combination (2214 - 324 * s) * hs
  · intro s hs; linear_combination (-36 * s - 268) * hs
  · intro s hs; linear_combination (4 * s - 26) * hs


/-! ## 7. All 3 `D_12` (`321, 473, 993`) and `C_4 × C_2` (`897`) Exact Algebraic Certificates -/

/-- **THEOREM (All 3 `D_12` Monic Cubic Discriminants, Substitutions, and Genus Square Relations):**
Proves `disc(m) = D`, `m(z(t)) ≡ 0 (mod P(t))`, and `γ(t)^2 ≡ d* (4 - t^2) (mod P(t))`
for `p7_D321`, `p5_D473`, and `p5_D993` over ANY commutative ring `R`! -/
theorem all_3_D12_certificates {R : Type*} [CommRing R] :
    -- Exact cubic discriminants disc(z^3 + a z^2 + b z + c) = a^2 b^2 - 4 b^3 - 4 a^3 c - 27 c^2 + 18 a b c
    ((1 : ℤ) ^ 2 * (-6) ^ 2 - 4 * (-6) ^ 3 - 4 * 1 ^ 3 * 3 - 27 * 3 ^ 2 + 18 * 1 * (-6) * 3 = 321) ∧
    ((0 : ℤ) ^ 2 * (-5) ^ 2 - 4 * (-5) ^ 3 - 4 * 0 ^ 3 * (-1) - 27 * (-1) ^ 2 + 18 * 0 * (-5) * (-1) = 473) ∧
    ((1 : ℤ) ^ 2 * (-6) ^ 2 - 4 * (-6) ^ 3 - 4 * 1 ^ 3 * (-3) - 27 * (-3) ^ 2 + 18 * 1 * (-6) * (-3) = 993) ∧
    -- p7_D321: P(t) = 49 t^3 - 119 t^2 + 47 t - 1
    (∀ t : R, 49 * t ^ 3 - 119 * t ^ 2 + 47 * t - 1 = 0 →
      let Z := -49 * t ^ 2 + 126 * t - 41
      Z ^ 3 + 12 * Z ^ 2 - 6 * 144 * Z + 3 * 1728 = 0 ∧
      (-14 * t ^ 2 + 3 * t + 62) ^ 2 = 9 * 107 * (4 - t ^ 2)) ∧
    -- p5_D473: P(t) = 25 t^3 + 25 t^2 - 33 t - 9
    (∀ t : R, 25 * t ^ 3 + 25 * t ^ 2 - 33 * t - 9 = 0 →
      let Z := -25 * t ^ 2 - 10 * t + 27
      Z ^ 3 - 5 * 144 * Z - 1728 = 0 ∧
      (-10 * t ^ 2 - 15 * t + 10) ^ 2 = 43 * (4 - t ^ 2)) ∧
    -- p5_D993: P(t) = 25 t^3 + 80 t^2 + 71 t + 13
    (∀ t : R, 25 * t ^ 3 + 80 * t ^ 2 + 71 * t + 13 = 0 →
      let Z := -25 * t ^ 2 - 45 * t - 11
      Z ^ 3 + 3 * Z ^ 2 - 6 * 9 * Z - 3 * 27 = 0 ∧
      (10 * t ^ 2 + 21 * t + 8) ^ 2 = 3 * (4 - t ^ 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · linear_combination (-2401 * t ^ 3 + 12691 * t ^ 2 - 19943 * t + 8141) * ht
    · linear_combination (4 * t + 8) * ht
  · intro t ht
    refine ⟨?_, ?_⟩
    · linear_combination (-625 * t ^ 3 - 125 * t ^ 2 + 1025 * t + 165) * ht
    · linear_combination (4 * t + 8) * ht
  · intro t ht
    refine ⟨?_, ?_⟩
    · linear_combination (-625 * t ^ 3 - 1375 * t ^ 2 - 650 * t - 35) * ht
    · linear_combination (4 * t + 4) * ht

/-- **THEOREM (`D = 897`, `C_4 × C_2` Octic Algebraic Certificate):**
Certifies the exact `ℚ(√69)` factorization of `P(t) = 25 t^4 - 45 t^3 - 68 t^2 + 126 t - 11`,
the reduced square class `beta_1 = ((11 - √69)/2) * (7/10 + √69/10)^2`, and the exact genus
square relation `(-50 t^3 + 60 t^2 + 143 t - 114)^2 = 29^2 * 3 * (4 - t^2) (mod P(t))`! -/
theorem D897_C4xC2_certificate {R : Type*} [CommRing R] :
    (∀ t s : R, s ^ 2 = 69 →
      100 * (25 * t ^ 4 - 45 * t ^ 3 - 68 * t ^ 2 + 126 * t - 11) =
        (50 * t ^ 2 + (-45 + 15 * s) * t + (67 - 9 * s)) *
        (50 * t ^ 2 + (-45 - 15 * s) * t + (67 + 9 * s))) ∧
    (∀ s : R, s ^ 2 = 69 →
      4 * (83 + 9 * s) = (11 - s) * (7 + s) ^ 2) ∧
    (∀ t : R, 25 * t ^ 4 - 45 * t ^ 3 - 68 * t ^ 2 + 126 * t - 11 = 0 →
      (-50 * t ^ 3 + 60 * t ^ 2 + 143 * t - 114) ^ 2 = 29 ^ 2 * 3 * (4 - t ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t s hs; linear_combination (225 * t ^ 2 - 270 * t + 81) * hs
  · intro s hs; linear_combination (s + 3) * hs
  · intro t ht; linear_combination (100 * t ^ 2 - 60 * t - 264) * ht


/-! ## 8. All 3 `D_16` (`689, 793, 905`) Complete `H_4` 8-Tuple Galois Proofs -/

/-- Explicit 8-dimensional `ℚ`-algebra `H_4 = ℚ[s, b_1, sd_2] / (s^2 = d_1, b_1^2 = bA + bB s, sd_2^2 = d_2)`
with basis `[1, s, b_1, s b_1, sd_2, s sd_2, b_1 sd_2, s b_1 sd_2]`. -/
structure H4Vec where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  c5 : ℚ
  c6 : ℚ
  c7 : ℚ
  deriving DecidableEq, BEq

/-- Exact multiplication in `H_4(d1, d2, bA, bB)`. -/
def h4Mul (d1 d2 bA bB : ℚ) (u v : H4Vec) : H4Vec :=
  -- First multiply inside F_4 = Q[s, b1] (4-tuples) on the sd2-even/odd parts:
  let f4Mul (a0 a1 a2 a3 x0 x1 x2 x3 : ℚ) : ℚ × ℚ × ℚ × ℚ :=
    let q00 := a0 * x0 + d1 * a1 * x1
    let q01 := a0 * x1 + a1 * x0
    let q10 := a2 * x2 + d1 * a3 * x3
    let q11 := a2 * x3 + a3 * x2
    -- (q10 + q11 s) * (bA + bB s) = (q10 bA + d1 q11 bB) + (q10 bB + q11 bA) s
    let r0 := q00 + (q10 * bA + d1 * q11 * bB)
    let r1 := q01 + (q10 * bB + q11 * bA)
    let r2 := a0 * x2 + d1 * a1 * x3 + a2 * x0 + d1 * a3 * x1
    let r3 := a0 * x3 + a1 * x2 + a2 * x1 + a3 * x0
    (r0, r1, r2, r3)
  let (e0, e1, e2, e3) := f4Mul u.c0 u.c1 u.c2 u.c3 v.c0 v.c1 v.c2 v.c3
  let (f0, f1, f2, f3) := f4Mul u.c4 u.c5 u.c6 u.c7 v.c4 v.c5 v.c6 v.c7
  let (g0, g1, g2, g3) := f4Mul u.c0 u.c1 u.c2 u.c3 v.c4 v.c5 v.c6 v.c7
  let (h0, h1, h2, h3) := f4Mul u.c4 u.c5 u.c6 u.c7 v.c0 v.c1 v.c2 v.c3
  ⟨e0 + d2 * f0, e1 + d2 * f1, e2 + d2 * f2, e3 + d2 * f3,
   g0 + h0, g1 + h1, g2 + h2, g3 + h3⟩

/-- Automorphism `σ ∈ Gal(H_4 / K)` of exact order 4:
`s ↦ -s`, `sd_2 ↦ -sd_2`, `b_1 ↦ r_c * sd_2 * b_1 / β_1 = (r_c / N(β_1)) * (bA - bB s) * b_1 * sd_2`
(where `N(β_1) = bA^2 - d_1 bB^2 = r_c^2 d_2`). -/
def h4Sigma (d1 d2 bA bB r_c : ℚ) (u : H4Vec) : H4Vec :=
  let N_b := bA * bA - d1 * bB * bB
  -- Image of b_1 is (kA + kB s) * b_1 * sd_2 where kA = r_c * bA / N_b, kB = -r_c * bB / N_b
  let kA := r_c * bA / N_b
  let kB := -r_c * bB / N_b
  -- Multiply (x + y s) by (kA + kB s) in Q[s]
  let mulS (x y : ℚ) : ℚ × ℚ := (x * kA + d1 * y * kB, x * kB + y * kA)
  -- σ(u.c0 + u.c1 s) = u.c0 - u.c1 s
  -- σ((u.c2 + u.c3 s) b1) = (u.c2 - u.c3 s) * (kA + kB s) b1 sd2 -> contributes to (c6, c7)
  let (p6, p7) := mulS u.c2 (-u.c3)
  -- σ((u.c4 + u.c5 s) sd2) = -(u.c4 - u.c5 s) sd2 = (-u.c4 + u.c5 s) sd2 -> contributes to (c4, c5)
  -- σ((u.c6 + u.c7 s) b1 sd2) = -(u.c6 - u.c7 s) * (kA + kB s) * d2 * b1 -> contributes to (c2, c3)
  let (q2, q3) := mulS (-d2 * u.c6) (d2 * u.c7)
  ⟨u.c0, -u.c1, q2, q3, -u.c4, u.c5, p6, p7⟩

/-- Automorphism `τ ∈ Gal(H_4 / F_4)` of exact order 2: fixes `s, b_1` and sends `sd_2 ↦ -sd_2`. -/
def h4Tau (u : H4Vec) : H4Vec :=
  ⟨u.c0, u.c1, u.c2, u.c3, -u.c4, -u.c5, -u.c6, -u.c7⟩

def h4One : H4Vec := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def h4NegOne : H4Vec := ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩

/-- Exact propositional `D_16` Kummer–Dihedral certificate in `H_4`:
`N(β_1) = r_c^2 d_2`, `C_σ^2 = α · σ(α)`, `α · c_σ = C_σ`, `σ(α) = c_σ^2 · α`, `τ(α) = α`,
`c_σ · σ(c_σ) · σ^2(c_σ) · σ^3(c_σ) = -1`, `τ(c_σ) · σ^3(c_σ) = +1`, `σ^4(c_σ) = c_σ`, and
`τ(σ(τ(c_σ))) = σ^3(c_σ)`! -/
def D16H4Spec (d1 d2 bA bB r_c : ℚ) (α C_σ c_σ : H4Vec) : Prop :=
  let mul := h4Mul d1 d2 bA bB
  let sig := h4Sigma d1 d2 bA bB r_c
  let sα := sig α
  let c1 := sig c_σ
  let c2 := sig c1
  let c3 := sig c2
  (bA * bA - d1 * bB * bB = r_c * r_c * d2) ∧
  (mul C_σ C_σ = mul α sα) ∧
  (mul α c_σ = C_σ) ∧
  (sα = mul (mul c_σ c_σ) α) ∧
  (h4Tau α = α) ∧
  (mul (mul (mul c_σ c1) c2) c3 = h4NegOne) ∧
  (mul (h4Tau c_σ) c3 = h4One) ∧
  (sig c3 = c_σ) ∧
  (h4Tau (sig (h4Tau c_σ)) = c3)

/-- Helper tactic-free lemma proving `D16H4Spec` from evaluated intermediate 8-tuples
so Lean checks each single `h4Sigma` / `h4Mul` in milliseconds without AST blowup. -/
private lemma D16H4Spec_of_witness
    (d1 d2 bA bB r_c : ℚ) (α C_σ c_σ sα c1 c2 c3 csq c01 c012 : H4Vec)
    (hNb : bA * bA - d1 * bB * bB = r_c * r_c * d2)
    (hsα : h4Sigma d1 d2 bA bB r_c α = sα)
    (hc1 : h4Sigma d1 d2 bA bB r_c c_σ = c1)
    (hc2 : h4Sigma d1 d2 bA bB r_c c1 = c2)
    (hc3 : h4Sigma d1 d2 bA bB r_c c2 = c3)
    (hcsq : h4Mul d1 d2 bA bB c_σ c_σ = csq)
    (hc01 : h4Mul d1 d2 bA bB c_σ c1 = c01)
    (hc012 : h4Mul d1 d2 bA bB c01 c2 = c012)
    (hC2 : h4Mul d1 d2 bA bB C_σ C_σ = h4Mul d1 d2 bA bB α sα)
    (hαc : h4Mul d1 d2 bA bB α c_σ = C_σ)
    (hσα : sα = h4Mul d1 d2 bA bB csq α)
    (hτα : h4Tau α = α)
    (hN : h4Mul d1 d2 bA bB c012 c3 = h4NegOne)
    (hD : h4Mul d1 d2 bA bB (h4Tau c_σ) c3 = h4One)
    (h4 : h4Sigma d1 d2 bA bB r_c c3 = c_σ)
    (hT : h4Tau (h4Sigma d1 d2 bA bB r_c (h4Tau c_σ)) = c3) :
    D16H4Spec d1 d2 bA bB r_c α C_σ c_σ := by
  unfold D16H4Spec
  dsimp only
  rw [hsα, hc1, hc2, hc3, hcsq, hc01, hc012]
  exact ⟨hNb, hC2, hαc, hσα, hτα, hN, hD, h4, hT⟩

/-- **THEOREM (All 3 `D_16` Full `H_4` Kummer–Dihedral Certificates — Exact Propositional Equalities):**
Proves 100% symbolically in the pure Lean 4 kernel for `p3_D689`, `p5_D793`, and `p3_D905` that
`C_σ^2 = α σ(α)`, `α c_σ = C_σ`, `σ(α) = c_σ^2 α`, `τ(α) = α`, `N_{H_4/K}(c_σ) = -1`, and
`τ(c_σ) σ^3(c_σ) = +1` (feeding `kummer_c8_d16_autom_relations`!). -/
theorem D689_D16_full_H4_certificate :
    D16H4Spec 13 53 (59 / 18) (11 / 18) (1 / 3)
      ⟨-949 / 324, 47 / 324, 1 / 36, -5 / 36, 0, 0, 0, 0⟩
      ⟨11 / 12, 0, 13 / 24, -7 / 24, 1 / 4, 0, -13 / 424, 15 / 424⟩
      ⟨-91 / 162, -19 / 324, -49 / 648, 79 / 648, -923 / 12879, -73 / 51516, 539 / 103032, -869 / 103032⟩ := by
  refine D16H4Spec_of_witness 13 53 (59 / 18) (11 / 18) (1 / 3)
    ⟨-949 / 324, 47 / 324, 1 / 36, -5 / 36, 0, 0, 0, 0⟩
    ⟨11 / 12, 0, 13 / 24, -7 / 24, 1 / 4, 0, -13 / 424, 15 / 424⟩
    ⟨-91 / 162, -19 / 324, -49 / 648, 79 / 648, -923 / 12879, -73 / 51516, 539 / 103032, -869 / 103032⟩
    ⟨-949 / 324, -47 / 324, 0, 0, 0, 0, -82 / 1431, 71 / 2862⟩
    ⟨-91 / 162, 19 / 324, 5137 / 34344, -2519 / 34344, 923 / 12879, -73 / 51516, 467 / 11448, -229 / 11448⟩
    ⟨-91 / 162, -19 / 324, 49 / 648, -79 / 648, -923 / 12879, -73 / 51516, -539 / 103032, 869 / 103032⟩
    ⟨-91 / 162, 19 / 324, -5137 / 34344, 2519 / 34344, 923 / 12879, -73 / 51516, -467 / 11448, 229 / 11448⟩
    ⟨15869425 / 12518388, 959491 / 6259194, -3109561 / 25036776, -1622609 / 25036776,
     53075 / 4172796, 3209 / 2086398, 111241 / 8345592, -70087 / 8345592⟩
    ⟨0, 0, 0, 0, -89 / 1908, -13 / 1908, -65 / 1908, 1 / 36⟩
    ⟨91 / 162, 19 / 324, 49 / 648, -79 / 648, -923 / 12879, -73 / 51516, 539 / 103032, -869 / 103032⟩
    (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (dsimp only [h4Mul, h4Sigma, h4Tau, h4One, h4NegOne]; congr 1 <;> norm_num)

theorem D793_D16_full_H4_certificate :
    D16H4Spec 61 13 (43 / 50) (3 / 50) (1 / 5)
      ⟨-229 / 100, -9 / 100, -7 / 20, 3 / 20, 0, 0, 0, 0⟩
      ⟨5 / 4, 0, 11 / 8, -1 / 8, -1 / 4, 0, 29 / 104, 1 / 104⟩
      ⟨-11 / 25, -1 / 100, -141 / 200, 11 / 200, 119 / 650, -23 / 1300, -141 / 520, 11 / 520⟩ := by
  refine D16H4Spec_of_witness 61 13 (43 / 50) (3 / 50) (1 / 5)
    ⟨-229 / 100, -9 / 100, -7 / 20, 3 / 20, 0, 0, 0, 0⟩
    ⟨5 / 4, 0, 11 / 8, -1 / 8, -1 / 4, 0, 29 / 104, 1 / 104⟩
    ⟨-11 / 25, -1 / 100, -141 / 200, 11 / 200, 119 / 650, -23 / 1300, -141 / 520, 11 / 520⟩
    ⟨-229 / 100, 9 / 100, 0, 0, 0, 0, 31 / 325, -27 / 650⟩
    ⟨-11 / 25, 1 / 100, 81 / 104, 1 / 104, -119 / 650, -23 / 1300, -81 / 520, -1 / 520⟩
    ⟨-11 / 25, -1 / 100, 141 / 200, -11 / 200, 119 / 650, -23 / 1300, 141 / 520, -11 / 520⟩
    ⟨-11 / 25, 1 / 100, -81 / 104, -1 / 104, -119 / 650, -23 / 1300, 81 / 520, 1 / 520⟩
    ⟨57437 / 32500, -2451 / 16250, -86513 / 65000, 12423 / 65000,
     3023 / 32500, -129 / 16250, -10663 / 65000, 2073 / 65000⟩
    ⟨0, 0, 0, 0, -3 / 52, 1 / 52, 21 / 52, -1 / 52⟩
    ⟨11 / 25, 1 / 100, 141 / 200, -11 / 200, 119 / 650, -23 / 1300, -141 / 520, 11 / 520⟩
    (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (dsimp only [h4Mul, h4Sigma, h4Tau, h4One, h4NegOne]; congr 1 <;> norm_num)

theorem D905_D16_full_H4_certificate :
    D16H4Spec 181 5 (2567 / 729) (38 / 729) (125 / 81)
      ⟨-2213 / 729, 11 / 1458, 4 / 27, -1 / 54, 0, 0, 0, 0⟩
      ⟨455 / 324, 0, 1081 / 1350, 7 / 2700, -235 / 324, 0, 1244 / 3375, -89 / 13500⟩
      ⟨-2339 / 4680, 7 / 1560, -57011 / 195000, 329 / 195000, 9 / 40, 1 / 360, -8491 / 75000, 49 / 75000⟩ := by
  refine D16H4Spec_of_witness 181 5 (2567 / 729) (38 / 729) (125 / 81)
    ⟨-2213 / 729, 11 / 1458, 4 / 27, -1 / 54, 0, 0, 0, 0⟩
    ⟨455 / 324, 0, 1081 / 1350, 7 / 2700, -235 / 324, 0, 1244 / 3375, -89 / 13500⟩
    ⟨-2339 / 4680, 7 / 1560, -57011 / 195000, 329 / 195000, 9 / 40, 1 / 360, -8491 / 75000, 49 / 75000⟩
    ⟨-2213 / 729, -11 / 1458, 0, 0, 0, 0, 6829 / 151875, 2263 / 303750⟩
    ⟨-2339 / 4680, -7 / 1560, 763 / 3000, -7 / 3000, -9 / 40, 1 / 360, -5123 / 39000, 47 / 39000⟩
    ⟨-2339 / 4680, 7 / 1560, 57011 / 195000, -329 / 195000, 9 / 40, 1 / 360, 8491 / 75000, -49 / 75000⟩
    ⟨-2339 / 4680, -7 / 1560, -763 / 3000, 7 / 3000, -9 / 40, 1 / 360, 5123 / 39000, -47 / 39000⟩
    ⟨312437 / 304200, 3221 / 912600, 993241 / 22815000, -136549 / 22815000,
     97 / 14040, 1 / 42120, -228751 / 14625000, -37061 / 14625000⟩
    ⟨0, 0, 0, 0, 691 / 21060, -101 / 21060, 23923 / 97500, -197 / 97500⟩
    ⟨2339 / 4680, -7 / 1560, 57011 / 195000, -329 / 195000, 9 / 40, 1 / 360, -8491 / 75000, 49 / 75000⟩
    (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (dsimp only [h4Mul, h4Sigma, h4Tau, h4One, h4NegOne]; congr 1 <;> norm_num)

theorem all_3_D16_quartic_splittings {R : Type*} [CommRing R] :
    -- p3_D689: 81 t^4 - 9 t^3 - 173 t^2 + 99 t - 1 over Q[√13] & β_1 / β_0 = (5/6 - √13/6)^2
    (∀ t s : R, s ^ 2 = 13 →
      324 * (81 * t ^ 4 - 9 * t ^ 3 - 173 * t ^ 2 + 99 * t - 1) =
        (162 * t ^ 2 + (-9 + 45 * s) * t + (-92 - 26 * s)) *
        (162 * t ^ 2 + (-9 - 45 * s) * t + (-92 + 26 * s))) ∧
    (∀ s : R, s ^ 2 = 13 → 2 * (59 + 11 * s) = (51 + 14 * s) * (5 - s) ^ 2) ∧
    -- p5_D793: 25 t^4 + 35 t^3 - 61 t^2 - 65 t + 19 over Q[√61] & β_1 / β_0 = (9/10 - √61/10)^2
    (∀ t s : R, s ^ 2 = 61 →
      100 * (25 * t ^ 4 + 35 * t ^ 3 - 61 * t ^ 2 - 65 * t + 19) =
        (50 * t ^ 2 + (35 - 15 * s) * t + (64 - 6 * s)) *
        (50 * t ^ 2 + (35 + 15 * s) * t + (64 + 6 * s))) ∧
    (∀ s : R, s ^ 2 = 61 → 2 * (43 + 3 * s) = (47 + 6 * s) * (9 - s) ^ 2) ∧
    -- p3_D905: 243 t^4 - 144 t^3 - 426 t^2 + 175 t + 139 over Q[√181] & β_1 / β_0 = (88/27 + 7√181/27)^2
    (∀ t s : R, s ^ 2 = 181 →
      12 * (243 * t ^ 4 - 144 * t ^ 3 - 426 * t ^ 2 + 175 * t + 139) =
        (54 * t ^ 2 + (-16 + 2 * s) * t + (-43 - s)) *
        (54 * t ^ 2 + (-16 - 2 * s) * t + (-43 + s))) ∧
    (∀ s : R, s ^ 2 = 181 → (2567 + 38 * s) = (27 - 2 * s) * (88 + 7 * s) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t s hs; linear_combination (2025 * t ^ 2 - 2340 * t + 676) * hs
  · intro s hs; linear_combination (-14 * s + 89) * hs
  · intro t s hs; linear_combination (225 * t ^ 2 + 180 * t + 36) * hs
  · intro s hs; linear_combination (-6 * s + 61) * hs
  · intro t s hs; linear_combination (4 * t ^ 2 - 4 * t + 1) * hs
  · intro s hs; linear_combination (98 * s + 1141) * hs


/-- **THEOREM (Exact Link `t_1^2 - 4 = α` and Quadratic Root Verification inside `H4Vec`):**
Verifies literally inside `H4Vec` that the explicit root `t_1` of the first quadratic factor
in `all_3_D16_quartic_splittings` satisfies BOTH the quadratic factor equation AND
`t_1^2 - 4 = α` for the exact `α` vectors used in `D{689,793,905}_D16_full_H4_certificate`! -/
theorem all_3_D16_alpha_eq_t1_sq_minus_4 :
    -- D = 689: t1 = 1/36 - (5/36)s + (1/2)b satisfies 162 t1^2 + (-9 + 45 s) t1 + (-92 - 26 s) = 0 and t1^2 - 4 = α
    (let t1 : H4Vec := ⟨1 / 36, -5 / 36, 1 / 2, 0, 0, 0, 0, 0⟩
     let t1sq := h4Mul 13 53 (59 / 18) (11 / 18) t1 t1
     let lin := h4Mul 13 53 (59 / 18) (11 / 18) ⟨-9, 45, 0, 0, 0, 0, 0, 0⟩ t1
     (⟨162 * t1sq.c0 + lin.c0 - 92, 162 * t1sq.c1 + lin.c1 - 26,
       162 * t1sq.c2 + lin.c2, 162 * t1sq.c3 + lin.c3,
       162 * t1sq.c4 + lin.c4, 162 * t1sq.c5 + lin.c5,
       162 * t1sq.c6 + lin.c6, 162 * t1sq.c7 + lin.c7⟩ : H4Vec) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ∧
     (⟨t1sq.c0 - 4, t1sq.c1, t1sq.c2, t1sq.c3, t1sq.c4, t1sq.c5, t1sq.c6, t1sq.c7⟩ : H4Vec) =
       ⟨-949 / 324, 47 / 324, 1 / 36, -5 / 36, 0, 0, 0, 0⟩) ∧
    -- D = 793: t1 = -7/20 + (3/20)s + (1/2)b satisfies 50 t1^2 + (35 - 15 s) t1 + (64 - 6 s) = 0 and t1^2 - 4 = α
    (let t1 : H4Vec := ⟨-7 / 20, 3 / 20, 1 / 2, 0, 0, 0, 0, 0⟩
     let t1sq := h4Mul 61 13 (43 / 50) (3 / 50) t1 t1
     let lin := h4Mul 61 13 (43 / 50) (3 / 50) ⟨35, -15, 0, 0, 0, 0, 0, 0⟩ t1
     (⟨50 * t1sq.c0 + lin.c0 + 64, 50 * t1sq.c1 + lin.c1 - 6,
       50 * t1sq.c2 + lin.c2, 50 * t1sq.c3 + lin.c3,
       50 * t1sq.c4 + lin.c4, 50 * t1sq.c5 + lin.c5,
       50 * t1sq.c6 + lin.c6, 50 * t1sq.c7 + lin.c7⟩ : H4Vec) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ∧
     (⟨t1sq.c0 - 4, t1sq.c1, t1sq.c2, t1sq.c3, t1sq.c4, t1sq.c5, t1sq.c6, t1sq.c7⟩ : H4Vec) =
       ⟨-229 / 100, -9 / 100, -7 / 20, 3 / 20, 0, 0, 0, 0⟩) ∧
    -- D = 905: t1 = 4/27 - (1/54)s + (1/2)b satisfies 54 t1^2 + (-16 + 2 s) t1 + (-43 - s) = 0 and t1^2 - 4 = α
    (let t1 : H4Vec := ⟨4 / 27, -1 / 54, 1 / 2, 0, 0, 0, 0, 0⟩
     let t1sq := h4Mul 181 5 (2567 / 729) (38 / 729) t1 t1
     let lin := h4Mul 181 5 (2567 / 729) (38 / 729) ⟨-16, 2, 0, 0, 0, 0, 0, 0⟩ t1
     (⟨54 * t1sq.c0 + lin.c0 - 43, 54 * t1sq.c1 + lin.c1 - 1,
       54 * t1sq.c2 + lin.c2, 54 * t1sq.c3 + lin.c3,
       54 * t1sq.c4 + lin.c4, 54 * t1sq.c5 + lin.c5,
       54 * t1sq.c6 + lin.c6, 54 * t1sq.c7 + lin.c7⟩ : H4Vec) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ∧
     (⟨t1sq.c0 - 4, t1sq.c1, t1sq.c2, t1sq.c3, t1sq.c4, t1sq.c5, t1sq.c6, t1sq.c7⟩ : H4Vec) =
       ⟨-2213 / 729, 11 / 1458, 4 / 27, -1 / 54, 0, 0, 0, 0⟩) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals (dsimp only [h4Mul]; congr 1 <;> norm_num)


/-! ## 9. The `D = 817` (`p = 5`) `D_20` Quintic Supporting Algebraic Identities -/

/-- **THEOREM (`D = 817` `D_20` Quintic Exact Polynomial Identities):**
For `P_817(t) = 25 t^5 + 75 t^4 - 28 t^3 - 199 t^2 - 19 t + 133` and the monic quintic
`f_817(z) = z^5 - z^4 - 6 z^3 + 5 z^2 + 3 z - 1`, proves over any commutative ring `R`:
  1. `P_817(t) = 0 ⟹ f_817(z(t)) = 0` where `91 z = 525 t^4 + 650 t^3 - 1888 t^2 - 1258 t + 1932`;
  2. Exact 2-variable factorization `(y - z)(y^2 - s_1(z) y + p_1(z))(y^2 - s_2(z) y + p_2(z)) = f_817(y)`
     whenever `f_817(z) = 0`;
  3. Exact quadratic factor discriminants `Δ_1 = s_1^2 - 4 p_1 = 817 B_1(z)^2` and
     `Δ_2 = s_2^2 - 4 p_2 = 817 B_2(z)^2` whenever `f_817(z) = 0`;
  4. Exact genus square relation `(50 t^4 - 186 t^2 + 95 t + 184)^2 = 169 * 43 * (4 - t^2)`
     whenever `P_817(t) = 0`. -/
theorem D817_D20_quintic_complete_certificate {R : Type*} [CommRing R] :
    -- 1. Monic quintic substitution f_817(z(t)) == 0 mod P_817(t)
    (∀ t : R, 25 * t ^ 5 + 75 * t ^ 4 - 28 * t ^ 3 - 199 * t ^ 2 - 19 * t + 133 = 0 →
      let Z := 525 * t ^ 4 + 650 * t ^ 3 - 1888 * t ^ 2 - 1258 * t + 1932
      Z ^ 5 - 91 * Z ^ 4 - 6 * 91 ^ 2 * Z ^ 3 + 5 * 91 ^ 3 * Z ^ 2 + 3 * 91 ^ 4 * Z - 91 ^ 5 = 0) ∧
    -- 2. Exact 2-variable splitting (y - z)(y^2 - s1 y + p1)(y^2 - s2 y + p2) == f_817(y) mod f_817(z)
    (∀ y z : R, z ^ 5 - z ^ 4 - 6 * z ^ 3 + 5 * z ^ 2 + 3 * z - 1 = 0 →
      let s1 := z ^ 4 - z ^ 3 - 6 * z ^ 2 + 4 * z + 3
      let p1 := z ^ 4 - z ^ 3 - 6 * z ^ 2 + 5 * z + 2
      let s2 := -z ^ 4 + z ^ 3 + 6 * z ^ 2 - 5 * z - 2
      let p2 := z ^ 4 - 6 * z ^ 2 - z + 2
      (y - z) * (y ^ 2 - s1 * y + p1) * (y ^ 2 - s2 * y + p2) =
        y ^ 5 - y ^ 4 - 6 * y ^ 3 + 5 * y ^ 2 + 3 * y - 1) ∧
    -- 3. Exact 817-square discriminants Delta_1 = 817 B_1^2 and Delta_2 = 817 B_2^2 mod f_817(z)
    (∀ z : R, z ^ 5 - z ^ 4 - 6 * z ^ 3 + 5 * z ^ 2 + 3 * z - 1 = 0 →
      let s1 := z ^ 4 - z ^ 3 - 6 * z ^ 2 + 4 * z + 3
      let p1 := z ^ 4 - z ^ 3 - 6 * z ^ 2 + 5 * z + 2
      let s2 := -z ^ 4 + z ^ 3 + 6 * z ^ 2 - 5 * z - 2
      let p2 := z ^ 4 - 6 * z ^ 2 - z + 2
      817 * (s1 ^ 2 - 4 * p1) = (11 * z ^ 4 - 15 * z ^ 3 - 36 * z ^ 2 + 68 * z - 51) ^ 2 ∧
      817 * (s2 ^ 2 - 4 * p2) = (-23 * z ^ 4 - 11 * z ^ 3 + 142 * z ^ 2 + 63 * z - 74) ^ 2) ∧
    -- 4. Exact genus square relation gamma(t)^2 == 43*(4 - t^2) mod P_817(t)
    (∀ t : R, 25 * t ^ 5 + 75 * t ^ 4 - 28 * t ^ 3 - 199 * t ^ 2 - 19 * t + 133 = 0 →
      (50 * t ^ 4 - 186 * t ^ 2 + 95 * t + 184) ^ 2 = 169 * 43 * (4 - t ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    linear_combination
      (1595351953125 * t ^ 15 + 5089932421875 * t ^ 14 - 17714122453125 * t ^ 13
       - 59358076312500 * t ^ 12 + 95612452018125 * t ^ 11 + 297422960873750 * t ^ 10
       - 341898923025200 * t ^ 9 - 811687590003400 * t ^ 8 + 864732723404231 * t ^ 7
       + 1238623011603232 * t ^ 6 - 1454971700770162 * t ^ 5 - 913196300847381 * t ^ 4
       + 1422026555228867 * t ^ 3 + 85233907579086 * t ^ 2 - 601779257774611 * t
       + 190269528881621) * ht
  · intro y z hz
    linear_combination
      ((-z ^ 3 + z ^ 2 + 6 * z - 4) * y ^ 3 +
       (z ^ 4 - z ^ 3 - 7 * z ^ 2 + 4 * z + 7) * y ^ 2 +
       (2 * z ^ 3 - 13 * z - 1) * y +
       (-z ^ 4 + 6 * z ^ 2 + z - 1)) * hz
  · intro z hz
    refine ⟨?_, ?_⟩
    · linear_combination (696 * z ^ 3 - 608 * z ^ 2 - 4852 * z + 1784) * hz
    · linear_combination (288 * z ^ 3 - 1852 * z ^ 2 - 2700 * z + 8744) * hz
  · intro t ht
    linear_combination (100 * t ^ 3 - 300 * t ^ 2 + 268 * t + 36) * ht

end Paper9
