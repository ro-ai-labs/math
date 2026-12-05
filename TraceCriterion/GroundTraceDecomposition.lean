import TraceCriterion.ScalePointComparison
import TraceCriterion.ExtensionScaleComparison

/-! The two elliptic trace decompositions over the prime field. -/

namespace TraceCriterion.GroundTraceDecomposition

open MarkedScales SexticTwist

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- At split primes the nonzero abscissae form triples with the same ordinate count. -/
theorem elliptic_trace_mod_three (hp : 7 < p) (hs : p % 3 = 1) (d : K) :
    trace d ≡ -quadraticChar K d [ZMOD 3] := by
  have h₃ : 3 ∣ Fintype.card K - 1 := by rw [ZMod.card]; omega
  have h := sum_cubes h₃ (fun u : CubeOrbit K => quadraticChar K ((u.val : K) + d))
  change (∑ x : Kˣ, quadraticChar K ((x : K)^3 + d)) = _ at h
  rw [trace_eq_char_sum hp, sum_zero_units (fun x : K => quadraticChar K (x^3+d)), h]
  simp only [zero_pow (by decide : 3 ≠ 0), zero_add]
  change _ % 3 = _ % 3
  omega

/-- The character-sum decomposition at scale minus one, in terms of projective elliptic traces. -/
theorem trace_minus_one (hp : 7 < p) {b : K} (hb : b ≠ 0) :
    sexticTrace b (-1) = trace (b^2) + trace (-b^4) := by
  rw [MinusOneDecomposition.trace_eq_two_sums (by rw [ZMod.ringChar_zmod_n]; omega) hb,
    trace_eq_char_sum hp, trace_eq_char_sum hp]
  simp only [sub_eq_add_neg]

private theorem elliptic_bounds {k : ℕ} (hp : 7 < p) (hk : p = 6*k+1) {d : K} (hd : d ≠ 0) :
    -(p : ℤ) < trace d ∧ trace d < p := by
  have bounds (z : K) : -1 ≤ quadraticChar K z ∧ quadraticChar K z ≤ 1 := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rcases quadraticChar_dichotomy hz with h | h <;> simp [h]
  let f (x : K) := quadraticChar K (x^3+d)
  have hl := Finset.sum_le_sum (s := (Finset.univ : Finset K))
    (f := fun _ => (-1:ℤ)) (g := f) (fun x _ => (bounds (x^3+d)).1)
  have hu := Finset.sum_le_sum (s := (Finset.univ : Finset K))
    (f := f) (g := fun _ => (1:ℤ)) (fun x _ => (bounds (x^3+d)).2)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_neg,
    mul_one] at hl hu
  have ht : trace d = -∑ x : K, f x := trace_eq_char_sum hp d
  have hres : (trace d : K) ≠ 0 := by
    rw [trace_mod_six_mul_add_one hp hk]
    exact mul_ne_zero (choose_ne_zero hk) (pow_ne_zero _ hd)
  constructor <;> by_contra! h
  · have hh : trace d = -(p:ℤ) := by omega
    exact hres (by simp [hh])
  · have hh : trace d = (p:ℤ) := by omega
    exact hres (by simp [hh])

private theorem eq_of_residues (hs : p % 3 = 1) {t e f : ℤ}
    (h₃ : t ≡ e + f [ZMOD 3]) (hₚ : (t : K) = ((e + f : ℤ) : K))
    (ht : -(p : ℤ)-1 ≤ t ∧ t ≤ p+1)
    (he : -(p : ℤ) < e ∧ e < p) (hf : -(p : ℤ) < f ∧ f < p) :
    t = e + f := by
  have cop : (3 : ℤ).natAbs.Coprime (p : ℤ).natAbs := by
    change Nat.Coprime 3 p
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  have both := (Int.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨h₃, (ZMod.intCast_eq_intCast_iff _ _ p).mp hₚ⟩
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs both.dvd
  have hsmall : |e + f - t| < 3*(p : ℤ) := abs_lt.mpr (by omega)
  have heq : e + f - t = 0 := hz (by
    exact_mod_cast (show ((e+f-t).natAbs : ℤ) < ((3*(p:ℤ)).natAbs : ℤ) by
      simpa only [Int.natCast_natAbs, abs_of_nonneg (show (0:ℤ) ≤ 3*p by positivity)] using hsmall))
  omega

/-- The integer trace at scale five fourths is the sum of the two elliptic traces
for every good prime and every nonzero parameter. -/
theorem trace_five_fourths (hp : 7 < p) {b : K} (hb : b ≠ 0) :
    sexticTrace b (5/4) = trace (b^2) + trace (4*b^4/5) := by
  have hn (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : K) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hn hlt ((ZMod.natCast_eq_zero_iff n p).mp h)
  have h₄ : (4 : K) ≠ 0 := hn 4 (by decide) (by omega)
  have h₅ : (5 : K) ≠ 0 := hn 5 (by decide) (by omega)
  have hc : (5/4 : K) ≠ 0 := div_ne_zero h₅ h₄
  have hd : (4*b^4/5 : K) ≠ 0 := div_ne_zero (mul_ne_zero h₄ (pow_ne_zero _ hb)) h₅
  by_cases hi : p % 3 = 2
  · have hc₁ : (5/4 : K) ≠ 1 := by
      intro h
      have hh := (div_eq_iff h₄).mp h
      exact one_ne_zero (by linear_combination hh : (1:K)=0)
    simp only [sexticTrace, ZMod.card, ScalePointComparison.inert_points hp hi hb hc hc₁,
      trace_inert hp hi, sub_self, add_zero]
  have hthree : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h with h | h <;> omega
  have hs : p % 3 = 1 := by omega
  obtain ⟨j,hj⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hk : p = 6*((p-1)/6)+1 := by omega
  apply eq_of_residues hs
  · have hchar : ringChar K ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hdchar : quadraticChar K (4*b^4/5) = quadraticChar K (5/4) := by
      have he : 4*b^4/5 = (4*b^2/5)^2 * (5/4) := by field_simp
      rw [he, map_mul, quadraticChar_sq_one' (div_ne_zero (mul_ne_zero h₄ (pow_ne_zero _ hb)) h₅),
        one_mul]
    have he := (elliptic_trace_mod_three hp hs (b^2)).add
      (elliptic_trace_mod_three hp hs (4*b^4/5))
    rw [quadraticChar_sq_one' hb, hdchar] at he
    apply Int.ModEq.trans _ he.symm
    obtain ⟨n, hpoints⟩ := ScalePointComparison.point_orbits hs b (5/4)
    simp only [sexticTrace, ZMod.card, hpoints, fiberSize, quadraticChar_card_sqrts hchar,
      ← sq b, quadraticChar_sq_one' hb]
    change _ % 3 = _ % 3
    omega
  · rw [(StandardCollision.reduced_trace_formulas hp hk hb).2, Int.cast_add,
      trace_mod_six_mul_add_one hp hk, trace_mod_six_mul_add_one hp hk, mul_add]
  · have h := ScalePointComparison.point_bounds hp b (5/4)
    rw [sexticTrace, ZMod.card]
    omega
  · exact elliptic_bounds hp hk (pow_ne_zero _ hb)
  · exact elliptic_bounds hp hk hd

/-- The extension-comparison hypothesis holds unconditionally in degree one. -/
theorem five_fourths_trace_formula (hp : 7 < p) {b : K} (hb : b ≠ 0) :
    ExtensionScaleComparison.FiveFourthsTraceFormula K b := by
  simpa only [ExtensionScaleComparison.FiveFourthsTraceFormula, ExtensionScaleComparison.ellipticTrace,
    SexticTwist.trace, ZMod.card, ExtensionTwistOrder.points, SexticTwist.points, fiberSize] using
    trace_five_fourths hp hb

end TraceCriterion.GroundTraceDecomposition
