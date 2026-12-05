import TraceCriterion.QuadraticBranchResidue
import TraceCriterion.QuadraticScaleComparison
import TraceCriterion.GroundTraceDecomposition
import TraceCriterion.ThinTracePrimes
import Mathlib.Algebra.BigOperators.ModEq

/-! Integer degree-two trace decompositions from branch counts and Cartier residues. -/
namespace TraceCriterion.QuadraticTraceDecomposition

open Finset MarkedScales SexticTwist QuadraticBranchResidue StandardCartierPair

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

/-- The two marked shapes have the same formula for the first trace in terms of their parameters. -/
theorem first_trace (hp : 7 < p) {b c : F} (hb : b ≠ 0) (hc : c = -1 ∨ c = 5/4) :
    sexticTrace b c = trace (b^2) + trace (b^4/c) := by
  rcases hc with rfl | rfl
  · simpa only [div_neg, div_one] using GroundTraceDecomposition.trace_minus_one hp hb
  · rw [GroundTraceDecomposition.trace_five_fourths hp hb]
    have h : b^4 / (5/4 : F) = 4*b^4/5 := by rw [div_div_eq_mul_div]; ring
    rw [h]

private theorem cube_square {b : F} (hb : b ≠ 0) :
    cubeIndicator (b^2) = cubeIndicator b := by
  have H : (∃ x : F, x^3=b^2) ↔ ∃ x : F, x^3=b := by
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨b/x,?_⟩
      rw [div_pow, hx]
      field_simp
    · rintro ⟨x,rfl⟩
      exact ⟨x^2, by ring⟩
  simp only [cubeIndicator,H]

private theorem cube_shift {b c : F} (hb : b ≠ 0) :
    cubeIndicator (b^4/c) = cubeIndicator (b/c) := by
  have he : b^4/c = b^3*(b/c) := by ring
  have H : (∃ x : F, x^3=b^4/c) ↔ ∃ x : F, x^3=b/c := by
    rw [he]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x/b, by rw [div_pow,hx]; field_simp⟩
    · rintro ⟨x,hx⟩
      exact ⟨b*x, by rw [mul_pow,hx]⟩
  simp only [cubeIndicator,H]

/-- At split primes the parity of the elliptic trace is read from the rational cubic branch. -/
theorem elliptic_square_mod_four (hp : 7 < p) (hs : p%3=1) {d : F} (hd : d ≠ 0) :
    trace d ^ 2 ≡ 1 - cubeIndicator d [ZMOD 4] := by
  classical
  have hs' : 3 ∣ p-1 := by omega
  have term (x : F) : quadraticChar F (x^3+d) ≡
      1 - (if x^3 = -d then (1:ℤ) else 0) [ZMOD 2] := by
    by_cases h : x^3 = -d
    · simp [h,Int.ModEq]
    · have h' : x^3+d ≠ 0 := fun hh => h ((add_eq_zero_iff_eq_neg).mp hh)
      rcases quadraticChar_dichotomy h' with hh | hh <;> simp [h,hh,Int.ModEq]
  have H := Int.ModEq.sum (s := (univ : Finset F)) (fun x _ => term x)
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, sum_boole] at H
  have count : ((univ.filter (fun x : F => x^3 = -d)).card : ℤ) = 3*cubeIndicator d := by
    by_cases hx : ∃ t : F, t^3=d
    · obtain ⟨t,ht⟩ := hx
      have hn : -t ≠ 0 := neg_ne_zero.mpr (fun h => hd (by simp [← ht,h]))
      have he : -d = (-t)^3 := by rw [← ht]; ring
      rw [he, ThinTracePrimes.cube_fiber_card hs', ite_eq_right hn]
      simp [cubeIndicator, show ∃ t : F, t^3=d from ⟨t,ht⟩]
    · have h (x : F) : x^3 ≠ -d := fun hh => hx ⟨-x, by linear_combination -hh⟩
      simp [h,cubeIndicator,hx]
  rw [count] at H
  have ht := trace_eq_char_sum hp d
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hi : cubeIndicator d = 0 ∨ cubeIndicator d = 1 := by
    unfold cubeIndicator
    split <;> simp
  unfold Int.ModEq at *
  rw [sq, Int.mul_emod]
  have hr : trace d % 4 = 0 ∨ trace d % 4 = 1 ∨ trace d % 4 = 2 ∨ trace d % 4 = 3 := by omega
  rcases hr with h|h|h|h <;> rw [h] <;> rcases hi with h'|h' <;> omega

/-- For either marked shape the trace in degree two is the sum of the two elliptic
second traces. The sole geometric input is the genus-two Hasse–Weil bound. -/
theorem second_trace (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    (hp : 7 < p) (hK : Fintype.card K = p^2) {b c : F} (hb : b ≠ 0) (hc : c = -1 ∨ c = 5/4)
    (hw : |sexticTrace (algebraMap F K b) (algebraMap F K c)| ≤ 4*(p:ℤ)) :
    sexticTrace (algebraMap F K b) (algebraMap F K c) =
      trace (b^2)^2 + trace (b^4/c)^2 - 4*(p:ℤ) := by
  by_cases hi : p%3=2
  · rw [QuadraticScaleComparison.inert_second_trace K hp hi hK hb hc hw,
      trace_inert hp hi, trace_inert hp hi]
    ring
  have hn3 : ¬3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h with h | h <;> omega
  have hs : p%3=1 := by omega
  obtain ⟨s,hs'⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hk : p = 6*((p-1)/6)+1 := by omega
  obtain ⟨hm,hz,ho⟩ := QuadraticScaleComparison.comparison_parameters hp
  have cn : c ≠ 0 := hc.elim (fun h => h ▸ neg_ne_zero.mpr one_ne_zero) (fun h => h ▸ hz)
  have co : c ≠ 1 := hc.elim (fun h => h ▸ hm) (fun h => h ▸ ho)
  have hd := div_ne_zero (pow_ne_zero 4 hb) cn
  have he := pow_ne_zero 2 hb
  obtain ⟨r,hr⟩ := ThinTracePrimes.trace_norm_form hp (by omega) he
  obtain ⟨w,hw'⟩ := ThinTracePrimes.trace_norm_form hp (by omega) hd
  apply QuadraticTraceLift.unique_in_weil_interval (by omega : 0 < p)
    (QuadraticScaleComparison.coprime_twelve hp) _ _ hw
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg r, sq_nonneg w, sq_nonneg (trace (b^2)), sq_nonneg (trace (b^4/c))]
  · have ⟨t3,t4⟩ := trace_congruences K hK hp hs hb cn co
    have e4 := elliptic_square_mod_four hp hs he
    have d4 := elliptic_square_mod_four hp hs hd
    rw [cube_square hb] at e4
    rw [cube_shift hb] at d4
    apply (Int.modEq_and_modEq_iff_modEq_mul (by decide : (3:ℤ).natAbs.Coprime (4:ℤ).natAbs)).mp
    unfold Int.ModEq at *
    constructor <;> omega
  · have H : (sexticTrace b c : F) = (coeffPair b c).1 + (coeffPair b c).2 :=
      SexticTraceCoefficients.sexticTrace_eq_coefficients (by omega) b c
    have upper := upper_coefficient hp hk hb hc
    rw [first_trace hp hb hc, Int.cast_add,upper] at H
    have lower : (coeffPair b c).1 = (trace (b^4/c) : F) := by linear_combination -H
    rw [QuadraticTraceLift.residue K hk hp hK,upper,lower]
    push_cast
    simp [add_comm]

end TraceCriterion.QuadraticTraceDecomposition
