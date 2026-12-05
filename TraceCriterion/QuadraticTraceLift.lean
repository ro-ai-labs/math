import TraceCriterion.QuadraticTraceResidue
import TraceCriterion.QuadraticOrbitCount
import TraceCriterion.StandardCartierPair

/-! Unique recovery of a second Frobenius trace from two congruences in the genus-two Weil interval. -/
namespace TraceCriterion.QuadraticTraceLift

/-- The interval of length `8p` contains at most one member of a class modulo `12p`. -/
theorem unique_in_weil_interval {p : ℕ} (hp : 0 < p) (cop : Nat.Coprime 12 p)
    {t u : ℤ} (hm : t ≡ u [ZMOD 12]) (hr : (t : ZMod p) = (u : ZMod p))
    (ht : |t| ≤ 4 * (p : ℤ)) (hu : |u| ≤ 4 * (p : ℤ)) : t = u := by
  have modp := (ZMod.intCast_eq_intCast_iff t u p).mp hr
  have hcop : (12 : ℤ).natAbs.Coprime (p : ℤ).natAbs := cop
  have both := (Int.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm, modp⟩
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp both
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rw [abs_le] at ht hu
  by_cases hz : a = 0
  · simp [hz] at ha; omega
  · rcases lt_or_gt_of_ne hz with h | h
    · have h' := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) (show (0 : ℤ) ≤ 12*p by positivity)
      linarith
    · have h' := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (show (0 : ℤ) ≤ 12*p by positivity)
      linarith

/-- For genus two, Newton's identity and reciprocity give the numerator from the first two traces. -/
noncomputable def newtonNumerator (q t₁ t₂ : ℤ) : Polynomial ℤ :=
  let T := Polynomial.X (R := ℤ)
  let C := Polynomial.C (R := ℤ)
  1 - C t₁ * T + C ((t₁^2-t₂)/2) * T^2 - C (q*t₁) * T^3 + C (q^2) * T^4

open Polynomial Secp256k1

abbrev secondTrace : ℤ := -219102277684563468780438891230941534573023738766991063739926068556729850513074
abbrev secondCount : ℤ := 13407807929942597099574024998205846127479365820592393377723561443720769383374688763425532251281732520194085715474174829120978283788800076316255522865698644

/-- Both traces give a reciprocal polynomial with the displayed pair of elliptic factors. -/
theorem standard_factorization : newtonNumerator p 193508920647619669885755136084601127234 secondTrace =
    (1 + C (238911465918039986966665730306072050093 : ℤ)*X + C (p : ℤ)*X^2) *
    (1 - C (432420386565659656852420866390673177327 : ℤ)*X + C (p : ℤ)*X^2) := by
  let a : ℤ := -238911465918039986966665730306072050093
  let b : ℤ := 432420386565659656852420866390673177327
  have e₁ : (193508920647619669885755136084601127234 : ℤ) = a+b := by decide
  have e₂ : ((193508920647619669885755136084601127234 : ℤ)^2-secondTrace)/2 = a*b+2*p := by decide
  unfold newtonNumerator
  rw [e₂,e₁,show (238911465918039986966665730306072050093:ℤ) = -a from by decide]
  change _ = (1+C (-a)*X+C (p:ℤ)*X^2)*(1-C b*X+C (p:ℤ)*X^2)
  simp only [map_add,map_mul,map_neg,map_ofNat,map_pow]
  ring

open MarkedScales StandardCartierPair

variable {q k : ℕ} [Fact q.Prime]

/-- The measured second trace modulo the characteristic. The coefficients are from the prime field. -/
theorem residue (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (hk : q=6*k+1) (hq : 7 < q) (hK : Fintype.card K=q^2) (b c : ZMod q) :
    (sexticTrace (algebraMap (ZMod q) K b) (algebraMap (ZMod q) K c) : ZMod q) =
      (coeffPair b c).1^2 + (coeffPair b c).2^2 := by
  apply (algebraMap (ZMod q) K).injective
  rw [map_intCast]
  exact QuadraticTraceResidue.sexticTrace_eq_sum_squares K hk hq hK b c

private theorem standard_scale {c : F} (hc : c = -1 ∨ c = 5/4) :
    c ≠ 0 ∧ ∃ x : F, x^3 = c := by
  rcases hc with rfl | rfl
  · exact ⟨neg_ne_zero.mpr one_ne_zero, -1, by ring⟩
  · exact ⟨div_ne_zero (by decide +kernel) (by decide +kernel), five_fourths_cube⟩

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K]

/-- An unconditional certificate for the second trace at each standard scale. -/
theorem standard_congruences (hK : Fintype.card K = p^2) {c : F} (hc : c = -1 ∨ c = 5/4) :
    let t := sexticTrace (algebraMap F K 7) (algebraMap F K c)
    t ≡ secondTrace [ZMOD 12] ∧ (t : F) = (secondTrace : F) := by
  dsimp only
  have mod12 := QuadraticOrbitCount.points_mod_twelve K hK (show 7 < p by decide)
    (show p % 3 = 1 by decide) (by decide +kernel : (7:F) ≠ 0)
    (fun ⟨x,hx⟩ => seven_noncube x hx) (standard_scale hc).1 (standard_scale hc).2
  constructor
  · change ((Fintype.card K : ℤ)+1-sexticPoints _ _) % 12 = secondTrace % 12
    rw [hK]
    have hp2 : ((p^2 : ℕ) : ℤ) % 12 = 1 := by decide
    have hs : secondTrace % 12 = 10 := by decide
    rw [Int.sub_emod, mod12, Int.add_emod, hp2, hs]
    decide
  · rw [residue K (k:=(p-1)/6) (by decide) (by decide) hK, standard_coefficients hc]
    decide +kernel

/-- A single use of the genus-two Hasse–Weil bound selects the recorded integer count. -/
theorem standard_quadratic_count (hK : Fintype.card K = p^2) {c : F} (hc : c = -1 ∨ c = 5/4)
    (hweil : |sexticTrace (algebraMap F K 7) (algebraMap F K c)| ≤ 4*(p:ℤ)) :
    sexticTrace (algebraMap F K 7) (algebraMap F K c) = secondTrace ∧
    sexticPoints (algebraMap F K 7) (algebraMap F K c) = secondCount := by
  obtain ⟨hm,hr⟩ := standard_congruences K hK hc
  have h := unique_in_weil_interval (by decide : 0 < p) (by decide +kernel) hm hr hweil (by decide)
  refine ⟨h,?_⟩
  unfold sexticTrace at h
  rw [hK] at h
  have num : ((p^2 : ℕ) : ℤ)+1-secondTrace = secondCount := by decide
  omega

/-- The reciprocal quartic recovered from the two actual point counts. -/
theorem standard_newton_numerator (hK : Fintype.card K = p^2) {c : F} (hc : c = -1 ∨ c = 5/4)
    (hweil : |sexticTrace (algebraMap F K 7) (algebraMap F K c)| ≤ 4*(p:ℤ)) :
    newtonNumerator p (sexticTrace (7 : F) c) (sexticTrace (algebraMap F K 7) (algebraMap F K c)) =
    (1 + C (238911465918039986966665730306072050093 : ℤ)*X + C (p : ℤ)*X^2) *
    (1 - C (432420386565659656852420866390673177327 : ℤ)*X + C (p : ℤ)*X^2) := by
  rw [(standard_quadratic_count K hK hc hweil).1]
  rcases hc with rfl | rfl
  · rw [StandardCount.exact_sextic_traces.1]; exact standard_factorization
  · rw [StandardCount.exact_sextic_traces.2]; exact standard_factorization

end TraceCriterion.QuadraticTraceLift
