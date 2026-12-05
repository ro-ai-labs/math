import TraceCriterion.SingleCartierCoefficient
import TraceCriterion.QuadraticBranchResidue
import TraceCriterion.QuadraticTraceLift
import TraceCriterion.ScalePointComparison
import TraceCriterion.WeilTraceReconstruction

/-! Reconstruction of the first two traces at arbitrary good scales from a single
coefficient over the prime field and the cubic characters of the two branches. -/

namespace TraceCriterion.ArbitraryScaleReconstruction

open MarkedScales SingleCartierCoefficient QuadraticBranchResidue SexticTraceCoefficients

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

/-- The diagonal entries at a split prime, or the off-diagonal entries at an inert prime.
Only the coefficient in degree `p/3` of the normalized quadratic power is required. -/
noncomputable def cartierValues (b c : F) : F × F :=
  let h := p/2
  let j := p/3
  let v := H c h j
  (b^(2*h-j)*v, b^j*c^(h-j)*v)

/-- Over the quadratic extension the second trace is 10, 1, or 4 modulo 12
according as zero, one, or two of the branch parameters are prime-field cubes. -/
noncomputable def branchResidue (b c : F) : ℤ :=
  10 + 3*(cubeIndicator b + cubeIndicator (b/c))

/-- The elementary fiber bound and the residue tests for a candidate ground trace. -/
def GroundCandidate (b c : F) (s : ℤ) : Prop :=
  |s| ≤ (p : ℤ)+1 ∧
  if p%3=1 then s ≡ -1 - quadraticChar F c [ZMOD 3] ∧
    (s : F) = (cartierValues b c).1 + (cartierValues b c).2
  else s=0

/-- The Weil interval, branch residue, and Cartier residue of a candidate second trace. -/
def SecondCandidate (b c : F) (t : ℤ) : Prop :=
  |t| ≤ 4*(p : ℤ) ∧ t ≡ branchResidue b c [ZMOD 12] ∧
    (t : F) = if p%3=1 then (cartierValues b c).1^2 + (cartierValues b c).2^2
      else 2*(cartierValues b c).1*(cartierValues b c).2

private theorem inert_of_not_split (hp : 7 < p) (hs : p%3 ≠ 1) : p%3=2 := by
  have hn : ¬3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 h with h | h <;> omega
  omega

private theorem twelve_coprime (hp : 7 < p) : Nat.Coprime 12 p := by
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
  intro hd
  rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 3*4 from hd) with h | h <;>
    have := Nat.le_of_dvd (by decide) h <;> omega

private theorem split_entries (hs : p%3=1) (hp : 7 < p) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) :
    (sextic b c ^ (p/2)).coeff (p-1) = (cartierValues b c).1 ∧
    (sextic b c ^ (p/2)).coeff (2*(p-1)) = (cartierValues b c).2 := by
  obtain ⟨r, hr⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [show p-1 = 3*(p/3) by omega, show 2*(3*(p/3)) = 3*(2*(p/2)-p/3) by omega]
  exact entries hb hc (by omega)

private theorem inert_entries (hi : p%3=2) (hp : 7 < p) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) :
    (sextic b c ^ (p/2)).coeff (p-2) = (cartierValues b c).1 ∧
    (sextic b c ^ (p/2)).coeff (2*p-1) = (cartierValues b c).2 := by
  obtain ⟨r, hr⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [show p-2 = 3*(p/3) by omega, show 2*p-1 = 3*(2*(p/2)-p/3) by omega]
  exact entries hb hc (by omega)

private theorem ground_candidate_actual (hp : 7 < p) {b c : F} (hb : b ≠ 0)
    (hc : c ≠ 0) (hc1 : c ≠ 1) : GroundCandidate b c (sexticTrace b c) := by
  constructor
  · have h := ScalePointComparison.point_bounds hp b c
    rw [sexticTrace, ZMod.card, abs_le]
    omega
  by_cases hs : p%3=1
  · rw [ite_eq_left hs]
    obtain ⟨m, hm⟩ := ScalePointComparison.point_orbits hs b c
    have hchar : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    obtain ⟨ha, he⟩ := split_entries hs hp hb hc
    constructor
    · simp only [sexticTrace, ZMod.card, hm, fiberSize, quadraticChar_card_sqrts hchar,
        ← sq b, quadraticChar_sq_one' hb]
      unfold Int.ModEq
      omega
    · rw [sexticTrace_eq_coefficients (by omega), ha, he]
  · rw [ite_eq_right hs, sexticTrace, ZMod.card,
      ScalePointComparison.inert_points hp (inert_of_not_split hp hs) hb hc hc1, sub_self]

private theorem ground_unique (hp : 7 < p) {b c : F} {s u : ℤ}
    (hs : GroundCandidate b c s) (hu : GroundCandidate b c u) : s=u := by
  obtain ⟨ws, hs⟩ := hs
  obtain ⟨wu, hu⟩ := hu
  by_cases h : p%3=1
  · rw [ite_eq_left h] at hs hu
    have cop : (3 : ℤ).natAbs.Coprime (p : ℤ).natAbs := by
      change Nat.Coprime 3 p
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      omega
    have hh := (Int.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨hs.1.trans hu.1.symm, (ZMod.intCast_eq_intCast_iff _ _ p).mp (hs.2.trans hu.2.symm)⟩
    have hshift := hh.add_right ((p:ℤ)+1)
    rw [abs_le] at ws wu
    change (s+(p+1)) % (3*(p:ℤ)) = (u+(p+1)) % (3*(p:ℤ)) at hshift
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hshift
    omega
  · rw [ite_eq_right h] at hs hu
    exact hs.trans hu.symm

/-- The ground trace is recovered unconditionally, using only the elementary fiber bound. -/
theorem ground_candidate_iff (hp : 7 < p) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0)
    (hc1 : c ≠ 1) (s : ℤ) : GroundCandidate b c s ↔ s = sexticTrace b c := by
  have ha := ground_candidate_actual hp hb hc hc1
  exact ⟨fun hs => ground_unique hp hs ha, fun he => he ▸ ha⟩

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
local notation "ι" => algebraMap (ZMod p) K

/-- The quadratic-extension congruence modulo twelve is uniform in the splitting behavior of three. -/
theorem second_mod_twelve (hp : 7 < p) (hK : Fintype.card K = p^2) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1) :
    sexticTrace (ι b) (ι c) ≡ branchResidue b c [ZMOD 12] := by
  obtain ⟨r, hr⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  by_cases hs : p%3=1
  · obtain ⟨h3, h4⟩ := trace_congruences K hK hp hs hb hc hc1
    unfold Int.ModEq at h3 h4 ⊢
    unfold branchResidue
    omega
  · have hi := inert_of_not_split hp hs
    have cube := (SexticTwist.cube_bijective hi).surjective
    have hm := QuadraticOrbitCount.points_mod_twelve_of_cube K hK hp hb (cube b) hc hc1 (cube c)
    have hmod : (p : ℤ)%12=5 ∨ (p : ℤ)%12=11 := by omega
    have hq : (p : ℤ)^2 % 12 = 1 := by
      rw [sq, Int.mul_emod]
      rcases hmod with h | h <;> rw [h] <;> decide
    simp only [branchResidue, cubeIndicator, ite_eq_left (cube _), sexticTrace, hK, Nat.cast_pow]
    unfold Int.ModEq
    omega

/-- The two quadratic Cartier entries give a sum of squares in the split case and
twice their product in the inert case. Both are derived from `H c (p/2) (p/3)`. -/
theorem second_mod_p (hp : 7 < p) (hK : Fintype.card K = p^2) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) :
    (sexticTrace (ι b) (ι c) : F) =
      if p%3=1 then (cartierValues b c).1^2 + (cartierValues b c).2^2
      else 2*(cartierValues b c).1*(cartierValues b c).2 := by
  obtain ⟨r,hr⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  by_cases hs : p%3=1
  · obtain ⟨ha,he⟩ := split_entries hs hp hb hc
    rw [ite_eq_left hs, ← ha, ← he]
    apply (algebraMap (ZMod p) K).injective
    rw [map_intCast]
    exact QuadraticTraceResidue.sexticTrace_eq_sum_squares K
      (k := (p-1)/6) (by omega) hp hK b c
  · have hi := inert_of_not_split hp hs
    obtain ⟨ha,he⟩ := inert_entries hi hp hb hc
    rw [ite_eq_right hs, ← ha, ← he]
    apply (algebraMap (ZMod p) K).injective
    rw [map_intCast]
    exact QuadraticTraceResidue.sexticTrace_eq_twice_product K
      (k := (p-5)/6) (by omega) hK b c

/-- The quadratic Weil interval has room for only one integer with the two certified residues. -/
theorem second_candidate_iff (hp : 7 < p) (hK : Fintype.card K = p^2) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (hw : |sexticTrace (ι b) (ι c)| ≤ 4*(p:ℤ)) (t : ℤ) :
    SecondCandidate b c t ↔ t = sexticTrace (ι b) (ι c) := by
  have qs : SecondCandidate b c (sexticTrace (ι b) (ι c)) :=
    ⟨hw, second_mod_twelve K hp hK hb hc hc1, second_mod_p K hp hK hb hc⟩
  refine ⟨fun d => ?_, fun he => he ▸ qs⟩
  exact QuadraticTraceLift.unique_in_weil_interval (by omega) (twelve_coprime hp)
    (d.2.1.trans qs.2.1.symm) (d.2.2.trans qs.2.2.symm) d.1 hw

/-- Given the quadratic Weil bound, the certificates characterize the two actual
integer traces simultaneously at every good scale. -/
theorem candidate_iff (hp : 7 < p) (hK : Fintype.card K = p^2) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (hw : |sexticTrace (ι b) (ι c)| ≤ 4*(p:ℤ)) (s t : ℤ) :
    GroundCandidate b c s ∧ SecondCandidate b c t ↔
      s = sexticTrace b c ∧ t = sexticTrace (ι b) (ι c) :=
  and_congr (ground_candidate_iff hp hb hc hc1 s) (second_candidate_iff K hp hK hb hc hc1 hw t)

/-- The same candidate traces recover the full reciprocal numerator under the
classical genus-two Weil form for the sequence of actual extension traces. -/
theorem numerator_of_candidate (hp : 7 < p) (hK : Fintype.card K = p^2) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (hw : |sexticTrace (ι b) (ι c)| ≤ 4*(p:ℤ)) {s t : ℤ}
    (gs : GroundCandidate b c s) (qs : SecondCandidate b c t)
    {T : ℕ → ℤ} (h₁ : T 1 = sexticTrace b c) (h₂ : T 2 = sexticTrace (ι b) (ι c))
    (hform : WeilTraceReconstruction.GenusTwoWeilForm p T) :
    WeilTraceReconstruction.HasWeilNumerator T
      (WeilTraceReconstruction.genusTwoNumerator p s ((s^2-t)/2)) := by
  obtain ⟨sg,tq⟩ := (candidate_iff K hp hK hb hc hc1 hw s t).mp ⟨gs,qs⟩
  obtain ⟨a,d,had⟩ := hform
  obtain ⟨ha,hd⟩ := WeilTraceReconstruction.first_two_of_genusTwoNumerator had
  have hs : s = a := sg.trans (h₁.symm.trans ha)
  have ht : t = a^2-2*d := tq.trans (h₂.symm.trans hd)
  rw [hs, ht, show (a^2-(a^2-2*d))/2 = d by omega]
  exact had

end TraceCriterion.ArbitraryScaleReconstruction
