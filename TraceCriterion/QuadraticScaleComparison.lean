import TraceCriterion.QuadraticTraceLift
import TraceCriterion.InertCartier
import TraceCriterion.QuadraticPrimeDensity

/-! Comparison of the two shapes over the quadratic field using their trace residues and orbit counts. -/
namespace TraceCriterion.QuadraticScaleComparison

open MarkedScales QuadraticTraceLift StandardCartierPair

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod p) K]
local notation "ι" => algebraMap (ZMod p) K

theorem comparison_parameters (hp : 7 < p) :
    (-1 : ZMod p) ≠ 1 ∧ (5/4 : ZMod p) ≠ 0 ∧ (5/4 : ZMod p) ≠ 1 := by
  have hn (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hn hlt ((ZMod.natCast_eq_zero_iff n p).mp h)
  have h₄ : (4 : ZMod p) ≠ 0 := hn 4 (by decide) (by omega)
  refine ⟨fun h => (hn 2 (by decide) (by omega)) (by linear_combination -h),
    div_ne_zero (hn 5 (by decide) (by omega)) h₄,?_⟩
  intro h
  have H := (div_eq_iff h₄).mp h
  exact one_ne_zero (by linear_combination H : (1:ZMod p)=0)

theorem coprime_twelve (hp : 7 < p) : Nat.Coprime 12 p := by
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime p)).2 (by
    intro hd
    have H := (Nat.Prime.dvd_mul (Fact.out : p.Prime)).1 (show p ∣ 3*4 from hd)
    rcases H with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega) |>.symm

/-- At split primes, the second trace already distinguishes a noncube ratio modulo p. -/
theorem split_trace_residues_iff {k : ℕ} (hk : p=6*k+1) (hp : 7 < p)
    (hK : Fintype.card K=p^2) {b : ZMod p} (hb : b ≠ 0) :
    (sexticTrace (ι b) (ι (-1)) : ZMod p) = (sexticTrace (ι b) (ι (5/4)) : ZMod p) ↔
    ∃ z : ZMod p, z^3=5/4 := by
  rw [residue K hk hp hK, residue K hk hp hK]
  exact sum_squares_collision_iff_cube hp hk hb

/-- At a good inert prime the second trace vanishes modulo p at both scales. -/
theorem inert_trace_residue {k : ℕ} (hk : p=6*k+5) (hp : 7 < p)
    (hK : Fintype.card K=p^2) {b c : ZMod p} (hb : b ≠ 0) (hc : c = -1 ∨ c = 5/4) :
    (sexticTrace (ι b) (ι c) : ZMod p) = 0 := by
  apply (algebraMap (ZMod p) K).injective
  rw [map_intCast,map_zero,QuadraticTraceResidue.sexticTrace_eq_twice_product K hk hK,
    InertCartier.standard_scale_coeff_vanish hp hk hb hc, mul_zero, zero_mul, map_zero]

/-- At inert primes the second trace is −4p; a genus-two Weil bound is sufficient to lift it. -/
theorem inert_second_trace (hp : 7 < p) (hi : p % 3 = 2) (hK : Fintype.card K = p^2)
    {b c : ZMod p} (hb : b ≠ 0) (hc : c = -1 ∨ c = 5/4)
    (hw : |sexticTrace (ι b) (ι c)| ≤ 4*(p:ℤ)) :
    sexticTrace (ι b) (ι c) = -4*(p:ℤ) := by
  obtain ⟨w, hw'⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hk : p = 6*((p-5)/6)+5 := by omega
  obtain ⟨hm,hz,ho⟩ := comparison_parameters hp
  have cn : c ≠ 0 := hc.elim (fun h => h ▸ neg_ne_zero.mpr one_ne_zero) (fun h => h ▸ hz)
  have co : c ≠ 1 := hc.elim (fun h => h ▸ hm) (fun h => h ▸ ho)
  have cube := (SexticTwist.cube_bijective hi).surjective
  have h12 := QuadraticOrbitCount.points_mod_twelve_of_cube K hK hp hb (cube b) cn co (cube c)
  apply unique_in_weil_interval (p:=p) (by omega) (coprime_twelve hp) _ _ hw
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p:ℤ))]; norm_num
  · change ((Fintype.card K : ℤ)+1-sexticPoints (ι b) (ι c))%12 = (-4*(p:ℤ))%12
    rw [hK, Nat.cast_pow, sq, Int.sub_emod, h12, Int.add_emod,
      Int.mul_emod (p:ℤ) (p:ℤ), Int.mul_emod (-4) (p:ℤ)]
    have he : (p : ℤ) % 12 = 5 ∨ (p : ℤ) % 12 = 11 := by omega
    rcases he with e|e <;> rw [e] <;> decide
  · rw [inert_trace_residue K hk hp hK hb hc]; simp

/-- For any good prime and nonzero b, the two quadratic-field point counts agree iff 5/4 is a cube. -/
theorem quadratic_points_iff_cube (hp : 7 < p) (hK : Fintype.card K = p^2)
    {b : ZMod p} (hb : b ≠ 0)
    (hw₁ : |sexticTrace (ι b) (ι (-1))| ≤ 4*(p:ℤ))
    (hw₂ : |sexticTrace (ι b) (ι (5/4))| ≤ 4*(p:ℤ)) :
    sexticPoints (ι b) (ι (-1)) = sexticPoints (ι b) (ι (5/4)) ↔ ∃ z : ZMod p, z^3=5/4 := by
  have ht : sexticPoints (ι b) (ι (-1)) = sexticPoints (ι b) (ι (5/4)) ↔
      sexticTrace (ι b) (ι (-1)) = sexticTrace (ι b) (ι (5/4)) := by simp [sexticTrace]
  rw [ht]
  by_cases hi : p%3=2
  · exact ⟨fun _ => (SexticTwist.cube_bijective hi).surjective _, fun _ =>
      (inert_second_trace K hp hi hK hb (Or.inl rfl) hw₁).trans
        (inert_second_trace K hp hi hK hb (Or.inr rfl) hw₂).symm⟩
  have hthree : ¬3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h with h | h <;> omega
  obtain ⟨w, hw'⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hk : p=6*((p-1)/6)+1 := by omega
  have hr := split_trace_residues_iff K hk hp hK hb
  constructor
  · exact fun h => hr.mp (congrArg (Int.cast (R := ZMod p)) h)
  · intro cube
    obtain ⟨hm,hz,ho⟩ := comparison_parameters hp
    have h12 := QuadraticOrbitCount.points_mod_twelve_eq K hK hp hb (neg_ne_zero.mpr one_ne_zero) hm
      ⟨-1, by ring⟩ hz ho cube
    apply unique_in_weil_interval (by omega : 0 < p) (coprime_twelve hp) _ (hr.mpr cube) hw₁ hw₂
    exact (Int.ModEq.refl _).sub (show sexticPoints (ι b) (ι (-1)) ≡ sexticPoints (ι b) (ι (5/4)) [ZMOD 12] from h12)

/-- The two genus-two Newton polynomials agree precisely on the ground-field agreement set. -/
theorem newton_numerators_iff (hp : 7 < p) (hK : Fintype.card K = p^2)
    {b : ZMod p} (hb : b ≠ 0)
    (hw₁ : |sexticTrace (ι b) (ι (-1))| ≤ 4*(p:ℤ))
    (hw₂ : |sexticTrace (ι b) (ι (5/4))| ≤ 4*(p:ℤ)) :
    newtonNumerator p (sexticTrace b (-1)) (sexticTrace (ι b) (ι (-1))) =
      newtonNumerator p (sexticTrace b (5/4)) (sexticTrace (ι b) (ι (5/4))) ↔
    sexticPoints b (-1) = sexticPoints b (5/4) := by
  have lin (t u : ℤ) : (newtonNumerator p t u).coeff 1 = -t := by
    simp only [newtonNumerator, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one]
    norm_num
  constructor
  · intro h
    have H := congrArg (fun P : Polynomial ℤ => P.coeff 1) h
    simp only [lin,neg_inj] at H
    simpa [sexticTrace] using H
  · intro h
    have cu : ∃ z : ZMod p, z^3=5/4 := by
      rcases (ScalePointComparison.collision_points_iff hp hb).mp h with hi | ⟨_,hc,_⟩
      · exact (SexticTwist.cube_bijective hi).surjective _
      · exact hc
    have e := (quadratic_points_iff_cube K hp hK hb hw₁ hw₂).mpr cu
    simp only [sexticTrace,h,e]

private noncomputable instance quadraticFintype (q : ℕ) [Fact q.Prime] : Fintype (GaloisField q 2) :=
  Fintype.ofFinite _
private noncomputable instance quadraticDecEq (q : ℕ) [Fact q.Prime] : DecidableEq (GaloisField q 2) :=
  Classical.decEq _

/-- Actual good-prime point-count agreement, using a fixed quadratic field for each prime. -/
def QuadraticAgreement (q : ℕ) : Prop := ∃ (_ : Fact q.Prime), 7 < q ∧
  sexticPoints (7 : GaloisField q 2) (-1) = sexticPoints (7 : GaloisField q 2) (5/4)

/-- The classical genus-two estimate for the two specific models, stated in the chart counts. -/
def GoodWeilBounds : Prop := ∀ (q : ℕ) [Fact q.Prime], 7 < q → ∀ c : ZMod q, c = -1 ∨ c = 5/4 →
  |sexticTrace (7 : GaloisField q 2) (algebraMap (ZMod q) (GaloisField q 2) c)| ≤ 4*(q:ℤ)

theorem quadratic_agreement_iff (hw : GoodWeilBounds) (q : ℕ) :
    QuadraticAgreement q ↔ QuadraticPrimeDensity.CubicCriterion q := by
  have useCriterion [Fact q.Prime] (hq : 7 < q) :
      sexticPoints (7 : GaloisField q 2) (-1) = sexticPoints (7 : GaloisField q 2) (5/4) ↔
        ∃ z : ZMod q, z^3=5/4 := by
    let L := GaloisField q 2
    have hL : Fintype.card L = q^2 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q 2 (by decide)
    have hb : (7 : ZMod q) ≠ 0 := by
      intro h; exact Nat.not_dvd_of_pos_of_lt (by decide) hq ((ZMod.natCast_eq_zero_iff 7 q).mp h)
    have hw₁ := hw q hq (-1) (Or.inl rfl)
    have hw₂ := hw q hq (5/4) (Or.inr rfl)
    simpa only [map_ofNat,map_neg,map_one,map_div₀] using
        quadratic_points_iff_cube L hq hL hb (by simpa only [map_ofNat] using hw₁)
          (by simpa only [map_ofNat] using hw₂)
  constructor
  · rintro ⟨inst,hq,hn⟩; exact ⟨inst,hq,(useCriterion hq).mp hn⟩
  · rintro ⟨inst,hq,hc⟩; exact ⟨inst,hq,(useCriterion hq).mpr hc⟩

/-- Natural prime densities for measured quadratic counts and for agreement only after extension. -/
theorem quadratic_agreement_densities (hw : GoodWeilBounds)
    (h₆ : PrimeDensities.HasDensity DensityReductions.Model.six.splitsAt (1/6))
    (h₁₂ : PrimeDensities.HasDensity DensityReductions.Model.twelve.splitsAt (1/12)) :
    MarkedDensity.HasDensity QuadraticAgreement (2/3) ∧
    MarkedDensity.HasDensity (fun p => QuadraticAgreement p ∧ ¬MarkedDensity.PointsAgree p) (1/12) := by
  have h : QuadraticAgreement = QuadraticPrimeDensity.CubicCriterion := funext fun q => propext (quadratic_agreement_iff hw q)
  rw [h]
  exact ⟨QuadraticPrimeDensity.cubic_density h₆, QuadraticPrimeDensity.quadratic_only_density h₆ h₁₂⟩

end TraceCriterion.QuadraticScaleComparison
