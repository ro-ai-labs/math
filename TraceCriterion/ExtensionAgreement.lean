import TraceCriterion.ExtensionScaleComparison
import TraceCriterion.ExtensionPrimeDensity
import Mathlib.RingTheory.PowerSeries.Log

/-! Agreement in fixed finite fields, point-count sequences after base extension,
and prime densities of actual agreement. -/

namespace TraceCriterion.ExtensionAgreement

open ExtensionPrimeDensity ExtensionScaleComparison DensityReductions

private noncomputable instance (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) :=
  Fintype.ofFinite _
private noncomputable instance (p n : ℕ) [Fact p.Prime] : DecidableEq (GaloisField p n) :=
  Classical.decEq _

/-- Rational chart count over the fixed field of order pⁿ for positive n. -/
noncomputable def count (p n : ℕ) [Fact p.Prime] (b c : ZMod p) : ℤ :=
  let ι := algebraMap (ZMod p) (GaloisField p n)
  MarkedScales.sexticPoints (ι b) (ι c)

/-- Degree-five trace identity at one parameter and in one specified field. -/
def DegreeFiveFormula (p n : ℕ) [Fact p.Prime] (b : ZMod p) : Prop :=
  FiveFourthsTraceFormula (GaloisField p n) (algebraMap (ZMod p) (GaloisField p n) b)

/-- Good primes at which the two integer point counts at b = 7 agree in degree n. -/
def ActualAgreement (n p : ℕ) : Prop := ∃ (_ : Fact p.Prime), 7 < p ∧
  count p n 7 (-1) = count p n 7 (5/4)

/-- The single geometric input for the global density statements. -/
def GoodDegreeFiveFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 < p → ∀ n : ℕ, 0 < n → DegreeFiveFormula p n 7

/-- The order indexing the entire sequence of agreement degrees at one prime. -/
noncomputable def agreementOrder (p : ℕ) [Fact p.Prime] : ℕ :=
  if p % 3 = 2 then 1 else ExtensionTwistOrder.twistOrder p ((p-1)/6)

theorem count_eq_iff_order_dvd {p n : ℕ} [Fact p.Prime] (hp : 7 < p) (hn : 0 < n)
    {b : ZMod p} (hb : b ≠ 0) (h₅ : DegreeFiveFormula p n b) :
    count p n b (-1) = count p n b (5/4) ↔ agreementOrder p ∣ n := by
  let K := GaloisField p n
  have hK : Fintype.card K = p^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn.ne'
  simpa only [count, map_neg, map_one, map_div₀, map_ofNat, agreementOrder] using
    points_iff_agreement_degree K hp hn hK hb h₅

/-- Equality in degree n is equivalent to equality over every finite extension of
that field. The functions list the integer point counts in degrees n, 2n, 3n, …. -/
theorem tower_count_sequence_iff {p n : ℕ} [Fact p.Prime] (hp : 7 < p) (hn : 0 < n)
    {b : ZMod p} (hb : b ≠ 0) (h₅ : ∀ j : ℕ, 0 < j → DegreeFiveFormula p (j*n) b) :
    (fun j : ℕ => count p ((j+1)*n) b (-1)) = (fun j : ℕ => count p ((j+1)*n) b (5/4)) ↔
      count p n b (-1) = count p n b (5/4) := by
  constructor
  · intro h
    simpa using congrFun h 0
  · intro h
    have H := (count_eq_iff_order_dvd hp hn hb (by simpa using h₅ 1 (by decide))).mp h
    funext j
    apply (count_eq_iff_order_dvd hp (Nat.mul_pos (Nat.succ_pos j) hn) hb
      (h₅ (j+1) (Nat.succ_pos j))).mpr
    exact H.trans (dvd_mul_left n (j+1))

/-- The logarithm of the Hasse–Weil zeta series. The input lists counts starting
at extension degree one, so its j-th entry has coefficient aⱼ/(j+1). -/
private noncomputable def logCountSeries (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 0
    | j+1 => (a j : ℚ) / (j+1)

/-- The zeta series of a point-count sequence indexed from degree one. -/
noncomputable def zetaOfCounts (a : ℕ → ℤ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (logCountSeries a)

/-- The Hasse–Weil zeta power series exp(∑ NⱼTʲ/j) over the degree-n field. -/
noncomputable def zetaSeries (p n : ℕ) [Fact p.Prime] (b c : ZMod p) : PowerSeries ℚ :=
  zetaOfCounts fun j => count p ((j+1)*n) b c

private theorem logOf_exp_subst (a : ℕ → ℤ) :
    PowerSeries.logOf ((PowerSeries.exp ℚ).subst (logCountSeries a)) = logCountSeries a := by
  let f := logCountSeries a
  have hf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' (by rfl)
  have h1 : (1 : PowerSeries ℚ).subst f = 1 := by
    rw [← PowerSeries.coe_substAlgHom hf, map_one]
  change PowerSeries.logOf ((PowerSeries.exp ℚ).subst f) = f
  rw [PowerSeries.logOf_eq, ← h1, ← PowerSeries.subst_sub hf,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hf,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hf]

/-- A zeta series determines every coefficient of its integer count sequence. -/
theorem zetaOfCounts_injective : Function.Injective zetaOfCounts := by
  intro a b h
  funext j
  have H := congrArg (fun s : PowerSeries ℚ => PowerSeries.coeff (j+1) (PowerSeries.logOf s)) h
  simp only [zetaOfCounts,logOf_exp_subst] at H
  simp only [logCountSeries, PowerSeries.coeff_mk] at H
  exact_mod_cast (div_left_inj₀ (show (j : ℚ)+1 ≠ 0 by positivity)).mp H

/-- The Hasse–Weil zeta series determines the whole point-count sequence. -/
theorem zeta_eq_iff_all_counts {p n : ℕ} [Fact p.Prime] (b c d e : ZMod p) :
    zetaSeries p n b c = zetaSeries p n d e ↔
      (fun j : ℕ => count p ((j+1)*n) b c) = (fun j : ℕ => count p ((j+1)*n) d e) :=
  zetaOfCounts_injective.eq_iff

theorem zeta_eq_iff_tower_counts {p n : ℕ} [Fact p.Prime] (b c e : ZMod p) :
    zetaSeries p n b c = zetaSeries p n b e ↔
      (fun j : ℕ => count p ((j+1)*n) b c) = (fun j : ℕ => count p ((j+1)*n) b e) :=
  zeta_eq_iff_all_counts b c b e

/-- Equality of the Hasse–Weil zeta series after degree-n base extension is
equivalent to equality of the two integer counts in degree n itself. -/
theorem zeta_series_eq_iff {p n : ℕ} [Fact p.Prime] (hp : 7 < p) (hn : 0 < n)
    {b : ZMod p} (hb : b ≠ 0) (h₅ : ∀ j : ℕ, 0 < j → DegreeFiveFormula p (j*n) b) :
    zetaSeries p n b (-1) = zetaSeries p n b (5/4) ↔
      count p n b (-1) = count p n b (5/4) :=
  (zeta_eq_iff_tower_counts b _ _).trans (tower_count_sequence_iff hp hn hb h₅)

theorem agreementOrder_dvd_six {p : ℕ} [Fact p.Prime] (hp : 7 < p) : agreementOrder p ∣ 6 := by
  by_cases hi : p % 3 = 2
  · simp [agreementOrder, hi]
  · have hthree : ¬3 ∣ p := by
      intro h
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h with h | h <;> omega
    obtain ⟨j,hj⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    simp only [agreementOrder, hi, ↓reduceIte]
    exact ExtensionTwistOrder.twistOrder_dvd_six hp (by omega)

/-- The least positive degree giving actual agreement for each nonzero parameter b. -/
theorem agreementOrder_isLeast {p : ℕ} [Fact p.Prime] (hp : 7 < p)
    {b : ZMod p} (hb : b ≠ 0) (h₅ : ∀ n : ℕ, 0 < n → DegreeFiveFormula p n b) :
    IsLeast {n : ℕ | 0 < n ∧ count p n b (-1) = count p n b (5/4)} (agreementOrder p) := by
  have hm := Nat.pos_of_dvd_of_pos (agreementOrder_dvd_six hp) (by decide : 0 < 6)
  refine ⟨⟨hm,(count_eq_iff_order_dvd hp hm hb (h₅ _ hm)).mpr dvd_rfl⟩, ?_⟩
  rintro n ⟨hn,he⟩
  exact Nat.le_of_dvd hn ((count_eq_iff_order_dvd hp hn hb (h₅ n hn)).mp he)

private theorem degree_predicate {p n : ℕ} [Fact p.Prime] (hp : 7 < p) :
    AgreementDegree n p ↔ agreementOrder p ∣ n := by
  by_cases hi : p % 3 = 2
  · rw [agreementOrder, ite_eq_left hi]
    exact ⟨fun _ => one_dvd _, fun _ => Or.inl ⟨Fact.out, hp, hi⟩⟩
  · have hs : p % 3 = 1 := by
      have h3 : ¬3 ∣ p := by
        intro h
        rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h with h | h <;> omega
      omega
    rw [agreementOrder, ite_eq_right_iff.mpr (fun h => (hi h).elim)]
    change AgreementDegree n p ↔ splitOrder p ∣ n
    exact ⟨fun h => h.elim (fun h => (hi h.2.2).elim) (fun ⟨_,_,_,hd⟩ => hd),
      fun hd => Or.inr ⟨inferInstance,hp,hs,hd⟩⟩

private theorem seven_ne_zero {p : ℕ} [Fact p.Prime] (hp : 7 < p) : (7 : ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff 7 p).mp h)

/-- At b = 7 the arithmetic prime predicate agrees with actual genus-two point-count equality. -/
theorem actual_agreement_iff (h₅ : GoodDegreeFiveFormula) {n : ℕ} (hn : 0 < n) (p : ℕ) :
    ActualAgreement n p ↔ AgreementDegree n p := by
  have useCriterion [Fact p.Prime] (hp : 7 < p) :
      count p n 7 (-1) = count p n 7 (5/4) ↔ AgreementDegree n p :=
    (count_eq_iff_order_dvd hp hn (seven_ne_zero hp) (h₅ p hp n hn)).trans (degree_predicate hp).symm
  constructor
  · rintro ⟨inst,hp,he⟩
    exact (useCriterion hp).mp he
  · intro hd
    have good : p.Prime ∧ 7 < p := hd.elim (fun h => ⟨h.1,h.2.1⟩)
      (fun ⟨h,hp,_,_⟩ => ⟨h.out,hp⟩)
    let inst : Fact p.Prime := ⟨good.1⟩
    exact ⟨inst,good.2,(useCriterion good.2).mpr hd⟩

/-- Least positive degree in which the two actual chart counts agree. -/
def FirstActualDegree (d p : ℕ) : Prop := 0 < d ∧ ActualAgreement d p ∧
  ∀ n, 0 < n → ActualAgreement n p → d ≤ n

theorem first_degree_iff_least_actual (h₅ : GoodDegreeFiveFormula) (d p : ℕ) :
    FirstDegree d p ↔ FirstActualDegree d p := by
  rw [first_degree_iff_least, FirstActualDegree]
  constructor
  · rintro ⟨hd,h,hmin⟩
    exact ⟨hd,(actual_agreement_iff h₅ hd p).mpr h,
      fun n hn he => hmin n hn ((actual_agreement_iff h₅ hn p).mp he)⟩
  · rintro ⟨hd,h,hmin⟩
    exact ⟨hd,(actual_agreement_iff h₅ hd p).mp h,
      fun n hn he => hmin n hn ((actual_agreement_iff h₅ hn p).mpr he)⟩

/-- Natural prime density for equality of the actual genus-two counts in degree n. -/
theorem actual_agreement_density (h₅ : GoodDegreeFiveFormula) {n : ℕ} (hn : 0 < n)
    (h₁₂ : PrimeDensities.HasDensity Model.twelve.splitsAt (1/12))
    (h₆ : PrimeDensities.HasDensity Model.six.splitsAt (1/6))
    (h₄ : PrimeDensities.HasDensity SquareSplit (1/4))
    (h₂ : PrimeDensities.HasDensity GoodSplit (1/2)) :
    MarkedDensity.HasDensity (ActualAgreement n) (1/2 + (n.gcd 6 : ℝ)/12) := by
  rw [show ActualAgreement n = AgreementDegree n from
    funext fun p => propext (actual_agreement_iff h₅ hn p)]
  exact agreement_density n h₁₂ h₆ h₄ h₂

/-- Prime densities stratified by the least degree of actual point-count agreement. -/
theorem actual_first_degree_densities (h₅ : GoodDegreeFiveFormula)
    (h₁₂ : PrimeDensities.HasDensity Model.twelve.splitsAt (1/12))
    (h₆ : PrimeDensities.HasDensity Model.six.splitsAt (1/6))
    (h₄ : PrimeDensities.HasDensity SquareSplit (1/4))
    (h₂ : PrimeDensities.HasDensity GoodSplit (1/2)) :
    MarkedDensity.HasDensity (FirstActualDegree 1) (7/12) ∧
    MarkedDensity.HasDensity (FirstActualDegree 2) (1/12) ∧
    MarkedDensity.HasDensity (FirstActualDegree 3) (1/6) ∧
    MarkedDensity.HasDensity (FirstActualDegree 6) (1/6) := by
  have h (d : ℕ) : FirstActualDegree d = FirstDegree d :=
    funext fun p => propext (first_degree_iff_least_actual h₅ d p).symm
  simpa only [h] using first_degree_densities h₁₂ h₆ h₄ h₂

end TraceCriterion.ExtensionAgreement
