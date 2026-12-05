import TraceCriterion.ExtensionAgreement
import TraceCriterion.QuadraticTraceDecomposition
import TraceCriterion.WeilTraceReconstruction

/-! # The two chart trace decompositions over finite extensions

All three Weil statements below concern the point counts of individual curves.
The measured traces in degrees one and two identify the genus-two numerator
and hence the chart trace over every finite extension.
-/

namespace TraceCriterion.DegreeFiveWeilBridge

open MarkedScales WeilTraceReconstruction

variable {p : ℕ} [Fact p.Prime]

private noncomputable instance (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) :=
  Fintype.ofFinite _
private noncomputable instance (p n : ℕ) [Fact p.Prime] : DecidableEq (GaloisField p n) :=
  Classical.decEq _

/-- The projective chart trace at each positive extension degree. -/
noncomputable def chartTrace (b c : ZMod p) (n : ℕ) : ℤ :=
  let ι := algebraMap (ZMod p) (GaloisField p n)
  sexticTrace (ι b) (ι c)

/-- The projective trace of the elliptic curve with equation `y² = x³ + d`. -/
noncomputable def ellipticTrace (d : ZMod p) (n : ℕ) : ℤ :=
  ExtensionScaleComparison.ellipticTrace (GaloisField p n) (algebraMap _ _ d)

/-- Individual Weil statements for the chart and its two elliptic curves. -/
structure WeilData (b c : ZMod p) : Prop where
  chart : GenusTwoWeilRoots p (chartTrace b c)
  firstElliptic : EllipticWeilForm p (SexticTwist.trace (b^2)) (ellipticTrace (b^2))
  secondElliptic : EllipticWeilForm p (SexticTwist.trace (b^4/c)) (ellipticTrace (b^4/c))

/-- The elliptic hypotheses can also be supplied as two ordinary pairs of reciprocal roots. -/
theorem WeilData.of_roots {b c : ZMod p} (hC : GenusTwoWeilRoots p (chartTrace b c))
    {u v : Fin 2 → ℂ}
    (hu : HasWeilRoots (ellipticTrace (b^2)) (ellipticNumerator p (SexticTwist.trace (b^2))) u)
    (hv : HasWeilRoots (ellipticTrace (b^4/c)) (ellipticNumerator p (SexticTwist.trace (b^4/c))) v) :
    WeilData b c :=
  ⟨hC, hasWeilNumerator_of_roots hu, hasWeilNumerator_of_roots hv⟩

section Transport

variable {K L : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L]

private theorem fiberSize_equiv (e : K ≃+* L) (s : K) :
    fiberSize (e s) = fiberSize s := by
  let f : {x : K // x^2 = s} ≃ {x : L // x^2 = e s} :=
    e.toEquiv.subtypeEquiv (fun x => by change _ ↔ (e x)^2 = e s; rw [← map_pow, e.injective.eq_iff])
  simp only [fiberSize, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  exact_mod_cast (Nat.card_congr f).symm

private theorem chart_equiv (e : K ≃+* L) (b c : K) :
    sexticTrace (e b) (e c) = sexticTrace b c := by
  unfold sexticTrace sexticPoints
  rw [← Fintype.card_congr e.toEquiv, ← e.toEquiv.sum_comp, fiberSize_equiv]
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, ← map_pow, ← map_mul, ← map_add,
    fiberSize_equiv]

private theorem elliptic_equiv (e : K ≃+* L) (d : K) :
    ExtensionScaleComparison.ellipticTrace L (e d) = ExtensionScaleComparison.ellipticTrace K d := by
  unfold ExtensionScaleComparison.ellipticTrace ExtensionTwistOrder.points
  rw [← Fintype.card_congr e.toEquiv, ← e.toEquiv.sum_comp]
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, ← map_pow, ← map_add, fiberSize_equiv]

end Transport

section Field

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]

/-- Evaluation of the chart sequence in any finite field of the specified cardinality. -/
theorem chartTrace_eq {n : ℕ} (hK : Fintype.card K = p^n) (b c : ZMod p) :
    chartTrace b c n = sexticTrace (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c) := by
  let e := GaloisField.algEquivGaloisFieldOfFintype p n hK
  simpa only [chartTrace, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes] using
    chart_equiv e.toRingEquiv (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c)

/-- Evaluation of the elliptic sequence in any finite field of the specified cardinality. -/
theorem ellipticTrace_eq {n : ℕ} (hK : Fintype.card K = p^n) (d : ZMod p) :
    ellipticTrace d n = ExtensionScaleComparison.ellipticTrace K (algebraMap (ZMod p) K d) := by
  let e := GaloisField.algEquivGaloisFieldOfFintype p n hK
  simpa only [ellipticTrace, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes] using
    elliptic_equiv e.toRingEquiv (algebraMap (ZMod p) K d)

end Field

section Reconstruction

variable {b c : ZMod p}

/-- On the fixed fields of order `pⁿ`, two measured traces determine every positive trace.
The degree-two Hasse–Weil bound follows from the four reciprocal roots. -/
theorem tower_trace (hp : 7 < p) (hb : b ≠ 0) (hc : c = -1 ∨ c = 5/4)
    (w : WeilData b c) {n : ℕ} (hn : 0 < n) :
    chartTrace b c n = ellipticTrace (b^2) n + ellipticTrace (b^4/c) n := by
  obtain ⟨hz,hw⟩ := w.chart.form_and_bound
  apply trace_eq_add_of_first_two hz w.firstElliptic w.secondElliptic _ _ hn
  · rw [chartTrace_eq (ZMod p) (by simp)]
    exact QuadraticTraceDecomposition.first_trace hp hb hc
  · have hK : Fintype.card (GaloisField p 2) = p^2 :=
      Nat.card_eq_fintype_card.symm.trans (GaloisField.card p 2 (by decide))
    exact QuadraticTraceDecomposition.second_trace (GaloisField p 2) hp hK hb hc hw

/-- The measured degree-one and degree-two traces give the decomposition in the
specified finite field, for either of the two marked shapes. -/
theorem extended_trace (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hp : 7 < p) {n : ℕ} (hn : 0 < n) (hK : Fintype.card K = p^n) (hb : b ≠ 0)
    (hc : c = -1 ∨ c = 5/4) (w : WeilData b c) :
    let ι := algebraMap (ZMod p) K
    sexticTrace (ι b) (ι c) = ExtensionScaleComparison.ellipticTrace K (ι (b^2)) +
      ExtensionScaleComparison.ellipticTrace K (ι (b^4/c)) := by
  dsimp only
  rw [← chartTrace_eq K hK, ← ellipticTrace_eq K hK, ← ellipticTrace_eq K hK]
  exact tower_trace hp hb hc w hn

/-- At scale five fourths the reconstructed trace is the input used by the
point-count, zeta-series and prime-density comparison theorems. -/
theorem degreeFiveFormula (hp : 7 < p) {n : ℕ} (hn : 0 < n) (hb : b ≠ 0)
    (w : WeilData b (5/4)) :
    ExtensionAgreement.DegreeFiveFormula p n b := by
  let ι := algebraMap (ZMod p) (GaloisField p n)
  have he : b^4 / (5/4 : ZMod p) = 4*b^4/5 := by rw [div_div_eq_mul_div]; ring
  have H := tower_trace hp hb (Or.inr rfl) w hn
  rw [he] at H
  change sexticTrace (ι b) (5/4) = ExtensionScaleComparison.ellipticTrace _ ((ι b)^2) +
    ExtensionScaleComparison.ellipticTrace _ (4*(ι b)^4/5)
  simpa only [chartTrace, ellipticTrace, ι, map_div₀, map_ofNat, map_mul, map_pow] using H

end Reconstruction

/-- The individual Weil statements at the five-fourths shape suffice for every
use of the global degree-five comparison hypothesis. -/
theorem goodDegreeFiveFormula
    (hw : ∀ (q : ℕ) [Fact q.Prime], 7 < q → WeilData (7 : ZMod q) (5/4)) :
    ExtensionAgreement.GoodDegreeFiveFormula := by
  intro q hq hp n hn
  have hb : (7 : ZMod q) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff 7 q).mp h)
  exact degreeFiveFormula hp hn hb (hw q hp)

end TraceCriterion.DegreeFiveWeilBridge
