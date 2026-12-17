import TraceCriterion.ExplicitTraceFiber
import Mathlib.RingTheory.Polynomial.Dickson

/-! Extension counts for the four certified geometric classes.
In degree two the subgroup orders and one characteristic residue suffice
to determine the actual point count without any Weil hypothesis. -/
namespace TraceCriterion.ExplicitFiberExtensions

open Secp256k1 ExplicitTraceFiber SquareScaleQuotients MarkedScales Finset

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
local notation "ι" => algebraMap F K

omit [Fintype K] [DecidableEq K] in
private theorem oddChar : ringChar K ≠ 2 := by
  rw [←Algebra.ringChar_eq F K, ZMod.ringChar_zmod_n]
  decide

omit [Fintype K] [DecidableEq K] in
private theorem lift_characteristic_two : (2:K) ≠ 0 := by
  simpa only [map_ofNat] using (map_ne_zero ι).mpr (by decide : (2:F) ≠ 0)

/-- Every listed scale has one of the four quotient pairs, including the reciprocal representatives. -/
theorem listed_pair {c : F} (hc : c ∈ listed) :
    ∃ (i : Fin 4) (r : F), r ≠ 0 ∧ r^6 ≠ 1 ∧ c = r^6 ∧ parameter i = r^3+(r⁻¹)^3 := by
  rcases mem_union.mp hc with hm | hm
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact ⟨i, sixthRoot i, (parameters i).1, (parameters i).2.1, rfl, (parameters i).2.2⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    refine ⟨i, (sixthRoot i)⁻¹, inv_ne_zero (parameters i).1, ?_, ?_, ?_⟩
    · rw [inv_pow]
      exact fun he => (parameters i).2.1 (inv_eq_one.mp he)
    · rw [inv_pow]; rfl
    · rw [inv_inv, add_comm, (parameters i).2.2]

private theorem oriented_pair (i : Fin 4) :
    orientedParameter (i.castLE (by decide)) = parameter i ∧
    orientedParameter (i.natAdd 4) = -parameter i := by
  fin_cases i <;> decide +kernel

private theorem prime_extension_trace {l n : ℕ} [Fact l.Prime] (L : Type*)
    [Field L] [Fintype L] [DecidableEq L] [Algebra (ZMod l) L] (hL : Fintype.card L = l^n)
    (hs : l%3=1) (hchar : ringChar L ≠ 2) (h₂ : (2:L) ≠ 0) {b r : ZMod l} (hb : b ≠ 0)
    (hnc : ¬∃ x : ZMod l, x^3=b) (hr : r ≠ 0) (hc : r^6 ≠ 1) :
    let f := algebraMap (ZMod l) L
    let a := f (r^3+(r⁻¹)^3)
    2*sexticTrace (f b) (f (r^6)) =
      (if 3 ∣ n then 2 else -1)*(quotientTrace a+quotientTrace (-a)) :=
  extension_trace L (by simpa only [ZMod.card] using hL)
    (by simpa only [ZMod.card] using hs) hchar h₂ hb hnc hr hc

/-- All extension counts follow from the two actual elliptic character sums in the same field. -/
theorem tower_trace {n : ℕ} (hK : Fintype.card K = p^n) {c : F} (hc : c ∈ listed) :
    ∃ i : Fin 4, 2 * sexticTrace (ι 7) (ι c) =
      (if 3 ∣ n then 2 else -1) *
        (quotientTrace (ι (orientedParameter (i.castLE (by decide)))) +
         quotientTrace (ι (orientedParameter (i.natAdd 4)))) := by
  obtain ⟨i,r,hr,hr1,rfl,ha⟩ := listed_pair hc
  refine ⟨i, ?_⟩
  have trace := prime_extension_trace (l:=p) K hK (by decide)
    (oddChar K) (lift_characteristic_two K) (by decide : (7:F) ≠ 0)
    CubicTwistTraces.secp_parameters.2.2.1 hr hr1
  let a := r^3+(r⁻¹)^3
  have pos : ι a = ι (orientedParameter (i.castLE (by decide))) :=
    congrArg ι (ha.symm.trans (oriented_pair i).1.symm)
  have neg : -(ι a) = ι (orientedParameter (i.natAdd 4)) :=
    (map_neg ι a).symm.trans (congrArg ι ((congrArg Neg.neg ha.symm).trans (oriented_pair i).2.symm))
  exact trace.trans (congrArg (fun z : ℤ => (if 3 ∣ n then 2 else -1)*z)
    (congrArg₂ (· + ·) (congrArg quotientTrace pos) (congrArg quotientTrace neg)))

/-- Applying the ordinary elliptic extension formula gives a single second-order
recurrence for all eight scales. Its ground trace comes from the torsion certificates. -/
theorem trace_from_elliptic (n : ℕ) (hK : Fintype.card K = p^n) {c : F} (hc : c ∈ listed)
    (hE : ∀ i : Fin 8, quotientTrace (ι (orientedParameter i)) =
      (Polynomial.dickson 1 (p:ℤ) n).eval (quotientTrace (orientedParameter i))) :
    sexticTrace (ι 7) (ι c) = (if 3 ∣ n then 2 else -1) *
      (Polynomial.dickson 1 (p:ℤ) n).eval (2*(OrdinaryTraceMultiplicity.cmX:ℤ)) := by
  obtain ⟨i,h⟩ := tower_trace K hK hc
  let D := (Polynomial.dickson 1 (p:ℤ) n).eval (2*(OrdinaryTraceMultiplicity.cmX:ℤ))
  let w : ℤ := if 3 ∣ n then 2 else -1
  have common (j : Fin 8) : quotientTrace (ι (orientedParameter j)) = D := by
    have hg : quotientTrace (orientedParameter j) = 2*(OrdinaryTraceMultiplicity.cmX:ℤ) := by
      exact (congrArg Neg.neg (quotient_character_sum j)).trans (by ring)
    exact (hE j).trans (congrArg (fun z : ℤ => (Polynomial.dickson 1 (p:ℤ) n).eval z) hg)
  have both := congrArg₂ (· + ·) (common (i.castLE (by decide))) (common (i.natAdd 4))
  have eq : 2*sexticTrace (ι 7) (ι c) = 2*(w*D) :=
    (h.trans (congrArg (w * ·) both)).trans (by ring)
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) eq

omit [Fintype K] in
private theorem base_order_dvd (W : WeierstrassCurve.Affine F) :
    Nat.card W.Point ∣ Nat.card ((W.baseChange K).toAffine.Point) := by
  have h := AddSubgroup.card_dvd_of_injective _
    (WeierstrassCurve.Affine.Point.map_injective (W':=W) (Algebra.ofId F K))
  simpa only [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id] using h

private theorem short_base_card (b d : F) (hΔ : (short b d).Δ ≠ 0) :
    (Nat.card (((short b d).baseChange K).toAffine.Point) : ℤ) =
      Fintype.card K + 1 + ∑ x : K, quadraticChar K (x^3+(ι b)*x+ι d) := by
  have model : (short b d).baseChange K = short (ι b) (ι d) := by
    ext <;> simp [short,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have disc : (short (ι b) (ι d)).Δ ≠ 0 := by
    rw [←model]
    exact (WeierstrassCurve.map_Δ _ ι).symm ▸ (map_ne_zero ι).mpr hΔ
  rw [model,short_card (oddChar K) _ _ disc]
  simp only [sum_add_distrib, sum_const, card_univ,nsmul_eq_mul,mul_one]
  ring

private theorem quotient_card (i : Fin 8) :
    (Nat.card (((quotient i).baseChange K).toAffine.Point) : ℤ) =
      Fintype.card K + 1 - quotientTrace (ι (orientedParameter i)) := by
  let a := orientedParameter i
  rw [short_base_card K _ _ (nonsingular i).1]
  have shift := Equiv.sum_comp (Equiv.addRight (-3:K)) (fun x : K =>
    quadraticChar K (OrdinaryTraceMultiplicity.quotientRhs (ι a) x))
  change (∑ x : K, quadraticChar K (OrdinaryTraceMultiplicity.quotientRhs (ι a) (x+ -3))) = _ at shift
  simp_rw [←sub_eq_add_neg, quotient_translation] at shift
  unfold quotientTrace
  rw [sub_neg_eq_add,← shift]
  simp only [a,linearCoeff,constantCoeff,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat]

private theorem quadratic_orders_equal (hK : Fintype.card K = p^2) (i : Fin 8) :
    Nat.card (((twist i).baseChange K).toAffine.Point) =
      Nat.card (((quotient i).baseChange K).toAffine.Point) := by
  let b := ι (linearCoeff (orientedParameter i))
  let d := ι (constantCoeff (orientedParameter i))
  have ch : quadraticChar K (-1) = 1 := by rw [quadraticChar_neg_one (oddChar K),hK]; decide +kernel
  have term (x : K) : quadraticChar K ((-x)^3+b*(-x)+ -d) = quadraticChar K (x^3+b*x+d) := by
    rw [show (-x)^3+b*(-x)+ -d = (-1)*(x^3+b*x+d) by ring,map_mul,ch,one_mul]
  have perm := Equiv.sum_comp (Equiv.neg K) (fun x : K => quadraticChar K (x^3+b*x+ -d))
  change (∑ x : K, quadraticChar K ((-x)^3+b*(-x)+ -d)) = _ at perm
  simp_rw [term] at perm
  apply Int.ofNat_inj.mp
  rw [short_base_card K _ _ (nonsingular i).2, short_base_card K _ _ (nonsingular i).1,map_neg]
  exact congrArg (fun z : ℤ => Fintype.card K+1+z) perm.symm

private theorem quotient_divisors (hK : Fintype.card K = p^2) (i : Fin 8) :
    let m : ℤ := p^2+1-quotientTrace (ι (orientedParameter i))
    (ell:ℤ) ∣ m ∧ (ellTwist:ℤ) ∣ m := by
  have a := base_order_dvd K (quotient i)
  have b := base_order_dvd K (twist i)
  rw [(quotient_orders i).1] at a
  rw [(quotient_orders i).2,quadratic_orders_equal K hK i] at b
  have left := (show ell ∣ expected by decide +kernel).trans a
  have right := (show ellTwist ∣ expectedTwist by decide +kernel).trans b
  have eq := quotient_card K i
  rw [hK,Nat.cast_pow] at eq
  exact ⟨eq ▸ Int.natCast_dvd_natCast.mpr left,eq ▸ Int.natCast_dvd_natCast.mpr right⟩

omit [Algebra F K] in
private theorem quotient_bound (a : K) : |quotientTrace a| ≤ Fintype.card K := by
  unfold quotientTrace
  rw [abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x : K, (1:ℤ) := by
      apply sum_le_sum
      intro x _
      by_cases h : OrdinaryTraceMultiplicity.quotientRhs a x = 0
      · simp [h]
      · rcases quadraticChar_dichotomy h with h | h <;> simp [h]
    _ = _ := by simp

private theorem unique_bounded {m q t u a b : ℤ} (hd : m ∣ 2*(t-u))
    (hm : 2*(q+|u|) < m) (ha : -q ≤ a ∧ a ≤ q) (hb : -q ≤ b ∧ b ≤ q)
    (ht : 2*t = -(a+b)) : t = u := by
  have bound : |2*(t-u)| < m := by
    rw [abs_lt]
    constructor <;> linarith [neg_abs_le u,le_abs_self u,ha.1,ha.2,hb.1,hb.2]
  linarith [Int.eq_zero_of_abs_lt_dvd hd bound]

/-- The measured degree-two trace over the actual quadratic field. This uses only
subgroup divisibility, the elementary character bound and the Cartier residue. -/
theorem quadratic_trace (hK : Fintype.card K = p^2) {c : F} (hc : c ∈ listed) :
    sexticTrace (ι 7) (ι c) = 2*(p:ℤ)-(2*(OrdinaryTraceMultiplicity.cmX:ℤ))^2 := by
  let t := sexticTrace (ι 7) (ι c)
  let t₀ : ℤ := 2*p-(2*(OrdinaryTraceMultiplicity.cmX:ℤ))^2
  obtain ⟨i,h⟩ := tower_trace K hK hc
  change 2*t = _ at h
  rw [ite_eq_right (by decide : ¬3 ∣ 2),neg_one_mul] at h
  let j := i.castLE (show 4 ≤ 8 by decide)
  let k := i.natAdd 4
  have total : (p^2+1-quotientTrace (ι (orientedParameter j))) +
      (p^2+1-quotientTrace (ι (orientedParameter k))) = 2*((p:ℤ)^2+1+t) := by
    dsimp only [j,k]; linarith
  have dj := quotient_divisors K hK j
  have dk := quotient_divisors K hK k
  have divL := total ▸ dvd_add dj.1 dk.1
  have divT := total ▸ dvd_add dj.2 dk.2
  have diff (l : ℤ) (dv : l ∣ 2*((p:ℤ)^2+1+t)) (ref : l ∣ 2*((p:ℤ)^2+1+t₀)) :
      l ∣ 2*(t-t₀) := by
    rw [show 2*(t-t₀) = 2*((p:ℤ)^2+1+t)-2*((p:ℤ)^2+1+t₀) by ring]
    exact dvd_sub dv ref
  have dl := diff ell divL (by decide +kernel)
  have dt := diff ellTwist divT (by decide +kernel)
  obtain ⟨_,r,hr,hc1,hcEq,_⟩ := listed_pair hc
  have sixth : (r^6)^(p/6) = 1 := by
    rw [←pow_mul,show 6*(p/6) = p-1 by decide,ZMod.pow_card_sub_one_eq_one hr]
  have res := (Secp256k1MarkedReconstruction.residues K hK (hcEq ▸ pow_ne_zero _ hr)
    (hcEq ▸ hc1) ⟨r^2, by rw [hcEq]; ring⟩).2.1 (hcEq ▸ sixth)
  rw [listed_ground_trace hc] at res
  have dcast : (t:F) = (t₀:F) := by
    calc
      _ = -((-2*(OrdinaryTraceMultiplicity.cmX:ℤ) : ℤ):F)^2 := res
      _ = _ := by decide +kernel
  have dp := dvd_mul_of_dvd_right ((ZMod.intCast_eq_intCast_iff t₀ t p).mp dcast.symm).dvd 2
  have cp₁ : IsCoprime (ell:ℤ) (ellTwist:ℤ) := by
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)
  have cp₂ : IsCoprime ((ell:ℤ)*ellTwist) (p:ℤ) := by
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)
  have divisor := cp₂.mul_dvd (cp₁.mul_dvd dl dt) dp
  have b₁ := abs_le.mp (quotient_bound K (ι (orientedParameter j)))
  have b₂ := abs_le.mp (quotient_bound K (ι (orientedParameter k)))
  rw [hK,Nat.cast_pow] at b₁ b₂
  exact unique_bounded divisor (by decide +kernel) b₁ b₂ h

private noncomputable instance (n : ℕ) : Fintype (GaloisField p n) := Fintype.ofFinite _
private noncomputable instance (n : ℕ) : DecidableEq (GaloisField p n) := Classical.decEq _

open DegreeFiveWeilBridge WeilTraceReconstruction in
/-- The measured first two counts identify the zeta series using reciprocal quartics alone. -/
theorem zeta_of_reciprocity {c d : F} (hc : c ∈ listed) (hd : d ∈ listed)
    (wc : GenusTwoWeilForm p (chartTrace (7:F) c)) (wd : GenusTwoWeilForm p (chartTrace (7:F) d)) :
    ExtensionAgreement.zetaSeries p 1 7 c = ExtensionAgreement.zetaSeries p 1 7 d := by
  have first {v : F} (hv : v ∈ listed) : chartTrace (7:F) v 1 = -2*(OrdinaryTraceMultiplicity.cmX:ℤ) := by
    rw [chartTrace_eq F (by simp)]
    exact listed_ground_trace hv
  have second {v : F} (hv : v ∈ listed) : chartTrace (7:F) v 2 =
      2*(p:ℤ)-(2*(OrdinaryTraceMultiplicity.cmX:ℤ))^2 := by
    have card : Fintype.card (GaloisField p 2) = p^2 :=
      Nat.card_eq_fintype_card.symm.trans (GaloisField.card p 2 (by decide))
    exact quadratic_trace (GaloisField p 2) card hv
  rw [ExtensionAgreement.zeta_eq_iff_all_counts]
  funext j
  rw [mul_one]
  simpa only [chartTrace,sexticTrace,ExtensionAgreement.count,sub_right_inj] using
    NoncubeGroundRigidity.tower_eq_of_first_two wc wd ((first hc).trans (first hd).symm)
      ((second hc).trans (second hd).symm) (n:=j+1) (by omega)

end TraceCriterion.ExplicitFiberExtensions
