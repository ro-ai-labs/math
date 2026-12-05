import TraceCriterion.NoncubeGroundRigidity
import TraceCriterion.ReciprocalTrace

/-! Recover the common Cartier coefficient at a fixed scale from one measured
ground trace, then reconstruct the first two traces at every starting parameter. -/
namespace TraceCriterion.FixedScaleTransfer

open MarkedScales ArbitraryScaleReconstruction SingleCartierCoefficient

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

/-- The two factors multiplying the common coefficient in the split Cartier matrix. -/
def weights (b c : F) : F × F :=
  (b^(2*(p/2)-p/3), b^(p/3)*c^(p/2-p/3))

def multiplier (b c : F) : F := (weights b c).1 + (weights b c).2

private theorem factor (hp : 7<p) (hs : p%3=1) {b c : F} (hb : b≠0) :
    multiplier b c = (b^(p/3))^2*(1+(c/b^2)^(p/6)) := by
  obtain ⟨l,hl⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  simp only [multiplier,weights,show 2*(p/2)-p/3=(p/3)*2 by omega,
    show p/2-p/3=p/6 by omega, pow_mul,div_pow,← pow_mul b 2,
    show 2*(p/6)=p/3 by omega]
  field_simp

/-- The measured ground trace is a linear equation for the coefficient. -/
theorem ground_eq_mul (hp : 7<p) (hs : p%3=1) {b c : F}
    (hb : b≠0) (hc : c≠0) (hc1 : c≠1) :
    (sexticTrace b c : F)=multiplier b c * H c (p/2) (p/3) := by
  have g := ((ground_candidate_iff hp hb hc hc1 _).mpr rfl).2
  rw [ite_eq_left hs] at g
  simpa only [multiplier,weights,cartierValues,add_mul] using g.2

/-- Exactly the nonsquare scales with cubed ratio lose the coefficient. -/
theorem multiplier_zero_iff (hp : 7<p) (hs : p%3=1) {b c : F} (hb : b≠0) (hc : c≠0) :
    multiplier b c=0 ↔ quadraticChar F c = -1 ∧ ∃ x : F, x^3=c/b^2 := by
  obtain ⟨l,hl⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hk : p=6*(p/6)+1 := by omega
  let d := c/b^2
  have hd : d≠0 := div_ne_zero hc (pow_ne_zero 2 hb)
  let r := d^(p/6)
  have char_ne : ringChar F≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have he : r^3=(quadraticChar F c : F) := by
    change ((c/b^2)^(p/6))^3 = _
    rw [←pow_mul,show p/6*3=p/2 by omega,div_pow,←pow_mul,show 2*(p/2)=p-1 by omega,
      ZMod.pow_card_sub_one_eq_one hb,div_one,quadraticChar_eq_pow_of_char_ne_two' char_ne,ZMod.card]
  have hcube : r^2=1 ↔ ∃ x : F, x^3=d := by
    constructor
    · intro h
      have hh : (d^2)^(p/6)=1 := by rwa [←pow_mul, Nat.mul_comm 2, pow_mul]
      obtain ⟨t,ht⟩ := SexticTwist.sixth_power_of_pow_eq_one hk (by omega) (pow_ne_zero 2 hd) hh
      refine ⟨d/t^2, ?_⟩
      rw [div_pow,←pow_mul,show 2*3=6 by decide,ht]
      field_simp
    · rintro ⟨x,hx⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hd (by simpa only [zero_pow (by decide : 3 ≠ 0)] using hx.symm)
      change (d^(p/6))^2=1
      rw [←hx,←pow_mul,←pow_mul,show 3*((p/6)*2)=p-1 by omega,ZMod.pow_card_sub_one_eq_one hx0]
  rw [factor hp hs hb,mul_eq_zero,or_iff_right (pow_ne_zero _ (pow_ne_zero _ hb))]
  change 1+r=0 ↔ _ ∧ ∃ x : F, x^3=d
  constructor
  · intro h
    have hr : r = -1 := by linear_combination h
    refine ⟨?_,hcube.mp (by rw [hr]; norm_num)⟩
    rcases quadraticChar_dichotomy hc with e|e
    · rw [hr,e,Int.cast_one] at he
      have h₂ : (2:F)≠0 := fun h =>
        (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
      exact (h₂ (by linear_combination -he)).elim
    · exact e
  · rintro ⟨e,ec⟩
    rw [pow_succ r 2,hcube.mpr ec,one_mul,e,Int.cast_neg,Int.cast_one] at he
    rw [he,add_neg_cancel]

theorem trace_zero_of_multiplier_zero (hp : 7<p) (hs : p%3=1) {b c : F}
    (hb : b≠0) (hc : c≠0) (h : multiplier b c=0) : sexticTrace b c=0 := by
  obtain ⟨e,x,hx⟩ := (multiplier_zero_iff hp hs hb hc).mp h
  apply ReciprocalTrace.sexticTrace_eq_zero (by rw [ZMod.ringChar_zmod_n]; omega) hb hc _ e
  exact ⟨x⁻¹, by rw [inv_pow,hx,inv_div]⟩

/-- The number of references with invertible multiplier at a fixed scale. -/
theorem reference_count (hp : 7<p) (hs : p%3=1) (c : Fˣ) :
    Nat.card {a : Fˣ // multiplier (a:F) (c:F) ≠ 0} =
      if quadraticChar F (c:F)=1 then p-1 else 2*((p-1)/3) := by
  rcases quadraticChar_dichotomy c.ne_zero with hc|hc
  · rw [ite_eq_left hc]
    let e : {a : Fˣ // multiplier (a:F) (c:F) ≠ 0} ≃ Fˣ :=
      Equiv.subtypeUnivEquiv fun a hz => by
        have h := ((multiplier_zero_iff hp hs a.ne_zero c.ne_zero).mp hz).1
        omega
    rw [Nat.card_congr e,Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]
  · rw [hc,ite_eq_right (by decide : (-1:ℤ)≠1)]
    apply Eq.trans _ (NoncubeGroundRigidity.eligible_count hs c)
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro a
    simp only [ne_eq,multiplier_zero_iff hp hs a.ne_zero c.ne_zero,hc,true_and]

/-- Changing the base by a cube preserves the projective count over any
finite field of odd characteristic, including every finite extension. -/
theorem points_mul_cube {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) (b c : K) {t : K} (ht : t≠0) :
    sexticPoints (t^3*b) c = sexticPoints b c := by
  unfold sexticPoints
  congr 1
  let e := Equiv.mulLeft₀ t ht
  rw [← Equiv.sum_comp e (fun x : K => fiberSize ((t^3*b+x^3)*(t^3*b+c*x^3)))]
  apply Finset.sum_congr rfl
  intro x _
  change fiberSize ((t^3*b+(t*x)^3)*(t^3*b+c*(t*x)^3))=_
  rw [show (t^3*b+(t*x)^3)*(t^3*b+c*(t*x)^3) = (t^3)^2*((b+x^3)*(b+c*x^3)) by ring]
  simp only [fiberSize,quadraticChar_card_sqrts hchar,map_mul,
    quadraticChar_sq_one' (pow_ne_zero 3 ht),one_mul]

/-- A single noncube u gives the explicit usable reference b=u/c at every scale. -/
theorem reference_ne_zero (hp : 7<p) (hs : p%3=1) {u c : F} (hu : u≠0)
    (hn : ¬∃ x : F, x^3=u) (hc : c≠0) : multiplier (u/c) c ≠ 0 := by
  intro h
  obtain ⟨_,x,hx⟩ := (multiplier_zero_iff hp hs (div_ne_zero hu hc) hc).mp h
  apply hn
  refine ⟨x*(u/c), ?_⟩
  rw [mul_pow,hx]
  field_simp

theorem recover_coefficient (hp : 7<p) (hs : p%3=1) {b c : F}
    (hb : b≠0) (hc : c≠0) (hc1 : c≠1) (hm : multiplier b c≠0) :
    (sexticTrace b c : F) / multiplier b c = H c (p/2) (p/3) := by
  rw [div_eq_iff hm, ground_eq_mul hp hs hb hc hc1, mul_comm]

/-- A nonzero integer trace always works, including at a cube ratio. -/
theorem recover_of_trace_ne_zero (hp : 7<p) (hs : p%3=1) {b c : F}
    (hb : b≠0) (hc : c≠0) (hc1 : c≠1) (h : sexticTrace b c≠0) :
    (sexticTrace b c : F) / multiplier b c = H c (p/2) (p/3) :=
  recover_coefficient hp hs hb hc hc1 (fun hz => h (trace_zero_of_multiplier_zero hp hs hb hc hz))

/-- The same explicit reference works at every scale at the standard prime. -/
theorem secp_reference (c : Secp256k1.F) (hc : c≠0) (hc1 : c≠1) :
    (sexticTrace (7/c) c : Secp256k1.F) / multiplier (7/c) c =
      H c (Secp256k1.p/2) (Secp256k1.p/3) :=
  recover_coefficient (by decide) (by decide) (div_ne_zero (by decide) hc) hc hc1
    (reference_ne_zero (by decide) (by decide) (by decide)
      (fun ⟨x,h⟩ => Secp256k1.seven_noncube x h) hc)

/-- Test the proposed traces s and t at the target (b,c) using the
signed ground trace measured at (a,c). -/
def ReferenceCandidate (a b c : F) (measurement s t : ℤ) : Prop :=
    let v := (measurement : F) / multiplier a c
    let A := (weights b c).1*v
    let B := (weights b c).2*v
    (|s|≤(p:ℤ)+1 ∧ s ≡ -1-quadraticChar F c [ZMOD 3] ∧ (s:F)=A+B) ∧
     (|t|≤4*(p:ℤ) ∧ t ≡ branchResidue b c [ZMOD 12] ∧ (t:F)=A^2+B^2)

/-- At fixed scale c, one reference trace supplies the two integer traces
for every target b. Only the target quadratic Weil bound is required. -/
theorem candidate_iff_from_reference (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod p) K] (hp : 7<p) (hs : p%3=1) (hK : Fintype.card K=p^2)
    {a b c : F} (ha : a≠0) (hm : multiplier a c≠0) (hb : b≠0) (hc : c≠0) (hc1 : c≠1)
    (hw : |sexticTrace (algebraMap F K b) (algebraMap F K c)| ≤ 4*(p:ℤ)) (s t : ℤ) :
    ReferenceCandidate a b c (sexticTrace a c) s t ↔
      s=sexticTrace b c ∧ t=sexticTrace (algebraMap F K b) (algebraMap F K c) := by
  unfold ReferenceCandidate
  dsimp only
  rw [recover_coefficient hp hs ha hc hc1 hm]
  simpa only [GroundCandidate,SecondCandidate,ite_eq_left hs,cartierValues,weights] using
    (candidate_iff K hp hK hb hc hc1 hw s t)

/-- For the actual target count sequence, the two CRT lifts from a single
reference give its complete reciprocal numerator under its individual Weil data. -/
theorem numerator_from_reference (hp : 7<p) (hs : p%3=1) {a b c : F}
    (ha : a≠0) (hm : multiplier a c≠0) (hb : b≠0) (hc : c≠0) (hc1 : c≠1)
    {s t : ℤ} (h : ReferenceCandidate a b c (sexticTrace a c) s t)
    (w : WeilTraceReconstruction.GenusTwoWeilRoots p (DegreeFiveWeilBridge.chartTrace b c)) :
    WeilTraceReconstruction.HasWeilNumerator (DegreeFiveWeilBridge.chartTrace b c)
      (WeilTraceReconstruction.genusTwoNumerator p s ((s^2-t)/2)) := by
  classical
  let L := GaloisField p 2
  let _ : Fintype L := Fintype.ofFinite _
  have card : Fintype.card L=p^2 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p 2 (by decide))
  obtain ⟨form,bound⟩ := w.form_and_bound
  obtain ⟨g,q⟩ := (candidate_iff_from_reference L hp hs card ha hm hb hc hc1 bound s t).mp h
  apply numerator_of_candidate L hp card hb hc hc1 bound
    ((ground_candidate_iff hp hb hc hc1 s).mpr g)
    ((second_candidate_iff L hp card hb hc hc1 bound t).mpr q) _ rfl form
  rw [DegreeFiveWeilBridge.chartTrace_eq F (by simp)]
  rfl

section StandardExample

open Secp256k1

/-- At scale −1 the certified b=7 trace evaluates H at the full field prime. -/
theorem minus_one_coefficient : H (-1 : Secp256k1.F) (Secp256k1.p/2) (Secp256k1.p/3) =
    -671331852483699643819086596696745227420 := by
  let m := multiplier (7:Secp256k1.F) (-1)
  have hn : m≠0 := by decide +kernel
  apply mul_left_cancel₀ hn
  have g := ground_eq_mul (by decide : 7<Secp256k1.p) (by decide) (b:=(7:Secp256k1.F))
    (c := -1) (by decide) (by decide) (by decide)
  rw [StandardCount.exact_sextic_traces.1] at g
  change _ = m * _ at g
  rw [←g]
  decide +kernel

/-- A zero-trace target at b=1, c=−1 reconstructed from the b=7 reference. -/
theorem minus_one_target (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra Secp256k1.F K]
    (hK : Fintype.card K=Secp256k1.p^2)
    (hw : |sexticTrace (algebraMap Secp256k1.F K 1) (algebraMap Secp256k1.F K (-1))| ≤
      4*(Secp256k1.p:ℤ)) :
    sexticTrace (1:Secp256k1.F) (-1)=0 ∧
    sexticTrace (algebraMap Secp256k1.F K 1) (algebraMap Secp256k1.F K (-1)) =
      438204555369126937560877782461883069146047477533982127479852137113459701026148 := by
  refine ⟨trace_zero_of_multiplier_zero (by decide) (by decide) one_ne_zero (by decide)
    (by decide +kernel), ?_⟩
  symm
  apply (second_candidate_iff K (by decide) hK (b := (1:Secp256k1.F)) (c := -1)
    one_ne_zero (by decide) (by decide) hw _).mp
  have h₁ : ∃ t : Secp256k1.F, t^3=1 := ⟨1,one_pow _⟩
  have h₂ : ∃ t : Secp256k1.F, t^3=1/(-1) := ⟨-1, by norm_num⟩
  refine ⟨by decide, ?_, ?_⟩
  · simp only [branchResidue,QuadraticBranchResidue.cubeIndicator,ite_eq_left h₁,ite_eq_left h₂]
    decide
  · rw [ite_eq_left (by decide : Secp256k1.p%3=1),cartierValues,minus_one_coefficient]
    decide +kernel

end StandardExample

end TraceCriterion.FixedScaleTransfer
