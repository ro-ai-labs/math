import TraceCriterion.DegreeFiveWeilBridge
import TraceCriterion.ArbitraryScaleReconstruction
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! One ground count determines the zeta function when c/b² is a noncube
at a split prime. The two residues use only the ground trace modulo 2 and 3. -/
namespace TraceCriterion.NoncubeGroundRigidity

open MarkedScales DegreeFiveWeilBridge WeilTraceReconstruction ArbitraryScaleReconstruction

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

/-- A test for the second trace depending only on the prime and ground trace. -/
def SecondFromGround (p : ℕ) (s t : ℤ) : Prop :=
  |t| ≤ 4*(p:ℤ) ∧ t ≡ (if s%2=0 then 10 else 1) [ZMOD 12] ∧
    if s%3=0 then 3*(t:ZMod p)=(s:ZMod p)^2 else (t:ZMod p) = -(s:ZMod p)^2

private theorem cubic_symbol {b : F} (hp : 7 < p) (hk : p=6*(p/6)+1)
    (hb : b ≠ 0) (hn : ¬∃ x : F, x^3=b) :
    (b^(p/3))^2 + b^(p/3) + 1 = 0 := by
  let w := b^(p/3)
  have he : w^3=1 := by
    rw [show w^3=b^((p/3)*3) by rw [pow_mul],
      show (p/3)*3=p-1 by omega, ZMod.pow_card_sub_one_eq_one hb]
  have hw : w ≠ 1 := by
    intro h
    have h' : (b^2)^(p/6)=1 := by
      rwa [← pow_mul, show 2*(p/6)=p/3 by omega]
    obtain ⟨t,ht⟩ := SexticTwist.sixth_power_of_pow_eq_one hk (by omega) (pow_ne_zero 2 hb) h'
    apply hn
    refine ⟨b/t^2, ?_⟩
    rw [div_pow, ← pow_mul, show 2*3=6 by decide, ht]
    field_simp
  have product : (w-1)*(w^2+w+1)=0 := by linear_combination he
  exact (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr hw)

theorem tower_eq_of_first_two {q : ℤ} {S T : ℕ → ℤ}
    (hS : GenusTwoWeilForm q S) (hT : GenusTwoWeilForm q T)
    (h₁ : S 1 = T 1) (h₂ : S 2 = T 2) {n : ℕ} (hn : 0 < n) :
    S n = T n := by
  obtain ⟨a,b,ha⟩ := hS
  obtain ⟨d,e,hd⟩ := hT
  obtain ⟨sa,sb⟩ := first_two_of_genusTwoNumerator ha
  obtain ⟨td,te⟩ := first_two_of_genusTwoNumerator hd
  have had : a=d := by omega
  rw [← had] at te hd
  have hbe : b=e := by linarith only [sb,te,h₂]
  rw [← hbe] at hd
  have nz : genusTwoNumerator q a b ≠ 0 := by
    intro hz
    have H := congrArg (PowerSeries.constantCoeff (R := ℤ)) hz
    simp [genusTwoNumerator] at H
  have H : traceSeries S = traceSeries T := mul_left_cancel₀ nz (ha.trans hd.symm)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa only [traceSeries, PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff (R := ℤ) m) H

private noncomputable instance (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) := Fintype.ofFinite _
private noncomputable instance (p n : ℕ) [Fact p.Prime] : DecidableEq (GaloisField p n) := Classical.decEq _

/-- The noncube condition includes every cubed scale at a noncube base. -/
theorem noncube_ratio_of_cube {b c : F} (hb : b ≠ 0) (hn : ¬∃ x : F, x^3=b)
    (hc : c ≠ 0) (cc : ∃ a : F, a^3=c) : ¬ ∃ x : F, x^3=c/b^2 := by
  obtain ⟨a,ha⟩ := cc
  rintro ⟨x,hx⟩
  apply hn
  refine ⟨b*x/a, ?_⟩
  rw [div_pow,mul_pow,hx,ha]
  field_simp

private theorem cube_ratio_iff {b c : Fˣ} :
    (∃ x : F, x^3=(c:F)/(b:F)^2) ↔ b*c ∈ (powMonoidHom 3 : Fˣ →* Fˣ).range := by
  constructor
  · rintro ⟨x,hx⟩
    have hx₀ : x ≠ 0 := by
      intro he
      simp only [he,zero_pow (by decide : 3 ≠ 0)] at hx
      exact div_ne_zero c.ne_zero (pow_ne_zero 2 b.ne_zero) hx.symm
    refine ⟨Units.mk0 (x*b) (mul_ne_zero hx₀ b.ne_zero), Units.ext ?_⟩
    change (x*(b:F))^3 = (b:F)*(c:F)
    rw [mul_pow,hx]
    field_simp
  · rintro ⟨y,hy⟩
    have he : (y:F)^3=(b:F)*(c:F) := congrArg Units.val hy
    refine ⟨(y:F)/(b:F), ?_⟩
    rw [div_pow,he]
    field_simp

/-- For each nonzero scale, exactly two thirds of the nonzero starting
parameters satisfy the noncube hypothesis. -/
theorem eligible_count (hs : p%3=1) (c : Fˣ) :
    Nat.card {b : Fˣ // ¬∃ x : F, x^3=(c:F)/(b:F)^2} = 2*((p-1)/3) := by
  classical
  let G := (powMonoidHom 3 : Fˣ →* Fˣ).range
  let e : {b : Fˣ // ¬∃ x : F, x^3=(c:F)/(b:F)^2} ≃ {y : Fˣ // y ∉ G} :=
    (Equiv.mulRight c).subtypeEquiv (fun _ => not_congr cube_ratio_iff)
  have size : Fintype.card {y : Fˣ // y ∈ G} = (p-1)/3 := by
    change Fintype.card (CubeOrbit F) = _
    rw [← Nat.card_eq_fintype_card,orbit_card (by rw [ZMod.card]; omega),ZMod.card]
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,size,
    Fintype.card_units,ZMod.card]
  omega

private theorem residue_options {b c : F} (hb : b ≠ 0) (hc : c ≠ 0)
    (hn : ¬∃ x : F, x^3=c/b^2) : branchResidue b c=10 ∨ branchResidue b c=13 := by
  have separate (cb : ∃ x : F, x^3=b) : ¬ ∃ y : F, y^3=b/c := by
    obtain ⟨x,hx⟩ := cb
    rintro ⟨y,hy⟩
    apply hn
    refine ⟨(x*y)⁻¹, ?_⟩
    rw [inv_pow,mul_pow,hx,hy]
    field_simp
  by_cases a : ∃ x : F, x^3=b
  · simp [branchResidue,QuadraticBranchResidue.cubeIndicator,a,separate a]
  · by_cases d : ∃ y : F, y^3=b/c <;> simp [branchResidue,QuadraticBranchResidue.cubeIndicator,a,d]

/-- At a noncube ratio, the sign of the quadratic character chooses the
characteristic residue, and the parity of the first trace chooses the residue
modulo twelve. The sole geometric input is the usual individual Weil data. -/
theorem second_from_ground_iff (hp : 7 < p) (hs : p%3=1) {b c : F} (hb : b ≠ 0)
    (hc : c ≠ 0) (hc1 : c ≠ 1) (hn : ¬∃ x : F, x^3=c/b^2)
    (wc : GenusTwoWeilRoots p (chartTrace b c)) (t : ℤ) :
    SecondFromGround p (sexticTrace b c) t ↔ t = chartTrace b c 2 := by
  obtain ⟨l,hl⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hk : p=6*(p/6)+1 := by omega
  let L := GaloisField p 2
  have card : Fintype.card L=p^2 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p 2 (by decide))
  obtain ⟨form,hw⟩ := wc.form_and_bound
  obtain ⟨a,m,ha⟩ := form
  obtain ⟨h₁,h₂⟩ := first_two_of_genusTwoNumerator ha
  have first : chartTrace b c 1 = sexticTrace b c := by rw [chartTrace_eq F (by simp)]; rfl
  rw [first] at h₁
  have parity : chartTrace b c 2 % 2 = sexticTrace b c % 2 := by
    have := Int.sq_emod_two a
    omega
  have hm : chartTrace b c 2 ≡ branchResidue b c [ZMOD 12] := second_mod_twelve L hp card hb hc hc1
  have small : chartTrace b c 2 ≡ (if sexticTrace b c%2=0 then 10 else 1) [ZMOD 12] := by
    unfold Int.ModEq at hm ⊢
    rcases residue_options hb hc hn with h|h <;> rw [h] at hm <;> split <;> omega
  let r := (c/b^2)^(p/6)
  have unity := cubic_symbol hp hk (div_ne_zero hc (pow_ne_zero 2 hb)) hn
  have r₂ : (c/b^2)^(p/3) = r^2 := by
    change _ = ((c/b^2)^(p/6))^2
    rw [←pow_mul,show p/6*2=p/3 by omega]
  have hchar : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have r₃ : r^3=(quadraticChar F c:F) := by
    change ((c/b^2)^(p/6))^3 = _
    rw [← pow_mul,show p/6*3=p/2 by omega,div_pow,← pow_mul,show 2*(p/2)=p-1 by omega,
      ZMod.pow_card_sub_one_eq_one hb,div_one,quadraticChar_eq_pow_of_char_ne_two' hchar,ZMod.card]
  have r₄ : (r^2)^2=(quadraticChar F c:F)*r := by rw [← r₃]; ring
  rw [r₂,r₄] at unity
  let u := b^(p/3)
  let v := SingleCartierCoefficient.H c (p/2) (p/3)
  let A := u^2*v
  have ru : r*u=c^(p/6) := by
    change (c/b^2)^(p/6)*b^(p/3)=_
    rw [div_pow,← pow_mul,show 2*(p/6)=p/3 by omega,div_mul_cancel₀ _ (pow_ne_zero _ hb)]
  have vals : cartierValues b c=(A,A*r) := by
    simp only [cartierValues, show 2*(p/2)-p/3=(p/3)*2 by omega,
      show p/2-p/3=p/6 by omega, pow_mul, ←ru]
    change (A,u*(r*u)*v)=(A,(u^2*v)*r)
    ring_nf
  have gr := ((ground_candidate_iff hp hb hc hc1 _).mpr rfl).2
  rw [ite_eq_left hs, vals] at gr
  obtain ⟨gm,g⟩ := gr
  have q : (chartTrace b c 2 : F) = A^2+(A*r)^2 := by
    have H := second_mod_p L hp card hb hc
    rwa [ite_eq_left hs,vals] at H
  have actual : SecondFromGround p (sexticTrace b c) (chartTrace b c 2) := by
    refine ⟨hw, small, ?_⟩
    unfold Int.ModEq at gm
    rcases quadraticChar_dichotomy hc with h|h
    · rw [h,Int.cast_one,one_mul] at unity
      rw [h] at gm
      rw [ite_eq_right (by omega),g,q]
      linear_combination 2*A^2 * unity
    · rw [h,Int.cast_neg,Int.cast_one,neg_one_mul] at unity
      rw [h] at gm
      rw [ite_eq_left (by omega),g,q]
      linear_combination 2*A^2 * unity
  refine ⟨fun h => ?_, fun he => he ▸ actual⟩
  obtain ⟨ht,htm,hr⟩ := h
  obtain ⟨_,ham,ar⟩ := actual
  apply QuadraticTraceLift.unique_in_weil_interval (by omega) (QuadraticScaleComparison.coprime_twelve hp)
    (htm.trans ham.symm) _ ht hw
  by_cases z : sexticTrace b c%3=0
  · rw [ite_eq_left z] at hr ar
    have nz : (3:F) ≠ 0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
        ((ZMod.natCast_eq_zero_iff 3 p).mp h)
    exact mul_left_cancel₀ nz (hr.trans ar.symm)
  · rw [ite_eq_right z] at hr ar
    exact hr.trans ar.symm

/-- At a fixed split prime, both parameters can vary: the ground count
classifies the zeta series whenever the ratio of the scale to the squared base is a noncube. -/
theorem zeta_iff_ground (hp : 7 < p) (hs : p%3=1) {b c d e : F}
    (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1) (cc : ¬∃ x : F, x^3=c/b^2)
    (hd : d ≠ 0) (he : e ≠ 0) (he1 : e ≠ 1) (ce : ¬∃ x : F, x^3=e/d^2)
    (wc : GenusTwoWeilRoots p (chartTrace b c)) (we : GenusTwoWeilRoots p (chartTrace d e)) :
    ExtensionAgreement.zetaSeries p 1 b c = ExtensionAgreement.zetaSeries p 1 d e ↔
      sexticPoints b c = sexticPoints d e := by
  rw [ExtensionAgreement.zeta_eq_iff_all_counts]
  have first (u v : F) : chartTrace u v 1 = sexticTrace u v := by
    rw [chartTrace_eq F (by simp)]
    rfl
  have conversion (n : ℕ) :
      ExtensionAgreement.count p n b c = ExtensionAgreement.count p n d e ↔
      chartTrace b c n = chartTrace d e n := by
    simp only [chartTrace, sexticTrace, ExtensionAgreement.count, sub_right_inj]
  constructor
  · intro H
    have H₁ := congrFun H 0
    simp only [Nat.zero_add, mul_one] at H₁
    simpa [first,sexticTrace] using (conversion 1).mp H₁
  · intro H
    have eq₁ : sexticTrace b c = sexticTrace d e := by simp [sexticTrace,H]
    obtain ⟨fc,_⟩ := wc.form_and_bound
    obtain ⟨fe,_⟩ := we.form_and_bound
    have can := (second_from_ground_iff hp hs hb hc hc1 cc wc _).mpr rfl
    rw [eq₁] at can
    have eq₂ : chartTrace b c 2 = chartTrace d e 2 :=
      (second_from_ground_iff hp hs hd he he1 ce we _).mp can
    funext j
    rw [mul_one]
    exact (conversion (j+1)).mpr (tower_eq_of_first_two fc fe (by simpa only [first] using eq₁) eq₂ (by omega))

end TraceCriterion.NoncubeGroundRigidity
