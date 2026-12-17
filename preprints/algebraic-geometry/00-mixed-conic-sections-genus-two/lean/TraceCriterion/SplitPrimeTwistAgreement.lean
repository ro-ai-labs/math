import TraceCriterion.CubicTwistTraces

/-! A ground count classifies agreement of the reciprocal cubic twists at split primes. -/
namespace TraceCriterion.SplitPrimeTwistAgreement

open MarkedScales CubicTwistTraces DegreeFiveWeilBridge WeilTraceReconstruction

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

private noncomputable instance (p d : ℕ) [Fact p.Prime] : Fintype (GaloisField p d) := Fintype.ofFinite _
private noncomputable instance (p d : ℕ) [Fact p.Prime] : DecidableEq (GaloisField p d) := Classical.decEq _

private theorem split_six (hp : 7<p) (hs : p%3=1) : p=6*(p/6)+1 := by
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  omega

private theorem ground_cast_ne_zero (hp : 7<p) (hs : p%3=1) {b c : F}
    (hb : b≠0) (hc : c≠0) (hc1 : c≠1) (ns : ¬IsSquare c) (h : sexticTrace b c≠0) :
    (sexticTrace b c : F)≠0 := by
  obtain ⟨bound,mod3⟩ := (ArbitraryScaleReconstruction.ground_candidate_iff hp hb hc hc1 _).mpr rfl
  rw [ite_eq_left hs,quadraticChar_neg_one_iff_not_isSquare.mpr ns] at mod3
  have hm := mod3.1
  unfold Int.ModEq at hm
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  intro hz
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have pos : 0 ≤ (p:ℤ) := by positivity
  have low : -2 < k := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left hh pos
    omega
  have high : k < 2 := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left hh pos
    omega
  have rem : (p:ℤ)%3=1 := by exact_mod_cast hs
  interval_cases k <;> simp_all
  omega

/-- Two field elements with opposite cubes can have opposite odd n-th powers,
for 3 coprime to n, only if they were already opposites. -/
private theorem opposite_powers {K : Type*} [Field K] {A B : K} {n : ℕ}
    (odd : Odd n) (three : ¬3 ∣ n) (cube : A^3+B^3=0) (power : A^n+B^n=0) : A+B=0 := by
  by_cases ha : A=0
  · rw [ha,zero_pow (by decide : 3 ≠ 0),zero_add] at cube
    have hz : B = 0 := by
      by_contra hb
      exact (pow_ne_zero 3 hb) cube
    simp [ha,hz]
  have equalCube : B^3=(-A)^3 := by linear_combination cube
  have equalPower : B^n=(-A)^n := by rw [odd.neg_pow]; linear_combination power
  let r := B/(-A)
  have rc : r^3=1 := by rw [show r^3=B^3/(-A)^3 from div_pow _ _ _,equalCube,div_self (pow_ne_zero _ (neg_ne_zero.mpr ha))]
  have rn : r^n=1 := by rw [show r^n=B^n/(-A)^n from div_pow _ _ _,equalPower,div_self (pow_ne_zero _ (neg_ne_zero.mpr ha))]
  have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one rc) (orderOf_dvd_of_pow_eq_one rn)
  rw [(Nat.prime_three.coprime_iff_not_dvd.mpr three).gcd_eq_one] at d
  have hr : r=1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)
  have eq := (div_eq_iff (neg_ne_zero.mpr ha)).mp hr
  linear_combination eq

/-- The extension trace at the squared base changes sign in odd degrees and
is identical in every degree divisible by three. -/
private theorem comparison {n : ℕ} (hp : 7<p) (hs : p%3=1) (hn : 0<n)
    {b c : F} (hb : b≠0) (hnc : ¬∃ x : F, x^3=b) (hc : c≠0) (ns : ¬IsSquare c)
    (cube : ∃ t : F, t^3=c) :
    chartTrace (b^2) c n = (if 2 ∣ n then 1 else -1)*chartTrace b c n ∧
      (3 ∣ n → chartTrace (b^2) c n = chartTrace b c n) := by
  let L := GaloisField p n
  let ι := algebraMap F L
  have card : Fintype.card L=p^n :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p n hn.ne')
  have orderL : Fintype.card L=(Fintype.card F)^n := by simpa only [ZMod.card] using card
  have six := split_six hp hs
  have h₂ : ringChar L ≠ 2 := by rw [←Algebra.ringChar_eq F L,ZMod.ringChar_zmod_n]; omega
  have hcL := (map_ne_zero ι).mpr hc
  have hbL := (map_ne_zero ι).mpr hb
  obtain ⟨l,hl⟩ := cube
  have hlL : (ι l)^3=ι c := by rw [←map_pow,hl]
  have sqL : IsSquare (ι c) ↔ 2 ∣ n := by
    rw [isSquare_iff_exists_sq]
    exact (exists_congr fun _ => eq_comm).trans (acquires_root L (e:=2) (k:=p/2)
      (by rw [ZMod.card]; omega) orderL hc (fun ⟨t,ht⟩ => ns ((isSquare_iff_exists_sq _).mpr ⟨t,ht.symm⟩)))
  have sign : quadraticChar L (ι c) = if 2 ∣ n then 1 else -1 := by
    split_ifs with even
    · exact (quadraticChar_one_iff_isSquare hcL).mpr (sqL.mpr even)
    · exact quadraticChar_neg_one_iff_not_isSquare.mpr (fun z => even (sqL.mp z))
  rw [chartTrace_eq L card,chartTrace_eq L card,map_pow]
  refine ⟨(square_base h₂ hbL hcL hlL).trans (congrArg (· * sexticTrace (ι b) (ι c)) sign),?_⟩
  intro three
  obtain ⟨t,ht⟩ := (acquires_root L (e:=3) (k:=p/3) (by rw [ZMod.card]; omega) orderL hb hnc).mpr three
  have ht0 : t ≠ 0 := by rintro rfl; exact hbL (by simpa using ht.symm)
  rw [show (ι b)^2=t^3*ι b by rw [ht,sq]]
  simp only [sexticTrace,FixedScaleTransfer.points_mul_cube h₂ _ _ ht0]
  rfl

private theorem powers_of_zero {n : ℕ} (hp : 7<p) (hs : p%3=1) (hn : 0<n) {b c : F}
    (h : chartTrace b c n=0) :
    (StandardCartierPair.coeffPair b c).1^n+(StandardCartierPair.coeffPair b c).2^n=0 := by
  let L := GaloisField p n
  have card : Fintype.card L=p^n :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p n hn.ne')
  have e := ExtensionTraceResidue.sexticTrace_eq_sum_powers L (split_six hp hs) hp hn card b c
  rw [chartTrace_eq L card] at h
  rw [h,Int.cast_zero] at e
  exact (map_eq_zero (algebraMap F L)).mp e.symm

/-- For nonzero ground trace the degree classification needs only finite-field arithmetic. -/
theorem nonzero_agreement {n : ℕ} (hp : 7<p) (hs : p%3=1) (hn : 0<n)
    {b c : F} (hb : b≠0) (hnc : ¬∃ x : F, x^3=b) (hc : c≠0) (hc1 : c≠1)
    (ns : ¬IsSquare c) (cube : ∃ t : F, t^3=c) (ground : sexticTrace b c≠0) :
    chartTrace b c n = chartTrace (b^2) c n ↔ 2 ∣ n ∨ 3 ∣ n := by
  obtain ⟨sign,third⟩ := comparison hp hs hn hb hnc hc ns cube
  by_cases even : 2 ∣ n
  · simp [sign,even]
  by_cases three : 3 ∣ n
  · simp [third three,three]
  simp only [even,three,or_self,iff_false]
  intro equal
  rw [ite_eq_right even,neg_one_mul,←equal] at sign
  have zero : chartTrace b c n=0 := by omega
  obtain ⟨s3,t3⟩ := comparison (n:=3) hp hs (by decide) hb hnc hc ns cube
  rw [ite_eq_right (by decide : ¬2 ∣ 3),neg_one_mul,t3 (dvd_refl 3)] at s3
  have cubeZero : chartTrace b c 3=0 := by omega
  have collapse := opposite_powers (n:=n) (by exact ⟨n/2,by omega⟩) three
    (powers_of_zero hp hs (by decide) cubeZero) (powers_of_zero hp hs hn zero)
  apply ground_cast_ne_zero hp hs hb hc hc1 ns ground
  exact (SexticTraceCoefficients.sexticTrace_eq_coefficients (by omega) b c).trans collapse

open SingleCartierCoefficient FixedScaleTransfer ArbitraryScaleReconstruction

private theorem zero_of_coefficient (hp : 7<p) (hs : p%3=1) {b c : F}
    (hb : b≠0) (hc : c≠0) (hc1 : c≠1) (ns : ¬IsSquare c)
    (hz : H c (p/2) (p/3)=0) : sexticTrace b c=0 := by
  by_contra h
  apply ground_cast_ne_zero hp hs hb hc hc1 ns h
  rw [ground_eq_mul hp hs hb hc hc1,hz,mul_zero]

/-- At a noncube base, one integer ground trace detects vanishing of the normalized
Cartier coefficient shared by the entire scale. -/
theorem zero_iff_coefficient (hp : 7<p) (hs : p%3=1) {b c : F}
    (hb : b≠0) (hnc : ¬∃ x : F, x^3=b) (hc : c≠0) (hc1 : c≠1)
    (ns : ¬IsSquare c) (cube : ∃ t : F, t^3=c) :
    sexticTrace b c=0 ↔ H c (p/2) (p/3)=0 := by
  have hm : multiplier b c ≠ 0 := fun h =>
    NoncubeGroundRigidity.noncube_ratio_of_cube hb hnc hc cube ((multiplier_zero_iff hp hs hb hc).mp h).2
  refine ⟨?_,zero_of_coefficient hp hs hb hc hc1 ns⟩
  intro hz
  have e := ground_eq_mul hp hs hb hc hc1
  rw [hz,Int.cast_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hm

/-- A ground count determines all degrees of agreement. The only geometric inputs
are the standard reciprocal Weil forms for the two individual curves. -/
theorem count_agreement {n : ℕ} (hp : 7<p) (hs : p%3=1) (hn : 0<n)
    {b c : F} (hb : b≠0) (hnc : ¬∃ x : F, x^3=b) (hc : c≠0) (hc1 : c≠1)
    (ns : ¬IsSquare c) (cube : ∃ t : F, t^3=c)
    (w₁ : GenusTwoWeilForm p (chartTrace b c)) (w₂ : GenusTwoWeilForm p (chartTrace (b^2) c)) :
    ExtensionAgreement.count p n b c = ExtensionAgreement.count p n (b^2) c ↔
      sexticTrace b c=0 ∨ 2 ∣ n ∨ 3 ∣ n := by
  have conv : chartTrace b c n = chartTrace (b^2) c n ↔
      ExtensionAgreement.count p n b c = ExtensionAgreement.count p n (b^2) c := by
    simp only [chartTrace,sexticTrace,ExtensionAgreement.count,sub_right_inj]
  rw [←conv]
  by_cases zero : sexticTrace b c=0
  · have g1 : chartTrace b c 1=0 := by rw [chartTrace_eq F (by simp)]; exact zero
    obtain ⟨s1,_⟩ := comparison (n:=1) hp hs (by decide) hb hnc hc ns cube
    obtain ⟨s2,_⟩ := comparison (n:=2) hp hs (by decide) hb hnc hc ns cube
    have h₁ : chartTrace b c 1=chartTrace (b^2) c 1 := by rw [s1,g1,mul_zero]
    have h₂ : chartTrace b c 2=chartTrace (b^2) c 2 := by rw [s2]; simp
    simp only [zero,true_or,iff_true]
    exact NoncubeGroundRigidity.tower_eq_of_first_two w₁ w₂ h₁ h₂ hn
  · simpa only [zero,false_or] using nonzero_agreement hp hs hn hb hnc hc hc1 ns cube zero

/-- After extension of degree n the complete zetas agree in precisely the same
cases as the single count in that degree. -/
theorem zeta_agreement {n : ℕ} (hp : 7<p) (hs : p%3=1) (hn : 0<n)
    {b c : F} (hb : b≠0) (hnc : ¬∃ x : F, x^3=b) (hc : c≠0) (hc1 : c≠1)
    (ns : ¬IsSquare c) (cube : ∃ t : F, t^3=c)
    (w₁ : GenusTwoWeilForm p (chartTrace b c)) (w₂ : GenusTwoWeilForm p (chartTrace (b^2) c)) :
    ExtensionAgreement.zetaSeries p n b c = ExtensionAgreement.zetaSeries p n (b^2) c ↔
      sexticTrace b c=0 ∨ 2 ∣ n ∨ 3 ∣ n := by
  rw [ExtensionAgreement.zeta_eq_iff_all_counts]
  constructor
  · intro h
    apply (count_agreement hp hs hn hb hnc hc hc1 ns cube w₁ w₂).mp
    simpa using congrFun h 0
  · intro h
    funext j
    apply (count_agreement hp hs (Nat.mul_pos (Nat.succ_pos j) hn) hb hnc hc hc1 ns cube w₁ w₂).mpr
    exact h.imp_right fun k => k.imp (fun d => dvd_mul_of_dvd_right d _) (fun d => dvd_mul_of_dvd_right d _)

/-- If the common coefficient vanishes, the cube class of the base selects
one of two explicit quartic numerators. -/
theorem exceptional_numerator (hp : 7<p) (hs : p%3=1) {b c : F}
    (hb : b≠0) (hc : c≠0) (hc1 : c≠1) (ns : ¬IsSquare c)
    (cube : ∃ t : F, t^3=c) (hz : H c (p/2) (p/3)=0)
    (weil : GenusTwoWeilRoots p (chartTrace b c)) :
    sexticTrace b c=0 ∧ HasWeilNumerator (chartTrace b c)
      (genusTwoNumerator p 0 (if ∃ t : F, t^3=b then -2*(p:ℤ) else p)) := by
  classical
  have zero := zero_of_coefficient hp hs hb hc hc1 ns hz
  refine ⟨zero,?_⟩
  let L := GaloisField p 2
  have card : Fintype.card L=p^2 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p 2 (by decide))
  obtain ⟨⟨a,m,ha⟩,bound⟩ := weil.form_and_bound
  obtain ⟨first,second⟩ := first_two_of_genusTwoNumerator ha
  have ground : chartTrace b c 1 = sexticTrace b c := by rw [chartTrace_eq F (by simp)]; rfl
  have az : a=0 := first.symm.trans (ground.trans zero)
  rw [az] at ha second
  norm_num at second
  obtain ⟨l,hl⟩ := cube
  have sameBranches : (∃ x : F, x^3=b/c) ↔ ∃ x : F, x^3=b := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x*l,by rw [mul_pow,hx,hl,div_mul_cancel₀ _ hc]⟩
    · rintro ⟨x,hx⟩
      exact ⟨x/l,by rw [div_pow,hx,hl]⟩
  have vals : cartierValues b c=(0,0) := by simp [cartierValues,hz]
  have six : (p:ℤ) = 6*((p/6 : ℕ):ℤ)+1 := by exact_mod_cast split_six hp hs
  have pos : 0 ≤ (p:ℤ) := by positivity
  have t2 (t : ℤ) (cand : SecondCandidate b c t) : t = chartTrace b c 2 :=
    (second_candidate_iff L hp card hb hc hc1 bound t).mp cand
  by_cases cb : ∃ x : F, x^3=b
  · have cb' := sameBranches.mpr cb
    have q : 4*(p:ℤ) = chartTrace b c 2 := by
      apply t2
      refine ⟨abs_le.mpr ⟨by omega,by omega⟩,?_,?_⟩
      · simp only [branchResidue,QuadraticBranchResidue.cubeIndicator,ite_eq_left cb,ite_eq_left cb']
        unfold Int.ModEq
        omega
      · simp [hs,vals]
    have middle : m = -2*(p:ℤ) := by linarith only [q,second]
    rw [ite_eq_left cb,←middle]
    exact ha
  · have cb' := mt sameBranches.mp cb
    have q : -2*(p:ℤ) = chartTrace b c 2 := by
      apply t2
      refine ⟨abs_le.mpr ⟨by omega,by omega⟩,?_,?_⟩
      · simp only [branchResidue,QuadraticBranchResidue.cubeIndicator,ite_eq_right cb,ite_eq_right cb']
        unfold Int.ModEq
        omega
      · simp [hs,vals]
    have middle : m = (p:ℤ) := by linarith only [q,second]
    rw [ite_eq_right cb]
    exact middle ▸ ha

end TraceCriterion.SplitPrimeTwistAgreement
