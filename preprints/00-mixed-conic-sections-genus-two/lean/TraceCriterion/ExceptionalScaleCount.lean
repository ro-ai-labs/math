import TraceCriterion.SplitPrimeTwistAgreement
import Mathlib.Data.Nat.Prime.Factorial

/-! Rational roots of the Ibukiyama–Katsura–Oort polynomial as exceptional
scales for agreement of reciprocal cubic twists. -/
namespace TraceCriterion.ExceptionalScaleCount

open Polynomial Finset SingleCartierCoefficient MarkedScales ArbitraryScaleReconstruction
open DegreeFiveWeilBridge WeilTraceReconstruction

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

/-- Value of the polynomial g_p of Ibukiyama, Katsura and Oort, in the
normalization of Karl and Morton, equation (3.1). -/
def ikoValue (p : ℕ) (c : ZMod p) : ZMod p :=
  ∑ i ∈ range (p/3+1), ((p/2).choose ((p+1)/6+i) : ZMod p) * ((p/2).choose i : ZMod p) * c^i

theorem coefficient_eq_iko (hp : 7<p) (hs : p%3=1) (c : F) :
    H c (p/2) (p/3) = ikoValue p c := by
  obtain ⟨_,_⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have comp : ((1+X : F[X])^(p/2)).comp (C c*X) = (1+C c*X)^(p/2) := by simp
  unfold H quadratic ikoValue
  rw [C_1, mul_comm (1+X) (1+C c*X),mul_pow,←comp,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [comp_C_mul_X_coeff,coeff_one_add_X_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have bound := Finset.mem_range.mp hi
  rw [show p/3-i=p/2-((p+1)/6+i) by omega,Nat.choose_symm (by omega)]
  ring

private theorem choose_ne_zero {n j : ℕ} (hj : j≤n) (hn : n<p) :
    (n.choose j : F) ≠ 0 := by
  intro h
  have divides := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hf : n.choose j ∣ n.factorial := ⟨j.factorial*(n-j).factorial, by
    rw [←mul_assoc,Nat.choose_mul_factorial_mul_factorial hj]⟩
  exact hn.not_ge ((Fact.out : p.Prime).dvd_factorial.mp (divides.trans hf))

private theorem endpoints (hp : 7<p) :
    H (0:F) (p/2) (p/3) ≠ 0 ∧ H (1:F) (p/2) (p/3) ≠ 0 := by
  constructor
  · simpa [H,quadratic,coeff_one_add_X_pow] using (choose_ne_zero (p:=p) (n:=p/2) (j:=p/3) (by omega) (by omega))
  · have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨_,_⟩ := odd
    simpa only [H,quadratic,C_1,one_mul,←sq,←pow_mul,coeff_one_add_X_pow] using
      (choose_ne_zero (p:=p) (n:=2*(p/2)) (j:=p/3) (by omega) (by omega))

/-- If the common coefficient vanishes at a smooth scale, every unit base has
the same ground trace by uniqueness of the lift. The sum of those traces is zero. -/
private theorem all_zero (hp : 7<p) (hs : p%3=1) {c : F} (hc : c≠0) (hc1 : c≠1)
    (hz : H c (p/2) (p/3)=0) (b : Fˣ) : sexticTrace (b:F) c=0 := by
  have cand := (ground_candidate_iff hp b.ne_zero hc hc1 _).mpr rfl
  have same (a : Fˣ) : sexticTrace (a:F) c=sexticTrace (b:F) c := by
    apply Eq.symm
    apply (ground_candidate_iff hp a.ne_zero hc hc1 _).mp
    simpa only [GroundCandidate,ite_eq_left hs,cartierValues,hz,mul_zero] using cand
  have total := CubicTwistTraces.sum_traces (by rw [ZMod.ringChar_zmod_n]; omega : ringChar F ≠ 2) hc hc1
  simp only [same,sum_const,card_univ,nsmul_eq_mul] at total
  exact (mul_eq_zero.mp total).resolve_left (by positivity)

/-- Over the prime field, a nonzero branch value has an even number of
ordinates. This formulation also covers the single ordinate at a branch root. -/
private theorem fiber_parity (hchar : ringChar F ≠ 2) (v : F) :
    (fiberSize v : ZMod 2) = if v=0 then 1 else 0 := by
  rw [fiberSize,quadraticChar_card_sqrts hchar]
  by_cases hv : v=0
  · simp [hv]
  by_cases sqr : IsSquare v
  · rw [(quadraticChar_one_iff_isSquare hv).mpr sqr,ite_eq_right hv]
    decide
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr sqr,ite_eq_right hv]
    decide

/-- At base -1, a noncube scale leaves a single cube orbit of branch
abscissae. Its three members force an odd projective point count. -/
private theorem odd_points_of_noncube (hp : 7<p) (hs : p%3=1) {c : F}
    (hc : c≠0) (nc : ¬∃ x : F, x^3=c) : (sexticPoints (-1:F) c : ZMod 2)=1 := by
  classical
  have hchar : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h3 : 3 ∣ Fintype.card F - 1 := by rw [ZMod.card]; omega
  let f (z : F) := fiberSize ((-1+z)*(-1+c*z))
  have orbits := sum_cubes h3 (fun u : CubeOrbit F => f (u.val:F))
  change (∑ x : Fˣ, f ((x:F)^3))=3*∑ u : CubeOrbit F, f (u.val:F) at orbits
  have term (u : CubeOrbit F) : (f (u.val:F) : ZMod 2) = if u=1 then 1 else 0 := by
    obtain ⟨t,ht⟩ := u.property
    have hu : (t:F)^3=(u.val:F) := congrArg Units.val ht
    have right : -1+c*(u.val:F)≠0 := by
      intro he
      have prod : c*(u.val:F)=1 := by linear_combination he
      apply nc
      refine ⟨(t:F)⁻¹,?_⟩
      rw [inv_pow,hu]
      exact (mul_left_cancel₀ u.val.ne_zero) (by rw [mul_inv_cancel₀ u.val.ne_zero,mul_comm,prod])
    have left : -1+(u.val:F)=0 ↔ u=1 := by
      constructor
      · intro he
        exact Subtype.ext (Units.ext (show (u.val:F)=1 by linear_combination he))
      · rintro rfl; simp
    simp only [f,fiber_parity hchar,mul_eq_zero,right,or_false,left]
  have count : sexticPoints (-1:F) c = f 0+3*(∑ u : CubeOrbit F, f (u.val:F))+fiberSize c := by
    change (∑ x : F, f (x^3))+fiberSize c=_
    rw [sum_zero_units (fun x : F => f (x^3)),orbits]
    simp
  rw [count]
  push_cast
  simp [term,f,fiber_parity hchar,hc]
  decide

/-- Every rational root belongs to the admissible nonsquare cube class. -/
theorem root_class (hp : 7<p) (hs : p%3=1) {c : F} (hz : ikoValue p c=0) :
    c≠0 ∧ c≠1 ∧ ¬IsSquare c ∧ ∃ x : F, x^3=c := by
  rw [←coefficient_eq_iko hp hs] at hz
  have ⟨z,o⟩ := endpoints (p:=p) hp
  have hc : c≠0 := fun h => z (h ▸ hz)
  have hc1 : c≠1 := fun h => o (h ▸ hz)
  have zero := all_zero hp hs hc hc1 hz (-1)
  change sexticTrace (-1:F) c=0 at zero
  have ground := (ground_candidate_iff hp (neg_ne_zero.mpr (one_ne_zero : (1:F)≠0)) hc hc1 _).mpr rfl
  rw [GroundCandidate,ite_eq_left hs,zero] at ground
  refine ⟨hc,hc1,?_,?_⟩
  · intro sqr
    have rem := ground.2.1
    rw [(quadraticChar_one_iff_isSquare hc).mpr sqr] at rem
    exact (by decide : ¬ (0 : ℤ) ≡ -1-1 [ZMOD 3]) rem
  · by_contra nc
    have par := odd_points_of_noncube hp hs hc nc
    rw [sexticTrace,ZMod.card] at zero
    have count : sexticPoints (-1:F) c=(p:ℤ)+1 := by omega
    obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    rw [count,hk] at par
    push_cast at par
    ring_nf at par
    exact (by decide : (0:ZMod 2)≠1) par

/-- Equality in degree one already characterizes all-degree agreement on these
scales by SplitPrimeTwistAgreement.zeta_agreement. -/
noncomputable def exceptionalScales (b : F) : Finset F := by
  classical
  exact univ.filter fun c => c≠0 ∧ c≠1 ∧ ¬IsSquare c ∧ (∃ x : F, x^3=c) ∧
    sexticPoints b c = sexticPoints (b^2) c

/-- This finset equality transfers the published rational-root count for g_p
directly to the marked twists at any noncube base. -/
theorem exceptionalScales_eq_roots (hp : 7<p) (hs : p%3=1) {b : F}
    (hb : b≠0) (hnc : ¬∃ x : F, x^3=b) :
    exceptionalScales b = univ.filter (fun c : F => ikoValue p c=0) := by
  classical
  ext c
  simp only [exceptionalScales,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hc,hc1,ns,⟨l,hl⟩,eq⟩
    rw [←coefficient_eq_iko hp hs,←SplitPrimeTwistAgreement.zero_iff_coefficient hp hs hb hnc hc hc1 ns ⟨l,hl⟩]
    have sign := CubicTwistTraces.square_base (by rw [ZMod.ringChar_zmod_n]; omega : ringChar F ≠ 2) hb hc hl
    have same : sexticTrace b c = sexticTrace (b^2) c := by simp only [sexticTrace,eq]
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr ns,neg_one_mul] at sign
    omega
  · intro root
    obtain ⟨hc,hc1,ns,cube⟩ := root_class hp hs root
    rw [←coefficient_eq_iko hp hs] at root
    have h₁ := all_zero hp hs hc hc1 root (Units.mk0 b hb)
    have h₂ := all_zero hp hs hc hc1 root (Units.mk0 (b^2) (pow_ne_zero 2 hb))
    simp only [sexticTrace,Units.val_mk0] at h₁ h₂
    exact ⟨hc,hc1,ns,cube,by omega⟩

private theorem exists_noncube (hp : 7<p) (hs : p%3=1) :
    ∃ b : Fˣ, ¬∃ x : F, x^3=(b:F) := by
  obtain ⟨b,hb⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α:=Fˣ)).mp inferInstance
  refine ⟨b,?_⟩
  rintro ⟨x,hx⟩
  have hx0 : x≠0 := by rintro rfl; exact b.ne_zero (by simpa using hx.symm)
  have he : b^(p/3)=1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,←hx,←pow_mul,show 3*(p/3)=p-1 by omega,ZMod.pow_card_sub_one_eq_one hx0]
    rfl
  have divides := orderOf_dvd_of_pow_eq_one he
  rw [hb,Nat.card_units,Nat.card_eq_fintype_card,ZMod.card] at divides
  have := Nat.le_of_dvd (by omega : 0<p/3) divides
  omega

/-- The empty half of the class-number formula has a proof entirely in
finite-field arithmetic, including at the secp256k1 field prime. -/
theorem no_root_of_seven_mod_twelve (hp : 7<p) (hq : p%12=7) (c : F) :
    ikoValue p c≠0 := by
  intro root
  have hs : p%3=1 := by omega
  obtain ⟨hc,hc1,ns,cube⟩ := root_class hp hs root
  obtain ⟨b,hb⟩ := exists_noncube hp hs
  have member : c∈exceptionalScales (b:F) := by
    rw [exceptionalScales_eq_roots hp hs b.ne_zero hb]
    exact mem_filter.mpr ⟨mem_univ _,root⟩
  classical
  obtain ⟨_,_,_,_,eq⟩ := (mem_filter.mp member).2
  have law := CubicTwistTraces.counts_agree_iff (K:=F) F
    (by rw [ZMod.ringChar_zmod_n]; omega) (by rwa [ZMod.card]) (n:=1) (by decide)
    (by simp) b.ne_zero hb hc hc1 cube
  have forbidden := law.mp (by simpa using eq)
  simp [ns] at forbidden

/-- For each smooth nonsquare cubed scale, a rational root gives agreement
over every extension. At the other scales only even degrees and multiples of
three give agreement. The geometric inputs are the two reciprocal Weil forms. -/
theorem zeta_agreement_iko {n : ℕ} (hp : 7<p) (hs : p%3=1) (hn : 0<n)
    {b c : F} (hb : b≠0) (hnc : ¬∃ x : F, x^3=b) (hc : c≠0) (hc1 : c≠1)
    (ns : ¬IsSquare c) (cube : ∃ t : F, t^3=c)
    (w₁ : GenusTwoWeilForm p (chartTrace b c)) (w₂ : GenusTwoWeilForm p (chartTrace (b^2) c)) :
    ExtensionAgreement.zetaSeries p n b c = ExtensionAgreement.zetaSeries p n (b^2) c ↔
      ikoValue p c=0 ∨ 2 ∣ n ∨ 3 ∣ n := by
  rw [SplitPrimeTwistAgreement.zeta_agreement hp hs hn hb hnc hc hc1 ns cube w₁ w₂,
    SplitPrimeTwistAgreement.zero_iff_coefficient hp hs hb hnc hc hc1 ns cube,coefficient_eq_iko hp hs]

/-- Class-number transfer. Specialize h to the class number of ℚ(√(-3p))
and use Karl–Morton Theorem 3(a) for the stated input in the 1 mod 12 case.
The 7 mod 12 case uses only the finite-field proof above. -/
theorem exceptional_count (hp : 7<p) (hs : p%3=1) {b : F}
    (hb : b≠0) (hnc : ¬∃ x : F, x^3=b) (h : ℕ)
    (km : p%12=1 → (univ.filter (fun c : F => ikoValue p c=0)).card = h/2) :
    (exceptionalScales b).card = if p%12=1 then h/2 else 0 := by
  rw [exceptionalScales_eq_roots hp hs hb hnc]
  split_ifs with one
  · exact km one
  · obtain ⟨_,_⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    simp [no_root_of_seven_mod_twelve hp (by omega : p%12=7)]

/-- At the SEC 2 field prime the common Cartier coefficient never vanishes at
any prime-field parameter, including the endpoint values 0 and 1. -/
theorem secp_coefficient_nonzero (c : Secp256k1.F) :
    H c (Secp256k1.p/2) (Secp256k1.p/3) ≠ 0 := by
  rw [coefficient_eq_iko (by decide : 7<Secp256k1.p) (by decide)]
  exact no_root_of_seven_mod_twelve (by decide) (by decide) c

/-- The coefficient matrix for a genus-two hyperelliptic chart with basis
dx/y and x dx/y. At split primes it is diagonal. -/
noncomputable def chartMatrix (b c : F) : Matrix (Fin 2) (Fin 2) F :=
  let f := SexticTraceCoefficients.sextic b c ^ (p/2)
  !![f.coeff (p-1), f.coeff (p-2); f.coeff (2*p-1), f.coeff (2*(p-1))]

theorem chartMatrix_diagonal (hp : 7<p) (hs : p%3=1) {b c : F} (hb : b≠0) (hc : c≠0) :
    chartMatrix b c = !![(cartierValues b c).1,0;0,(cartierValues b c).2] := by
  obtain ⟨_,_⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ex : expand F 3 (quadratic b c ^ (p/2)) = SexticTraceCoefficients.sextic b c ^ (p/2) := by
    simp [quadratic,SexticTraceCoefficients.sextic]
  have off (d : ℕ) (hd : ¬3 ∣ d) : (SexticTraceCoefficients.sextic b c ^ (p/2)).coeff d=0 := by
    rw [←ex,coeff_expand (by decide : 0<3)]
    simp [hd]
  obtain ⟨lo,hi⟩ := entries (h:=p/2) (j:=p/3) hb hc (by omega)
  rw [chartMatrix,off (p-2) (by omega),off (2*p-1) (by omega),
    show p-1=3*(p/3) by omega,show 2*(3*(p/3))=3*(2*(p/2)-p/3) by omega,lo,hi]
  rfl

/-- At every smooth model of a split prime field the matrix vanishes at the
exceptional scales and has nonzero determinant at every other scale. -/
theorem chartMatrix_dichotomy (hp : 7<p) (hs : p%3=1) {b c : F} (hb : b≠0) (hc : c≠0) :
    (chartMatrix b c = 0 ↔ ikoValue p c=0) ∧ ((chartMatrix b c).det≠0 ↔ ikoValue p c≠0) := by
  rw [chartMatrix_diagonal hp hs hb hc,←coefficient_eq_iko hp hs]
  by_cases hz : H c (p/2) (p/3)=0
  · have zero : (!![(cartierValues b c).1,0;0,(cartierValues b c).2] : Matrix (Fin 2) (Fin 2) F)=0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cartierValues,hz]
    simp [hz,zero]
  · have det : (!![(cartierValues b c).1,0;0,(cartierValues b c).2] : Matrix (Fin 2) (Fin 2) F).det≠0 := by
      simp [Matrix.det_fin_two,cartierValues,hb,hc,hz]
    have nz : (!![(cartierValues b c).1,0;0,(cartierValues b c).2] : Matrix (Fin 2) (Fin 2) F)≠0 := by
      rintro eq
      apply det
      simp [eq]
    exact ⟨iff_of_false nz hz,iff_of_true det hz⟩

/-- The arithmetic input to ordinarity for every smooth model of the
marked genus-two family at the secp256k1 field prime. -/
theorem secp_chartMatrix_det_ne_zero {b c : Secp256k1.F} (hb : b≠0) (hc : c≠0) :
    (chartMatrix b c).det≠0 :=
  (chartMatrix_dichotomy (by decide : 7<Secp256k1.p) (by decide) hb hc).2.mpr
    (no_root_of_seven_mod_twelve (by decide) (by decide) c)

end TraceCriterion.ExceptionalScaleCount
