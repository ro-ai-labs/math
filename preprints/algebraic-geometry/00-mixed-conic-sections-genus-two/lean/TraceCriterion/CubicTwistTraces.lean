import TraceCriterion.FixedScaleTransfer
import TraceCriterion.ExtensionTwistOrder

/-! The integer traces at fixed scale across the three cubic twist classes. -/
namespace TraceCriterion.CubicTwistTraces

open Finset MarkedScales

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def summand (c z : K) : ℤ := quadraticChar K ((1+z)*(1+c*z))

private theorem trace_units (h₂ : ringChar K ≠ 2) {b : K} (hb : b ≠ 0) (c : K) :
    sexticTrace b c = -quadraticChar K c - 1 - ∑ x : Kˣ, summand c ((x:K)^3/b) := by
  have term (x : K) : quadraticChar K ((b+x^3)*(b+c*x^3)) = summand c (x^3/b) := by
    have e : (b+x^3)*(b+c*x^3) = b^2*((1+x^3/b)*(1+c*(x^3/b))) := by
      field_simp
    rw [e,map_mul,quadraticChar_sq_one' hb,one_mul,summand]
  simp only [sexticTrace,sexticPoints,fiberSize,quadraticChar_card_sqrts h₂,
    sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,term]
  rw [sum_zero_units]
  simp [summand]
  ring

/-- At each smooth scale the first moment over all nonzero bases is zero. -/
theorem sum_traces (h₂ : ringChar K ≠ 2) {c : K} (hc : c ≠ 0) (hc1 : c ≠ 1) :
    ∑ b : Kˣ, sexticTrace (b:K) c = 0 := by
  have total := ExtensionTwistOrder.two_factor_sum h₂ (b := (1:K)) one_ne_zero hc hc1
  change (∑ z : K, summand c z) = _ at total
  rw [sum_zero_units] at total
  have atZero : summand c 0 = 1 := by simp [summand]
  rw [atZero] at total
  have row (x : Kˣ) : (∑ b : Kˣ, summand c ((x:K)^3/(b:K))) = -quadraticChar K c - 1 := by
    let e := (Equiv.inv Kˣ).trans (Equiv.mulLeft (x^3))
    have perm := e.sum_comp (fun b : Kˣ => summand c (b:K))
    change (∑ b : Kˣ, summand c (((x^3)*b⁻¹ : Kˣ):K)) = _ at perm
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_inv_eq_inv_val] at perm
    simp only [div_eq_mul_inv]
    omega
  simp_rw [trace_units h₂ (Units.ne_zero _) c]
  rw [sum_sub_distrib,sum_comm]
  simp_rw [row]
  simp

/-- Reciprocal bases have traces differing by the quadratic character of the scale. -/
theorem reciprocal (h₂ : ringChar K ≠ 2) {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    sexticTrace (c/b) c = quadraticChar K c * sexticTrace b c := by
  have invTerm (x : Kˣ) : summand c (((x⁻¹:Kˣ):K)^3/(c/b)) =
      quadraticChar K c * summand c ((x:K)^3/b) := by
    let z := (x:K)^3/b
    have hz : z ≠ 0 := div_ne_zero (pow_ne_zero _ x.ne_zero) hb
    have arg : ((x⁻¹:Kˣ):K)^3/(c/b) = 1/(c*z) := by
      dsimp [z]
      rw [Units.val_inv_eq_inv_val]
      field_simp
    have eqn : ((1+1/(c*z))*(1+c*(1/(c*z))))*(c*z)^2 = c*((1+z)*(1+c*z)) := by
      field_simp
      ring
    have H := congrArg (quadraticChar K) eqn
    rw [map_mul,quadraticChar_sq_one' (mul_ne_zero hc hz),mul_one,
      map_mul (quadraticChar K) c _] at H
    simpa only [arg,summand,z] using H
  have sumInv := Equiv.sum_comp (Equiv.inv Kˣ) (fun x : Kˣ => summand c ((x:K)^3/(c/b)))
  change (∑ x : Kˣ, summand c (((x⁻¹:Kˣ):K)^3/(c/b))) = _ at sumInv
  simp_rw [invTerm, ←mul_sum] at sumInv
  rw [trace_units h₂ (div_ne_zero hc hb), trace_units h₂ hb, ←sumInv]
  rcases quadraticChar_dichotomy hc with h|h <;> rw [h] <;> ring

private theorem trace_cube (h₂ : ringChar K ≠ 2) (t b : Kˣ) (c : K) :
    sexticTrace ((t^3*b : Kˣ):K) c = sexticTrace (b:K) c := by
  simp only [sexticTrace,Units.val_mul,Units.val_pow_eq_pow_val,
    FixedScaleTransfer.points_mul_cube h₂ _ _ t.ne_zero]

/-- Three successive cubic twist classes sum to zero. The identity still holds
when cubing is bijective and all three parameters lie in the same class. -/
theorem three_traces (h₂ : ringChar K ≠ 2) {c : K} (hc : c ≠ 0) (hc1 : c ≠ 1)
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (a : Kˣ) :
    sexticTrace (a:K) c + sexticTrace ((g*a : Kˣ):K) c +
      sexticTrace ((g^2*a : Kˣ):K) c = 0 := by
  let f (x : Kˣ) := sexticTrace (x:K) c
  let S (x : Kˣ) := f x + f (g*x) + f (g^2*x)
  have step (x : Kˣ) : S (g*x) = S x := by
    dsimp only [S]
    rw [show g*(g*x)=g^2*x by simp [pow_succ, mul_assoc], show g^2*(g*x)=g^3*x by simp [pow_succ, mul_assoc],
      show f (g^3*x)=f x from trace_cube h₂ g x c]
    ring
  have constant (x : Kˣ) : S x = S 1 := by
    obtain ⟨n,hn⟩ : x ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]; exact hg x
    change g^n=x at hn
    subst x
    induction n with
    | zero => simp
    | succ n ih => rwa [pow_succ',step]
  have total : ∑ x, S x = 0 := by
    change ∑ x, (f x + f (g*x) + f (g^2*x)) = 0
    have shift (r : Kˣ) : (∑ x, f (r*x)) = ∑ x, f x := Equiv.sum_comp (Equiv.mulLeft r) f
    rw [sum_add_distrib,sum_add_distrib,shift,shift]
    have zero : ∑ x, f x = 0 := sum_traces h₂ hc hc1
    rw [zero]; norm_num
  simp_rw [constant] at total
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_eq_zero] at total
  exact (constant a).trans (total.resolve_left (by exact_mod_cast Fintype.card_ne_zero))

/-- The nontrivial cubic classes are reciprocal up to a cube. One integer trace
therefore gives the three labelled values, over any finite field of odd characteristic. -/
theorem trace_table (h₂ : ringChar K ≠ 2) (c g : Kˣ) (hc1 : (c:K) ≠ 1)
    (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    let s := sexticTrace ((g:K)/(c:K)) (c:K)
    let e := quadraticChar K (c:K)
    sexticTrace (1/(c:K)) (c:K) = -(1+e)*s ∧
      sexticTrace ((g:K)^2/(c:K)) (c:K) = e*s := by
  dsimp only
  have sum : sexticTrace (1/(c:K)) (c:K) + sexticTrace ((g:K)/(c:K)) (c:K) +
      sexticTrace ((g:K)^2/(c:K)) (c:K) = 0 := by
    simpa only [one_div,div_eq_mul_inv,one_mul,Units.val_mul,Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val] using three_traces h₂ c.ne_zero hc1 g hg c⁻¹
  have paired := reciprocal h₂ (div_ne_zero g.ne_zero c.ne_zero) c.ne_zero
  have changeBase : (g:K)^2/(c:K) = ((g:K)/(c:K))^3*((c:K)/((g:K)/(c:K))) := by
    field_simp
  have other : sexticTrace ((g:K)^2/(c:K)) (c:K) =
      quadraticChar K (c:K)*sexticTrace ((g:K)/(c:K)) (c:K) := by
    rw [changeBase]
    simpa only [sexticTrace, FixedScaleTransfer.points_mul_cube h₂ _ _
      (div_ne_zero g.ne_zero c.ne_zero)] using paired
  exact ⟨by linarith only [sum,other],other⟩

omit [DecidableEq K] in
/-- A nonzero non-e-th-power acquires an e-th root precisely in degrees
divisible by e, when e is prime and divides the base unit-group order. -/
theorem acquires_root (L : Type*) [Field L] [Fintype L] [Algebra K L]
    {e k n : ℕ} [he : Fact e.Prime] (hq : Fintype.card K = e*k+1)
    (hL : Fintype.card L = (Fintype.card K)^n) {a : K} (ha : a ≠ 0)
    (hn : ¬∃ t : K, t^e=a) :
    (∃ t : L, t^e=algebraMap K L a) ↔ e ∣ n := by
  let q := Fintype.card K
  let geom (j : ℕ) := ∑ i ∈ range j, q^i
  have card : Fintype.card L = e*(k*geom n)+1 := by
    have H := geom_sum_mul_add (e*k) n
    rw [←hq] at H
    exact hL.trans (by simpa only [geom,q,mul_left_comm,mul_assoc,mul_comm] using H.symm)
  have reduced (u : K) (j : ℕ) : u^(geom j)=u^j := by
    induction j with
    | zero => simp [geom]
    | succ j ih =>
      change u^(∑ i ∈ range (j+1), (Fintype.card K)^i) = u^(j+1)
      rw [geom_sum_succ,pow_add,pow_one,pow_mul,FiniteField.pow_card,pow_succ]
      exact congrArg (· * u) ih
  have ord : orderOf (a^k)=e := by
    apply orderOf_eq_prime
    · rw [←pow_mul, show k*e=Fintype.card K-1 by rw [hq,Nat.mul_comm k]; omega,
        FiniteField.pow_card_sub_one_eq_one a ha]
    · exact fun hz => hn ((ExtensionTwistOrder.power_iff he.out.pos hq ha).mpr hz)
  let ι := algebraMap K L
  rw [ExtensionTwistOrder.power_iff he.out.pos card ((map_ne_zero ι).mpr ha),
    ←map_pow,←map_one ι,ι.injective.eq_iff,pow_mul,reduced,←orderOf_dvd_iff_pow_eq_one,ord]

private theorem trace_nonzero (h₂ : ringChar K ≠ 2) (hq : Fintype.card K % 12=7)
    {b c l : K} (hb : b ≠ 0) (hn : ¬∃ t : K, t^3=b) (hl : l^3=c) (hc : c ≠ 0)
    (he : quadraticChar K c = -1) : sexticTrace b c ≠ 0 := by
  have hl0 : l ≠ 0 := by rintro rfl; simp_all
  let d := StandardCollision.cubeScale l hl0
  have nb (u : CubeOrbit K) : b+(u.val:K) ≠ 0 := by
    obtain ⟨z,hz⟩ := u.property
    change z^3=u.val at hz
    rw [←hz,Units.val_pow_eq_pow_val]
    intro h
    exact hn ⟨-(z:K),by linear_combination -h⟩
  have count := six_mul_marked b d h₂ (by omega) hb nb
  change 6*(marked b d:ℤ) = Fintype.card K + quadraticChar K (l^3) + sexticTrace b (l^3) at count
  obtain ⟨m,hm⟩ := marked_even b d
  rw [hl,he,hm,Nat.cast_add] at count
  omega

/-- At cubed scales, the base b² is the reciprocal of b up to a cube. -/
theorem square_base (h₂ : ringChar K ≠ 2) {b c l : K}
    (hb : b ≠ 0) (hc : c ≠ 0) (hl : l^3=c) :
    sexticTrace (b^2) c = quadraticChar K c * sexticTrace b c := by
  have hl0 : l ≠ 0 := by rintro rfl; simp_all
  have ratio : b^2=(b/l)^3*(c/b) := by rw [←hl]; field_simp
  rw [ratio]
  simpa only [sexticTrace,FixedScaleTransfer.points_mul_cube h₂ _ _ (div_ne_zero hb hl0)]
    using reciprocal h₂ hb hc

/-- Over any finite field of order 7 modulo 12, the pair with bases b and b²
at a smooth cubed scale, for a noncube b, has explicitly determined agreement
degrees. The proof uses the parity of the marked count in odd degrees. -/
theorem counts_agree_iff (L : Type*) [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (h₂ : ringChar L ≠ 2) (hq : Fintype.card K % 12 = 7) {n : ℕ} (_hn : 0 < n)
    (hL : Fintype.card L=(Fintype.card K)^n) {b c : K} (hb : b ≠ 0)
    (hnc : ¬∃ t : K, t^3=b) (hc : c ≠ 0) (_hc1 : c ≠ 1) (hcu : ∃ l : K, l^3=c) :
    let ι := algebraMap K L
    sexticPoints (ι b) (ι c) = sexticPoints (ι (b^2)) (ι c) ↔
      IsSquare c ∨ 2 ∣ n ∨ 3 ∣ n := by
  dsimp only
  let ι := algebraMap K L
  obtain ⟨l,hl⟩ := hcu
  have hroot : (ι l)^3=ι c := by rw [←map_pow,hl]
  have hbL := (map_ne_zero ι).mpr hb
  have hcL := (map_ne_zero ι).mpr hc
  have cubed := acquires_root L (e:=3) (k:=Fintype.card K/3) (by omega) hL hb hnc
  have same : sexticPoints (ι b) (ι c) = sexticPoints (ι (b^2)) (ι c) ↔
      sexticTrace (ι b) (ι c) = quadraticChar L (ι c)*sexticTrace (ι b) (ι c) := by
    rw [←square_base h₂ hbL hcL hroot,map_pow]
    simp [sexticTrace]
  by_cases hs : IsSquare c
  · rw [same,(quadraticChar_one_iff_isSquare hcL).mpr (hs.map ι),one_mul]
    simp [hs]
  · have square : IsSquare (ι c) ↔ 2 ∣ n := by
      have H := acquires_root L (e:=2) (k:=Fintype.card K/2) (by omega) hL hc
        (fun ⟨t,ht⟩ => hs ((isSquare_iff_exists_sq _).mpr ⟨t,ht.symm⟩))
      rw [isSquare_iff_exists_sq]
      exact (exists_congr fun _ => eq_comm).trans H
    by_cases even : 2 ∣ n
    · rw [same,(quadraticChar_one_iff_isSquare hcL).mpr (square.mpr even),one_mul]
      simp [even]
    · by_cases three : 3 ∣ n
      · obtain ⟨t,ht⟩ := cubed.mpr three
        have ht0 : t ≠ 0 := by rintro rfl; exact hbL (by simpa using ht.symm)
        rw [map_pow,show (ι b)^2=t^3*ι b by rw [ht,sq],FixedScaleTransfer.points_mul_cube h₂ _ _ ht0]
        simp [three,ι]
      · have sign := quadraticChar_neg_one_iff_not_isSquare.mpr (fun z => even (square.mp z))
        obtain ⟨j,hj⟩ : ∃ j, n=2*j+1 := ⟨n/2,by omega⟩
        have modq : Fintype.card K ≡ 7 [MOD 12] := hq
        have sqmod : (Fintype.card K)^2 ≡ 1 [MOD 12] := (modq.pow 2).trans (by decide)
        have modL : Fintype.card L % 12=7 := by
          have H := (sqmod.pow j).mul modq
          rw [hL,hj,pow_succ,pow_mul]
          simpa only [one_pow,one_mul,Nat.ModEq] using H
        have nz := trace_nonzero h₂ modL hbL (fun z => three (cubed.mp z)) hroot hcL sign
        rw [same,sign,neg_one_mul]
        simp only [hs,even,three,or_self]
        apply iff_false_intro
        intro eq
        apply nz
        change sexticTrace (ι b) (ι c) = -sexticTrace (ι b) (ι c) at eq
        omega

/-- The criterion for equality of the complete zeta series over the degree-n
extension, using fields of order q^d in every positive degree d. -/
theorem zeta_agree_iff (L : ℕ → Type*) [∀ d, Field (L d)] [∀ d, Fintype (L d)]
    [∀ d, DecidableEq (L d)] [∀ d, Algebra K (L d)] (h₂ : ringChar K ≠ 2)
    (hq : Fintype.card K % 12 = 7) (hL : ∀ d, 0<d → Fintype.card (L d)=(Fintype.card K)^d)
    {b c : K} (hb : b ≠ 0) (hnc : ¬∃ t : K, t^3=b) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (hcu : ∃ l : K, l^3=c) {n : ℕ} (hn : 0<n) :
    let N (a : K) (j : ℕ) :=
      let ι := algebraMap K (L ((j+1)*n))
      sexticPoints (ι a) (ι c)
    ExtensionAgreement.zetaOfCounts (N b) = ExtensionAgreement.zetaOfCounts (N (b^2)) ↔
      IsSquare c ∨ 2 ∣ n ∨ 3 ∣ n := by
  dsimp only
  rw [ExtensionAgreement.zetaOfCounts_injective.eq_iff]
  have atDegree (d : ℕ) (hd : 0<d) := counts_agree_iff (L d)
    (by rw [←Algebra.ringChar_eq K (L d)]; exact h₂) hq hd (hL d hd) hb hnc hc hc1 hcu
  constructor
  · intro h
    have first := (atDegree ((0+1)*n) (Nat.mul_pos (by decide) hn)).mp (congrFun h 0)
    simpa only [Nat.zero_add,one_mul] using first
  · intro h
    funext j
    apply (atDegree ((j+1)*n) (Nat.mul_pos (Nat.succ_pos j) hn)).mpr
    exact h.imp_right (fun k => k.imp (fun d => dvd_mul_of_dvd_right d _)
      (fun d => dvd_mul_of_dvd_right d _))

/-- Use the canonical Galois fields in the project's prime-base zeta series. -/
theorem prime_zeta_agreement {p : ℕ} [Fact p.Prime] (hp : p%12=7) {n : ℕ} (hn : 0<n)
    {b c : ZMod p} (hb : b≠0) (hnc : ¬∃ t : ZMod p, t^3=b) (hc : c≠0) (hc1 : c≠1)
    (hcu : ∃ l : ZMod p, l^3=c) :
    ExtensionAgreement.zetaSeries p n b c = ExtensionAgreement.zetaSeries p n (b^2) c ↔
      IsSquare c ∨ 2 ∣ n ∨ 3 ∣ n := by
  classical
  let L (d : ℕ) := GaloisField p d
  let (d : ℕ) : Fintype (L d) := Fintype.ofFinite _
  have card (d : ℕ) (hd : 0<d) : Fintype.card (L d)=(Fintype.card (ZMod p))^d := by
    exact (Nat.card_eq_fintype_card.symm.trans (GaloisField.card p d hd.ne')).trans
      (congrArg (· ^ d) (ZMod.card p).symm)
  exact zeta_agree_iff (K:=ZMod p) L (by rw [ZMod.ringChar_zmod_n]; omega)
    ((congrArg (· % 12) (ZMod.card p)).trans hp) card hb hnc hc hc1 hcu hn

section StandardPrime

open Secp256k1

/-- The concrete standard-prime inputs to the two agreement theorems. -/
theorem secp_parameters : p % 12 = 7 ∧ (7:F) ≠ 0 ∧ (¬ ∃ t : F, t^3=7) ∧ (7:F)^2=49 :=
  ⟨by decide,by decide,fun ⟨t,ht⟩ => seven_noncube t ht,by decide⟩

/-- The pair 7 and 49 in the standard-prime zeta series, stated using the
same power-of-the-base parameter as the general theorem. -/
theorem secp_zeta_agreement {n : ℕ} (hn : 0 < n) {c : F}
    (hc : c ≠ 0) (hc1 : c ≠ 1) (hcu : ∃ l : F, l^3=c) :
    ExtensionAgreement.zetaSeries p n 7 c = ExtensionAgreement.zetaSeries p n 49 c ↔
      IsSquare c ∨ 2 ∣ n ∨ 3 ∣ n := by
  obtain ⟨res,hb,hnc,square⟩ := secp_parameters
  have H := prime_zeta_agreement res hn hb hnc hc hc1 hcu
  exact (congrArg (fun x : F => ExtensionAgreement.zetaSeries p n 7 c =
    ExtensionAgreement.zetaSeries p n x c ↔ IsSquare c ∨ 2 ∣ n ∨ 3 ∣ n) square).mp H

end StandardPrime

end TraceCriterion.CubicTwistTraces
