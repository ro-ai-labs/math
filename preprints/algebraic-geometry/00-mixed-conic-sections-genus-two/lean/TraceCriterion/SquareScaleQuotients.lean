import TraceCriterion.OrdinaryTraceMultiplicity
import TraceCriterion.CubicTwistTraces

/-! Finite character sums for the two elliptic quotients of a square scale.
All sums include the corrections at zero, infinity and the Cayley pole. -/
namespace TraceCriterion.SquareScaleQuotients

open Finset MarkedScales OrdinaryTraceMultiplicity
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def sextic (a z : K) := z^6 + a*z^3 + 1
private def cubic (a v : K) := (2-a)*v^3 + (30+3*a)*v^2 + (30-3*a)*v + (2+a)

private theorem cube_trace (h₂ : ringChar K ≠ 2) {b r : K} (hb : b ≠ 0)
    (hn : ¬∃ x : K, x^3=b) (hr : r ≠ 0) (hc : r^6 ≠ 1) :
    sexticTrace 1 (r^6) + 2*sexticTrace b (r^6) = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨k, hk⟩ : Units.mk0 b hb ∈ Submonoid.powers g := by
    rw [mem_powers_iff_mem_zpowers]; exact hg _
  change g^k = Units.mk0 b hb at hk
  have ge : (g:K)^k = b := by rw [←Units.val_pow_eq_pow_val, hk]; rfl
  let c := r^6
  have H := CubicTwistTraces.three_traces h₂ (pow_ne_zero 6 hr) hc g hg 1
  simp only [Units.val_one, mul_one, Units.val_pow_eq_pow_val] at H
  have pair := CubicTwistTraces.square_base h₂ g.ne_zero (pow_ne_zero 6 hr)
    (show (r^2)^3 = r^6 by ring)
  have ch : quadraticChar K (r^6) = 1 := by
    rw [show r^6=(r^3)^2 by ring, quadraticChar_sq_one' (pow_ne_zero 3 hr)]
  rw [ch,one_mul] at pair
  have decomp : b = ((g:K)^(k/3))^3*(g:K)^(k%3) := by
    rw [←ge, ←pow_mul, ←pow_add]; congr 1; omega
  have rem : k%3 ≠ 0 := by
    intro e
    exact hn ⟨(g:K)^(k/3), by simpa [e] using decomp.symm⟩
  have eq : sexticTrace b c = sexticTrace ((g:K)^(k%3)) c := by
    rw [decomp]
    simp only [sexticTrace,FixedScaleTransfer.points_mul_cube h₂ _ _ (pow_ne_zero _ g.ne_zero)]
  change sexticTrace b (r^6) = _ at eq
  rcases (show k%3=1 ∨ k%3=2 by omega) with e | e
  · simp only [e,pow_one,c] at eq
    linarith
  · simp only [e,c] at eq
    linarith

private theorem normalized_trace (h₂ : ringChar K ≠ 2) {r : K} (hr : r ≠ 0) :
    sexticTrace 1 (r^6) = -1 - ∑ z : K, quadraticChar K (sextic (r^3+(r⁻¹)^3) z) := by
  let a := r^3+(r⁻¹)^3
  have term (x : K) : sextic a (r*x) = (1+x^3)*(1+r^6*x^3) := by
    dsimp [sextic,a]; field_simp; ring
  have reindex := Equiv.sum_comp (Equiv.mulLeft₀ r hr) (fun z : K => quadraticChar K (sextic a z))
  change (∑ x : K, quadraticChar K (sextic a (r*x))) = _ at reindex
  simp_rw [term] at reindex
  have ch : quadraticChar K (r^6) = 1 := by
    rw [show r^6=(r^3)^2 by ring, quadraticChar_sq_one' (pow_ne_zero 3 hr)]
  simp only [sexticTrace,sexticPoints,fiberSize,quadraticChar_card_sqrts h₂,ch,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [reindex]
  dsimp only [a]; ring

/-- Move the reciprocal involution to x ↦ -x. At its pole x=1 the finite
field permutation takes the value -1, producing the infinity correction. -/
private theorem cayley (a : K) (h₂ : (2:K) ≠ 0) :
    (∑ z : K, quadraticChar K (sextic a z)) + 1 =
      (∑ x : K, quadraticChar K (cubic a (x^2))) + quadraticChar K (2-a) := by
  let e := (Equiv.neg K).trans <| (Equiv.addRight (1:K)).trans <|
    (Equiv.inv K).trans <| (Equiv.mulLeft₀ 2 h₂).trans (Equiv.addRight (-1:K))
  let χ := quadraticChar K
  have eq (x : K) : χ (sextic a (e x)) = χ (cubic a (x^2)) +
      (if x=1 then χ (2-a)-1 else 0) := by
    change χ (sextic a (2*(-x+1)⁻¹ + -1)) = _
    by_cases h : x=1
    · subst x
      have u : sextic a (-1) = 2-a := by unfold sextic; ring
      have v : cubic a (1^2) = ((2:K)^3)^2 := by unfold cubic; ring
      simp only [neg_add_cancel,inv_zero,mul_zero,zero_add,u,v,ite_true]
      rw [show χ (((2:K)^3)^2) = 1 from quadraticChar_sq_one' (pow_ne_zero _ h₂)]
      ring
    · have hden : -x+1 ≠ 0 := by intro hh; apply h; linear_combination -hh
      have id : ((-x+1)^3)^2 * sextic a (2*(-x+1)⁻¹ + -1) = cubic a (x^2) := by
        unfold sextic cubic; field_simp; ring
      rw [ite_eq_right h,add_zero,←id,map_mul,show χ (((-x+1)^3)^2) = 1 from
        quadraticChar_sq_one' (pow_ne_zero _ hden),one_mul]
  rw [←Equiv.sum_comp e (fun z : K => χ (sextic a z))]
  simp_rw [eq]
  rw [sum_add_distrib]
  simp [χ]; ring

private theorem split_sum (a : K) (h₂ : ringChar K ≠ 2) :
    (∑ x : K, quadraticChar K (cubic a (x^2))) + quadraticChar K (2-a) =
      (∑ z : K, quadraticChar K (cubic a z)) + ∑ z : K, quadraticChar K (cubic (-a) z) := by
  let χ := quadraticChar K
  let f (z : K) := χ (cubic a z)
  have squares : (∑ x : K, f (x^2)) = ∑ z : K, (χ z + 1) * f z := by
    rw [← Fintype.sum_fiberwise' (fun x : K => x^2) f]
    apply sum_congr rfl
    intro z _
    rw [sum_const,card_univ,nsmul_eq_mul]; congr 1
    simpa only [Set.toFinset_ofPred,Fintype.card_subtype] using quadraticChar_card_sqrts h₂ z
  have reciprocal (z : K) : χ z * f z = χ (cubic (-a) z⁻¹) - (if z=0 then χ (2-a) else 0) := by
    by_cases hz : z=0
    · subst z; simp [χ,cubic,sub_eq_add_neg]
    · have id : z*cubic a z = (z^2)^2*cubic (-a) z⁻¹ := by unfold cubic; field_simp; ring
      rw [ite_eq_right hz,sub_zero]
      dsimp only [f]
      rw [←map_mul,id,map_mul,show χ ((z^2)^2)=1 from quadraticChar_sq_one' (pow_ne_zero _ hz),one_mul]
  have perm := Equiv.sum_comp (Equiv.inv K) (fun z : K => χ (cubic (-a) z))
  change (∑ z : K, χ (cubic (-a) z⁻¹)) = _ at perm
  change (∑ x : K, f (x^2)) + _ = _
  rw [squares]
  simp_rw [add_mul,one_mul,reciprocal]
  rw [sum_add_distrib,sum_sub_distrib,perm]
  simp [χ,f]
  ring

private theorem quotient_sum (a : K) (ha : a ≠ 2) (h₂ : (2:K) ≠ 0) :
    (∑ u : K, quadraticChar K (cubic a u)) = ∑ x : K, quadraticChar K (quotientRhs a x) := by
  have h₄ : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ h₂
  have h₈ : (8:K) ≠ 0 := by rw [show (8:K)=2^3 by ring]; exact pow_ne_zero _ h₂
  let e := (Equiv.neg K).trans <| (Equiv.addRight (1:K)).trans (Equiv.mulLeft₀ ((a-2)/4) (div_ne_zero (sub_ne_zero.mpr ha) h₄))
  rw [← Equiv.sum_comp e (fun x : K => quadraticChar K (quotientRhs a x))]
  apply sum_congr rfl
  intro u _
  change _ = quadraticChar K (quotientRhs a (((a-2)/4)*(-u+1)))
  have eq : quotientRhs a (((a-2)/4)*(-u+1)) = ((a-2)/8)^2*cubic a u := by
    unfold quotientRhs cubic; field_simp; ring
  rw [eq,map_mul,quadraticChar_sq_one' (div_ne_zero (sub_ne_zero.mpr ha) h₈),one_mul]

/-- The projective trace of the quotient with equation y² = quotientRhs a x. -/
noncomputable def quotientTrace (a : K) : ℤ :=
  -(∑ x : K, quadraticChar K (quotientRhs a x))

/-- The curve at base one splits at the level of point counts over the field itself. -/
theorem base_one_trace (hchar : ringChar K ≠ 2) (h₂ : (2:K) ≠ 0)
    {r : K} (hr : r ≠ 0) (hc : r^6 ≠ 1) :
    let a := r^3+(r⁻¹)^3
    sexticTrace 1 (r^6) = quotientTrace a + quotientTrace (-a) := by
  let a := r^3+(r⁻¹)^3
  have ha (sign : Bool) : (if sign then a else -a) ≠ 2 := by
    cases sign <;> intro eq <;> simp only [Bool.false_eq_true,ite_false,ite_true,a] at eq
    all_goals
      field_simp at eq
    · have sq : (r^3+1)^2=0 := by linear_combination -eq
      have val := sq_eq_zero_iff.mp sq
      apply hc
      rw [show r^6=(r^3)^2 by ring,show r^3 = -1 by linear_combination val]; ring
    · have sq : (r^3-1)^2=0 := by linear_combination eq
      have val := sq_eq_zero_iff.mp sq
      apply hc
      rw [show r^6=(r^3)^2 by ring,sub_eq_zero.mp val]; ring
  have move := cayley a h₂
  rw [split_sum a hchar, quotient_sum a (ha true) h₂, quotient_sum (-a) (ha false) h₂] at move
  rw [normalized_trace hchar hr]
  change -1 - (∑ z : K, quadraticChar K (sextic a z)) = quotientTrace a + quotientTrace (-a)
  unfold quotientTrace
  linarith

/-- At every smooth sixth-power scale and noncube base, the actual
genus-two ground trace is minus the mean of the two elliptic traces. -/
theorem twice_ground_trace (hchar : ringChar K ≠ 2) (h₂ : (2:K) ≠ 0)
    {r b : K} (hr : r ≠ 0) (hc : r^6 ≠ 1) (hb : b ≠ 0) (hn : ¬∃ x : K, x^3=b) :
    let a := r^3+(r⁻¹)^3
    2*sexticTrace b (r^6) =
      (∑ x : K, quadraticChar K (quotientRhs a x)) + ∑ x : K, quadraticChar K (quotientRhs (-a) x) := by
  have twist := cube_trace hchar hb hn hr hc
  rw [base_one_trace hchar h₂ hr hc] at twist
  dsimp only [quotientTrace] at twist ⊢
  linarith

omit [DecidableEq K] in
/-- Over any finite extension the two quotient traces enter with the same coefficient.
The coefficient changes precisely when the original noncube acquires a cube root. -/
theorem extension_trace (L : Type*) [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    {n : ℕ} (hL : Fintype.card L = (Fintype.card K)^n) (hq : Fintype.card K % 3 = 1)
    (hchar : ringChar L ≠ 2) (h₂ : (2:L) ≠ 0) {b r : K} (hb : b ≠ 0)
    (hnc : ¬∃ x : K, x^3=b) (hr : r ≠ 0) (hc : r^6 ≠ 1) :
    let ι := algebraMap K L
    let a := ι (r^3+(r⁻¹)^3)
    2 * sexticTrace (ι b) (ι (r^6)) =
      (if 3 ∣ n then 2 else -1) * (quotientTrace a + quotientTrace (-a)) := by
  dsimp only
  let ι := algebraMap K L
  have hrL := (map_ne_zero ι).mpr hr
  have hbL := (map_ne_zero ι).mpr hb
  have hcL : (ι r)^6 ≠ 1 := by rw [←map_pow,←map_one ι]; exact fun e => hc (ι.injective e)
  have roots := CubicTwistTraces.acquires_root L (e:=3) (k:=Fintype.card K/3) (by omega) hL hb hnc
  change 2*sexticTrace (ι b) (ι (r^6)) = _
  simp only [map_add, map_pow, map_inv₀]
  by_cases hd : 3 ∣ n
  · obtain ⟨t,ht⟩ := roots.mpr hd
    have ht0 : t ≠ 0 := by rintro rfl; exact hbL (by simpa using ht.symm)
    have same := FixedScaleTransfer.points_mul_cube hchar (1:L) ((ι r)^6) ht0
    rw [mul_one,ht] at same
    have tr : sexticTrace (ι b) ((ι r)^6) = sexticTrace 1 ((ι r)^6) := by
      exact congrArg (fun m => (Fintype.card L:ℤ)+1-m) same
    rw [ite_eq_left hd, tr, base_one_trace hchar h₂ hrL hcL]
  · have tr := twice_ground_trace hchar h₂ hrL hcL hbL (fun e => hd (roots.mp e))
    rw [ite_eq_right hd,neg_one_mul]
    simpa only [quotientTrace, neg_add, neg_neg] using tr

/-- At fixed sixth-power scale, passing from a noncube base to any nonzero
cube multiplies the ground trace by -2. -/
theorem cube_base_ground_trace (hchar : ringChar K ≠ 2) {b r t : K} (hb : b ≠ 0)
    (hbn : ¬∃ x : K, x^3=b) (hr : r ≠ 0) (hc : r^6 ≠ 1) (ht : t ≠ 0) :
    sexticTrace (t^3) (r^6) = -2 * sexticTrace b (r^6) := by
  have move := FixedScaleTransfer.points_mul_cube hchar 1 (r^6) ht
  rw [mul_one] at move
  have same : sexticTrace (t^3) (r^6) = sexticTrace 1 (r^6) := by
    simp only [sexticTrace,move]
  linarith only [same,cube_trace hchar hb hbn hr hc]

omit [DecidableEq K] in
/-- The noncube choice of base does not affect the trace at any extension degree
for a smooth sixth-power scale. -/
theorem noncube_base_trace_eq (L : Type*) [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    {n : ℕ} (hL : Fintype.card L = (Fintype.card K)^n) (hq : Fintype.card K % 3 = 1)
    (hchar : ringChar L ≠ 2) (h₂ : (2:L) ≠ 0) {b d r : K} (hb : b ≠ 0) (hd : d ≠ 0)
    (hbn : ¬∃ x : K, x^3=b) (hdn : ¬∃ x : K, x^3=d) (hr : r ≠ 0) (hc : r^6 ≠ 1) :
    let ι := algebraMap K L
    sexticTrace (ι b) (ι (r^6)) = sexticTrace (ι d) (ι (r^6)) := by
  dsimp only
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    ((extension_trace L hL hq hchar h₂ hb hbn hr hc).trans
      (extension_trace L hL hq hchar h₂ hd hdn hr hc).symm)

end TraceCriterion.SquareScaleQuotients
