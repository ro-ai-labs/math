import Paper3.Kernel

/-! The third distribution relation follows from the first two and the addition
formula. In particular no nontrivial unit, and no restriction on x, is needed. -/
namespace Paper3
open scoped ComplexConjugate Classical
noncomputable section

variable {E : Type} [AddCommGroup E] (m : E →+ E) (s : E → Finset E)
  (mem : ∀ x t, t ∈ s x ↔ m t = x)

include mem in
private theorem shift_sum (f : E → ℂ) (x y t : E) (ht : t ∈ s x) :
    ∑ u ∈ s y, f (t + u) = ∑ r ∈ s (x+y), f r := by
  replace ht := (mem x t).mp ht
  refine Finset.sum_bij' (fun u _ => t+u) (fun r _ => r-t) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    rw [mem,map_add,ht,(mem y u).mp hu]
  · intro r hr
    rw [mem,map_sub,ht,(mem _ r).mp hr,add_sub_cancel_left]
  · intro u _
    abel
  · intro r _
    abel

include mem in
private theorem pair_sum (f g : E → ℂ) (x y : E) :
    (∑ t ∈ s x, ∑ u ∈ s y, f t * g (t+u)) =
      (∑ t ∈ s x, f t) * (∑ r ∈ s (x+y), g r) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.mul_sum,shift_sum m s mem g x y t ht]

include mem in
private theorem trace_delta (x : E) : ∑ t ∈ s x, delta t = delta x := by
  by_cases hx : x = 0
  · subst x
    rw [Finset.sum_eq_single_of_mem 0 ((mem 0 0).mpr (map_zero m))]
    exact fun t _ h => by simp [delta,h]
  rw [delta,ite_eq_right hx]
  refine Finset.sum_eq_zero fun t ht => ?_
  have h : t ≠ 0 := fun he => hx (by simpa [he] using ((mem x t).mp ht).symm)
  simp [delta,h]

include mem in
theorem trace_F (c : ℂ) (hc : c ≠ 0)
    (card : ∀ x, ((s x).card : ℂ) = c * conj c)
    (Z X F : E → ℂ)
    (hz : ∀ x, (∑ t ∈ s x, Z t) = c * Z x)
    (hx : ∀ x, (∑ t ∈ s x, X t) = c ^ 2 * X x)
    (add : ∀ t u, (Z t + Z u) * Z (t+u) - Z t * Z u =
      F t + F u + F (t+u) + delta t * X u + delta u * X t + delta (t+u) * X t)
    (x : E) : (∑ t ∈ s x, F t) = c / conj c * F x := by
  let D (z : E) := c * conj c * (∑ t ∈ s z, F t) - c^2 * F z
  have rel (z y : E) : D z + D y + D (z+y) = 0 := by
    have e := Finset.sum_congr (rfl : s z = _) fun t _ =>
      Finset.sum_congr (rfl : s y = _) fun u _ => add t u
    have q : (∑ t ∈ s z, ∑ u ∈ s y, Z u * Z (t+u)) =
        (∑ u ∈ s y, Z u) * (∑ r ∈ s (z+y), Z r) := by
      rw [Finset.sum_comm]
      simpa only [add_comm y z,add_comm _ ( _ : E)] using pair_sum m s mem Z Z y z
    have r : (∑ t ∈ s z, ∑ u ∈ s y, F (t+u)) =
        ((s z).card : ℂ) * ∑ w ∈ s (z+y), F w := by
      simpa using pair_sum m s mem (fun _ => 1) F z y
    have p : (∑ t ∈ s z, ∑ u ∈ s y, delta (t+u) * X t) =
        (∑ t ∈ s z, X t) * (∑ w ∈ s (z+y), delta w) := by
      simpa only [mul_comm] using pair_sum m s mem X delta z y
    simp only [add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      pair_sum m s mem Z Z,q,r,p] at e
    simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul,
      trace_delta m s mem,card,hz,hx] at e
    dsimp only [D]
    linear_combination c^2 * add z y - e
  have hd : D x = 0 := by
    have e := rel x 0
    have e' := rel 0 0
    simp only [add_zero] at e e'
    linear_combination e / 2 - e' / 6
  have hn : conj c ≠ 0 := by simpa using hc
  apply mul_left_cancel₀ (mul_ne_zero hc hn)
  rw [← mul_assoc (c*conj c),mul_assoc c (conj c) (c/conj c),mul_div_cancel₀ _ hn,← sq]
  exact sub_eq_zero.mp hd

end
end Paper3
