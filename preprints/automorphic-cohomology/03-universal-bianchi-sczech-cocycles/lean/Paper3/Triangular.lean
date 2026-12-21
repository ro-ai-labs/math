import Paper3.Symbol

/-! The cocycle law when a lower-left entry vanishes. Single-point
fibres give all unit scalings. Cancellation in a product of two
nontriangular matrices reduces to the triangular law via inversion. -/
namespace Paper3.Kernel
open scoped ComplexConjugate Classical
noncomputable section

variable {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]

private lemma unit_data (k : Kernel R E) (u v : R) (hu : u*v = 1) :
    u ≠ 0 ∧ k.ι u * k.ι v = 1 := by
  have he : k.ι u * k.ι v = 1 := by rw [← map_mul,hu,map_one]
  refine ⟨fun h => ?_,he⟩
  simp [h] at he

private lemma unit_fib (k : Kernel R E) (u v : R) (hu : u*v = 1) (x : E) :
    k.fib u x = {v • x} := by
  ext t
  rw [k.mem_fib _ (unit_data k u v hu).1,Finset.mem_singleton]
  constructor
  · intro ht
    rw [← ht,← mul_smul,mul_comm v,hu,one_smul]
  · rintro rfl
    rw [← mul_smul,hu,one_smul]

private lemma unit_z (k : Kernel R E) (u v : R) (hu : u*v = 1) (x : E) :
    k.Z (v • x) = k.ι u * k.Z x := by
  have hz := k.ztrace u (unit_data k u v hu).1 x
  rwa [unit_fib k u v hu,Finset.sum_singleton] at hz

private lemma unit_k (k : Kernel R E) (u b v : R) (hu : u*v = 1) (q : ℂ) (x y : E) :
    k.K q (u • x) (b • x + v • y) = k.K (k.ι u ^ 2 * q) x y := by
  obtain ⟨hu₀,he⟩ := unit_data k u v hu
  have hv : v*u = 1 := by rwa [mul_comm]
  have hv₀ := (unit_data k v u hv).1
  have hn := k.card v hv₀ x
  rw [unit_fib k v u hv,Finset.card_singleton,Nat.cast_one] at hn
  have hbar : conj (k.ι u) = k.ι v := by
    apply mul_left_cancel₀ (k.nz u hu₀)
    rw [he]
    simpa [unit_fib k u v hu] using (k.card u hu₀ x).symm
  have hf : k.F (u • x) = k.ι v ^ 2 * k.F x := by
    have hh := k.ftrace v hv₀ x
    rw [unit_fib k v u hv,Finset.sum_singleton] at hh
    rw [hh,show k.ι v / conj (k.ι v) = k.ι v ^ 2 by
      rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_left hn.symm,sq]]
  have hx := k.xtrace u hu₀ y
  rw [unit_fib k u v hu,Finset.sum_singleton] at hx
  have hs : u • x = 0 ↔ x = 0 := by
    constructor
    · intro h
      simpa only [← mul_smul,hv,one_smul,smul_zero] using congrArg (v • ·) h
    · rintro rfl
      exact smul_zero _
  rw [K,K,hf,map_mul,map_pow,hbar]
  by_cases h : x = 0
  · simp only [delta,h,ite_true,smul_zero,zero_add,hx]
    ring
  · simp only [delta,hs,h,ite_false]
    ring

private lemma unit_prod_ne (u v c : R) (hu : u*v = 1) (hc : c ≠ 0) : u*c ≠ 0 := by
  intro he
  apply hc
  rw [← one_mul c,← hu,mul_comm u v,mul_assoc,he,mul_zero]

private lemma left_h (k : Kernel R E) (u b v a c : R) (hu : u*v = 1) (hc : c ≠ 0)
    (x y : E) :
    k.H (u*a+b*c) (v*c) x y = k.H a c (u • x) (b • x + v • y) := by
  have hv : v*u = 1 := by rwa [mul_comm]
  have hw := unit_prod_ne v u c hv hc
  have he : k.fib (v*c) x = k.fib c (u • x) := by
    ext t
    rw [k.mem_fib _ hw,k.mem_fib _ hc,mul_smul]
    constructor
    · intro ht
      rw [← ht,← mul_smul,hu,one_smul]
    · intro ht
      rw [ht,← mul_smul,hv,one_smul]
  rw [H,H,he,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hct := (k.mem_fib _ hc _ _).mp ht
  have hh : (u*a+b*c) • t + y = u • (a • t + (b • x + v • y)) := by
    rw [add_smul,mul_smul,mul_smul,hct]
    calc
      _ = u • (a • t + b • x) + (u*v) • y := by rw [hu,one_smul]; module
      _ = _ := by module
  rw [hh,unit_z k v u hv,map_mul]
  have hi := k.nz v (unit_data k v u hv).1
  field_simp

private lemma right_h (k : Kernel R E) (a c u v : R) (hu : u*v = 1) (hc : c ≠ 0)
    (x y : E) : k.H (a*u) (c*u) x y = k.H a c x y := by
  have hv : v*u = 1 := by rwa [mul_comm]
  have hw : c*u ≠ 0 := by rw [mul_comm]; exact unit_prod_ne u v c hu hc
  rw [H,H,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_bij' (fun t _ => u • t) (fun s _ => v • s) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [k.mem_fib _ hc,← mul_smul]
    exact (k.mem_fib _ hw _ _).mp ht
  · intro s hs
    rw [k.mem_fib _ hw,mul_smul,← mul_smul u v,hu,one_smul]
    exact (k.mem_fib _ hc _ _).mp hs
  · intro t _
    rw [← mul_smul,hv,one_smul]
  · intro s _
    rw [← mul_smul,hu,one_smul]
  · intro t _
    have hz := unit_z k u v hu (u • t)
    rw [← mul_smul,hv,one_smul] at hz
    rw [map_mul,hz,mul_smul]
    have hi := k.nz u (unit_data k u v hu).1
    field_simp

/-- Multiplication by a triangular matrix on the left. -/
private lemma left_phi (k : Kernel R E) (u b v a B c d : R) (hu : u*v = 1)
    (hq : a*d-B*c = 1) (x y : E) :
    k.phi (u*a+b*c) (u*B+b*d) (v*c) (v*d) x y =
      k.phi u b 0 v x y + k.phi a B c d (u • x) (b • x + v • y) := by
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero,add_zero,phi,ite_true,map_mul,map_add,unit_k k u b v hu]
    have he : k.ι a * k.ι d = 1 :=
      (unit_data k a d (by simpa using hq)).2
    rw [show (k.ι u*k.ι a)*(k.ι u*k.ι B+k.ι b*k.ι d) =
      k.ι u*k.ι b+k.ι u^2*(k.ι a*k.ι B) by linear_combination k.ι u*k.ι b*he,k.K_add]
    abel
  have hv : v*u = 1 := by rwa [mul_comm]
  have hw := unit_prod_ne v u c hv hc
  have h₁ : k.ι (u*a+b*c) / k.ι (v*c) =
      k.ι u*k.ι b + k.ι u^2*(k.ι a/k.ι c) := by
    have hi := k.nz c hc
    rw [map_add,map_mul,map_mul,map_mul,mul_comm (k.ι v),div_mul_eq_div_div,
      div_eq_mul_inv _ (k.ι v),inv_eq_of_mul_eq_one_left (unit_data k u v hu).2]
    field_simp
    ring
  have h₂ : k.ι (v*d) / k.ι (v*c) = k.ι d / k.ι c := by
    rw [map_mul,map_mul,mul_div_mul_left _ _ (k.nz v (unit_data k v u hv).1)]
  have hx : (u*a+b*c) • x + (v*c) • y = a • (u • x) + c • (b • x + v • y) := by module
  have hy : (u*B+b*d) • x + (v*d) • y = B • (u • x) + d • (b • x + v • y) := by module
  rw [phi,ite_eq_right hw,phi,ite_eq_left rfl,phi,ite_eq_right hc,
    left_h k u b v a c hu hc,h₁,h₂,k.K_add,unit_k k u b v hu,hx,hy]
  abel

/-- Multiplication by a triangular matrix on the right. -/
private lemma right_phi (k : Kernel R E) (a b c d u w v : R) (hu : u*v = 1)
    (hc : c ≠ 0) (x y : E) :
    k.phi (a*u) (a*w+b*v) (c*u) (c*w+d*v) x y =
      k.phi a b c d x y + k.phi u w 0 v (a • x + c • y) (b • x + d • y) := by
  have hw : c*u ≠ 0 := by rw [mul_comm]; exact unit_prod_ne u v c hu hc
  have hi := k.nz u (unit_data k u v hu).1
  have h₁ : k.ι (a*u) / k.ι (c*u) = k.ι a / k.ι c := by
    rw [map_mul,map_mul,mul_div_mul_right _ _ hi]
  have h₂ : k.ι u^2*(k.ι (c*w+d*v)/k.ι (c*u)) = k.ι d/k.ι c + k.ι u*k.ι w := by
    have hj := k.nz c hc
    have he := (unit_data k u v hu).2
    rw [map_add,map_mul,map_mul,map_mul]
    field_simp
    linear_combination k.ι d*he
  have hx : (a*u) • x + (c*u) • y = u • (a • x + c • y) := by module
  have hy : (a*w+b*v) • x + (c*w+d*v) • y =
      w • (a • x + c • y) + v • (b • x + d • y) := by module
  rw [phi,ite_eq_right hw,phi,ite_eq_right hc,phi,ite_eq_left rfl,
    right_h k a c u v hu hc,h₁,hx,hy,unit_k k u w v hu,h₂,k.K_add]
  abel

/-- The two sums for a matrix and its inverse are negatives. The
substitution is injective by the determinant and hence bijective
because the fibres of c and −c have equal cardinalities. -/
private lemma inv_h (k : Kernel R E) (a b c d : R) (hp : a*d-b*c = 1)
    (hc : c ≠ 0) (x y : E) :
    k.H d (-c) (a • x + c • y) (b • x + d • y) = -k.H a c x y := by
  let T := k.fib c x
  let S := k.fib (-c) (a • x + c • y)
  let i (t : E) := -(a • t + y)
  have hn := neg_ne_zero.mpr hc
  have hm : Set.MapsTo i (T : Set E) (S : Set E) := by
    intro t ht
    have he := (k.mem_fib _ hc _ _).mp ht
    change i t ∈ k.fib (-c) _
    rw [k.mem_fib _ hn,← he]
    dsimp only [i]
    module
  have hi (t : E) (ht : t ∈ T) : d • i t + (b • x + d • y) = -t := by
    have he := (k.mem_fib _ hc _ _).mp ht
    calc
      _ = -((a*d-b*c) • t) := by rw [← he]; dsimp only [i]; module
      _ = _ := by rw [hp,one_smul]
  have hinj : Set.InjOn i (T : Set E) := by
    intro t ht s hs he
    apply neg_injective
    rw [← hi t ht,← hi s hs,he]
  have he : T.card = S.card := by
    apply Nat.cast_injective (R := ℂ)
    simp only [T,S,k.card _ hc,k.card _ hn,map_neg,neg_mul_neg]
  have hs : (∑ t ∈ T, k.Z t * k.Z (a • t + y)) =
      ∑ s ∈ S, k.Z s * k.Z (d • s + (b • x + d • y)) := by
    refine Finset.sum_nbij i (fun _ ht => hm ht) hinj
      (Finset.surjOn_of_injOn_of_card_le i hm hinj he.ge) ?_
    intro t ht
    rw [hi t ht]
    dsimp only [i]
    rw [k.zneg,k.zneg,neg_mul_neg,mul_comm]
  rw [H,H,hs,map_neg,div_neg,neg_mul]

private lemma inverse_rows (a b c d : R) (hp : a*d-b*c = 1) (x y : E) :
    d • (a • x + c • y) + (-c) • (b • x + d • y) = x ∧
    (-b) • (a • x + c • y) + a • (b • x + d • y) = y := by
  constructor
  · calc
      _ = (a*d-b*c) • x := by module
      _ = _ := by rw [hp,one_smul]
  · calc
      _ = (a*d-b*c) • y := by module
      _ = _ := by rw [hp,one_smul]

private lemma inv_phi (k : Kernel R E) (a b c d : R) (hp : a*d-b*c = 1)
    (hc : c ≠ 0) (x y : E) :
    k.phi d (-b) (-c) a (a • x + c • y) (b • x + d • y) = -k.phi a b c d x y := by
  obtain ⟨hx,hy⟩ := inverse_rows a b c d hp x y
  have hk (q : ℂ) (z w : E) : k.K (-q) z w = -k.K q z w := by
    rw [K,K,map_neg]
    ring
  rw [phi,ite_eq_right (neg_ne_zero.mpr hc),phi,ite_eq_right hc,
    inv_h k a b c d hp hc,hx,hy,map_neg,div_neg,div_neg,hk,hk]
  abel

/-- All cases with a zero lower-left entry. If only the product is
triangular, factor the second matrix through the inverse of the first. -/
theorem degenerate (k : Kernel R E) (a b c d e f g h : R)
    (hp : a*d-b*c=1) (hq : e*h-f*g=1) (hd : c = 0 ∨ g = 0 ∨ c*e+d*g = 0)
    (x y : E) :
    k.phi (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) x y =
      k.phi a b c d x y + k.phi e f g h (a • x + c • y) (b • x + d • y) := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul,zero_add,zero_smul,add_zero]
    exact left_phi k a b d e f g h (by simpa using hp) hq x y
  by_cases hg : g = 0
  · subst g
    simp only [mul_zero,add_zero]
    exact right_phi k a b c d e f h (by simpa using hq) hc x y
  have hC := (hd.resolve_left hc).resolve_left hg
  let A := a*e+b*g
  let B := a*f+b*h
  let D := c*f+d*h
  have hu : A*D = 1 := by
    dsimp only [A,D]
    linear_combination (e*h-f*g)*hp + hq + (a*f+b*h)*hC
  have he : d*A = e := by dsimp only [A]; linear_combination e*hp + b*hC
  have hf : d*B + -b*D = f := by dsimp only [B,D]; linear_combination f*hp
  have hg' : -c*A = g := by dsimp only [A]; linear_combination g*hp - a*hC
  have hh : -c*B + a*D = h := by dsimp only [B,D]; linear_combination h*hp
  obtain ⟨hx,hy⟩ := inverse_rows a b c d hp x y
  have hi := right_phi k d (-b) (-c) a A B D hu (neg_ne_zero.mpr hc)
    (a • x + c • y) (b • x + d • y)
  rw [he,hf,hg',hh,hx,hy,inv_phi k a b c d hp hc] at hi
  rw [hi,hC,add_neg_cancel_left]

end
end Paper3.Kernel
