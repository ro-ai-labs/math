import Paper3.Kernel

/-! A common finite sum when all three lower-left entries are nonzero.
The changes of variables are invertible on the given module, so there
is no coprimality assumption between the three multipliers. -/
namespace Paper3.Kernel
open scoped ComplexConjugate Classical
noncomputable section

variable {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]

private lemma row_iff (a b c d : R) (hp : a*d-b*c = 1) (x y u v : E) :
    a • x + c • y = a • u + c • v ∧ b • x + d • y = b • u + d • v ↔ x = u ∧ y = v := by
  have inv₁ (x y : E) : d • (a • x + c • y) - c • (b • x + d • y) = x := by
    calc
      _ = (a*d-b*c) • x := by module
      _ = _ := by rw [hp,one_smul]
  have inv₂ (x y : E) : a • (b • x + d • y) - b • (a • x + c • y) = y := by
    calc
      _ = (a*d-b*c) • y := by module
      _ = _ := by rw [hp,one_smul]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by rw [← inv₁ x y,h₁,h₂,inv₁],by rw [← inv₂ x y,h₁,h₂,inv₂]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

private lemma first_row (a b c d e g : R) (hp : a*d-b*c = 1) (x y t s : E) :
    let A := a*e+b*g
    let C := c*e+d*g
    (c*C) • t = x ∧ g • s = (A*c) • t + y ↔
      (g*c) • (t+s) = a • x + c • y ∧
        C • s = (e*c) • (t+s) + (b • x + d • y) := by
  intro A C
  have h₁ : a • ((c*C) • t) + c • (g • s - (A*c) • t) = (g*c) • (t+s) := by
    calc
      _ = ((a*d-b*c)*(g*c)) • t + (g*c) • s := by dsimp only [A,C]; module
      _ = _ := by rw [hp,one_mul,smul_add]
  have h₂ : b • ((c*C) • t) + d • (g • s - (A*c) • t) =
      C • s - (e*c) • (t+s) := by
    calc
      _ = (d*g) • s - ((a*d-b*c)*(e*c)) • t := by dsimp only [A,C]; module
      _ = _ := by rw [hp,one_mul]; dsimp only [C]; module
  conv_rhs => rhs; rw [← sub_eq_iff_eq_add']
  rw [← sub_eq_iff_eq_add',← h₁,← h₂,row_iff a b c d hp]

private lemma last_row (c d e f g h : R) (hq : e*h-f*g = 1) (x y r s : E) :
    let C := c*e+d*g
    let D := c*f+d*h
    (g*c) • r = x ∧ C • s = (e*c) • r + y ↔
      (g*C) • s = e • x + g • y ∧
        c • (r-s) = (D*g) • s + -(f • x + h • y) := by
  intro C D
  have h₁ : e • ((g*c) • r) + g • (C • s - (e*c) • r) = (g*C) • s := by module
  have h₂ : f • ((g*c) • r) + h • (C • s - (e*c) • r) =
      (D*g) • s - c • (r-s) := by
    calc
      _ = (D*g) • s - ((e*h-f*g)*c) • (r-s) := by dsimp only [C,D]; module
      _ = _ := by rw [hq,one_mul]
  conv_rhs => rhs; rw [← sub_eq_iff_eq_add']
  rw [← sub_eq_iff_eq_add',← neg_inj (a := c • _ - _),neg_sub,
    neg_neg,← h₁,← h₂,row_iff e f g h hq]

private lemma nonzero_mul (k : Kernel R E) {m n : R} (hm : m ≠ 0) (hn : n ≠ 0) :
    m*n ≠ 0 := by
  intro he
  exact mul_ne_zero (k.nz m hm) (k.nz n hn) (by rw [← map_mul,he,map_zero])

/-- The two rows of the triangular system prescribe successive fibres. -/
private def tri (k : Kernel R E) (m n a : R) (x y : E) (f : E → E → ℂ) : ℂ :=
  ∑ t ∈ k.fib m x, ∑ s ∈ k.fib n (a • t + y), f t s

private lemma tri_prod (k : Kernel R E) (m l n a : R)
    (hm : m ≠ 0) (hl : l ≠ 0) (hn : n ≠ 0) (x y : E) :
    tri k (m*l) n (a*l) x y (fun t s => k.Z t * k.Z s) =
      k.ι m * k.ι l * k.ι n * k.H a m x y := by
  have hml := nonzero_mul k hm hl
  have hproj (t : E) (ht : t ∈ k.fib (m*l) x) : l • t ∈ k.fib m x := by
    rw [k.mem_fib m hm,← mul_smul]
    exact (k.mem_fib _ hml x t).mp ht
  have hf (u : E) (hu : u ∈ k.fib m x) :
      (k.fib (m*l) x).filter (fun t => l • t = u) = k.fib l u := by
    ext t
    rw [Finset.mem_filter,k.mem_fib _ hml,k.mem_fib _ hl]
    refine and_iff_right_of_imp fun he => ?_
    rw [mul_smul,he]
    exact (k.mem_fib _ hm _ _).mp hu
  rw [tri,← Finset.sum_fiberwise_of_maps_to hproj,H,← mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [hf u hu]
  have hz (t : E) (ht : t ∈ k.fib l u) :
      (∑ s ∈ k.fib n ((a*l) • t+y), k.Z t * k.Z s) = k.Z t * (k.ι n * k.Z (a • u+y)) := by
    rw [mul_smul,(k.mem_fib _ hl _ _).mp ht,← Finset.mul_sum,k.ztrace n hn]
  rw [Finset.sum_congr rfl hz,← Finset.sum_mul,k.ztrace l hl]
  have hi := k.nz m hm
  field_simp

private lemma tri_cost (k : Kernel R E) (m n a : R)
    (hm : m ≠ 0) (hn : n ≠ 0) (x y : E) :
    tri k m n a x y (fun t s => k.F t + delta t * k.X s) =
      k.ι m * k.ι n * k.K (k.ι n / k.ι m) x y := by
  have hi := k.nz m hm
  have hj : conj (k.ι m) ≠ 0 := by simpa using hi
  have hd : (∑ t ∈ k.fib m x, delta t * (k.ι n ^ 2 * k.X (a • t + y))) =
      delta x * (k.ι n ^ 2 * k.X y) := by
    simp only [delta,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',k.mem_fib m hm,
      smul_zero,zero_add,eq_comm (a := (0:E))]
  simp only [tri,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,k.card n hn,
    ← Finset.mul_sum,k.xtrace n hn,hd,k.ftrace m hm,K,map_div₀]
  field_simp

/-- Hold t fixed and replace s by the sum t+s. -/
private lemma lift_first (k : Kernel R E) (a b c d e g : R) (hp : a*d-b*c = 1)
    (hg : g ≠ 0) (x y : E) (φ : E → E → ℂ) :
    let A := a*e+b*g
    let C := c*e+d*g
    tri k (c*C) g (A*c) x y (fun t s => φ t (t+s)) =
      tri k (c*C) g (a*C) x y φ := by
  intro A C
  have he : a*C = g + A*c := by
    dsimp only [A,C]
    linear_combination g*hp
  unfold tri
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_bij' (fun s _ => t+s) (fun r _ => r-t) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    rw [k.mem_fib _ hg] at hs ⊢
    rw [smul_add,hs,he,add_smul,add_assoc]
  · intro r hr
    rw [k.mem_fib _ hg] at hr ⊢
    rw [smul_sub,hr,he,add_smul]
    abel
  · intro s _
    exact add_sub_cancel_left t s
  · intro r _
    exact add_sub_cancel _ _

/-- The transformation (t,s) ↦ (t+s,s) gives the middle row. -/
private lemma lift_middle (k : Kernel R E) (a b c d e g : R) (hp : a*d-b*c = 1)
    (hc : c ≠ 0) (hg : g ≠ 0) (hC : c*e+d*g ≠ 0) (x y : E) (φ : E → E → ℂ) :
    let A := a*e+b*g
    let C := c*e+d*g
    tri k (c*C) g (A*c) x y (fun t s => φ (t+s) s) =
      tri k (g*c) C (e*c) (a • x + c • y) (b • x + d • y) φ := by
  intro A C
  have hC : C ≠ 0 := hC
  rw [tri,tri,Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1+p.2,p.2⟩) (fun p _ => ⟨p.1-p.2,p.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨t,s⟩ hs
    simp only [Finset.mem_sigma,k.mem_fib _ (nonzero_mul k hc hC),k.mem_fib _ hg,
      k.mem_fib _ (nonzero_mul k hg hc),k.mem_fib _ hC] at hs ⊢
    exact (first_row a b c d e g hp x y t s).mp hs
  · rintro ⟨r,s⟩ hs
    simp only [Finset.mem_sigma,k.mem_fib _ (nonzero_mul k hc hC),k.mem_fib _ hg,
      k.mem_fib _ (nonzero_mul k hg hc),k.mem_fib _ hC] at hs ⊢
    apply (first_row a b c d e g hp x y (r-s) s).mpr
    rwa [sub_add_cancel]
  · rintro ⟨t,s⟩ _
    simp
  · rintro ⟨r,s⟩ _
    simp

/-- The transformation (r,s) ↦ (s,r−s) gives the last row. -/
private lemma lift_last (k : Kernel R E) (c d e f g h : R) (hq : e*h-f*g = 1)
    (hc : c ≠ 0) (hg : g ≠ 0) (hC : c*e+d*g ≠ 0) (x y : E) (φ : E → E → ℂ) :
    let C := c*e+d*g
    let D := c*f+d*h
    tri k (g*c) C (e*c) x y (fun r s => φ s (r-s)) =
      tri k (g*C) c (D*g) (e • x + g • y) (-(f • x + h • y)) φ := by
  intro C D
  have hC : C ≠ 0 := hC
  rw [tri,tri,Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2,p.1-p.2⟩) (fun p _ => ⟨p.2+p.1,p.1⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r,s⟩ hs
    simp only [Finset.mem_sigma,k.mem_fib _ (nonzero_mul k hg hc),k.mem_fib _ hC,
      k.mem_fib _ (nonzero_mul k hg hC),k.mem_fib _ hc] at hs ⊢
    exact (last_row c d e f g h hq x y r s).mp hs
  · rintro ⟨s,t⟩ hs
    simp only [Finset.mem_sigma,k.mem_fib _ (nonzero_mul k hg hc),k.mem_fib _ hC,
      k.mem_fib _ (nonzero_mul k hg hC),k.mem_fib _ hc] at hs ⊢
    apply (last_row c d e f g h hq x y (t+s) s).mpr
    rwa [add_sub_cancel_right]
  · rintro ⟨r,s⟩ _
    simp
  · rintro ⟨s,t⟩ _
    simp

/-- Group each indicator with the F-value of the same argument. At
t+s = 0 the two possible arguments of X give the same value. -/
private lemma tri_addition (k : Kernel R E) (m n a : R) (x y : E) :
    tri k m n a x y (fun t s => k.Z t * k.Z (t+s)) +
    tri k m n a x y (fun t s => k.Z (t+s) * k.Z s) -
    tri k m n a x y (fun t s => k.Z t * k.Z s) =
    tri k m n a x y (fun t s => k.F t + delta t * k.X s) +
    tri k m n a x y (fun t s => k.F (t+s) + delta (t+s) * k.X s) +
    tri k m n a x y (fun t s => k.F s + delta s * k.X t) := by
  simp only [tri,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  have hd : delta (t+s) * k.X t = delta (t+s) * k.X s := by
    by_cases h : t+s=0
    · rw [eq_neg_of_add_eq_zero_left h,k.xneg]
    · simp [delta,h]
  have ha := k.addition t s
  rw [hd] at ha
  linear_combination ha

/-- The nondegenerate three-product identity. All six terms come from
one sum over ordered pairs, including points lying on the polar divisors. -/
theorem triple (k : Kernel R E) (a b c d e f g h : R)
    (hp : a*d-b*c=1) (hq : e*h-f*g=1) (hc : c ≠ 0) (hg : g ≠ 0) (hC : c*e+d*g ≠ 0)
    (x y : E) :
    let A := a*e+b*g
    let B := a*f+b*h
    let C := c*e+d*g
    let D := c*f+d*h
    k.H a c x y + k.H e g (a • x + c • y) (b • x + d • y) - k.H A C x y =
      k.K (k.ι g / (k.ι c * k.ι C)) x y +
      k.K (k.ι C / (k.ι c * k.ι g)) (a • x + c • y) (b • x + d • y) +
      k.K (k.ι c / (k.ι g * k.ι C)) (A • x + C • y) (B • x + D • y) := by
  intro A B C D
  have hC : C ≠ 0 := hC
  let x₁ := a • x + c • y
  let y₁ := b • x + d • y
  let Z (t s : E) := k.Z t * k.Z s
  let F (t s : E) := k.F t + delta t * k.X s
  have h₁ := lift_first k a b c d e g hp hg x y Z
  have h₂ := lift_middle k a b c d e g hp hc hg hC x y Z
  have h₃ := tri_prod k C c g A hC hc hg x y
  rw [mul_comm C c] at h₃
  have h₄ := lift_middle k a b c d e g hp hc hg hC x y F
  have h₅ := lift_middle k a b c d e g hp hc hg hC x y (fun r s => F s (r-s))
  simp only [add_sub_cancel_right] at h₅
  have h₆ := lift_last k c d e f g h hq hc hg hC x₁ y₁ F
  have hx : e • x₁ + g • y₁ = A • x + C • y := by dsimp only [x₁,y₁,A,C]; module
  have hy : f • x₁ + h • y₁ = B • x + D • y := by dsimp only [x₁,y₁,B,D]; module
  dsimp only at h₁ h₂ h₄ h₆
  rw [hx,hy] at h₆
  have hK (q : ℂ) (v w : E) : k.K q v (-w) = k.K q v w := by rw [K,K,k.xneg]
  have hs := tri_addition k (c*C) g (A*c) x y
  rw [h₁,h₂,h₃,h₄,h₅,h₆] at hs
  rw [tri_prod k c C g a hc hC hg,tri_prod k g c C e hg hc hC,
    tri_cost k _ _ _ (nonzero_mul k hc hC) hg,
    tri_cost k _ _ _ (nonzero_mul k hg hc) hC,
    tri_cost k _ _ _ (nonzero_mul k hg hC) hc,
    hK] at hs
  simp only [map_mul,mul_comm (k.ι g) (k.ι c)] at hs
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (k.nz c hc) (k.nz g hg)) (k.nz C hC))
  linear_combination hs

end
end Paper3.Kernel
