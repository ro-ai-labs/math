import Paper3.TorusKernel

/-! Fibres of nonzero endomorphisms of a complex torus. A finite sum
over a fibre can be evaluated on any translate of kernel representatives. -/
namespace Paper3
open Paper20
open scoped Classical
noncomputable section

variable (L : PeriodPair) (c : endRing L) (hc : c ≠ 0)

include hc in
theorem proj_mul_surjective : Function.Surjective (fun z : ℂ => proj L ((c:ℂ)*z)) := by
  intro t
  obtain ⟨z,rfl⟩ := proj_surjective L t
  have hn : (c:ℂ) ≠ 0 := fun h => hc (Subtype.ext h)
  exact ⟨z/c,congrArg (proj L) (mul_div_cancel₀ _ hn)⟩

private lemma mem_image_iff (s : Finset ℂ) (hs : cmFiber L (c:ℂ) 0 s)
    (z : ℂ) (t : Torus L) :
    t ∈ s.image (fun p => proj L (z+p)) ↔ c • t = proj L ((c:ℂ)*z) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [← proj_smul,proj_eq]
    simpa [mul_add] using hs.1 p hp
  · obtain ⟨y,rfl⟩ := proj_surjective L t
    rw [← proj_smul,proj_eq,← mul_sub]
    intro h
    obtain ⟨p,⟨hp,hp'⟩,_⟩ := hs.2 (y-z) (by rwa [sub_zero])
    refine ⟨p,hp,Eq.symm ((proj_eq L _ _).mpr ?_)⟩
    rwa [← sub_sub]

private lemma proj_injOn (s : Finset ℂ) (hs : cmFiber L (c:ℂ) 0 s) (z : ℂ) :
    Set.InjOn (fun p => proj L (z+p)) (s : Set ℂ) := by
  intro p hp q hq he
  rw [proj_eq,add_sub_add_left_eq_sub] at he
  exact (hs.2 p (hs.1 _ hp)).unique ⟨hp,by simp⟩ ⟨hq,he⟩

include hc in
private theorem fib_exists (x : Torus L) :
    ∃ b : Finset (Torus L), ∀ t : Torus L, t ∈ b ↔ c • t = x := by
  obtain ⟨z,rfl⟩ := proj_mul_surjective L c hc x
  obtain ⟨s,hs,_⟩ := kernel_exists L c hc
  exact ⟨_,mem_image_iff L c s hs z⟩

/-- All solutions of c • t = x for c ≠ 0. The value at c = 0 is defined as ∅. -/
def fib (x : Torus L) : Finset (Torus L) :=
  if h : c ≠ 0 then (fib_exists L c h x).choose else ∅

@[simp] theorem fib_zero (x : Torus L) : fib L 0 x = ∅ := by simp [fib]

include hc in
theorem mem_fib (x t : Torus L) : t ∈ fib L c x ↔ c • t = x := by
  rw [fib,dite_eq_left hc]
  exact (fib_exists L c hc x).choose_spec t

include hc in
theorem fib_eq_image (s : Finset ℂ) (hs : cmFiber L (c:ℂ) 0 s) (z : ℂ) :
    fib L c (proj L ((c:ℂ)*z)) = s.image (fun p => proj L (z+p)) := by
  ext t
  rw [mem_fib L c hc,mem_image_iff L c s hs]

include hc in
theorem card_fib (x : Torus L) :
    ((fib L c x).card : ℂ) = (c:ℂ) * star (c:ℂ) := by
  obtain ⟨z,rfl⟩ := proj_mul_surjective L c hc x
  obtain ⟨s,hs,hn⟩ := kernel_exists L c hc
  rw [fib_eq_image L c hc s hs,Finset.card_image_iff.mpr (proj_injOn L c s hs z),hn]

include hc in
theorem sum_fib (s : Finset ℂ) (hs : cmFiber L (c:ℂ) 0 s) (z : ℂ) (f : Torus L → ℂ) :
    (∑ t ∈ fib L c (proj L ((c:ℂ)*z)), f t) = ∑ p ∈ s, f (proj L (z+p)) := by
  rw [fib_eq_image L c hc s hs,Finset.sum_image (proj_injOn L c s hs z)]

end
end Paper3
