import Paper20.CMQuotient

namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

/-- A nonzero endomorphism with the expected number of representatives. -/
def cmGood (L : PeriodPair) (c : ℂ) : Prop :=
  c ≠ 0 ∧ cmEnd L c ∧ cmFiber L c 0 (cmKer L c) ∧ ((cmKer L c).card : ℂ) = c * star c

theorem cm_good (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁) (a : GInt) (hc : cmEmbed a ≠ 0) :
    cmGood L (cmEmbed a) :=
  ⟨hc,cm_end_embed L hs a,cm_ker L hs a hc⟩

theorem cm_ker_mem (L : PeriodPair) (c : ℂ) (h : cmGood L c)
    (p : ℂ) (hp : p ∈ cmKer L c) : c*p ∈ L.lattice := by
  simpa only [sub_zero] using h.2.2.1.1 p hp

theorem cm_ker_eq (L : PeriodPair) (c : ℂ) (h : cmGood L c)
    (p q : ℂ) (hp : p ∈ cmKer L c) (hq : q ∈ cmKer L c) (he : p-q ∈ L.lattice) :
    p = q := by
  have hh := h.2.2.1.2 p (h.2.2.1.1 p hp)
  exact hh.unique ⟨hp,by simp⟩ ⟨hq,he⟩

private theorem matching {α : Type} (L : PeriodPair) (c : ℂ) (hc : cmGood L c)
    (s : Finset α) (f : α → ℂ) (hf : ∀ p ∈ s, c*f p ∈ L.lattice)
    (hi : ∀ p ∈ s, ∀ q ∈ s, f p-f q ∈ L.lattice → p=q)
    (hn : s.card = (cmKer L c).card)
    (g : ℂ → ℂ) (hg : ∀ x y, x-y ∈ L.lattice → g x = g y) :
    ∑ p ∈ s, g (f p) = ∑ p ∈ cmKer L c, g p := by
  have hh : ∀ p : α, ∃ t : ℂ, p ∈ s → t ∈ cmKer L c ∧ f p - t ∈ L.lattice := by
    intro p
    by_cases hp : p ∈ s
    · obtain ⟨t,ht,_⟩ := hc.2.2.1.2 (f p) (by rw [sub_zero]; exact hf p hp)
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose i he using hh
  have hm : Set.MapsTo i (s : Set α) (cmKer L c : Set ℂ) := fun p hp => (he p hp).1
  have hinj : Set.InjOn i (s : Set α) := by
    intro p hp q hq heq
    have h := (he p hp).2
    rw [heq] at h
    exact hi p hp q hq (by simpa using sub_mem h (he q hq).2)
  exact Finset.sum_nbij i (fun _ hp => hm hp) hinj
    (Finset.surjOn_of_injOn_of_card_le i hm hinj hn.ge)
    (fun p hp => hg _ _ (he p hp).2)

theorem cm_ker_map (L : PeriodPair) (c : ℂ) (hc : cmGood L c)
    (f : ℂ → ℂ) (hf : ∀ p ∈ cmKer L c, c*f p ∈ L.lattice)
    (hi : ∀ p q, f p-f q ∈ L.lattice → p-q ∈ L.lattice)
    (g : ℂ → ℂ) (hg : ∀ x y, x-y ∈ L.lattice → g x = g y) :
    ∑ p ∈ cmKer L c, g (f p) = ∑ p ∈ cmKer L c, g p :=
  matching L c hc _ f hf
    (fun p hp q hq he => cm_ker_eq L c hc p q hp hq (hi p q he)) rfl g hg

theorem cm_ker_shift (L : PeriodPair) (c : ℂ) (hc : cmGood L c)
    (x y : ℂ) (hxy : c*(x-y) ∈ L.lattice)
    (f : ℂ → ℂ) (hf : ∀ a b, a-b ∈ L.lattice → f a = f b) :
    ∑ p ∈ cmKer L c, f (x+p) = ∑ p ∈ cmKer L c, f (y+p) := by
  have h := cm_ker_map L c hc (fun p => x-y+p)
    (fun p hp => by rw [mul_add]; exact add_mem hxy (cm_ker_mem L c hc p hp))
    (fun p q h => by simpa using h) (fun p => f (y+p))
    (fun a b ha => hf _ _ (by simpa using ha))
  simpa only [← add_assoc,add_sub_cancel] using h

/-- Addition of points identifies the two kernels with the kernel of ac.
The Bezout identity proves injectivity and the indices prove surjectivity. -/
theorem cm_ker_crt (L : PeriodPair) (a b c d : ℂ) (hdet : a*d-b*c=1)
    (ha : cmGood L a) (hc : cmGood L c) (hac : cmGood L (a*c))
    (hb : cmEnd L b) (hd : cmEnd L d)
    (g : ℂ → ℂ) (hg : ∀ x y, x-y ∈ L.lattice → g x = g y) :
    ∑ p ∈ cmKer L c, ∑ q ∈ cmKer L a, g (p+q) = ∑ r ∈ cmKer L (a*c), g r := by
  let s := cmKer L c ×ˢ cmKer L a
  have hn : s.card = (cmKer L (a*c)).card := by
    apply Nat.cast_injective (R := ℂ)
    rw [Finset.card_product,Nat.cast_mul,hac.2.2.2,ha.2.2.2,hc.2.2.2,star_mul]
    ring
  rw [← Finset.sum_product' _ _ (fun p q => g (p+q))]
  refine matching L (a*c) hac s (fun p => p.1+p.2) ?_ ?_ hn g hg
  · intro p hp
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hp
    rw [mul_add,mul_assoc,mul_comm a c,mul_assoc]
    exact add_mem (ha.2.1 _ (cm_ker_mem L c hc _ hp)) (hc.2.1 _ (cm_ker_mem L a ha _ hq))
  · intro p hp q hq he
    obtain ⟨hp,hp'⟩ := Finset.mem_product.mp hp
    obtain ⟨hq,hq'⟩ := Finset.mem_product.mp hq
    have h1 := sub_mem (cm_ker_mem L c hc _ hp) (cm_ker_mem L c hc _ hq)
    have h2 := sub_mem (cm_ker_mem L a ha _ hp') (cm_ker_mem L a ha _ hq')
    have h3 := sub_mem (ha.2.1 _ he) h2
    have eq : a*(p.1+p.2-(q.1+q.2))-(a*p.2-a*q.2) = a*(p.1-q.1) := by ring
    rw [eq] at h3
    have h4 := sub_mem (hd _ h3) (hb _ h1)
    rw [show d*(a*(p.1-q.1))-b*(c*p.1-c*q.1) = p.1-q.1 by
      linear_combination (p.1-q.1)*hdet] at h4
    have hh := cm_ker_eq L c hc _ _ hp hq h4
    rw [hh,add_sub_add_left_eq_sub] at he
    exact Prod.ext hh (cm_ker_eq L a ha _ _ hp' hq' he)

end
end Paper20
