import Paper20.CMFinite

namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

private theorem mem_same (L : PeriodPair) (x y : ℂ) (h : x-y ∈ L.lattice) :
    x ∈ L.lattice ↔ y ∈ L.lattice :=
  ⟨fun hx => by simpa using sub_mem hx h, fun hy => by simpa using add_mem h hy⟩

private theorem word_period (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (w : List SL2Zi.Gen) (x y x' y' : ℂ) (hx : x-x' ∈ L.lattice) (hy : y-y' ∈ L.lattice) :
    cmWord L w x y = cmWord L w x' y' := by
  induction w generalizing x y x' y' with
  | nil => rfl
  | cons s w ih =>
    have he : cmStep L s x y = cmStep L s x' y' := by
      cases s <;> simp only [cmStep,cm_zstar_period _ _ _ hx,cm_zstar_period _ _ _ hy,
        cm_x_period _ _ _ hx,cm_x_period _ _ _ hy,mem_same _ _ _ hx]
    cases s with
    | S =>
      exact congrArg₂ (· + ·) he (ih y (-x) y' (-x') hy (by
        rw [show -x - -x' = -(x-x') by abel]; exact neg_mem hx))
    | T q =>
      have h := add_mem (cm_end_sub L _ _ _ (cm_end_embed L hs q) hx) hy
      rw [show cmEmbed q*x-cmEmbed q*x'+(y-y') = (cmEmbed q*x+y)-(cmEmbed q*x'+y') by abel] at h
      exact congrArg₂ (· + ·) he (ih _ _ _ _ hx h)

/-- The shifted symbol descends in both arguments, including on the
exceptional divisors. -/
theorem cm_phi_period (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (M : SL2Zi) (x y x' y' : ℂ) (hx : x-x' ∈ L.lattice) (hy : y-y' ∈ L.lattice) :
    cmPhiMat L M x y = cmPhiMat L M x' y' := by
  rw [← wordMat_factorSL2 M,cm_phi_word L hs,cm_phi_word L hs]
  exact word_period L hs _ _ _ _ _ hx hy

/-- Two complete lists of division points give the same trace of a
periodic function. No equality of the cardinalities is presupposed. -/
theorem cm_trace_reps (L : PeriodPair) (c x : ℂ) (s t : Finset ℂ)
    (hs : cmFiber L c x s) (ht : cmFiber L c x t)
    (f : ℂ → ℂ) (hf : ∀ p q, p-q ∈ L.lattice → f p = f q) :
    ∑ p ∈ s, f p = ∑ q ∈ t, f q := by
  have hex (p : ℂ) (hp : p ∈ s) := ht.2 p (hs.1 _ hp)
  let i (p : ℂ) (hp : p ∈ s) := (hex p hp).exists.choose
  have hi (p : ℂ) (hp : p ∈ s) : i p hp ∈ t ∧ p-i p hp ∈ L.lattice :=
    (hex p hp).exists.choose_spec
  refine Finset.sum_bij i (fun p hp => (hi p hp).1) ?_ ?_ (fun p hp => hf _ _ (hi p hp).2)
  · intro p hp q hq he
    have hh := (hi p hp).2
    rw [he] at hh
    exact (hs.2 p (hs.1 p hp)).unique ⟨hp,by simp⟩ ⟨hq,by simpa using sub_mem hh (hi q hq).2⟩
  · intro q hq
    obtain ⟨p,⟨hp,he⟩,_⟩ := hs.2 q (ht.1 q hq)
    exact ⟨p,hp,(hex p hp).unique (hi p hp) ⟨hq,by simpa using neg_mem he⟩⟩

/-- A direct formula for any system of representatives of the kernel.
Here the origin is omitted by its torus class. -/
theorem cm_d_reps (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (s : Finset ℂ) (hs : cmFiber L (cmEmbed M.c) 0 s) :
    let R (z : ℂ) := cmLog L u (cmEmbed M.a*z) / cmLog L u z
    (∑ p ∈ s.filter (fun p => p ∉ L.lattice), (R p - (R (p+u) + R (p-u))/2)) /
      (4*I*cmEmbed M.c) = (KPlusMat M : ℂ) := by
  have hlog (z w : ℂ) (hz : z-w ∈ L.lattice) : cmLog L u z = cmLog L u w := by
    have hy : ℘'[L] z = ℘'[L] w := by simpa using L.derivWeierstrassP_add_coe w ⟨z-w,hz⟩
    rw [cmLog,cmLog,hy,cm_x_period L z w hz]
  let R (z : ℂ) := cmLog L u (cmEmbed M.a*z) / cmLog L u z
  have hr (z w : ℂ) (hz : z-w ∈ L.lattice) : R z = R w :=
    congrArg₂ (· / ·) (hlog _ _ (cm_end_sub L _ _ _ (cm_end_embed L h.1 M.a) hz)) (hlog _ _ hz)
  rw [← cm_d_symbol L u h M ha hc]
  dsimp only [cmD]
  rw [Finset.sum_filter,Finset.sum_filter]
  refine congrArg (· / (4*I*cmEmbed M.c)) (cm_trace_reps L _ _ _ _ hs
    (cm_ker L h.1 M.c (cm_primary_ne _ hc)).1
    (fun p => if p ∉ L.lattice then R p - (R (p+u) + R (p-u))/2 else 0) ?_)
  intro p q hp
  rw [hr p q hp,hr (p+u) (q+u) (by simpa using hp),hr (p-u) (q-u) (by simpa using hp)]
  simp [mem_same L p q hp]

end
end Paper20
