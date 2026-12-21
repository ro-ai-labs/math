module
public import Paper3.CMAdditionAnalytic
public import Mathlib.Tactic

@[expose] public section
/-! Working with finite fibres by representatives in the complex plane. -/
namespace Paper20
open Complex
open scoped PeriodPair
noncomputable section

open scoped Classical in
def cmZStar (L : PeriodPair) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then 0 else cmCompleted L z

theorem cm_zstar_period (L : PeriodPair) (x y : ℂ) (h : x-y ∈ L.lattice) :
    cmZStar L x = cmZStar L y := by
  have he : x ∈ L.lattice ↔ y ∈ L.lattice :=
    ⟨fun hx => by simpa using sub_mem hx h, fun hy => by simpa using add_mem h hy⟩
  by_cases hy : y ∈ L.lattice
  · simp [cmZStar,he,hy]
  simp [cmZStar,he,hy]
  simpa using cmCompleted_add L y hy ⟨x-y,h⟩

theorem cm_zstar_neg (L : PeriodPair) (x : ℂ) :
    cmZStar L (-x) = -cmZStar L x := by
  by_cases hx : x ∈ L.lattice <;> simp [cmZStar,hx,cmCompleted_neg]

theorem cm_x_period (L : PeriodPair) (x y : ℂ) (h : x-y ∈ L.lattice) :
    ℘[L] x = ℘[L] y := by
  simpa using L.weierstrassP_add_coe y ⟨x-y,h⟩

/-- A complex multiplier preserving the period lattice. -/
def cmEnd (L : PeriodPair) (c : ℂ) : Prop := ∀ t ∈ L.lattice, c*t ∈ L.lattice

/-- Exactly one representative of every solution of c t = x on the torus. -/
def cmFiber (L : PeriodPair) (c x : ℂ) (s : Finset ℂ) : Prop :=
  (∀ p ∈ s, c*p-x ∈ L.lattice) ∧
  ∀ t : ℂ, c*t-x ∈ L.lattice → ∃! p, p ∈ s ∧ t-p ∈ L.lattice

theorem cm_end_sub (L : PeriodPair) (c x y : ℂ) (hc : cmEnd L c)
    (h : x-y ∈ L.lattice) : c*x-c*y ∈ L.lattice := by
  rw [← mul_sub]
  exact hc _ h

end
end Paper20
