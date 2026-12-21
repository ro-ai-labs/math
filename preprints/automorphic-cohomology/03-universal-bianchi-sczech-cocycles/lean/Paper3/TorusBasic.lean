import Paper3.CMFiber

/-! The complex torus and its ring of multipliers. -/
namespace Paper3
open Paper20
noncomputable section

/-- The subring of complex multipliers that preserve the period lattice. -/
def endRing (L : PeriodPair) : Subring ℂ where
  carrier := {c | cmEnd L c}
  zero_mem' := fun t _ => by simp
  one_mem' := fun t ht => by simpa using ht
  add_mem' := by
    intro a b ha hb t ht
    rw [add_mul]
    exact add_mem (ha t ht) (hb t ht)
  neg_mem' := by
    intro a ha t ht
    rw [neg_mul]
    exact neg_mem (ha t ht)
  mul_mem' := by
    intro a b ha hb t ht
    rw [mul_assoc]
    exact ha _ (hb t ht)

abbrev Torus (L : PeriodPair) := ℂ ⧸ L.lattice

def proj (L : PeriodPair) : ℂ →+ Torus L := L.lattice.mkQ.toAddMonoidHom

theorem proj_surjective (L : PeriodPair) : Function.Surjective (proj L) :=
  Submodule.Quotient.mk_surjective _

theorem proj_eq (L : PeriodPair) (x y : ℂ) : proj L x = proj L y ↔ x-y ∈ L.lattice :=
  Submodule.Quotient.eq _

@[simp] theorem proj_eq_zero (L : PeriodPair) (x : ℂ) :
    proj L x = 0 ↔ x ∈ L.lattice := by simpa using proj_eq L x 0

instance torusSMul (L : PeriodPair) : SMul (endRing L) (Torus L) where
  smul c := L.lattice.mapQ L.lattice
    ((LinearMap.mul ℂ ℂ (c:ℂ)).restrictScalars ℤ) (fun _ hz => c.property _ hz)

theorem proj_smul (L : PeriodPair) (c : endRing L) (z : ℂ) :
    proj L ((c:ℂ)*z) = c • proj L z := rfl

instance torusModule (L : PeriodPair) : Module (endRing L) (Torus L) :=
  Function.Surjective.module _ (proj L) (proj_surjective L) (proj_smul L)

end
end Paper3
