module
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! Lattice index of an injective integral endomorphism. -/
namespace Paper20

public theorem cm_index (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (f : M →ₗ[ℤ] M) (h : Function.Injective f) :
    (LinearMap.det f).natAbs = Nat.card (M ⧸ LinearMap.range f) :=
  Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective f h)

end Paper20
