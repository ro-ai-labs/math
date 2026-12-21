module
public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
/-! The finite identities used in the proof of the shifted cocycle.
The ring acts on the points of the torus. Division only takes place in ℂ. -/
namespace Paper3
open scoped ComplexConjugate Classical
noncomputable section

def delta {E : Type} [Zero E] (x : E) : ℂ := if x = 0 then 1 else 0

structure Kernel (R E : Type) [CommRing R] [AddCommGroup E] [Module R E] where
  ι : R →+* ℂ
  inj : Function.Injective ι
  fib : R → E → Finset E
  mem_fib : ∀ (c : R), c ≠ 0 → ∀ (x t : E), t ∈ fib c x ↔ c • t = x
  card : ∀ (c : R), c ≠ 0 → ∀ x : E, ((fib c x).card : ℂ) = ι c * conj (ι c)
  Z : E → ℂ
  X : E → ℂ
  F : E → ℂ
  zneg : ∀ t, Z (-t) = -Z t
  xneg : ∀ t, X (-t) = X t
  ztrace : ∀ (c : R), c ≠ 0 → ∀ x, (∑ t ∈ fib c x, Z t) = ι c * Z x
  xtrace : ∀ (c : R), c ≠ 0 → ∀ x, (∑ t ∈ fib c x, X t) = ι c ^ 2 * X x
  ftrace : ∀ (c : R), c ≠ 0 → ∀ x, (∑ t ∈ fib c x, F t) = (ι c / conj (ι c)) * F x
  addition : ∀ t s, (Z t + Z s) * Z (t+s) - Z t * Z s =
    F t + F s + F (t+s) + delta t * X s + delta s * X t + delta (t+s) * X t

namespace Kernel
variable {R E : Type} [CommRing R] [AddCommGroup E] [Module R E] (k : Kernel R E)

def K (q : ℂ) (x y : E) := conj q * k.F x + q * delta x * k.X y

def H (a c : R) (x y : E) := (1 / k.ι c) * ∑ t ∈ k.fib c x, k.Z t * k.Z (a • t + y)

theorem nz (c : R) (hc : c ≠ 0) : k.ι c ≠ 0 :=
  fun h => hc (k.inj (h.trans (map_zero k.ι).symm))

end Kernel
end
end Paper3
