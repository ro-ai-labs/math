/-
  Paper19.LatticeSaturationAndContent

  Abstract lattice-saturation lemma proving that any `ℤ`-submodule arising as `ker(π)` for
  an additive map `π : N →+ Q` into a torsion-free target `Q` (in particular `im(D₂ᵀ)` once its
  nonzero Smith invariant factors are all `1`) is saturated in `N` and therefore yields a
  torsion-free quotient `H / im(D₂ᵀ)` for every intermediate lattice `im(D₂ᵀ) ≤ H ≤ N`.
  Also proves the Gaussian prime-above-2 ideal power identity `(8 + 8i) = i * (1 + i)^7`
  of norm `128 = 2^7`.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

namespace Paper19

local notation "ℤ[i]" => GaussianInt

/-- **Kernel Saturation in a Torsion-Free Codomain:**
    If an additive homomorphism `π : N →+ Q` targets a `ℤ`-torsion-free group `Q`, then `ker π`
    is saturated in `N`: for any `k : ℤ` (`k ≠ 0`), `(k • y) ∈ ker π → y ∈ ker π`. -/
theorem ker_saturated_of_torsionFree
    {N Q : Type*} [AddCommGroup N] [AddCommGroup Q] [Module.IsTorsionFree ℤ Q]
    (π : N →+ Q) {k : ℤ} (hk : k ≠ 0) {y : N} (hky : π (k • y) = 0) :
    π y = 0 := by
  rw [map_zsmul] at hky
  exact (smul_eq_zero.mp hky).resolve_left hk

/-- **Intermediate Quotient Torsion-Freeness:**
    If `im(f) = ker(π)` for a map `π : N →+ Q` into a torsion-free group `Q`, then for any
    element `y` in an intermediate subgroup (`S : AddSubgroup N` containing `range f`),
    `k • y ∈ range f` (`k ≠ 0`) forces `y ∈ range f`. Equivalently, `S / range f` is torsion-free. -/
theorem quotient_torsionFree_of_range_eq_ker
    {M N Q : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q] [Module.IsTorsionFree ℤ Q]
    (f : M →+ N) (π : N →+ Q)
    (hker : ∀ y : N, (∃ x : M, f x = y) ↔ π y = 0)
    {k : ℤ} (hk : k ≠ 0) {y : N} (hky : ∃ x : M, f x = k • y) :
    ∃ x : M, f x = y := by
  rw [hker] at hky ⊢
  exact ker_saturated_of_torsionFree π hk hky

/-- Ramified prime above `2` in `ℤ[i]`: `π₂ := 1 + i`. -/
def piTwo : ℤ[i] := ⟨1, 1⟩

theorem piTwo_norm : piTwo.norm = 2 := by decide

theorem piTwo_pow_seven : piTwo ^ 7 = ⟨8, -8⟩ := by decide

theorem norm_eight_plus_eight_i : (⟨8, 8⟩ : ℤ[i]).norm = 128 := by decide

/-- `(8 + 8i)` and `(1 + i)^7` are associates via multiplication by `i`:
    `i * (8 - 8i) = 8 + 8i`. -/
theorem eight_plus_eight_i_assoc_piTwo_pow7 :
    (⟨0, 1⟩ : ℤ[i]) * piTwo ^ 7 = ⟨8, 8⟩ := by
  decide

end Paper19
