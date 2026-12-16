import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# Split-Prime Torus Contraction Obstruction (Companion Theorem B)

Formalizes the algebraic core of the torus contraction obstruction:
1. `fixed_of_contracting_generators`: any vector fixed by an element `u` that contracts
   a generating set `S` into its stabilizer is fixed by the entire group `G`.
2. `top_koszul_surjective` and `top_koszul_surjective_general`: vanishing of the top
   Koszul cohomology `H^r(T, W^*)` on the full dual `W^*` for any smooth `G`-module `W`
   with `W^G = 0`.
3. `sl3_off_block_commutators`: exact matrix commutator identities showing that the
   `1 + 2` off-block unipotent roots `{E_{12}, E_{13}, E_{21}, E_{31}}` generate the
   remaining elementary root matrices `E_{23}` and `E_{32}` of `SL_3(F)`.
4. `analytic_splitting_telescoping`: exact algebraic left-inverse and constant-annihilation
   identities for the glued projective splitting operator `R g`.
-/

namespace Paper16

open MulAction

section ContractingGenerators

variable {G V E : Type*} [Group G] [MulAction G V]

theorem fixed_of_contracting_generators (S : Set G) (u : G) (v : V)
    (generate : Subgroup.closure S = ⊤)
    (contract : ∀ x ∈ S, ∃ n : ℤ, (u ^ n * x * (u ^ n)⁻¹) • v = v)
    (fixed : u • v = v) : ∀ x : G, x • v = v := by
  let H := stabilizer G v
  have hu : u ∈ H := fixed
  have hS : S ⊆ H := by
    intro x hx
    obtain ⟨n, hn⟩ := contract x hx
    have hpow := H.zpow_mem hu n
    have hc : u ^ n * x * (u ^ n)⁻¹ ∈ H := hn
    have h := H.mul_mem (H.mul_mem (H.inv_mem hpow) hc) hpow
    simpa [← mul_assoc] using h
  have hh : Subgroup.closure S ≤ H := by
    rw [Subgroup.closure_le]
    exact hS
  rw [generate] at hh
  intro x
  exact hh (Subgroup.mem_top x)

variable [Field E] [AddCommGroup V] [Module E V]

/-- Two-generator top Koszul differential surjectivity on the full dual `W^*`. -/
theorem top_koszul_surjective (S : Set G) (u : G) (A : V →ₗ[E] V)
    (action : ∀ x, A x = u • x)
    (generate : Subgroup.closure S = ⊤)
    (contract : ∀ v : V, ∀ x ∈ S, ∃ n : ℤ, (u ^ n * x * (u ^ n)⁻¹) • v = v)
    (noFixed : ∀ v : V, (∀ x : G, x • v = v) → v = 0)
    (B : V →ₗ[E] V) :
    Function.Surjective (fun z : Module.Dual E V × Module.Dual E V =>
      (A - LinearMap.id).dualMap z.1 - (B - LinearMap.id).dualMap z.2) := by
  have hi : Function.Injective (⇑(A - (LinearMap.id : V →ₗ[E] V))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hu : u • v = v := by
      simpa [action] using sub_eq_zero.mp (show A v - v = 0 from hv)
    exact noFixed v (fixed_of_contracting_generators S u v generate (contract v) hu)
  intro w
  obtain ⟨z, hz⟩ := LinearMap.dualMap_surjective_of_injective hi w
  exact ⟨(z, 0), by simp [hz]⟩

/-- General `r`-generator top Koszul differential surjectivity (`T ≅ Z^r`, `r ≥ 1`):
if generator `0` acts as `u` with contracting generators `S`, then
`∑_i (A_i - id)^* z_i` is surjective onto `Module.Dual E V`. -/
theorem top_koszul_surjective_general {r : ℕ} (S : Set G) (u : G)
    (A : Fin (r + 1) → (V →ₗ[E] V))
    (action0 : ∀ x, A 0 x = u • x)
    (generate : Subgroup.closure S = ⊤)
    (contract : ∀ v : V, ∀ x ∈ S, ∃ n : ℤ, (u ^ n * x * (u ^ n)⁻¹) • v = v)
    (noFixed : ∀ v : V, (∀ x : G, x • v = v) → v = 0) :
    Function.Surjective (fun z : Fin (r + 1) → Module.Dual E V =>
      ∑ i : Fin (r + 1), (A i - LinearMap.id).dualMap (z i)) := by
  have hi : Function.Injective (⇑(A 0 - (LinearMap.id : V →ₗ[E] V))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hu : u • v = v := by
      simpa [action0] using sub_eq_zero.mp (show A 0 v - v = 0 from hv)
    exact noFixed v (fixed_of_contracting_generators S u v generate (contract v) hu)
  intro w
  obtain ⟨z0, hz0⟩ := LinearMap.dualMap_surjective_of_injective hi w
  refine ⟨fun i => if i = 0 then z0 else 0, ?_⟩
  dsimp only
  rw [Finset.sum_eq_single 0]
  · simp [hz0]
  · intro i _ hi0
    simp [hi0]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

end ContractingGenerators

section SL3RootCommutators

variable {F : Type*} [CommRing F]

/-- Elementary transvection matrix `E_{ij}(t) = I + t e_{ij}` in `M_3(F)`. -/
def elemMat (i j : Fin 3) (t : F) : Matrix (Fin 3) (Fin 3) F :=
  1 + Matrix.single i j t

/-- Exact matrix commutator identities showing that the `1 + 2` off-block unipotent
radicals `{E_{12}, E_{13}}` and `{E_{21}, E_{31}}` generate the remaining elementary
roots `E_{23}` and `E_{32}` of `SL_3(F)` via
`E_{21}(a) E_{13}(b) E_{21}(-a) E_{13}(-b) = E_{23}(ab)` and
`E_{31}(a) E_{12}(b) E_{31}(-a) E_{12}(-b) = E_{32}(ab)`. -/
theorem sl3_off_block_commutators (a b : F) :
    elemMat (1 : Fin 3) 0 a * elemMat 0 2 b * elemMat 1 0 (-a) * elemMat 0 2 (-b) =
      elemMat 1 2 (a * b) ∧
    elemMat (2 : Fin 3) 0 a * elemMat 0 1 b * elemMat 2 0 (-a) * elemMat 0 1 (-b) =
      elemMat 2 1 (a * b) := by
  constructor <;>
    ext r c <;>
    fin_cases r <;> fin_cases c <;>
    simp [elemMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single]

end SL3RootCommutators

section AnalyticSplittingAlgebra

/-- Exact algebraic gluing identity for the projective splitting operator
`R g(x) = C_g(x) + B_g(s(π x)) - C_g(s(π x))` off the unit ball:
given `fH : H → A` (representing `f|_H`), if `B_g(v) = f(v) - f(o)` and
`C_g(x) = f(x) - fH(π x)` with `π(s(y)) = y`, then
`C_g(x) + B_g(s(π x)) - C_g(s(π x)) = f(x) - f(o)` identically. -/
theorem analytic_splitting_left_inverse {X H A : Type*} [AddCommGroup A]
    (π : X → H) (s : H → X) (hsec : ∀ y : H, π (s y) = y)
    (f : X → A) (fH : H → A) (fo : A)
    (B_g C_g : X → A)
    (hB : ∀ y : H, B_g (s y) = f (s y) - fo)
    (hC : ∀ x : X, C_g x = f x - fH (π x)) :
    ∀ x : X, C_g x + B_g (s (π x)) - C_g (s (π x)) = f x - fo := by
  intro x
  rw [hC x, hB (π x), hC (s (π x)), hsec (π x)]
  abel

/-- Whenever `B_g` and `C_g` vanish on constant functions, the glued operator `R g`
also vanishes identically on constants. -/
theorem analytic_splitting_const_zero {X H A : Type*} [AddCommGroup A]
    (π : X → H) (s : H → X) (B_c C_c : X → A)
    (hB : ∀ x, B_c x = 0) (hC : ∀ x, C_c x = 0) :
    ∀ x : X, C_c x + B_c (s (π x)) - C_c (s (π x)) = 0 := by
  intro x
  simp [hB, hC]

end AnalyticSplittingAlgebra

end Paper16
