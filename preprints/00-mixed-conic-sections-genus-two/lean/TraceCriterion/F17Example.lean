import TraceCriterion.ConicCriterion
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-! The mixed irreducible conic and the four-point relation over the quadratic field with square root of three. -/
namespace TraceCriterion.F17Example
open Polynomial

private def discriminant {R : Type*} [CommRing R] (d₁ d₀ e₂ e₁ e₀ : R) :=
  (2*d₁*d₀-4*e₁)^2-4*(d₁^2-4*e₂)*(d₀^2-4*e₀)

private theorem irreducible_of_discriminant {K : Type*} [Field K] (d₁ d₀ e₂ e₁ e₀ : K)
    (hd : discriminant d₁ d₀ e₂ e₁ e₀ ≠ 0) :
    Irreducible (X^2 + C (C d₁*X+C d₀)*X + C (C e₂*X^2+C e₁*X+C e₀) : K[X][X]) := by
  by_contra h
  obtain ⟨m,c,n,b,he⟩ := (Results.conic_not_irreducible_iff_splits _ _ _ _ _).mp h
  have hlin := congrArg (fun f : K[X][X] => f.coeff 1) he
  have hcon := congrArg (fun f : K[X][X] => f.coeff 0) he
  simp [mul_sub,sub_mul,add_mul,mul_add,coeff_X_pow] at hlin hcon
  have hD₀ := congrArg (fun f : K[X] => f.coeff 0) hlin
  have hD₁ := congrArg (fun f : K[X] => f.coeff 1) hlin
  have hE₀ := congrArg (fun f : K[X] => f.coeff 0) hcon
  have hE₁ := congrArg (fun f : K[X] => f.coeff 1) hcon
  have hE₂ := congrArg (fun f : K[X] => f.coeff 2) hcon
  simp [←mul_assoc] at hD₀ hD₁ hE₀ hE₁ hE₂
  have hp : (C (X : K[X]) : K[X][X])^2 = C (X^2) := (map_pow _ _ _).symm
  have hp₀ : ((C (X : K[X]) : K[X][X])^2).coeff 0 = X^2 := by rw [hp,coeff_C_zero]
  have hp₁ : ((C (X : K[X]) : K[X][X])^2).coeff 1 = 0 := by rw [hp,coeff_C_of_ne_zero (by decide : 1 ≠ 0)]
  simp [hp₀,hp₁,coeff_X_pow] at hD₀ hD₁ hE₀ hE₁ hE₂
  apply hd
  rw [discriminant,hD₀,hD₁,hE₀,hE₁,hE₂]
  ring

abbrev F := ZMod 17
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩
abbrev Q := QuadraticAlgebra F 3 0

private instance : Fact (∀ x : F, x^2 ≠ 3+0*x) := ⟨by decide⟩

def xs : Fin 6 → Q := ![1,15,0,4,7,11]
def ys : Fin 6 → Q := ![5,4,⟨0,5⟩,⟨0,1⟩,⟨0,14⟩,⟨0,2⟩]
def d₁ : Q := ⟨11,11⟩
def d₀ : Q := ⟨6,4⟩
def e₂ : Q := ⟨2,2⟩
def e₁ : Q := ⟨6,4⟩
def e₀ : Q := ⟨1,4⟩

/-- The printed abscissae are distinct; all six signed points satisfy the elliptic and conic equations. -/
theorem six_points : Function.Injective xs ∧ ∀ i, (ys i)^2=(xs i)^3+7 ∧
    (ys i)^2+(d₁*xs i+d₀)*ys i+(e₂*(xs i)^2+e₁*xs i+e₀)=0 := by
  constructor
  · change ∀ ⦃i j : Fin 6⦄, xs i=xs j → i=j
    decide +kernel
  · decide +kernel

/-- The first two ordinates are rational and the last four have nonzero imaginary part. -/
theorem rational_ordinates : ∀ i : Fin 6, ys i ∈ Set.range (algebraMap F Q) ↔ i.val < 2 := by
  have him : ∀ i : Fin 6, (ys i).im=0 ↔ i.val < 2 := by decide +kernel
  intro i
  rw [← him]
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr]; rfl
  · intro h
    exact ⟨(ys i).re, QuadraticAlgebra.ext rfl (by simpa using h.symm)⟩

/-- Scalar extension preserves the geometric irreducibility of this explicit conic. -/
theorem conic_irreducible {K : Type*} [Field K] (f : Q →+* K) :
    Irreducible (X^2 + C (C (f d₁)*X+C (f d₀))*X +
      C (C (f e₂)*X^2+C (f e₁)*X+C (f e₀)) : K[X][X]) := by
  apply irreducible_of_discriminant
  let d := discriminant d₁ d₀ e₂ e₁ e₀
  have unit : IsUnit d := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
  simpa only [d,discriminant,map_mul,map_sub,map_pow,map_ofNat] using (unit.map f).ne_zero

private def W := (Results.shortWeierstrassSeven Q).toAffine
private theorem nonsingular : (Results.shortWeierstrassSeven Q).Δ ≠ 0 := by
  rw [Results.shortWeierstrassSeven_discriminant]
  decide +kernel
private def point (x y : Q) (h : y^2=x^3+7) : W.Point :=
  .some _ _ (Results.short_curve_nonsingular nonsingular h)

/-- The rational pair and the twist pair both sum to the same two-torsion point. -/
theorem pair_subtotals :
    let T := point 3 0 (by decide +kernel)
    point 1 5 (by decide +kernel) + point 15 4 (by decide +kernel) = T ∧
      point 0 ⟨0,5⟩ (by decide +kernel) + point 11 ⟨0,15⟩ (by decide +kernel) = T ∧
      T + T = 0 := by decide +kernel

/-- The four nonrational signs of the six-point section have the same subtotal. -/
theorem four_point_subtotal :
    point 0 ⟨0,5⟩ (by decide +kernel) + point 4 ⟨0,1⟩ (by decide +kernel) +
      point 7 ⟨0,14⟩ (by decide +kernel) + point 11 ⟨0,2⟩ (by decide +kernel) =
      point 3 0 (by decide +kernel) := by decide +kernel

end TraceCriterion.F17Example
