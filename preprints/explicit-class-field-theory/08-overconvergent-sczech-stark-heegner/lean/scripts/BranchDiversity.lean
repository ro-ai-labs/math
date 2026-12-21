import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Finite parts of the ramification argument

For rational parameters, root tuples give a bound for the size of one
fibre once the modulus exceeds the determinant bound. The assumptions
supply the root labels and the divisibility. The final five identities
are denominator-free certificates for the two elliptic quotients.
-/

namespace BranchDiversity

theorem determinant {a b c d B m : ℤ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B)
    (hm : 2 * B^2 < m) (hdiv : m ∣ a*d - b*c) : a*d = b*c := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd hdiv
  calc
    |a*d - b*c| ≤ |a*d| + |b*c| := abs_sub _ _
    _ = |a| * |d| + |b| * |c| := by rw [abs_mul, abs_mul]
    _ ≤ B*B + B*B := add_le_add
      (mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha))
      (mul_le_mul hb hc (abs_nonneg _) ((abs_nonneg _).trans hb))
    _ = 2 * B^2 := by ring
    _ < m := hm

theorem rootTupleBound {I : Type*} [Fintype I] {d k : ℕ} {B m : ℤ}
    (a b : I → ℤ) (roots : I → Fin k → Fin d)
    (ha : ∀ i, |a i| ≤ B) (hb : ∀ i, |b i| ≤ B) (hm : 2 * B^2 < m)
    (distinct : ∀ i j, a i * b j = b i * a j → i = j)
    (divides : ∀ i j, roots i = roots j → m ∣ a i * b j - b i * a j) :
    Fintype.card I ≤ d ^ k := by
  have inj : Function.Injective roots := fun i j h =>
    distinct i j (determinant (ha i) (hb i) (ha j) (hb j) hm (divides i j h))
  simpa only [Fintype.card_pi_const, Fintype.card_fin] using Fintype.card_le_of_injective roots inj

variable {R : Type*} [CommRing R]

def sextic (t : R) : R := 3*(1-t^2)*(3125*t^4 + 875*t^2 + 608)
def g₁ (x z : R) : R := x*(16*x^2 - 95*x*z + 160*z^2)
def g₂ (x z : R) : R := x*(64*x^2 + 697*x*z + 4864*z^2)

theorem changeModel (t : R) :
    let n := 3*(1+t) - 7*(1-t)
    let d := 5*(1-t)
    (5*n + 7*d)*(128*n^4 + 549*n^3*d + 1007*n^2*d^2 + 936*n*d^3 + 368*d^4)*d =
      900*sextic t := by
  dsimp [sextic]
  ring

theorem firstQuotient (t : R) :
    3*g₁ (125*(1-t^2)) 48 = 10000*sextic t := by
  unfold g₁ sextic
  ring

theorem secondQuotient (t : R) :
    3*g₂ (19*(1-t^2)) (6*t^2) = 722*sextic t := by
  unfold g₂ sextic
  ring

theorem firstNorm (z : R) :
    (4*z+5)^2*g₁ z 1 - (-(20*z^2)+85*z+16)^2 = 256*(z-1)^5 := by
  unfold g₁
  ring

theorem secondNorm (z : R) :
    (16*z+9)^2*g₂ z 1 - (528*z^2+1219*z+128)^2 = 16384*(z-1)^5 := by
  unfold g₂
  ring

end BranchDiversity
