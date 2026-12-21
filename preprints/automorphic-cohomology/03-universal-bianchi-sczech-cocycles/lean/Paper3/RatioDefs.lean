import Paper3.Characters

/-! Weierstrass coordinates of the finite ratio sum in Corollary 2.2. -/
namespace Paper3
open scoped PeriodPair Classical
noncomputable section

/-- An ordering of the three nonzero half-periods. -/
def HalfPeriods {L : PeriodPair} (T : Fin 3 → Torus L) : Prop :=
  Function.Injective T ∧ ∀ j, T j ≠ 0 ∧ T j + T j = 0

/-- The points at which both numerator and denominator of the logarithmic
derivative are regular and nonzero. -/
def Safe {L : PeriodPair} (U z : Torus L) : Prop :=
  z + z ≠ 0 ∧ z ≠ U ∧ z ≠ -U

/-- Coprimality with twice the annihilator of U is written in Bézout form.
No choice of generator for the annihilator ideal is required. -/
def GoodDenominator {L : PeriodPair} (c : endRing L) (U : Torus L) : Prop :=
  c ≠ 0 ∧ ∃ b d : endRing L, b*c + 2*d = 1 ∧ d • U = 0

def Admissible {L : PeriodPair} (P : SL L) (U : Torus L) : Prop :=
  GoodDenominator (P 1 0) U ∧ (P 0 0 • U = U ∨ P 0 0 • U = -U)

def wpPrime (L : PeriodPair) (z : Torus L) : ℂ :=
  ℘'[L] ((proj_surjective L z).choose)

theorem wpPrime_proj (L : PeriodPair) (z : ℂ) : wpPrime L (proj L z) = ℘'[L] z := by
  let w := (proj_surjective L (proj L z)).choose
  have hw : w-z ∈ L.lattice := (proj_eq L _ _).mp (proj_surjective L _).choose_spec
  simpa [wpPrime,w] using L.derivWeierstrassP_add_coe z ⟨w-z,hw⟩

variable {L : PeriodPair}

def logDerivative (U z : Torus L) : ℂ :=
  wpPrime L z / (2 * (wpStar L z - wpStar L U))

def residue (T : Fin 3 → Torus L) (U : Torus L) (j : Fin 3) : ℂ :=
  (wpStar L (T j) - wpStar L U) / (3 * wpStar L (T j)^2 - L.g₂/4)

def ratio (a : endRing L) (U z : Torus L) : ℂ :=
  logDerivative U (a • z) / logDerivative U z

def ratioSum (a c : endRing L) (U : Torus L) : ℂ :=
  ∑ p ∈ (fib L c 0).erase 0, (ratio a U p - (ratio a U (p+U) + ratio a U (p-U))/2)

end
end Paper3
