import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Defs

open Polynomial
open scoped BigOperators

namespace TraceCriterion.Targets

def SignSumStatement : Prop :=
  ∀ (p r : ℕ), Nat.Prime p → Odd p → r < p →
    ∀ ε : Fin r → ZMod p, (∀ i, ε i = 1 ∨ ε i = -1) →
      ((∑ i, ε i) = (r : ZMod p) ↔ ∀ i, ε i = 1)

def CharacterSumStatement : Prop :=
  ∀ (p r : ℕ), Nat.Prime p → Odd p → r < p →
    ∀ u : Fin r → ZMod p, (∀ i, u i ≠ 0) →
      ((∑ i, u i ^ (p / 2)) = (r : ZMod p) ↔
        ∀ i, ∃ y : ZMod p, y ^ 2 = u i)

def ProductTraceStatement : Prop :=
  ∀ (F : Type*) [Field F] (r : ℕ) (w : Fin r → F),
    Algebra.trace F (Fin r → F) w = ∑ i, w i

noncomputable def splitPoly {F : Type*} [CommRing F] {r : ℕ} (x : Fin r → F) : F[X] :=
  ∏ i, (X - C (x i))

def SplitQuotientTraceStatement : Prop :=
  ∀ (F : Type*) [Field F] (r : ℕ), 0 < r →
    ∀ x : Fin r → F, Function.Injective x →
      ∀ f : F[X],
        Algebra.trace F (AdjoinRoot (splitPoly x)) (AdjoinRoot.mk (splitPoly x) f) =
          ∑ i, f.eval (x i)

def QuotientCharacterStatement : Prop :=
  ∀ (p r : ℕ), Nat.Prime p → Odd p → 0 < r → r < p →
    ∀ x : Fin r → ZMod p, Function.Injective x →
      ∀ g : (ZMod p)[X], (∀ i, g.eval (x i) ≠ 0) →
        (Algebra.trace (ZMod p) (AdjoinRoot (splitPoly x))
          (AdjoinRoot.mk (splitPoly x) g ^ (p / 2)) = (r : ZMod p) ↔
          ∀ i, ∃ y : ZMod p, y ^ 2 = g.eval (x i))

noncomputable def conicA {K : Type*} [Field K] (c : Fin 5 → K) : K[X] :=
  X ^ 3 + C (c 0) * X ^ 2 + C (c 1) * X + C (c 2)

noncomputable def conicB {K : Type*} [Field K] (c : Fin 5 → K) : K[X] :=
  C (c 3) * X + C (c 4)

def SixPointUniquenessStatement : Prop :=
  ∀ (K : Type*) [Field K] (x y : Fin 6 → K), Function.Injective x →
    (∀ i, y i ^ 2 = x i ^ 3 + 7) →
    ∀ c d : Fin 5 → K,
      (∀ i, (conicA c).eval (x i) + (conicB c).eval (x i) * y i = 0) →
      (∀ i, (conicA d).eval (x i) + (conicB d).eval (x i) * y i = 0) →
      c = d

end TraceCriterion.Targets
