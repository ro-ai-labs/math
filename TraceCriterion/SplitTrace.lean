import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Trace.Basic
import TraceCriterion.Targets

open scoped BigOperators
open Polynomial

namespace TraceCriterion.Results

/-- In the coordinate basis, the diagonal entries of multiplication by `w` are its entries. -/
theorem proveProductTrace : Targets.ProductTraceStatement := by
  intro F _ r w
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun F (Fin r)), Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp [Algebra.leftMulMatrix_eq_repr_mul]

private theorem splitPoly_eval {F : Type*} [Field F] {r : ℕ}
    (x : Fin r → F) (i : Fin r) : (Targets.splitPoly x).eval (x i) = 0 := by
  change (Lagrange.nodal Finset.univ x).eval (x i) = 0
  exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)

private noncomputable def splitEvalHom {F : Type*} [Field F] {r : ℕ}
    (x : Fin r → F) : AdjoinRoot (Targets.splitPoly x) →ₐ[F] (Fin r → F) :=
  AlgHom.pi fun i =>
    AdjoinRoot.liftAlgHom _ (AlgHom.id F F) (x i) (splitPoly_eval x i)

private theorem splitEvalHom_mk {F : Type*} [Field F] {r : ℕ}
    (x : Fin r → F) (f : F[X]) (i : Fin r) :
    splitEvalHom x (AdjoinRoot.mk (Targets.splitPoly x) f) i = f.eval (x i) := rfl

private theorem splitPoly_dvd_of_eval_eq_zero {F : Type*} [Field F] {r : ℕ}
    (x : Fin r → F) (hx : Function.Injective x) (f : F[X])
    (h : ∀ i, f.eval (x i) = 0) : Targets.splitPoly x ∣ f := by
  change Lagrange.nodal Finset.univ x ∣ f
  have hm : (Lagrange.nodal Finset.univ x).Monic := Lagrange.nodal_monic
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  apply eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hx.injOn
  · simpa only [Lagrange.degree_nodal] using degree_modByMonic_lt f hm
  · intro i _
    rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, h i, Lagrange.eval_nodal_at_node
      (Finset.mem_univ i), zero_mul, sub_zero]

/-- Evaluation at distinct nodes identifies the actual quotient with the product algebra. -/
noncomputable def splitEvalEquiv {F : Type*} [Field F] {r : ℕ}
    (x : Fin r → F) (hx : Function.Injective x) :
    AdjoinRoot (Targets.splitPoly x) ≃ₐ[F] (Fin r → F) := by
  refine AlgEquiv.ofBijective (splitEvalHom x) ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective b
    apply AdjoinRoot.mk_eq_mk.mpr
    apply splitPoly_dvd_of_eval_eq_zero x hx
    intro i
    have he := congrFun hab i
    rw [splitEvalHom_mk, splitEvalHom_mk] at he
    rw [eval_sub, he, sub_self]
  · intro w
    refine ⟨AdjoinRoot.mk (Targets.splitPoly x) (Lagrange.interpolate Finset.univ x w), ?_⟩
    funext i
    rw [splitEvalHom_mk, Lagrange.eval_interpolate_at_node w hx.injOn (Finset.mem_univ i)]

@[simp] theorem splitEvalEquiv_mk {F : Type*} [Field F] {r : ℕ}
    (x : Fin r → F) (hx : Function.Injective x) (f : F[X]) (i : Fin r) :
    splitEvalEquiv x hx (AdjoinRoot.mk (Targets.splitPoly x) f) i = f.eval (x i) :=
  splitEvalHom_mk x f i

/-- Trace is invariant under the evaluation equivalence. -/
theorem proveSplitQuotientTrace : Targets.SplitQuotientTraceStatement := by
  intro F _ r _ x hx f
  let a := AdjoinRoot.mk (Targets.splitPoly x) f
  let e := splitEvalEquiv x hx
  calc
    Algebra.trace F _ a = Algebra.trace F _ (e a) := (Algebra.trace_eq_of_algEquiv e a).symm
    _ = ∑ i, e a i := proveProductTrace F r (e a)
    _ = ∑ i, f.eval (x i) := Finset.sum_congr rfl (fun i _ => splitEvalEquiv_mk x hx f i)

end TraceCriterion.Results
