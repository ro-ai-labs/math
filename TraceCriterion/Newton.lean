import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FinCases
import TraceCriterion.NewtonMatrix

open Polynomial
open scoped BigOperators

namespace TraceCriterion.Results

/-- In the power basis of the monic quotient, multiplication by the class of
`X` has the companion matrix of the modulus. -/
theorem quotient_root_leftMulMatrix {F : Type*} [Field F] {f : F[X]} (hm : f.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.root f) =
      Matrix.of (fun i j : Fin f.natDegree =>
        if (j : ℕ) + 1 = f.natDegree then -f.coeff i else if (i : ℕ) = j + 1 then 1 else 0) := by
  let pb := AdjoinRoot.powerBasis' hm
  have hmin : pb.minpolyGen = f := by
    rw [PowerBasis.minpolyGen_eq]
    change minpoly F (AdjoinRoot.root f) = f
    rw [AdjoinRoot.minpoly_root hm.ne_zero, hm.leadingCoeff, inv_one, map_one, mul_one]
  change Algebra.leftMulMatrix pb.basis pb.gen =
    Matrix.of (fun i j : Fin pb.dim =>
      if (j : ℕ) + 1 = pb.dim then -f.coeff i else if (i : ℕ) = j + 1 then 1 else 0)
  simpa only [hmin] using pb.leftMulMatrix

/-- The remainder coefficients are the power-basis coordinates of a quotient
element. The trace is the corresponding linear combination of power traces. -/
theorem quotient_trace_mk_eq_sum {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (g : F[X]) :
    Algebra.trace F (AdjoinRoot f) (AdjoinRoot.mk f g) =
      ∑ i : Fin f.natDegree, (g %ₘ f).coeff i *
        Algebra.trace F (AdjoinRoot f) (AdjoinRoot.root f ^ (i : ℕ)) := by
  let b := AdjoinRoot.powerBasisAux' hm
  let a := AdjoinRoot.mk f g
  have hbasis (i : Fin f.natDegree) : b i = AdjoinRoot.root f ^ (i : ℕ) :=
    (AdjoinRoot.powerBasis' hm).basis_eq_pow i
  calc
    _ = Algebra.trace F (AdjoinRoot f) (∑ i, b.repr a i • b i) :=
      congrArg (Algebra.trace F (AdjoinRoot f)) (b.sum_repr a).symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul, hbasis]
      apply Finset.sum_congr rfl
      intro i _
      simp only [b, a, AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]

/-- The explicit five-by-five companion matrix is the multiplication matrix
after identifying the degree index with `Fin 5`. -/
theorem quintic_companion_eq_reindex_leftMulMatrix {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : f.natDegree = 5) :
    quinticCompanion (f.coeff 4) (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0) =
      Matrix.reindexAlgEquiv F F (finCongr hdeg)
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.root f)) := by
  ext i j
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    quotient_root_leftMulMatrix hm, Matrix.of_apply, finCongr_symm_apply, Fin.val_cast,
    quinticCompanion, hdeg]
  split
  · fin_cases i <;> rfl
  · rfl

private theorem trace_reindexAlgEquiv {F : Type*} [Field F] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix m m F) :
    Matrix.trace (Matrix.reindexAlgEquiv F F e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => M i i)

private theorem trace_root_pow_eq_companion {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : f.natDegree = 5) (k : ℕ) :
    Algebra.trace F (AdjoinRoot f) (AdjoinRoot.root f ^ k) =
      Matrix.trace (quinticCompanion (f.coeff 4) (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0) ^ k) := by
  let b := AdjoinRoot.powerBasisAux' hm
  let M := Algebra.leftMulMatrix b (AdjoinRoot.root f)
  let e := Matrix.reindexAlgEquiv F F (finCongr hdeg)
  have he : quinticCompanion (f.coeff 4) (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0) = e M :=
    quintic_companion_eq_reindex_leftMulMatrix hm hdeg
  calc
    _ = Matrix.trace (Algebra.leftMulMatrix b (AdjoinRoot.root f ^ k)) :=
      Algebra.trace_eq_matrix_trace b _
    _ = Matrix.trace (M ^ k) := congrArg Matrix.trace (map_pow (Algebra.leftMulMatrix b) _ _)
    _ = Matrix.trace (e (M ^ k)) := (trace_reindexAlgEquiv (finCongr hdeg) (M ^ k)).symm
    _ = _ := by rw [map_pow, ← he]

/-- The traces of powers zero through five of the class of `X` in a monic
quintic quotient, expressed in the modulus coefficients. -/
theorem quintic_quotient_trace_powers {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : f.natDegree = 5) :
    let t (k : ℕ) := Algebra.trace F (AdjoinRoot f) (AdjoinRoot.root f ^ k)
    let a := f.coeff 4
    let b := f.coeff 3
    let c := f.coeff 2
    let d := f.coeff 1
    let e := f.coeff 0
    t 0 = 5 ∧ t 1 = -a ∧ t 2 = a ^ 2 - 2 * b ∧ t 3 = -a ^ 3 + 3 * a * b - 3 * c ∧
      t 4 = a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 + 4 * a * c - 4 * d ∧
      t 5 = -a ^ 5 + 5 * a ^ 3 * b - 5 * a * b ^ 2 - 5 * a ^ 2 * c + 5 * b * c + 5 * a * d - 5 * e := by
  simpa only [← trace_root_pow_eq_companion hm hdeg] using
    quintic_companion_trace_powers (f.coeff 4) (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0)

/-- The trace of any quintic quotient element can be read from its reduced
representative and the coefficients of the modulus. -/
theorem quintic_quotient_trace_mk {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : f.natDegree = 5) (g : F[X]) :
    let r := g %ₘ f
    let a := f.coeff 4
    let b := f.coeff 3
    let c := f.coeff 2
    let d := f.coeff 1
    Algebra.trace F (AdjoinRoot f) (AdjoinRoot.mk f g) =
      r.coeff 0 * 5 + r.coeff 1 * (-a) + r.coeff 2 * (a ^ 2 - 2 * b) +
        r.coeff 3 * (-a ^ 3 + 3 * a * b - 3 * c) +
        r.coeff 4 * (a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 + 4 * a * c - 4 * d) := by
  obtain ⟨ht0, ht1, ht2, ht3, ht4, _⟩ := quintic_quotient_trace_powers hm hdeg
  simp only [pow_zero] at ht0
  simp only [pow_one] at ht1
  let term (i : ℕ) :=
    (g %ₘ f).coeff i * Algebra.trace F (AdjoinRoot f) (AdjoinRoot.root f ^ i)
  calc
    _ = ∑ i : Fin f.natDegree, term i := quotient_trace_mk_eq_sum hm g
    _ = ∑ i : Fin 5, term i := by
      symm
      exact (finCongr hdeg).symm.sum_comp (fun i : Fin f.natDegree => term i)
    _ = _ := by
      simp [Fin.sum_univ_succ, term, ht0, ht1, ht2, ht3, ht4, add_assoc]

end TraceCriterion.Results
