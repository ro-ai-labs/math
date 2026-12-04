import TraceCriterion.Newton

open Polynomial TraceCriterion.Results

#check (quotient_root_leftMulMatrix :
  ∀ {F : Type} [Field F] {f : F[X]} (hm : f.Monic),
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.root f) =
      Matrix.of (fun i j : Fin f.natDegree =>
        if (j : ℕ) + 1 = f.natDegree then -f.coeff i else if (i : ℕ) = j + 1 then 1 else 0))

#check (quintic_quotient_trace_mk :
  ∀ {F : Type} [Field F] {f : F[X]}, f.Monic → f.natDegree = 5 → ∀ (g : F[X]),
    let r := g %ₘ f
    let a := f.coeff 4
    let b := f.coeff 3
    let c := f.coeff 2
    let d := f.coeff 1
    Algebra.trace F (AdjoinRoot f) (AdjoinRoot.mk f g) =
      r.coeff 0 * 5 + r.coeff 1 * (-a) + r.coeff 2 * (a ^ 2 - 2 * b) +
        r.coeff 3 * (-a ^ 3 + 3 * a * b - 3 * c) +
        r.coeff 4 * (a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 + 4 * a * c - 4 * d))

#print axioms quintic_companion_trace_powers
#print axioms quotient_root_leftMulMatrix
#print axioms quotient_trace_mk_eq_sum
#print axioms quintic_companion_eq_reindex_leftMulMatrix
#print axioms quintic_quotient_trace_powers
#print axioms quintic_quotient_trace_mk
