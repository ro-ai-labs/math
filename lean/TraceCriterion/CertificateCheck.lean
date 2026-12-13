import TraceCriterion.RelationConverse
import Mathlib.RingTheory.Polynomial.Dickson

/-! Verification of supplied signed decompositions on the normalized E₇ chart.
The statement fixes the target and the allowed Dickson fibers independently of the
witness. A witness supplies five signed points, a normalized conic and the five
nonleading coefficients of a monic quintic. Everything in the witness is checked. -/

open Polynomial
open scoped BigOperators

namespace TraceCriterion.CertificateCheck

open Results

structure Statement (p : ℕ) where
  r : ZMod p
  yR : ZMod p
  degree : ℕ
  fibers : List (ZMod p)

structure Witness (p : ℕ) where
  /-- In order: a₂, a₁, a₀, s, t. -/
  c : Fin 5 → ZMod p
  /-- Ascending coefficients of the residual quintic below its monic leading term. -/
  q : Fin 5 → ZMod p
  x : Fin 5 → ZMod p
  y : Fin 5 → ZMod p

variable {p : ℕ}

private def aVal (w : Witness p) (z : ZMod p) :=
  z ^ 3 + w.c 0 * z ^ 2 + w.c 1 * z + w.c 2

private def bVal (w : Witness p) (z : ZMod p) :=
  w.c 3 * z + w.c 4

private def qVal (w : Witness p) (z : ZMod p) :=
  z ^ 5 + w.q 4 * z ^ 4 + w.q 3 * z ^ 3 + w.q 2 * z ^ 2 + w.q 1 * z + w.q 0

/-- The actual polynomial encoded by the witness. -/
noncomputable def quintic (w : Witness p) : (ZMod p)[X] :=
  X ^ 5 + C (w.q 4) * X ^ 4 + C (w.q 3) * X ^ 3 +
    C (w.q 2) * X ^ 2 + C (w.q 1) * X + C (w.q 0)

private def dicksonPair (z : ZMod p) : ℕ → ZMod p × ZMod p
  | 0 => (2, z)
  | n + 1 =>
    let (a, b) := dicksonPair z n
    (b, z * b - a)

/-- Value of Dₙ, with D₀ = 2 and D₁ = X. -/
def dicksonVal (n : ℕ) (z : ZMod p) := (dicksonPair z n).1

private theorem dicksonPair_spec (z : ZMod p) (n : ℕ) :
    dicksonPair z n = ((dickson 1 (1 : ZMod p) n).eval z,
      (dickson 1 (1 : ZMod p) (n + 1)).eval z) := by
  induction n with
  | zero => simp [dicksonPair]; ring
  | succ n ih => simp [dicksonPair, ih, dickson_add_two]

theorem dicksonVal_eq_eval (n : ℕ) (z : ZMod p) :
    dicksonVal n z = (dickson 1 (1 : ZMod p) n).eval z := by
  simp [dicksonVal, dicksonPair_spec]

private abbrev guards (s : Statement p) (w : Witness p) : Prop :=
  p.Prime ∧ 5 < p ∧ p ≠ 7 ∧
  s.yR ^ 2 = s.r ^ 3 + 7 ∧
  aVal w s.r - s.yR * bVal w s.r = 0 ∧ bVal w s.r ≠ 0 ∧
  dicksonVal s.degree s.r ∉ s.fibers ∧
  (∀ i j : Fin 6, (Fin.cons s.r w.x : Fin 6 → ZMod p) i = (Fin.cons s.r w.x : Fin 6 → ZMod p) j → i = j) ∧
  ∀ i, w.y i ^ 2 = w.x i ^ 3 + 7 ∧ w.y i ≠ 0 ∧
    qVal w (w.x i) = 0 ∧ bVal w (w.x i) ≠ 0 ∧
    aVal w (w.x i) + bVal w (w.x i) * w.y i = 0 ∧
    dicksonVal s.degree (w.x i) ∈ s.fibers

/-- The nonzero-square guard on the five supplied abscissae, evaluated in the base field.
It can reject an extension certificate's roots before any prime-field ordinates are supplied. -/
def checkRootLifts (x : Fin 5 → ZMod p) : Bool :=
  decide (∀ i, (x i ^ 3 + 7) ^ ((p - 1) / 2) = 1)

/-- Decide the field, distinctness, anchor, curve, root, incidence and membership checks. -/
def check (s : Statement p) (w : Witness p) : Bool :=
  checkRootLifts w.x && decide (guards s w)

/-- Mathematical meaning of acceptance, stated for the very points and coefficients supplied. -/
structure Valid [Fact p.Prime] (s : Statement p) (w : Witness p) : Prop where
  nonsingular : (shortWeierstrassSeven (ZMod p)).Δ ≠ 0
  target_on_curve : s.yR ^ 2 = s.r ^ 3 + 7
  points_on_curve : ∀ i, w.y i ^ 2 = w.x i ^ 3 + 7
  distinct : Function.Injective (Fin.cons s.r w.x)
  monic : (quintic w).Monic
  degree : (quintic w).natDegree = 5
  squarefree : Squarefree (quintic w)
  splits : (quintic w).Splits
  anchor_separate : (quintic w).eval s.r ≠ 0
  roots : ∀ i, (quintic w).IsRoot (w.x i)
  factorization : quintic w = Targets.splitPoly w.x
  character_trace : Algebra.trace (ZMod p) (AdjoinRoot (quintic w))
    (AdjoinRoot.mk (quintic w) (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p)
  norm_identity : conicNorm w.c = (X - C s.r) * quintic w
  anchor : (Targets.conicA w.c).eval s.r - s.yR * (Targets.conicB w.c).eval s.r = 0
  anchor_denominator : (Targets.conicB w.c).eval s.r ≠ 0
  anchor_outside : (dickson 1 (1 : ZMod p) s.degree).eval s.r ∉ s.fibers
  membership : ∀ i, (dickson 1 (1 : ZMod p) s.degree).eval (w.x i) ∈ s.fibers
  incidences : ∀ i, (Targets.conicA w.c).eval (w.x i) +
    (Targets.conicB w.c).eval (w.x i) * w.y i = 0
  signed : ∀ i, w.y i ≠ 0 ∧ (Targets.conicB w.c).eval (w.x i) ≠ 0 ∧
    w.y i = signedOrdinate (Targets.conicA w.c) (Targets.conicB w.c) (w.x i)
  projective_sum : (∑ i, shortWeierstrassSevenPoint nonsingular (points_on_curve i)) =
    shortWeierstrassSevenPoint nonsingular target_on_curve

/-- Boolean acceptance implies a decomposition in mathlib's projective elliptic curve group. -/
theorem check_sound (s : Statement p) (w : Witness p) (ha : check s w = true) :
    ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩; Valid s w := by
  obtain ⟨hp, h5, h7, hR, hanchor, hbR, hout, hdis, hpts⟩ :=
    of_decide_eq_true (p := guards s w) (Bool.and_eq_true_iff.mp ha).2
  have : Fact p.Prime := ⟨hp⟩
  let hΔ := shortWeierstrassSeven_discriminant_ne_zero p hp h5 h7
  have hA (z : ZMod p) : (Targets.conicA w.c).eval z = aVal w z := by
    simp [Targets.conicA, aVal]
  have hB (z : ZMod p) : (Targets.conicB w.c).eval z = bVal w z := by
    simp [Targets.conicB, bVal]
  have hx₆ : Function.Injective (Fin.cons s.r w.x) := fun _ _ h => hdis _ _ h
  have hx : Function.Injective w.x := hx₆.comp (Fin.succ_injective 5)
  have hy (i) := (hpts i).1
  have hinc (i) : (Targets.conicA w.c).eval (w.x i) +
      (Targets.conicB w.c).eval (w.x i) * w.y i = 0 := by
    rw [hA, hB]; exact (hpts i).2.2.2.2.1
  have hneg : (-s.yR) ^ 2 = s.r ^ 3 + 7 := by simpa only [neg_sq] using hR
  have hanch : (Targets.conicA w.c).eval s.r - s.yR * (Targets.conicB w.c).eval s.r = 0 := by
    rwa [hA, hB]
  have hanch' : (Targets.conicA w.c).eval s.r + (Targets.conicB w.c).eval s.r * (-s.yR) = 0 := by
    simpa only [mul_neg, neg_mul, sub_eq_add_neg, mul_comm] using hanch
  let xs : Fin 6 → ZMod p := Fin.cons s.r w.x
  let ys : Fin 6 → ZMod p := Fin.cons (-s.yR) w.y
  have hcurve (i : Fin 6) : ys i ^ 2 = xs i ^ 3 + 7 := Fin.cases hneg hy i
  have hinc₆ (i : Fin 6) : (Targets.conicA w.c).eval (xs i) +
      (Targets.conicB w.c).eval (xs i) * ys i = 0 := Fin.cases hanch' hinc i
  have hnorm := conic_norm_eq_splitPoly_of_incidence w.c xs ys hx₆ hcurve hinc₆
  have hnorm' : conicNorm w.c = (X - C s.r) * Targets.splitPoly w.x := by
    simpa only [Targets.splitPoly, xs, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using hnorm
  have hroot (i) : (quintic w).IsRoot (w.x i) := by
    simpa [IsRoot, quintic, qVal] using (hpts i).2.2.1
  have hdiv : Targets.splitPoly w.x ∣ quintic w :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hx) (fun i => dvd_iff_isRoot.mpr (hroot i))
  have hm : (quintic w).Monic := by unfold quintic; monicity!
  have hd : (quintic w).natDegree ≤ 5 := by unfold quintic; compute_degree!
  have hdeg : (Targets.splitPoly w.x).natDegree = 5 := by
    change (Lagrange.nodal Finset.univ w.x).natDegree = 5
    rw [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  have hmon : (Targets.splitPoly w.x).Monic := monic_prod_X_sub_C w.x Finset.univ
  have hfactor := (eq_of_dvd_of_natDegree_le_of_leadingCoeff hdiv (by rwa [hdeg])
    (hmon.leadingCoeff.trans hm.leadingCoeff.symm)).symm
  have hsq : Squarefree (Targets.splitPoly w.x) :=
    (separable_prod_X_sub_C_iff.mpr hx).squarefree
  have hr : (Targets.splitPoly w.x).eval s.r ≠ 0 := by
    simp only [Targets.splitPoly, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_ne_zero_iff]
    intro i _
    exact sub_ne_zero.mpr fun h => Fin.succ_ne_zero i ((hx₆ (show xs i.succ = xs 0 from h.symm)))
  have hb (i) : (Targets.conicB w.c).eval (w.x i) ≠ 0 := by rw [hB]; exact (hpts i).2.2.2.1
  have hsign (i) : w.y i = signedOrdinate (Targets.conicA w.c) (Targets.conicB w.c) (w.x i) := by
    apply (eq_div_iff (hb i)).mpr
    rw [mul_comm (w.y i), eq_neg_iff_add_eq_zero, add_comm]
    exact hinc i
  obtain ⟨_, hyy, hsum⟩ := norm_residual_points_sum_of_roots hΔ w.c _ hmon hsq hdeg
    w.x hx rfl s.r (-s.yR) hr hneg hanch' hnorm'
  have hlifts : ∀ i, (w.x i ^ 3 + 7) ^ ((p - 1) / 2) = 1 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
  refine ⟨hp, {
    nonsingular := hΔ
    target_on_curve := hR
    points_on_curve := hy
    distinct := hx₆
    monic := hm
    degree := by rwa [hfactor]
    squarefree := by rwa [hfactor]
    splits := by rw [hfactor, Targets.splitPoly]; exact Splits.prod fun i _ => Splits.X_sub_C _
    anchor_separate := by rwa [hfactor]
    roots := hroot
    factorization := hfactor
    character_trace := ?_
    norm_identity := by rwa [hfactor]
    anchor := hanch
    anchor_denominator := by rwa [hB]
    anchor_outside := by rwa [← dicksonVal_eq_eval]
    membership := fun i => by rw [← dicksonVal_eq_eval]; exact (hpts i).2.2.2.2.2
    incidences := hinc
    signed := fun i => ⟨(hpts i).2.1, hb i, hsign i⟩
    projective_sum := ?_ }⟩
  · rw [hfactor, ← map_pow (AdjoinRoot.mk (Targets.splitPoly w.x)) _ _,
      split_quotient_trace (ZMod p) 5 (by decide) w.x hx]
    simp [hlifts]
  · rw [short_curve_point_neg hΔ hR hneg, neg_neg] at hsum
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hsum
    unfold shortWeierstrassSevenPoint
    apply congrArg WeierstrassCurve.Projective.Point.fromAffine
    simp only [hsign i]

/-- At each of the paper's three nonliftable abscissae over F₁₃, no base-field
ordinate satisfies the curve equation. -/
theorem f13_no_ordinate :
    ∀ x : ZMod 13, x ∈ ([2, 5, 6] : List (ZMod 13)) →
      ∀ y : ZMod 13, y ^ 2 ≠ x ^ 3 + 7 := by decide

/-- All signed witnesses with even one of the three obstructed abscissae are rejected,
irrespective of their conic, other points, or membership description. -/
theorem f13_reject (s : Statement 13) (w : Witness 13) (i : Fin 5)
    (hx : w.x i ∈ ([2, 5, 6] : List (ZMod 13))) : check s w = false := by
  cases h : check s w with
  | false => rfl
  | true =>
    obtain ⟨hp, valid⟩ := check_sound s w h
    have : Fact (Nat.Prime 13) := ⟨hp⟩
    exact False.elim (f13_no_ordinate _ hx _ (valid.points_on_curve i))

end TraceCriterion.CertificateCheck
