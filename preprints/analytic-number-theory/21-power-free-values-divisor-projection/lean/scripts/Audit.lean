import Lean
import Paper21

open Lean

/-!
Strict audit script for Paper 21:
- Verifies exact typed signatures of all 13 core universal algebraic/combinatorial theorems.
- Verifies every theorem uses ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
  — ZERO `sorryAx`, ZERO `Lean.ofReduceBool` (`native_decide`).
-/

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

-- Exact typed signature guards
#check (Paper21.vandermonde_general :
  ∀ (m n r : Nat),
    Paper21.sumRange (fun i => Paper21.choose m i * Paper21.choose n (r - i)) (r + 1) =
    Paper21.choose (m + n) r)
#check (Paper21.vandermonde_finite :
  ∀ (h : Nat), 1 ≤ h →
    Paper21.sumRange (fun j => Paper21.choose h (j + 1) * Paper21.choose (h - 1) j) h =
    Paper21.choose (2 * h - 1) h)
#check (Paper21.vandermonde_ruled :
  ∀ (h : Nat), 1 ≤ h →
    Paper21.sumRange (fun i => Paper21.choose h i * Paper21.choose (h - 1) i) h =
    Paper21.choose (2 * h - 1) h)
#check (Paper21.vandermonde_ambient :
  ∀ (d : Nat), 2 ≤ d →
    Paper21.sumRange (fun j => Paper21.choose d (j + 1) * Paper21.choose (d - 2) j) (d - 1) =
    Paper21.choose (2 * d - 2) (d - 1))
#check (Paper21.ruled_sum_ge_central :
  ∀ (d h : Nat), 1 ≤ h → Paper21.choose (2 * h - 1) h ≤ Paper21.ruledSum d h)
#check (Paper21.ruled_sum_ge_linear :
  ∀ (d h : Nat), 1 ≤ h → h ≤ d → (d - h) * (2 ^ h - 1 - h) ≤ Paper21.ruledSum d h)
#check (Paper21.curve_balanced_degree :
  ∀ (d k : Nat), 5 ≤ d → 2 ≤ k → 4 * k - 1 ≤ 2 + d * (k - 1))
#check (Paper21.curve_balanced_degree_quartic :
  ∀ (k : Nat), 2 ≤ k → 2 * (2 * k - 1) = 2 + 4 * (k - 1))
#check (Paper21.tangent_line_identity :
  ∀ (p q : Int) (h : Nat),
    (h : Int) * p ^ (h + 1) + q ^ (h + 1) - ((h : Int) + 1) * p ^ h * q =
      (p - q) * (p - q) *
        Paper21.sumRangeInt (fun j => ((j : Int) + 1) * p ^ j * q ^ (h - 1 - j)) h)
#check (Paper21.central_binom_step :
  ∀ (h : Nat), 1 ≤ h →
    (h + 1) * Paper21.choose (2 * h + 1) (h + 1) =
      2 * (2 * h + 1) * Paper21.choose (2 * h - 1) h)
#check (Paper21.tangent_line_T0_nonneg :
  ∀ (p q : Int), 0 ≤ p → 0 ≤ q → ∀ (h : Nat),
    ((h : Int) + 1) * p ^ h * q ≤ (h : Int) * p ^ (h + 1) + q ^ (h + 1))
#check (Paper21.central_binom_lower :
  ∀ (h : Nat), 9 ≤ h →
    324 * h * Paper21.choose (2 * h - 1) h * Paper21.choose (2 * h - 1) h ≥ 25 * 16 ^ h)
#check (Paper21.balanced_height_cancellation :
  ∀ (a d k : Int), a * k + (d - k * a) * 1 = d)

private def targets : List Name :=
  [ `Paper21.vandermonde_general,
    `Paper21.vandermonde_finite,
    `Paper21.vandermonde_ruled,
    `Paper21.vandermonde_ambient,
    `Paper21.ruled_sum_ge_central,
    `Paper21.ruled_sum_ge_linear,
    `Paper21.curve_balanced_degree,
    `Paper21.curve_balanced_degree_quartic,
    `Paper21.tangent_line_identity,
    `Paper21.tangent_line_T0_nonneg,
    `Paper21.central_binom_step,
    `Paper21.central_binom_lower,
    `Paper21.balanced_height_cancellation ]

#eval show MetaM Unit from do
  for n in targets do
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError s!"AUDIT FAILURE: {n} depends on disallowed axiom {ax}"
  IO.println s!"PAPER 21 LEAN AUDIT PASS: {targets.length} universal theorems verified (standard axioms only, zero sorry, zero native_decide)."
