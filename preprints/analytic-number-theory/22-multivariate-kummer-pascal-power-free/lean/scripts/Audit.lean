import Lean
import Paper22

open Lean

/-!
Strict audit script for Paper 22:
- Verifies exact typed signatures of all exported theorems in `Paper22.KummerPascal`.
- Verifies every theorem uses ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
  — ZERO `sorryAx`, ZERO `Lean.ofReduceBool` (`native_decide`).
-/

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

#check (Paper22.vandermonde_general :
  ∀ (m n r : Nat),
    Paper22.sumRange (fun i => Paper22.choose m i * Paper22.choose n (r - i)) (r + 1) =
    Paper22.choose (m + n) r)
#check (Paper22.kummer_pascal_step :
  ∀ (m r a : Nat), r + 1 ≤ m → a + 2 ≤ m →
    Paper22.choose (m - r) (m - 1 - a) =
      Paper22.choose (m - 1 - r) (m - 1 - a) + Paper22.choose (m - 1 - r) (m - 2 - a))
#check (Paper22.blowup_two_term_ideal :
  ∀ (H E : Int) (j : Nat),
    ∃ Q : Int, (H + E) ^ (j + 1) - (H ^ (j + 1) + H ^ j * E) = Q * (E * (H + E)))
#check (Paper22.blowup_two_term_quot :
  ∀ (H E : Int), E * (H + E) = 0 → ∀ (j : Nat),
    (H + E) ^ (j + 1) = H ^ (j + 1) + H ^ j * E)
#check (Paper22.binomial_theorem_nat :
  ∀ (a b n : Nat),
    Paper22.sumRange (fun j => Paper22.choose n j * a ^ j * b ^ (n - j)) (n + 1) = (a + b) ^ n)
#check (Paper22.kummer_dominant_binom_sum :
  ∀ (m r k : Nat), r ≤ m →
    Paper22.sumRange (fun j => Paper22.choose (m - r) j * k ^ j) (m - r + 1) = (k + 1) ^ (m - r))
#check (Paper22.general_position_pigeonhole :
  ∀ (r k s : Nat) (f e : Nat → Nat),
    2 ≤ r → 1 ≤ k →
    Paper22.sumRange f s ≤ r - 1 →
    k ≤ Paper22.sumRange (fun i => f i * e i) s →
    ∃ i, i < s ∧ (k + r - 2) / (r - 1) ≤ e i)
#check (Paper22.pigeonhole_ceil_ge_two :
  ∀ (r k : Nat), 2 ≤ r → r ≤ k → 2 ≤ (k + r - 2) / (r - 1))
#check (Paper22.projective_lattice_minima_lower :
  ∀ (s m q C : Nat) (mu : Nat → Nat),
    1 ≤ q → 1 ≤ m → m ≤ s + 1 →
    (∀ j, j < s + 1 → mu j ≤ q) →
    q ^ s ≤ C * Paper22.prodRange mu (s + 1) →
    q ^ (m - 1) ≤ C * Paper22.prodRange mu m)
#check (Paper22.projective_lattice_endpoint_convexity :
  ∀ (P q s m : Nat), 2 ≤ m → m ≤ s + 1 →
    P ^ m * q ^ (s + 1 - m) ≤ max (P ^ 2 * q ^ (s - 1)) (P ^ (s + 1)))
#check (Paper22.binomial_entropy_nat :
  ∀ (N K : Nat), K ≤ N → 1 ≤ N →
    N ^ N ≤ (N + 1) * Paper22.choose N K * K ^ K * (N - K) ^ (N - K))

private def targets : List Name :=
  [ `Paper22.vandermonde_general,
    `Paper22.kummer_pascal_step,
    `Paper22.blowup_two_term_ideal,
    `Paper22.blowup_two_term_quot,
    `Paper22.binomial_theorem_nat,
    `Paper22.kummer_dominant_binom_sum,
    `Paper22.general_position_pigeonhole,
    `Paper22.pigeonhole_ceil_ge_two,
    `Paper22.projective_lattice_minima_lower,
    `Paper22.projective_lattice_endpoint_convexity,
    `Paper22.binomial_entropy_nat ]

#eval show MetaM Unit from do
  for n in targets do
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError s!"AUDIT FAILURE: {n} depends on disallowed axiom {ax}"
  IO.println s!"PAPER 22 LEAN AUDIT PASS: {targets.length} universal theorems verified (standard axioms only, zero sorry, zero native_decide)."
