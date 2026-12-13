# Lean 4 Formalizations (`TraceCriterion`)

This directory contains the single canonical Lean `v4.36.0` / Mathlib project accompanying all six manuscripts in [`../preprints/`](../preprints/).

## Structure

- [`TraceCriterion.lean`](TraceCriterion.lean) and `TraceCriterion/*.lean` (`118` modules): Complete formalization of **Paper 0** (*Counting mixed conic sections on elliptic curves and traces in a genus-two family*; proof index in [`../preprints/00-mixed-conic-sections-genus-two/FORMAL_PROOFS.txt`](../preprints/00-mixed-conic-sections-genus-two/FORMAL_PROOFS.txt)).
- [`TraceCriterion/ClassicalBarrierClosures.lean`](TraceCriterion/ClassicalBarrierClosures.lean): **116** zero-`sorry` algebraic supporting lemmas across **Papers 1–5** (Waves 1–14).
- [`TraceCriterion/Paper5Solution.lean`](TraceCriterion/Paper5Solution.lean): **10** zero-`sorry` end-to-end headline theorems for **Paper 5** (Two-Prime Absolute Irreducibility over arbitrary char-$q$ fields, `ZMod 3` & `ZMod 5` Scholze corollaries, `Hom_G(⋀² V, 1) = 0`, Universal-Coefficients cokernel $q$-torsion, three-ring character tables, Atkin–Lehner parity splitting, and exact Mordell–Weil Lutz / 9-torsion point identities).
- [`ComparatorChallenges/`](ComparatorChallenges/): Palomar / [`leanprover/comparator`](https://github.com/leanprover/comparator) trusted Mathlib-only challenge specification ([`Paper5.lean`](ComparatorChallenges/Paper5.lean)) and configuration ([`Paper5.json`](ComparatorChallenges/Paper5.json)).
- [`scripts/`](scripts/): Kernel axiom audits ([`AuditPaper0.lean`](scripts/AuditPaper0.lean), [`AuditPapers1To5.lean`](scripts/AuditPapers1To5.lean)) and statement-equality verifier ([`verify_comparator_spec.py`](scripts/verify_comparator_spec.py)).

## Build & Verify

From `lean/` with [`elan`](https://lean-lang.org/install/) installed:

```bash
# Download prebuilt Mathlib oleans
lake exe cache get

# Build Paper 0 + Papers 1–5 proof modules + Paper 5 challenge spec
lake build TraceCriterion TraceCriterion.ClassicalBarrierClosures TraceCriterion.Paper5Solution ComparatorChallenges.Paper5

# Audit zero nonstandard axioms & zero sorryAx across ALL modules
lake env lean scripts/AuditPaper0.lean
lake env lean scripts/AuditPapers1To5.lean

# Verify exact statement correspondence for ComparatorChallenges/Paper5.json
python3 scripts/verify_comparator_spec.py
```

If [`comparator`](https://github.com/leanprover/comparator) is installed on `PATH`, also run:

```bash
lake env comparator ComparatorChallenges/Paper5.json
```
