# Comparator Challenge Specification (Paper 05)

This directory contains the Mathlib-only Palomar / [`leanprover/comparator`](https://github.com/leanprover/comparator) challenge specification for Paper 05:

- [`Paper5.lean`](Paper5.lean) — Trusted definitions and 10 headline theorem statements (with deliberate `sorry`s, importing `Mathlib` only, in namespace `TraceCriterion.Paper5`).
- [`Paper5.json`](Paper5.json) — Machine-readable Comparator manifest linking `ComparatorChallenges.Paper5` to the zero-`sorry` end-to-end solution module [`../Paper5/Solution.lean`](../Paper5/Solution.lean) and restricting axioms to `[propext, Quot.sound, Classical.choice]`.

## Verification

```bash
cd ..
lake build Paper5 ComparatorChallenges.Paper5
lake env lean scripts/Audit.lean
python3 scripts/verify_comparator_spec.py
# Optional (if leanprover/comparator is installed):
lake env comparator ComparatorChallenges/Paper5.json
```
