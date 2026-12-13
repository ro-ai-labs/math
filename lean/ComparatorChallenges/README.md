# [Comparator](https://github.com/leanprover/comparator) Challenges

This directory contains Palomar / Comparator trusted challenge specifications and JSON configurations isolating headline theorem statements (importing only `Mathlib`) from their proof modules in `TraceCriterion/`.

## Verifying with `leanprover/comparator`

Install [`comparator`](https://github.com/leanprover/comparator), `landrun`, and a toolchain-matched `lean4export`, and make them available on `PATH`. Then, from `lean/`:

```bash
lake exe cache get
lake build ComparatorChallenges.Paper5 TraceCriterion.Paper5Solution
lake env comparator ComparatorChallenges/Paper5.json
```

## Lightweight Verification Without `comparator`

From `lean/`, run both the Lean kernel axiom audit and the static statement-correspondence check:

```bash
lake env lean scripts/AuditPapers1To5.lean
python3 scripts/verify_comparator_spec.py
```

| Config | Challenge Module | Solution Module | Headline Theorems | Permitted Axioms |
| :--- | :--- | :--- | ---: | :--- |
| [`Paper5.json`](Paper5.json) | [`ComparatorChallenges.Paper5`](Paper5.lean) | [`TraceCriterion.Paper5Solution`](../TraceCriterion/Paper5Solution.lean) | 10 | `propext`, `Quot.sound`, `Classical.choice` |
