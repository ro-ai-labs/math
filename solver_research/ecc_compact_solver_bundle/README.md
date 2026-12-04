# Compact relation solver and mathematical continuation

Start with `ecc_mathematical_analysis.md` for the mathematical proofs and `ecc_compact_solver_results.md` for the executed continuation. The previous five-point report and dependency snapshot remain included for provenance.

## Setup and bounded reproduction

The recorded environment is Python 3.12.16 on Linux. Binary dependencies are not bundled.

```bash
python -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python verify_manifest.py
python reproduce_compact_solver.py
```

This runs941 known-root polynomial checks for the quadratic-character trace identity and two unhinted compact point-decomposition solves. It saves fresh results separately. It calls no private-scalar extraction procedure.

The mathematical note proves a narrow obstruction to homomorphic transfer into the chosen norm-one torus, explains the four-dimensional conic family, and derives an exact compact trace condition for actual rational-point membership. The new quadratic-character condition has not been benchmarked as an unknown-input solver enhancement. The tested occupancy trace is a different constraint.

## Main new artifacts

- `compact_solver_research/baseline/compact_solver_corpus.json`: all22 fixed targets and test-only reference metadata.
- `compact_solver_research/alternative/compact_inline_matched_results.json`:14 completed compact outcomes and8 unresolved larger cases.
- `compact_solver_research/named_quintic_solver.py`: named-gate modes with minimal public inputs, pruning and optional occupancy trace.
- `compact_solver_research/trace_results.json`: four paired occupancy-trace controls.
- `compact_solver_research/quadratic_character_trace.py`: elementary finite-polynomial checker for the new trace proposition.
- `compact_solver_research/review_arithmetic_results.json`: saved60-assignment arithmetic checks from the interrupted review.

All completed compact results match the reference and all returned witnesses verify. Timeouts are not negative answers. The independent-review agent was interrupted by an automated cybersecurity filter; its final review is incomplete, and no final REVIEW.md is claimed. Details, including serialization fixes and single-pass timing caveats, are in the computational record.

See the source CLI help for individual reruns. Install `cvc5-gpl`, not the ordinary wheel, for the finite-field backend. The old source modules are included as unchanged dependencies; the new reproducer does not execute their scalar routines.
