# Elliptic Eisenstein Periods in Odd Rank and a Simple Hecke Zero in Degree Six

[Read Paper 06](higher_rank_elliptic_sczech_cocycles.pdf) · [LaTeX source](higher_rank_elliptic_sczech_cocycles.tex) · [Single-orbit figure](figures/fig8_higher_rank_sl3_shintani.pdf)

Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3

## Main results

For the Gaussian and Eisenstein integers, Paper 06 evaluates a single elliptic Eisenstein class on two kinds of commuting cycles.

- **Unipotent cycles.** In odd rank these periods determine the dimension of the span of torsion classes. The classes and their complex conjugates account for the full image of restriction to the unipotent radicals of hyperplane stabilizers. At rank three this gives lower bounds of 62 and 114 for the second Betti numbers at the Gaussian and Eisenstein prime levels of norms 5 and 7, respectively.
- **Unit cycles.** Alternating the shifts in a family of monogenic orders leaves a Vandermonde determinant times one elliptic series. For general units, integration on a compact logarithmic torus identifies the period with a continued norm series. The single-orbit estimate in the figure is a separate result.
- **Central values.** Four cycles give nonzero values of degree-six Hecke series. In the second field a character of conductor norm 19 has an exact central zero. Three nonzero terms cancel on the elliptic curve. An independent interval bound gives $1.162969 \le |L'(1)| \le 1.162981$.

## Verification

Run the following commands from this directory. The [Lean module](lean/Paper6/HigherRankSczech.lean) checks algebraic identities for determinants, changes of vertices, torus pairings, boundary cancellation and the cubic Vandermonde calculation. Its 23 named theorems generate 38 audited theorem declarations. The proofs of the Fourier comparison, restriction theorem, general odd-rank formula and analytic estimates are in the manuscript.

```bash
(cd lean && lake build Paper6 && lake env lean scripts/Audit.lean)
```

The Python audit recomputes the [recorded results](../../../python/results/higher_rank_sczech_audit.json). Run with assertions enabled. Use `--out` for a separate JSON file or omit `--dry-run` to update the recorded file.

```bash
cd ../../../python
python3 -m pip install -e '.[dev]'
python3 scripts/audit_higher_rank_sczech.py --dry-run
python3 -m pytest -q tests/test_higher_rank_sczech.py
python3 scripts/generate_paper6_figure.py
```

| Computation | Source | Check |
| --- | --- | --- |
| Alternating flag sums | [Rank 3 and 5 examples](../../../python/scripts/verify_paper6_alternation.py) | 1,236 rational constant terms |
| Rings, units and characters | [Field arithmetic](../../../python/src/ecdlp_barriers/higher_rank_fields.py) | Ideal counts, Gauss powers, finite characters, unit boxes and conductor factors |
| Nonzero periods | [Division-point evaluation](../../../python/scripts/verify_paper6_values.py) | Exact arithmetic in the two quadratic fields |
| Central cancellation | [Norm 19 calculation](../../../python/scripts/verify_paper6_zero.py) | Laurent corrections, three nonzero residues and six zero column sums |
| Simple zero | [Mellin integration](../../../python/src/ecdlp_barriers/higher_rank_derivative.py) | 8,000 coefficients, 224-bit balls and explicit tail bounds, given exact vanishing |
| Numerical diagnostics | [Elliptic series and orbit sums](../../../python/src/ecdlp_barriers/higher_rank_sczech.py) | Cross-checks of the cocycle, periods and both orientations of the boundary sum |

## Citation

```bibtex
@misc{Neon2026HigherRankSczech,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Elliptic Eisenstein Periods in Odd Rank and a Simple Hecke Zero in Degree Six},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/automorphic-cohomology/06-higher-rank-elliptic-sczech-cocycles}}
}
```
