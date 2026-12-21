# [Linking Numbers from Holonomy and Integral Sczech Characters](universal_bianchi_sczech_cocycles.pdf)

**Author** · Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3

**Manuscript** · [PDF](universal_bianchi_sczech_cocycles.pdf) · [LaTeX source](universal_bianchi_sczech_cocycles.tex)

**Figure** · [`fig5_universal_two_bridge_links.pdf`](figures/fig5_universal_two_bridge_links.pdf)

**Verification data** · [Exact tables and numerical checks](../../../python/results/universal_sczech_and_two_bridge_audit.json)

## What the paper proves

A loop in a two-component link complement has two signed linking numbers. Given its holonomy matrix in the meridian representation of Section 4, we recover both integers without finding a word or raising the matrix to a power. A lookup modulo the congruence level supplies a correction of bounded height.

| Link | Quotient size | Evaluations per component | Positive transitions checked |
| --- | ---: | ---: | ---: |
| $6_2^2 = S(10,3)$ | 30 | 4 | 60 |
| $6_3^2 = S(12,5)$ | 48 | 3 | 96 |

The evaluation counts are minimal among fixed rational linear combinations of the two coordinates of conjugate symbols. The algorithm takes $O(\log(2+H))$ nearest-quotient divisions for matrix height $H$. This measures divisions, whose bit costs vary with the inputs.

For $\tau=(1+\sqrt{-7})/2$, the symbol on every admissible residue column has exact image $\tau^2\mathbb Z[\tau]$. Its conjugate coordinates span the 18-dimensional rational first cohomology at level $2\tau$. The integral index is $2^{23}$ before normalization and $2^8$ after division by $\tau^2$. The normalized coordinates express the first linking character integrally.

## Worked example

From the repository's `python/` directory, with its dependencies installed, run the following. Entries are pairs of coefficients in the basis $1,\tau$. The input is the preferred longitude at the first cusp of $6_3^2$.

```bash
PYTHONPATH=src python3 - <<'PYTHON'
from ecdlp_barriers.universal_sczech import link_6_3_2_linking_numbers_direct
longitude = (((-1, 0), (2, -2)), ((0, 0), (-1, 0)))
vector, divisions = link_6_3_2_linking_numbers_direct(longitude)
assert vector == (0, 2)
print(vector, divisions)
PYTHON
```

The functions assume membership in the specified link group. The residue lookup alone cannot certify membership.

## From division points to characters

[Theorem 2.1](lean/Paper3/Shifted.lean) gives the right cocycle law on every complex torus. It applies to all rows, including the origin, and to determinant-one matrices over the full ring of complex multipliers preserving the lattice. The proof sums one addition formula over a common set of division points. Grouping by three different pairs gives the three matrix terms. This works even when the lower-left entries share factors.

Fix a torsion point $U\notin E[2]$ and write $\mathfrak n$ for its annihilator. The congruence level is $(2)\cap\mathfrak n$. For a primitive column $v=(a,c)^t$ with $c\ne0$ prime to $2\mathfrak n$, put $K(v)=\mathcal D_{E,U}(a,c)/c$. [Corollary 2.2](lean/Paper3/RatioIdentity.lean) gives $W(M;a,c)=K(v)+(d/c)\sigma_U(a)$ for a completion $M$ with lower-right entry $d$. Adding $qv$ to the second column changes $W$ by $q\sigma_U(a)$.

| Image of the mark | $\sigma_U(a)$ | Count among the $N$ distinct images in $\operatorname{End}(E)U$ |
| --- | ---: | ---: |
| $U$ or $-U$ | 0 | 2 |
| $O$ | 3 | 1 |
| Any other image | 1 | $N-3$ |

Every image occurs at every allowed denominator. [Proposition 2.3](lean/Paper3/ShearDistribution.lean) gives mean $1$ and variance $6/N$ for one representative per image. A single completion with $d=0$ always gives $K(v)$. Independence of **all** completions is equivalent to $aU=\pm U$.

[Theorem 2.4](lean/Paper3/RatioCharacter.lean) proves that the same condition is necessary and sufficient for $\gamma\mapsto K(\gamma v)-K(v)$ to be a character of the principal congruence subgroup. One lower and one upper elementary matrix detect every failure of additivity. For a common nonzero parameter $s$ in the level, the defect is $-s^3\sigma_U(a)/((c+sa)(c+sa+s^2c))$.

[Proposition 2.5](lean/Paper3/FourthMixed.lean) treats products of completed zeta values on $E[4]$. If $P,Q$ have order four with $2P=2Q$ and $Q\ne\pm P$, then $4Z(P)Z(Q)=\wp(P+Q)-\wp(P-Q)$. With different doubles the ordered pair fixes the sign of a square root of $-1$. Swapping the points reverses that sign and replacing $Q$ by $P+Q$ preserves it.

The trace formulas from Theorem 2.1 also determine the curve at discriminant $-7$. Write $G=G_2^*(\Lambda)$ in the sign convention of Section 2. For $\Lambda=\omega(\mathbb Z+\tau\mathbb Z)$ the two degree-two kernels give half-period abscissae $(4-\tau)G$ and $(3+\tau)G$. Thus $g_2=140G^2$ and $g_3=-392G^3$. Together the normalized invariants force $G=+1$.

| Result | Lean entry points |
| --- | --- |
| Legendre relation in either orientation and $B=\pi/\operatorname{area}(\Lambda)$ | [Legendre](lean/Paper3/Legendre.lean) |
| The multiplier ring, quotient torus and fibre size $m\bar m$ | [TorusBasic](lean/Paper3/TorusBasic.lean), [TorusKernel](lean/Paper3/TorusKernel.lean), [Torus](lean/Paper3/Torus.lean) |
| Trace identities including the poles | [Distribution](lean/Paper3/Distribution.lean), [FTrace](lean/Paper3/FTrace.lean), [AnalyticKernel](lean/Paper3/AnalyticKernel.lean) |
| Common finite sum, zero lower-left entries and full matrix law | [Triple](lean/Paper3/Triple.lean), [Triangular](lean/Paper3/Triangular.lean), [Shifted](lean/Paper3/Shifted.lean) |
| The 27-term weighted character and independence of residue lifts, Corollary 2.2(1) | [Characters](lean/Paper3/Characters.lean) |
| Half-period interpolation, nonzero residues and regularity of all ratio arguments | [Interpolation](lean/Paper3/Interpolation.lean), [Endpoint](lean/Paper3/Endpoint.lean), [Admissible](lean/Paper3/Admissible.lean) |
| The ratio identity, endpoint correction and completion criterion, Corollary 2.2(2–3) | [RatioIdentity](lean/Paper3/RatioIdentity.lean), [Completions](lean/Paper3/Completions.lean) |
| Lifts at a fixed denominator and distribution of changes, Proposition 2.3 | [Lifts](lean/Paper3/Lifts.lean), [ShearDistribution](lean/Paper3/ShearDistribution.lean) |
| The ratio difference and the two-matrix test, Theorem 2.4 | [RatioDifference](lean/Paper3/RatioDifference.lean), [RatioCharacter](lean/Paper3/RatioCharacter.lean) |
| Fourth-division squares, mixed products and sign rules, Proposition 2.5 | [FourthDivision](lean/Paper3/FourthDivision.lean), [FourthMixed](lean/Paper3/FourthMixed.lean) |
| Degree-two isogeny, half-period labels and normalized lattice, Proposition 3.1(1) | [Seven](lean/Paper3/Seven.lean), [SevenPeriods](lean/Paper3/SevenPeriods.lean) |
| The eight kernel points, all products and residues, and the sharp denominator $224$, Proposition 3.1(2–3) | [SevenSupport](lean/Paper3/SevenSupport.lean), [SevenValues](lean/Paper3/SevenValues.lean), [SevenClearing](lean/Paper3/SevenClearing.lean) |
| Character extension, generator tests and supporting algebra | [UniversalSczech](lean/Paper3/UniversalSczech.lean) |

The integer evaluation algorithm, topology and minimality arguments are proved in the manuscript. [Paper 20](../../explicit-class-field-theory/20-sharp-gaussian-extremality-maximizer-classification/README.md#from-the-square-lattice-to-the-symbol) proves the finite ratio formula and antisymmetry for primary Gaussian columns in Lean. The nine shared modules with filenames beginning in `CM` retain the `Paper20` namespace so the original signature checks still apply.

## Reproduction

The [audit](lean/scripts/Audit.lean) checks 589 distinct theorem declarations across 54 modules, including generated lemmas. It checks every declaration for nonstandard axioms. From this paper's directory, run the following blocks separately.

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [Python audit](../../../python/scripts/audit_universal_sczech_and_two_bridge.py) computes the peripheral tables, integral Smith forms, Schreier checks and all quotient transitions. Exact row reduction also rules out all 630 two-conjugate choices for $6_3^2$ and all 117,480 three-conjugate choices for $6_2^2$. Numerical comparisons and 400 sampled words provide additional regression tests.

```bash
cd ../../../python
PYTHONPATH=src python3 -m pytest -q tests/test_all.py -k v310
PYTHONPATH=src python3 scripts/audit_universal_sczech_and_two_bridge.py --out /tmp/paper03-audit.json
cmp /tmp/paper03-audit.json results/universal_sczech_and_two_bridge_audit.json
python3 scripts/generate_paper3_figure.py
```

The following exact check uses the discriminant $-7$ table in the Python package. Here $U$ has order four and $\tau=(1+\sqrt{-7})/2$. For the four columns $(a,1)^t$, the starting completion has $d=0$ and the shear has parameter $\tau$. The evaluator returns the two integral coordinates of $896W$. Run from the repository's `python/` directory.

```bash
PYTHONPATH=src python3 - <<'PYTHON'
from ecdlp_barriers.universal_sczech import eval_w_scz_o7_896, m7_mul

one, zero, tau = (1, 0), (0, 0), (0, 1)
shear = ((one, tau), (zero, one))
for a, slope in enumerate([3, 0, 1, 0]):
    matrix = (((a, 0), (-1, 0)), (one, zero))
    assert eval_w_scz_o7_896(matrix, (a, 0), one) == zero
    changed = m7_mul(matrix, shear)
    assert eval_w_scz_o7_896(changed, (a, 0), one) == (0, 896 * slope)
PYTHON
```

## Citation

```bibtex
@misc{Neon2026UniversalSczech,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Linking Numbers from Holonomy and Integral Sczech Characters},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles}}
}
```
