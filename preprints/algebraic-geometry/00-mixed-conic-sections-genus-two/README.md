# [From mixed conic sections to genus-two zeta functions](paper.pdf)

Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [arXiv metadata](arxiv-metadata.txt) · [Proof index](FORMAL_PROOFS.txt) · [Prior-art audit](prior_art_audit.txt) · [Visual explainer](visual_explainer/index.html)

On the elliptic curve $y^2=x^3+7$ over $\mathbb F_{13}$ every mixed conic section splits into lines. Over $\mathbb F_{17}$ most are irreducible. The rational intersection points explain the difference. Their sum lies in the rational two-torsion and vanishes exactly for split sections.

Prescribing two rotation orbits leads to $C_{c,b}: y^2=(b+x^3)(b+cx^3)$. For primes $p>7$ congruent to one modulo three, fix a noncube $b$ and vary $c$ over nonzero sixth powers other than one. At $p=37$ and $b=2$, the two curves with $c=10$ and $c=11$ have 40 points each. Their counts agree over every finite extension, although the curves remain geometrically distinct.

## Reading guide

| Section | Result |
| --- | --- |
| 2–3 | The criterion for splitting and limiting split fractions of $1$, $2/7$ and $2/17$ |
| 4.5–4.6 | Reconstruction of the zeta function and the Hurwitz class-number formula for each trace |
| 4.7 | An exact class mean in terms of $y^2=x^3+1$ and a first moment of Hurwitz class numbers |
| 4.8 | [Semicircle and arcsine limits](figures/trace_distributions.pdf) for normalized traces within fields and unscaled means across primes |
| 4.9 | Four explicit geometric classes sharing one zeta function at a large prime |

**Averaging convention.** Count $c$ and $c^{-1}$ once together. The singleton $c=-1$ contributes one class when it occurs. With this weighting the mean fraction of mixed pairs is at least one half. Equality holds precisely for primes of the form $1+3m^2$ or $4+3m^2$.

## Reproduce the trace statistics

From this directory, the [standalone script](trace_statistics.py) uses the Python 3.9+ standard library to recompute the [trace multiplicities](trace_statistics.csv). It checks 64,272 geometric classes over 329 primes through 5,000 on one representative of each noncube coset. It also checks the first moment, all predicted multiplicities using reduced forms, the equality primes, and the elliptic subgroup weights through 127.

```bash
python3 trace_statistics.py --output-dir build
cmp trace_statistics.csv build/trace_statistics.csv
```

To regenerate the figure, install Matplotlib 3.5 or later and run `python3 trace_statistics.py --plot`. Each panel gives the same mass to each of the 250 eligible primes between 1,000 and 5,000. The left panel then gives each class within a prime equal mass. The right panel takes one observation per prime.

## Build the paper

The LaTeX source uses Latin Modern fonts and includes the vector PDF from `figures/`. Run pdfLaTeX until the references stabilize.

```bash
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

## Lean verification

The [Lake package](lean/) uses Lean 4.36.0. Its [audit](lean/scripts/Audit.lean) covers 3,513 theorem declarations across 119 modules. The new [TraceMean](lean/TraceCriterion/TraceMean.lean) module checks finite sums, cubic twist moments and the algebra deriving the class mean and bias given the stated inputs. The geometric identifications and limiting laws are proved in the manuscript. See [the proof index](FORMAL_PROOFS.txt) for the precise hypotheses.

```bash
cd lean
lake exe cache get
lake build TraceCriterion TraceCriterion.NonsquareMarkedQuotient TraceCriterion.RotationPairAgreement
lake env lean scripts/Audit.lean
```

## Earlier point-count census

From the paper directory, replay the [original census](../../../python/paper0_conic_sections/) of 7,398 models and 14,796 direct point counts with Python 3.10+.

```bash
cd ../../../python/paper0_conic_sections
sha256sum --quiet -c SHA256SUMS
python3 sextic_zeta_reconstruction.py --verify sextic_zeta_reconstruction.json
python3 sextic_zeta_reconstruction.py --ordinary-traces
python3 sextic_zeta_reconstruction.py --exceptional-scales 1009
python3 sextic_zeta_reconstruction.py --secp-fiber
```

## Citation

```bibtex
@misc{Neon2026ConicSections,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {From mixed conic sections to genus-two zeta functions},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/algebraic-geometry/00-mixed-conic-sections-genus-two}}
}
```
