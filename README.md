# Counting mixed conic sections on elliptic curves and traces in a genus-two family

The research is motivated by recovering the scalar in an elliptic-curve point $Q=[k]G$. This paper studies which signed point relations are compatible with given abscissae. Mihail T. Cvasnievschi characterizes when six points with rational abscissae on an elliptic curve form a reducible conic. The paper also counts these configurations over finite fields and relates their distribution on secp256k1 to point counts on a family of genus-two curves. [Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

| Find | Where |
| --- | --- |
| arXiv submission bundle and metadata | [Source archive](arxiv-submission.tar.gz) · [Metadata](arxiv-metadata.txt) |
| Theorem statements, Lean declarations and geometric hypotheses | [Proof index](FORMAL_PROOFS.txt) · [Lean sources](TraceCriterion/) |
| Related results in the literature | [Prior-art audit](prior_art_audit.txt) |
| Ground and quadratic point counts | [Census code](sextic_zeta_reconstruction.py) · [Recorded results](sextic_zeta_reconstruction.json) |
| Interactive visual explanation | [Standalone HTML file](visual_explainer/index.html) (download and open in a browser) |

## Reproduce the results

From the repository root, with [elan](https://lean-lang.org/install/) installed, run the following commands. The project pins Lean and mathlib in the toolchain and Lake manifest.

```sh
lake exe cache get
lake build
lake env lean AuditPaper.lean
```

The audit checks the axiom dependencies of every theorem in the imported project modules. Individual geometric hypotheses are documented in the proof index.

Replay the point-count census with Python 3.10 or later and its standard library.

```sh
python3 sextic_zeta_reconstruction.py --verify sextic_zeta_reconstruction.json
```

Check the exceptional-scale formula through the prime 1009 by comparing polynomial roots, direct twist counts, and class numbers computed from reduced quadratic forms.

```sh
python3 sextic_zeta_reconstruction.py --exceptional-scales 1009
```

Compare the two class-number formulas with direct counts on the genus-two curves in all three cube classes. The saved census covers all 80 primes between 7 and 1009 congruent to 1 modulo 3, plus 5011. It also checks the geometric classes independently by normalizing ordered triples of branch points. Append prime arguments for a subset, for example `--ordinary-traces 13 31 37`.

```sh
python3 sextic_zeta_reconstruction.py --ordinary-traces
```

Four geometrically distinct genus-two curves have the same point count over every finite extension of the secp256k1 base field. The geometric classification is in the paper. The all-degree point count and equality of zeta series are proved in [SplitCubicEuler.lean](TraceCriterion/SplitCubicEuler.lean). Replay the four representatives, including the scale 27/28, their elliptic torsion certificates, and the independent check over the quadratic field.

```sh
python3 sextic_zeta_reconstruction.py --secp-fiber
```

To verify the published file hashes on Linux, run the following from the same directory.

```sh
sha256sum --quiet -c SOURCE_MANIFEST.sha256
sha256sum --quiet -c EXPERIMENT_MANIFEST.sha256
```

The older experiment notes describe their optional solver dependencies. The Linux binaries and Python packages originally bundled with those experiments are available in the initial Git snapshot (`ed6c51b`).
