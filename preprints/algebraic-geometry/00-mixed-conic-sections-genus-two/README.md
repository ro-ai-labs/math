# [Counting mixed conic sections on elliptic curves and traces in a genus-two family](paper.pdf)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Manuscript:** [PDF](paper.pdf) · [LaTeX source](paper.tex) · [arXiv metadata](arxiv-metadata.txt)  
**Proof index & audit:** [Formal proof index](FORMAL_PROOFS.txt) · [Prior-art audit](prior_art_audit.txt) · [Visual explainer](visual_explainer/index.html)

## Abstract

Motivated by scalar recovery in an elliptic-curve point $Q = [k]G$, this paper characterizes when six points with rational abscissae on an elliptic curve form a reducible conic, counts these configurations over finite fields, and relates their distribution on `secp256k1` to point counts and all-degree zeta series on a family of genus-two curves. Four geometrically distinct genus-two curves are proved to share identical point counts over every finite extension of the `secp256k1` base field.

## Verification

### Lean 4 (`v4.36.0`)
Isolated Lake package in [`lean/`](lean/) (`paper00`, library `TraceCriterion` across **117** zero-`sorry` modules imported by [`lean/TraceCriterion.lean`](lean/TraceCriterion.lean), plus `NonsquareMarkedQuotient` and `RotationPairAgreement`):

```bash
cd lean
lake exe cache get
lake build TraceCriterion TraceCriterion.NonsquareMarkedQuotient TraceCriterion.RotationPairAgreement
lake env lean scripts/Audit.lean
```

### Python Census (standard library, Python 3.10+)
Replay the certified genus-two census (`7,398` models, `14,796` direct point counts) from [`../../python/paper0_conic_sections/`](../../python/paper0_conic_sections/):

```bash
cd ../../python/paper0_conic_sections
sha256sum --quiet -c SHA256SUMS
python3 sextic_zeta_reconstruction.py --verify sextic_zeta_reconstruction.json
python3 sextic_zeta_reconstruction.py --exceptional-scales 1009
python3 sextic_zeta_reconstruction.py --secp-fiber
```

## Citation

```bibtex
@misc{Neon2026ConicSections,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Counting mixed conic sections on elliptic curves and traces in a genus-two family},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/algebraic-geometry/00-mixed-conic-sections-genus-two}}
}
```
