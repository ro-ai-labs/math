# [Structural Obstructions for Selected Classical Approaches to Prime-Field `secp256k1`-Class Elliptic Curve Discrete Logarithms](secp256k1_classical_barriers.pdf)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Manuscript:** [PDF](secp256k1_classical_barriers.pdf) · [LaTeX source](secp256k1_classical_barriers.tex)  
**Status:** Frozen (`v3.0.2`, compiled cleanly via 3-pass `pdfLaTeX`, 0 overfull boxes)

## Abstract

We analyze structural obstructions for selected classical approaches to prime-field elliptic curve discrete logarithms on `secp256k1`-class curves ($E_7: y^2 = x^3 + 7$ over $\mathbb{F}_p$). Across Closures A–H and three research programs (Picard–Fuchs jet/Cauchy displacement trade-offs, faithful finite-dimensional elliptic monoid representations with $\dim_{\mathbb{F}_p}(A) \ge \operatorname{ord}_n(p)$, and $S_3/S_4$ symbolic/F4/Wagner/$r$-SUM obstructions), we establish model-specific algebraic barriers and separate unconditional algebraic identities from conjectural complexity arguments. This paper does **not** prove an unconditional classical lower bound for prime-field ECDLP or exhaustiveness of the studied programs.

## Verification

### Lean 4 (`v4.36.0`)
Isolated Lake package in [`lean/`](lean/) (`paper01`, library `Paper1`, depending on Paper 00 via `[[require]] path = "../../00-mixed-conic-sections-genus-two/lean"`):
- [`lean/Paper1/ClassicalBarriers.lean`](lean/Paper1/ClassicalBarriers.lean) (`48` public theorems: Closures B–H, 2-isogeny $\mathrm{SU}(2)$ descent, cross-trace inversion, sublinear mixed evaluator, Blueprint Objects I–III, monoid faithfulness, and $\mu_6$ ratio invariance).
- [`lean/Paper1/ScalarInferenceGap.lean`](lean/Paper1/ScalarInferenceGap.lean) (`12` public theorems, cross-importing `TraceCriterion.RelationSoundness` from Paper 00 to formalize the point-relation to scalar-inference gap).

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

### Python Suite
```bash
cd ../../python
./reproduce.sh
pytest -v -k "barriers or blueprint or secp256k1 or closure"
```

## Citation

```bibtex
@misc{Neon2026ClassicalBarriers,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Structural Obstructions for Selected Classical Approaches to Prime-Field secp256k1-Class Elliptic Curve Discrete Logarithms},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/computational-cryptography/01-secp256k1-classical-barriers}}
}
```
