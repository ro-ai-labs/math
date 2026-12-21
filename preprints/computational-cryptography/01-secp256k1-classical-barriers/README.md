# [Structural Obstructions for Selected Classical Approaches to Prime-Field `secp256k1`-Class Elliptic Curve Discrete Logarithms](secp256k1_classical_barriers.pdf)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Manuscript:** [PDF](secp256k1_classical_barriers.pdf) · [LaTeX source](secp256k1_classical_barriers.tex)  
**Revision** — The current text distinguishes each restriction from the evidence that supports it. The previous benchmark discussion is preserved in the version history.

## What the paper proves

A group homomorphism out of a prime-order group is either trivial or injective. What can one conclude if the map instead goes from a multiplicative monoid onto the group? The dimension theorem shows that any finite-dimensional associative $\mathbb F_p$-algebra $A$ supporting such a quotient of prime order $n\ne p$ satisfies $\dim_{\mathbb F_p} A\ge\operatorname{ord}_n(p)$, even if the monoid contains singular elements.

Table 1 lists the hypotheses, conclusions and proof status of eight restrictions. The final table identifies which steps Lean checks. Cost estimates apply to the stated models, and numerical observations apply to the samples tested. A general classical lower bound for prime-field ECDLP remains open.

## Verification

### Lean 4 (`v4.36.0`)
Isolated Lake package in [`lean/`](lean/) (`paper01`, library `Paper1`, depending on Paper 00 via `[[require]] path = "../../../algebraic-geometry/00-mixed-conic-sections-genus-two/lean"`):
- [`lean/Paper1/ClassicalBarriers.lean`](lean/Paper1/ClassicalBarriers.lean) (`48` public theorems: including the target-order proposition, the translation identity for a point of order two, the monoid lemmas and inequalities for the cost model).
- [`lean/Paper1/ScalarInferenceGap.lean`](lean/Paper1/ScalarInferenceGap.lean) (`12` public theorems, cross-importing `TraceCriterion.RelationSoundness` from Paper 00 to formalize the point-relation to scalar-inference gap).

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

### Python Suite
```bash
cd ../../../python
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
