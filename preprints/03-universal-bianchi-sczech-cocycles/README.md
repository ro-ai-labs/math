# [Universal Elliptic Sczech $1$-Cocycles, Pure-Integer $D = -7$ Reciprocity, and Complete $O(\log\|\gamma\|)$ Linking Formulas for All Arithmetic Two-Bridge Links](universal_bianchi_sczech_cocycles.pdf)

**Author:** Mihai Cvasnievschi  
**Manuscript:** [PDF](universal_bianchi_sczech_cocycles.pdf) · [LaTeX source](universal_bianchi_sczech_cocycles.tex)  
**Figure:** [`fig5_universal_two_bridge_links.pdf`](figures/fig5_universal_two_bridge_links.pdf)  
**Status:** Frozen (`v3.1.0`)

## Abstract

We remove the CM lattice-unit hypothesis from the scalar elliptic Sczech $1$-cocycle by proving $\int_E F_2\,dA = 0$ on every complex elliptic curve via a doubling argument and deriving the exact $G_2^*(\Lambda)$-corrected exceptional-row cocycle valid globally on $\mathrm{SL}_2(\mathrm{End}(E))$ across arbitrary class numbers $h_K \ge 1$ and non-CM curves. On $E_{-7}: y^2 = x^3 - 35x + 98$, we prove $G_{2,\mathrm{alg}}^* = +1$, construct an $O(\log N(c))$ pure-algebraic reciprocity symbol $\mathcal{K}_{-7}(a, c) \in \mathcal{O}_{-7}$ with Schreier-certified unit-denominator integrality and `18/18` pure-Eisenstein cusp rank, and complete the Gehring–Maclachlan–Martin list of all four arithmetic two-bridge hyperbolic links with compact $O(\log\|\gamma\|)$ linking formulas for $6_2^2 = S(10, 3)$ and $6_3^2 = S(12, 5)$.

## Verification

### Lean 4 (`v4.36.0`)
Wave 12 algebraic lemmas in [`../../lean/TraceCriterion/ClassicalBarrierClosures.lean`](../../lean/TraceCriterion/ClassicalBarrierClosures.lean):

```bash
cd ../../lean
lake build TraceCriterion.ClassicalBarrierClosures
lake env lean scripts/AuditPapers1To5.lean
```

### Python Suite & Figure Regeneration
```bash
cd ../../python
./reproduce.sh
python3 scripts/audit_universal_sczech_and_two_bridge.py
python3 scripts/generate_paper3_figure.py
```

## Citation

```bibtex
@misc{Cvasnievschi2026UniversalSczech,
  author       = {Mihai Cvasnievschi},
  title        = {Universal Elliptic Sczech $1$-Cocycles, Pure-Integer $D = -7$ Reciprocity, and Complete $O(\log\|\gamma\|)$ Linking Formulas for All Arithmetic Two-Bridge Links},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/03-universal-bianchi-sczech-cocycles}}
}
```
