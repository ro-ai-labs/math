# [Pure-Integer Sczech Cup Products in Torsion Bianchi Cohomology, Unliftable Non-Eisenstein Mod-$q$ Eigenclasses, and the Orthogonal Root-Number Selection Law](bianchi_sczech_torsion_and_bsd.tex)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Manuscript:** [LaTeX source](bianchi_sczech_torsion_and_bsd.tex)  
**Figure:** [`fig7_bianchi_torsion_and_bsd.pdf`](figures/fig7_bianchi_torsion_and_bsd.pdf)  
**Palomar / Comparator Formalization:** [`lean/ComparatorChallenges/Paper5.lean`](lean/ComparatorChallenges/Paper5.lean) · [`lean/ComparatorChallenges/Paper5.json`](lean/ComparatorChallenges/Paper5.json) · [`lean/Paper5/Solution.lean`](lean/Paper5/Solution.lean)

## Abstract

We establish three arithmetic phenomena governing pure-integer elliptic Sczech Eisenstein cup products on torsion-free Bianchi $3$-manifolds across $\mathcal{O}_K \in \{\mathbb{Z}[\omega], \mathbb{Z}[i], \mathcal{O}_{-7}\}$: (1) **100% surjection** onto mod-$q$ torsion cohomology $H^2(\Gamma_{\mathfrak{p}}, \mathbb{F}_q)$ on five manifolds spanning all three rings, including unliftable, conjugate-asymmetric, non-Eisenstein Scholze eigenclasses proved **absolutely irreducible over $\overline{\mathbb{F}}_q$** via our Two-Prime Criterion on acuspidal $\mathbb{Z}[i]$ levels $5+2i$ ($q = 3$) and $6+i$ ($q = 5$, $5 \nmid 37 \pm 1$); (2) **Universal Multiplicity-Free Orthogonal Root-Number Vanishing** ($\operatorname{Hom}_{G_2}(\bigwedge^2 V_0, \mathbf{1}) = 0$) with exact certified character tables for $A_5$, $S_4 \times C_2$, and $S_3 \times S_3$; and (3) **Odd-Prime Lutz Mordell–Weil rank $\ge 1$ certificates** ($13^2, 17^2, 29^2$) alongside high-precision $K_1$-Bessel central $L$-value evaluations across 12 elliptic curves separating all 8/8 Sczech-hit curves ($\varepsilon = +1, L > 0$) from all 3/3 symmetry-allowed missed $V_3\varepsilon$ curves ($\varepsilon = -1, L = 0$, proved $\operatorname{rank} \ge 1$) and the local $(1+i)$ Steinberg dichotomy (`14a1` vs.\ $E_{7+2i}^{\mathrm{HIT}}$).

## Verification

### Lean 4 (`v4.36.0`) — Isolated Package & Palomar / Comparator Verified
Isolated Lake package in [`lean/`](lean/) (`paper05`, libraries `Paper5` and `ComparatorChallenges`, depending on Paper 04 via `[[require]] path = "../../04-bianchi-sczech-cup-products-cuspidal/lean"`):
- [`lean/Paper5/TorsionAndLValues.lean`](lean/Paper5/TorsionAndLValues.lean) (`6` supporting lemmas importing `Paper4.BianchiCupProducts`).
- [`lean/Paper5/Solution.lean`](lean/Paper5/Solution.lean) (`10` end-to-end Palomar / Comparator headline theorems matching the Mathlib-only specification [`lean/ComparatorChallenges/Paper5.lean`](lean/ComparatorChallenges/Paper5.lean)).

```bash
cd lean
lake build Paper5 ComparatorChallenges.Paper5
lake env lean scripts/Audit.lean
python3 scripts/verify_comparator_spec.py
# Optional (if leanprover/comparator is installed):
lake env comparator ComparatorChallenges/Paper5.json
```

### Python Suite & Figure Regeneration
```bash
cd ../../python
./reproduce.sh
pytest -v -k "test_32 or test_33"
python3 scripts/audit_bianchi_torsion_and_lvalues.py --dry-run
python3 scripts/generate_paper5_figure.py
```

## Citation

```bibtex
@misc{Neon2026BianchiTorsionBSD,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Pure-Integer Sczech Cup Products in Torsion Bianchi Cohomology, Unliftable Non-Eisenstein Mod-$q$ Eigenclasses, and the Orthogonal Root-Number Selection Law},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd}}
}
```
