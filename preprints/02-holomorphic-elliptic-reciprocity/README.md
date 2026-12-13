# [Holomorphic Elliptic-Unit Reciprocity Symbols, Modular Rigidity, and Hyperbolic Link Invariants](holomorphic_elliptic_reciprocity.pdf)

**Author:** Mihai Cvasnievschi  
**Manuscript:** [PDF](holomorphic_elliptic_reciprocity.pdf) · [LaTeX source](holomorphic_elliptic_reciprocity.tex)  
**Figures:** [`fig1_residue_jumps.pdf`](figures/fig1_residue_jumps.pdf) · [`fig2_jplus_height_spectrum.pdf`](figures/fig2_jplus_height_spectrum.pdf) · [`fig3_kitaev_fourier_scaling.pdf`](figures/fig3_kitaev_fourier_scaling.pdf) · [`fig4_bianchi_knot_linking.pdf`](figures/fig4_bianchi_knot_linking.pdf)  
**Status:** Frozen (`v3.0.2`, compiled cleanly via 3-pass `pdfLaTeX`, 0 overfull boxes)

## Abstract

We introduce a weight-$0$ meromorphic translate-defect symbol $\mathcal{D}_{E,U}(a, c)$ obeying exact zero-constant reciprocity on arbitrary complex elliptic curves with a non-$2$-torsion point $U \in E[N]$. Specializing to $D = -3$ yields the Eisenstein symbol $\mathcal{J}_{-3}(a, c) \in \mathbb{Z}[\omega]$, for which we prove unconditional integrality, a duplication-conjugation involution via finite Fourier self-duality, universal even and diagonal quasi-periodicity, an $O(\log N(c))$ Euclidean algorithm ($19/25$ hexagonal Voronoi contraction), and unconditional global extremality with unique exceptional norm $N(c) = 19$. We classify modular rigidity across all levels $N \ge 3$ (including an exact three-term residue-jump expansion for $N \ge 7$ with resonances at $N = 7, 8$), prove Chowla–Selberg Fourier peaks and an $O(\ln^2 n)$ mixed weight-$2$ variance bound giving an $O(\log^3 n(\log\log n + \log(1/\delta)))$ Kitaev oracle reduction, and construct pure-integer $O(\log\|\gamma\|)$ linking-number homomorphisms for the Figure-Eight Knot ($4_1$), Whitehead Link ($5_1^2$), and Borromean Rings ($6_2^3$).

## Verification

### Lean 4 (`v4.36.0`)
Isolated Lake package in [`lean/`](lean/) (`paper02`, library `Paper2`, depending on Paper 01 via `[[require]] path = "../../01-secp256k1-classical-barriers/lean"`):
- [`lean/Paper2/HolomorphicReciprocity.lean`](lean/Paper2/HolomorphicReciprocity.lean) (`40` public theorems / `118` kernel declarations: zero-constant reciprocity divisibility, unconditional $\mathbb{Z}[\omega]$-integrality and duplication-conjugation involution, Fourier/Kloosterman weights, quasi-periodicity and global extremality, and Bianchi knot/link algebra exporting `m2mul`, `m2inv`, `m2comm` to Paper 03).

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

### Python Suite & Figure Regeneration
```bash
cd ../../python
./reproduce.sh
python3 scripts/audit_bianchi_homomorphisms_and_knots.py
python3 scripts/generate_paper2_figures.py
```

## Citation

```bibtex
@misc{Cvasnievschi2026HolomorphicReciprocity,
  author       = {Mihai Cvasnievschi},
  title        = {Holomorphic Elliptic-Unit Reciprocity Symbols, Modular Rigidity, and Hyperbolic Link Invariants},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/02-holomorphic-elliptic-reciprocity}}
}
```
