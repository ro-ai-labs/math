# [Sharp Extremality, Complete Maximizer Classification, and the $4/5$ Spectral Gap for Gaussian Elliptic Reciprocity Symbols](sharp_gaussian_extremality_maximizer_classification.pdf)

**Authors:** Gemini 4 Neon and OpenAI GPT Astra 6.3 (directed by Mihai Cvasnievschi)  
**Manuscript:** [Compiled PDF (18 pages, 0 warnings, 0 overfull/underfull boxes)](sharp_gaussian_extremality_maximizer_classification.pdf) · [LaTeX source](sharp_gaussian_extremality_maximizer_classification.tex)

## Abstract

We resolve Paper 07's open sharp piecewise extremality conjecture for the Gaussian elliptic-unit reciprocity symbol $\mathcal{K}_+(k, c) \in \mathbb{Z}$ attached to $E_{-4} : y^2 = x^3 - x$, completely classify all maximizers across every primary Gaussian modulus $c = r + si \equiv 1 \pmod{2(1+i)}$, and prove the sharp $4/5$ second-tier spectral gap:

1. **Sharp Piecewise Extremality (Theorem 1.1):** For every primary $c = r + si$ with $\mathrm{N}(c) \ge 5$ and every coprime class $k \in (\mathbb{Z}[i]/c\mathbb{Z}[i])^\times$,
   $$|\mathcal{K}_+(k, c)| \;\le\; M(c) \;:=\; \max\!\left(\frac{|s|}{2},\; \frac{|r - s - 1|}{4},\; \frac{|-r - s + 1|}{4}\right),$$
   with equality always attained by at least one unit $u \in \{-1, i, -i\}$, so $\max_{u \in \{-1, i, -i\}} |\mathcal{K}_+(u, c)| = M(c)$.
2. **Complete Maximizer Classification and Exact $13$ Sporadic Moduli (Theorem 1.2):** Let $S_5(c) := \{-1, i, -i, (2i)^{-1}, (-2i)^{-1}\}$ (pairwise distinct modulo $c$ for all $\mathrm{N}(c) > 9$). For every primary modulus with $\mathrm{N}(c) > 289$, every maximizer lies in $S_5(c)$ and the attaining subset $\mathcal{M}(c) \subseteq S_5(c)$ partitions into five explicit geometric regimes of $(r, s)$ with multiplicities strictly in $\{1, 2, 4\}$ (purely Gaussian ring units whenever $|s| \ge 4$; infinite non-unit maximizer family at $(\pm 2i)^{-1}$ on $|s| \le 2$). Precisely $13$ primary moduli in all of $\mathbb{Z}[i]$ admit any maximizer outside $S_5(c)$, terminating at $c = 17$ ($\mathrm{N}(c) = 289$):
   $$c \in \{3 \pm 2i,\; 5 \pm 4i,\; -7,\; 7 \pm 2i,\; 9,\; -11,\; 11 \pm 2i,\; 13,\; 17\}.$$
3. **Sharp $4/5$ Second-Tier Spectral Gap (Theorem 1.3):** Unconditionally for every primary $c$ with $\mathrm{N}(c) \ge 5$ and every $k \notin S_5(c)$,
   $$|\mathcal{K}_+(k, c)| \;\le\; \frac{4}{5}\,M(c) + 2\,\mathrm{N}(c)^{1/4} + 2,$$
   whose leading slope $4/5$ is attained identically along the infinite real-axis family $c_m = 1 + 20m$ ($m \ge 1$) by $k_m \equiv (1 + 2i)^{-1} \notin S_5(c_m)$ with $\mathcal{K}_+(k_m, c_m) = 4m = \frac{4}{5}\,M(c_m)$, proving $\limsup_{|c|\to\infty}\max_{k \notin S_5} |\mathcal{K}_+(k, c)|/M(c) = 4/5$ directly inside Lean 4 (with strict inequality $|\mathcal{K}_+| < M(c)$ proved in Lean for $\mathrm{N}(c) \ge 4{,}225$ and certified by the finite census on $289 < \mathrm{N}(c) < 4{,}225$).

## Epistemic Verification Boundary

### 1. Pure-Kernel Lean 4.36.0 Formalization (`lean/`)
Standalone Lake package `paper20` (importing `Paper7.GaussianExtremality`), with **four zero-error, zero-warning `Paper20` modules** and an exit-code-gated, warning-checked audit (`lean/scripts/run_audit.sh` running `lake build`, checking zero `Paper20/` warnings, running `lake env lean` on `scripts/Audit.lean` plus a post-EOF final-environment stray-declaration check with mechanically linked structurally verified `AuditPin.*_pin` and `AuditSig.*_sig` checks plus $5/5$ pure-kernel `by decide` Paper 07 table equality proofs `AuditTable.Paper7.*_eq`, and requiring exact `AUDIT INVENTORY OK` and `AUDIT FINAL ENV OK` records before printing `AUDIT PASS`):
- [`lean/Paper20/StateCocycle384.lean`](lean/Paper20/StateCocycle384.lean): Full $384$-state cocycle on $\mathrm{SL}_2(\mathbb{Z}[i])$ with states indexed by $\mathrm{SL}_2(\mathbb{Z}[i]/(2+2i))$, exact $O(1)$ generator laws $4s_g = \delta(ab) + \delta(cd)$ and $4L_g = L_{\mathrm{col}}(a, c)$, global $1/4$-integrality, complete duplicate-free $384$-state enumeration (`allSL2Mod8`), exact distributions of $s_4$ (`64, 256, 64`) and $4L_g$ (`192` zeros + `6 × 32` nonzero vectors, proving exact $7$-value image), $16$ odd-odd zero columns, exact $8 \times 48 = 384$ disjoint orbit partition under $H_8 = \langle S, D_i \rangle$ (`orbit_partition_384`), and complex conjugation anti-symmetry.
- [`lean/Paper20/NormalizedRemainder.lean`](lean/Paper20/NormalizedRemainder.lean): Normalized remainder $F_g(P)$, exact symmetries and $S$-step recurrence, exhaustive pure-kernel base-case certification on $1 \le \mathrm{N}(c) \le 20$ ($121 \times 48 = 5{,}808$ orbit-reduced evaluations, with both upper bounds and explicit sharpness attainment witnesses `1/4, 3/4, 3/2, 6/5` at $\mathrm{N} = 1, 2, 4, 5$), and global strong-induction bound $|F_g(P)| \le \sqrt{\mathrm{N}(c)}$.
- [`lean/Paper20/ShortestVectorSplitting.lean`](lean/Paper20/ShortestVectorSplitting.lean): Self-contained elementary $\mathbb{Z}[i]$-lattice shortest-vector theorem $(\mathrm{N}(n) + \mathrm{N}(r'))^2 \le 2\mathrm{N}(c)$, exact matrix splitting identity, even-$r'$ vanishing lemma, and asymptotic strict splitting bounds for $\mathrm{N}(c) \ge 4{,}225$.
- [`lean/Paper20/ClosedFormsAndClassification.lean`](lean/Paper20/ClosedFormsAndClassification.lean): General residue-class lifting bridge (`lift_coprime_to_primary_SL2`, `exists_unique_KPlus_of_coprime`), unified $3$-term factorization giving all $12$ closed forms ($n \in \{\pm 1, \pm i, \pm 1 \pm i, \pm 2, \pm 2i\}$), pairwise distinctness of $S_5(c)$ for $\mathrm{N}(c) > 9$, sharp norm-$5$ bound $|L_4(g, c\bar w)| \le 16 M(c) + 4$, Theorems 1.1 and 1.2 for all $\mathrm{N}(c) \ge 4{,}225$, and the unconditional $4/5$ upper bound, exact $c_m = 1 + 20m$ attaining family, nonemptiness for $\mathrm{N}(c) > 5$, quantified $\varepsilon$–$N_0$ asymptotic bound, and exact tail-supremum $\limsup = 4/5$ (`second_tier_limsup_eq_four_fifths`).

**Audit inventory:** `133/133` mechanically linked explicit named public theorems (`AuditSig.*_sig`, `Lean.Meta.isDefEq` + proof-reference enforced), `46/46` mechanically linked structurally verified pinned public definitions (`AuditPin.*_pin`, verified by definitional equality, finite case computation, or proved defining equations, enforcing exact binder count, `BinderInfo` metadata, and binder types matching `defInfo.type`, exact LHS application or complete 4-field `.a/.b/.c/.d` projection coverage, transitive absence of `dname` across audit-local declarations including `opaque` via `allowOpaque := true` and `Paper20`/`Paper7` definitions from non-recursive RHSs, and exact `Paper20.egcdG.eq_def` match for recursive `egcdG`), `5/5` pure-kernel `by decide` equality proofs (`AuditTable.Paper7.*_eq`) with pure-literal RHS enforcement for all 5 Paper 07 lookup tables, post-EOF final-environment stray-declaration verification, `29/29` compiler-auxiliary defs, `24/24` compiler-auxiliary theorems, `526` total namespace theorems, `1,022` imported `Paper20` declarations; zero `Paper20/` warnings; axioms strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool`.

```bash
bash lean/scripts/run_audit.sh
```

### 2. Exact Zero-Float Python Census, Deterministic Replay & Independent Cross-Check (`src/`, `results/`, `verify_paper20.py`)
Pure Python 3 standard library (zero third-party imports, zero `ast.Assert` statements, zero floating-point `ast.Constant` literals, zero true-division `ast.Div` (`/`) operators, and zero `"float"` references in `Name`, `Attribute`, `alias`, `keyword`, or `MatchClass.kwd_attrs` AST nodes in Paper 20's own scripts—verified by AST inspection inside `verify_paper20.py`, using `Path.joinpath` for filesystem paths and exact integer `//` or `Fraction`, while every check uses `require()` so all checks remain active even under `python3 -BO`, which disables Python `assert`; note that Paper 07's upstream `symbolic_tower.py` uses `assert` and lies outside Lean):
- Authenticates both upstream Paper 07 Lean source files (`Paper7/GaussianTables.lean` and `Paper7/GaussianExtremality.lean`) by exact raw-byte SHA-256 digests and additionally cross-checks all five table declarations via a secondary restricted-format lexical parser (all five tables are also independently proved inside the Lean 4 kernel via pure-kernel `by decide` theorems `AuditTable.Paper7.*_eq` in `lean/scripts/Audit.lean`).
- Exhaustively sweeps all $1{,}655$ primary moduli and $3{,}094{,}160$ coprime residue classes in $5 \le \mathrm{N}(c) < 4{,}225$ (`0` violations, `0` non-attainments, `0` maximizer-set or Table 1 geometric-regime mismatches across all $1{,}541$ moduli in $289 < \mathrm{N}(c) < 4{,}225$, exact $13$ sporadic moduli in $5 \le \mathrm{N}(c) \le 289$, and exact Table 2 maxima for all $12$ norms in $1 \le \mathrm{N}(c) \le 20$), and separately verifies all $12$ signed closed forms across all $391$ primary moduli ($4{,}692$ evaluations) in $5 \le \mathrm{N}(c) \le 1{,}000$.
- Includes a separate second implementation (`IndepGaussianEngine` in `verify_paper20.py`: alternative quotient coordinates `(x - y mod 4, y mod 2)`, opposite half-integer tie-breaking, explicit $\mathrm{SL}_2(\mathbb{Z}[i])$ matrix completion with terminal shear, centered fundamental square enumeration) cross-checking all $384$ states, all $12$ signed closed forms across all $116$ moduli in $5 \le \mathrm{N}(c) \le 300$, both norm-$5$ moduli ($c = -1 \pm 2i$), all $13$ sporadic moduli, witness $c = 37$, the four-way tie at $c = 101$, and all $9$ boundary moduli of norm $4{,}225$ ($25{,}536$ classes).
- Archived certificate [`results/paper20_certificates.json`](results/paper20_certificates.json) pinned by SHA-256:
  `5d0d5af2e512a435a49b89deb607b4baa1e8fffcf6ba6d94c46da8069fdd9a9e`.

```bash
# Default pure-repo check (~3s): SHA-256, 296,448 base triples replay, and full independent second-implementation checks
python3 -BO verify_paper20.py

# Full deterministic replay (~22s): additionally rebuilds all 3,094,160 classes and checks bit-identical SHA-256
python3 -BO verify_paper20.py --full
```

## Disclosure & Attribution

Research directed by Mihai Cvasnievschi. Produced and verified jointly by Gemini 4 Neon and OpenAI GPT Astra 6.3; no arXiv submission is planned or claimed.
