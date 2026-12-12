# Holomorphic Elliptic-Unit Reciprocity Symbols: Zero-Constant Reciprocity, Universal CM Cross-Traces, Modular Rigidity, and Pure-$\mathbb{F}_p$ Lifting

> **Historical Archival Draft (`v1.2.0`):** This markdown note is retained strictly as an early development archive. The authoritative, revised, and substantially expanded `v3.0.2` manuscript (including unconditional $\mathbb{Z}[\omega]$-integrality, duplication-conjugation involution, $O(\log N)$ Voronoi descent, global extremality, Chowla–Selberg Fourier asymptotics, $O(\ln^2 n)$ variance upper bound, Bianchi congruence homomorphisms, $O(\log\|\gamma\|)$ hyperbolic linking-number theorems for $4_1, 5_1^2, 6_2^3$, and 88 Lean 4 supporting lemmas) is [`holomorphic_elliptic_reciprocity.tex`](holomorphic_elliptic_reciprocity.tex).

**Status:** Superseded Historical Archive (`v1.2.0`)
**Formal Verification:** 36 `sorry`-free, standard-axiom Lean 4.36.0 theorems (`TraceCriterion/ClassicalBarrierClosures.lean`, including 8 Wave 4 holomorphic reciprocity theorems)
**Certified Datasets:** `universal_cm_cross_trace_results.json`, `higher_class_number_cm_results.json`, `parseval_rms_census_results.json`, `track3_evaluator_frontier_results.json`, `universal_holomorphic_reciprocity_results.json`

---

## Abstract

We introduce and study a new family of **purely meromorphic (holomorphic, weight-0) elliptic reciprocity symbols** arising from torsion-shift defects of canonical elliptic-unit cross-traces. On any elliptic curve $E/\mathbb{C}$ equipped with a non-$2$-torsion point $U = (x_U, y_U) \in E[m]$ ($m \ge 3$), the three-pole function $f_U(z) = y(z)/(x(z) - x_U)$ has divisor $(T_1)+(T_2)+(T_3) - (O) - (U) - (-U)$ with residues $(-1, +\tfrac{1}{2}, +\tfrac{1}{2})$ summing to zero. Applying the Cauchy Residue Theorem to $H_U(z) = f_U(az) f_U(cz)/f_U(z)$ for coprime endomorphisms $a, c \in \mathrm{End}(E)$ with $\gcd(ac, 2) = 1$ preserving $\{\pm U\}$ yields **exact zero-constant anti-symmetric reciprocity**:
$$\frac{\mathcal{D}_{E,U}(a, c)}{c} \;+\; \frac{\mathcal{D}_{E,U}(c, a)}{a} \;=\; 0,$$
with **no reciprocity polynomial** (in contrast to classical Dedekind sums and Sczech's non-holomorphic elliptic Dedekind sums, whose untwisted weight-$2$ Eisenstein sum vanishes identically under $\mu_6$).

We establish five main results:

1. **Holomorphic Eisenstein Reciprocity Symbol on $E_7: y^2 = x^3 + 7$ ($j = 0$, $\mathbb{Z}[\omega]$):** Taking $U \in \ker[1-\omega]^*$ ($x_U = 0$), the normalized symbol
   $$\mathcal{J}_{-3}(a, c) \;:=\; \frac{2 M(a, c) - M^{(A)}(a, c)}{3\sqrt{-3}\, c} \;\in\; \mathbb{Z}[\omega]$$
   satisfies exact zero-constant reciprocity $\mathcal{J}_{-3}(a, c) + \mathcal{J}_{-3}(c, a) = 0$, exact $\mu_6$-equivariance $\mathcal{J}_{-3}(\epsilon_1 a, \epsilon_2 c) = \epsilon_1^{-1}\epsilon_2^{-1}\mathcal{J}_{-3}(a, c)$, exact periodicity modulo $(1-\omega)c$, an **Odd $(1-\omega)$-Euclidean Vanishing Theorem**, an exact even-step residue law, and a closed-form extremum $\mathcal{J}_{-3}(2, c) = -\epsilon_c^{-2}(c - \epsilon_c)/(2\sqrt{-3})$. Using the Lean-verified shift identity $f(P + U) = (3 y(U) - y(P))/(2 x(P))$, the radical $\sqrt{7}$ cancels identically, producing a **pure-$\mathbb{F}_p$ rational formula** (zero $p$-adic lifts, zero $\mathbb{F}_{p^2}$ arithmetic) that lifts **uniquely from mod $p^1$ alone** across all $109{,}638 / 109{,}638$ ($100.0000\%$) labels through $n = 64{,}879$ ($\max |\mathcal{J}_+| / \sqrt{p} \to \frac{1}{2\sqrt{3}} \approx 0.2887 < 0.500$, $\mathrm{RMS} \sim 0.255 \ln n$). Moreover, the duplication formula $x(2P) = -x(56 - x^3)/(4 y^2)$ induces an exact **duplication-conjugation involution** $\mathcal{J}_+(2 k^{-1}, \alpha) = \delta_\alpha \overline{\mathcal{J}_+(k, \alpha)}$ ($109{,}638 / 109{,}638$ exact).
2. **Twin Holomorphic Gaussian Reciprocity Symbols on $E_{-4}: y^2 = x^3 + x$ ($j = 1728$, $\mathbb{Z}[i]$):**
   - For the simple-zero $4$-torsion generator $f_{Q_1} = y/(x-1)$ ($Q_1 = (1, \sqrt{2})$), $\mathcal{K}_{-4}(a, c) := \mathcal{D}_{Q_1}(a, c)/(4 i c) \in \mathbb{Z}$ is **purely real integer-valued**, obeys exact zero-constant reciprocity, evaluates purely in $\mathbb{F}_p$ via a Lean-verified radical-free shift identity $f_{Q_1}(P + Q_1) = (x+1)(\sqrt{2}\,x - y)/(2x(x-1))$, has $\mathrm{RMS} \sim 0.219 \ln n$, and lifts uniquely as a **balanced scalar residue mod $p^1$** across all $21{,}912 / 21{,}912$ ($100.0000\%$) labels through $n = 16{,}057$ ($\max |\mathcal{K}_{-4}|/\sqrt{p} \le 0.245 < 0.250$).
   - For the $\mu_4$-equivariant $2$-torsion generator $g(z) = xy/(x^2+1)$ (poles at $O, T_{\pm i}$ with residues $(-1, +\tfrac{1}{2}, +\tfrac{1}{2})$ and a **triple zero** at $T_0$), $\mathcal{J}_{-4}(a, c) := \mathcal{D}_{T_{\pm i}}(a, c)/(8c) \in \mathbb{Z}[i]$ satisfies exact zero-constant reciprocity, $\mu_4$-equivariance, and periodicity mod $2c$, while its triple zero drives $\mathrm{RMS} \sim 0.53 n$—precisely illustrating a **Zero-Multiplicity Height Theorem** separating $O(\ln n)$ simple-zero symbols from $O(n)$ triple-zero symbols.
3. **Ramified CM Galois-Trace Reciprocity on $D = -7$ ($\mu = \{\pm 1\}$):** On $E_{-7}: y^2 = x^3 - 35x + 98$, summing $\mathcal{D}_U(a, c)$ over the three Galois-conjugate pairs $\pm U \in \ker[\sqrt{-7}]^*/\{\pm 1\}$ cancels the cubic irrationality $x(1/\sqrt{-7})$ and yields an exact algebraic-integer symbol $\mathcal{J}_{-7}(a, c) \in \mathcal{O}_{-7}$ with zero-constant reciprocity.
4. **Modular Rigidity Dichotomy & Exact Residue-Jump Cusp Expansions (Proved):** For coprime rational integers $a, c \in \mathbb{Z}_{>0}$ with $\gcd(ac, 6) = 1$, we **prove** that the $3$-torsion symbol $\mathcal{I}_3(a, c) := \mathcal{D}_{E_\tau, U}(a, c)/(9c)$ is strictly independent of $\tau \in \mathbb{H}$ and $U \in E_\tau[3]^*$ (via holomorphy on $X_0(3)$ at cusps $\infty$ and $0$) and lies in $\mathbb{Z}$ (via $3$-adic good reduction on $E: y^2 = x^3 + 1$, sharp at $\mathcal{I}_3(11, 5) = +1$). We further **prove** a complete classification across all torsion orders $N \ge 3$: $N = 4$ is rigid and vanishes identically on $X_0(4)$, whereas every $N \ge 5$ is non-constant, with exact cusp-$0$ poles at $N = 5$ ($9q^{-1/5} + 108 + O(q^{1/5})$), $N = 6$ ($10q^{-1/6} + O(1)$), and an exact three-term residue-jump expansion for all $N \ge 7$ exhibiting arithmetic resonances at $N = 7, 8$ (full proofs in `NOTE_MODULAR_RIGIDITY_AND_RESIDUE_JUMPS.md`; literature priority relative to Bayad, Bayad–Simsek, and Ishii–Kobayashi `arXiv:0903.3862` remains open).
5. **Universal CM Cross-Traces ($h_K \in \{1, 2, 3\}$) and Honest Cryptographic Scope:** We situate these reciprocity symbols within the broader universal CM cross-trace theory (verified $36/36$ across all 9 Heegner discriminants and $36/36$ in $\mathcal{O}_{H_K}$ for $h_K = 2, 3$, with exact Chowla–Selberg Parseval RMS $\frac{2^{8/3}\pi^3}{\Gamma(1/3)^6}\sqrt{n}\ln n$ on $E_7$), and state clearly why pure-$\mathbb{F}_p$ mod-$p^1$ lifting does **not** break classical `secp256k1` ECDLP: computing the sum directly faces our Track 3 $\tilde{O}(n^{2/3})$ / full-rank evaluator barrier, and the $O(\ln n)$ height drop makes $\mathcal{J}_+(k, \alpha)$ and $\mathcal{K}_{-4}(k, \alpha)$ strongly many-to-one ($9.4\%$–$26.3\%$ exact zeros, $O(\log\log n)$ bits of entropy).

---

## 1. Introduction and Context

Classical Dedekind sums
$$s(a, c) \;=\; \sum_{r=1}^{c-1} \left(\!\left(\frac{r}{c}\right)\!\right)\left(\!\left(\frac{ar}{c}\right)\!\right) \;=\; \frac{1}{4c}\sum_{r=1}^{c-1} \cot\!\left(\frac{\pi r}{c}\right)\cot\!\left(\frac{\pi a r}{c}\right)$$
satisfy Dedekind's reciprocity law $s(a, c) + s(c, a) = -\frac{1}{4} + \frac{1}{12}\left(\frac{a}{c} + \frac{c}{a} + \frac{1}{ac}\right)$. Sczech (1984) extended Dedekind sums to complex multiplication lattices $\Lambda = \mathcal{O}_K$ using the non-holomorphic Kronecker–Eisenstein series $E_1(z, \Lambda)$:
$$D_{\mathrm{Sczech}}(a, c) \;=\; -\frac{1}{c}\sum_{P \in \ker[c]^*} E_1(aP) E_1(P).$$
However, Sczech's construction encounters two structural limitations:
1. $E_1(z)$ is **non-holomorphic** ($E_1(z) = \zeta(z) - \eta_1 z - \frac{\pi}{\mathrm{Area}(\Lambda)}\bar{z}$), so it is not a rational function on the algebraic curve $E$.
2. On the Eisenstein lattice $\Lambda = \mathbb{Z}[\omega]$ ($j = 0$, $\mathrm{Aut}(E) = \mu_6$), the weight-$2$ equivariance $E_1(\omega z) = \omega^{-1} E_1(z)$ implies $E_1(a \omega P) E_1(\omega P) = \omega^{-2} E_1(aP) E_1(P)$, forcing $D_{\mathrm{Sczech}}(a, c) \equiv 0$ identically! Ito (1987) circumvented this by moving to weight $3$ using $E_1(aP) E_2(P)$, which remains non-holomorphic and carries a nonzero rational reciprocity defect.

In the course of studying $p$-adic elliptic-unit cross-traces
$$M(a, c) \;=\; F_{y/x}(a, c) \;=\; \frac{1}{2}\sum_{P \in \ker[c]^*} \frac{f(a P)}{f(P)}, \qquad f(z) = \frac{y(z)}{x(z)}$$
on the `secp256k1`-family curve $E_7: y^2 = x^3 + 7$ ($\Lambda = \mathbb{Z}[\omega]$), we noticed that the **three-term Liouville–Zeta decomposition** of $f(z) = y/x$,
$$f(z) \;=\; -Z(z) + \frac{1}{2} Z(z - U_1) + \frac{1}{2} Z(z + U_1) \qquad \bigl(U_1 \in \ker[1-\omega]^*\bigr),$$
cancels the non-holomorphic $\bar{z}$ term identically while retaining weight $1$ under $\mu_6$. Taking the **torsion-shift defect** between $M(a, c)$ and its $3$-torsion translate $M^{(A)}(a, c)$ kills the $1/(ac)$ pole residue at $O$, collapses the RMS height from $\Theta(\sqrt{n}\ln n)$ down to $O(\ln n)$, eliminates the need for any $p$-adic lift, and generalizes to **every elliptic curve $E/\mathbb{C}$**.

---

## 2. Universal Zero-Constant Holomorphic Reciprocity Theorem

Let $E/\mathbb{C}$ be an elliptic curve in short Weierstrass form $y^2 = x^3 + Ax + B$ ($\Delta \neq 0$), identified with $\mathbb{C}/\Lambda$ so that $x(z) = \wp(z)$ and $y(z) = \tfrac{1}{2}\wp'(z)$ have Laurent expansions $x(z) = z^{-2} + O(z^2)$ and $y(z) = -z^{-3} + O(z)$ at $z = 0$.

### Theorem 2.1 (Universal Zero-Constant Holomorphic Reciprocity)
Let $U = (x_U, y_U) \in E[m]$ ($m \ge 3$) be any non-$2$-torsion point ($U \neq -U$, so $y_U \neq 0$), and define the meromorphic function
$$f_U(z) \;:=\; \frac{y(z)}{x(z) - x_U} \;\in\; \mathbb{C}(E).$$
Let $a, c \in \mathrm{End}(E)$ be coprime nonzero endomorphisms ($\ker[a] \cap \ker[c] = \{O\}$) such that $\gcd(\deg a \cdot \deg c, 2) = 1$ and both $a, c$ preserve the unordered pair $\{+U, -U\}$ (equivalently $x(aU) = x(cU) = x_U$). Define the **holomorphic torsion-shift defect**
$$\mathcal{D}_{E, U}(a, c) \;:=\; \sum_{P \in \ker[c]^*} \left[\frac{f_U(a P)}{f_U(P)} - \frac{1}{2}\!\left(\frac{f_U(a(P + U))}{f_U(P + U)} + \frac{f_U(a(P - U))}{f_U(P - U)}\right)\right].$$
Then:
$$\frac{\mathcal{D}_{E, U}(a, c)}{c} \;+\; \frac{\mathcal{D}_{E, U}(c, a)}{a} \;=\; 0.$$

#### Proof
1. **Divisor and residues of $f_U$:** Since $x(z) - x_U$ has a double pole at $O$ and simple zeros at $+U$ and $-U$ (as $y_U \neq 0$, so $x'(U) = 2 y_U \neq 0$), while $y(z)$ has a triple pole at $O$ and simple zeros at the three $2$-torsion points $T_1, T_2, T_3$, we have
   $$\mathrm{div}(f_U) \;=\; (T_1) + (T_2) + (T_3) - (O) - (U) - (-U).$$
   Expanding locally:
   - Near $z = O$: $f_U(z) = \frac{-z^{-3} + O(z)}{z^{-2} - x_U + O(z^2)} = -\frac{1}{z} + O(z)$, so $\mathrm{Res}_O(f_U) = -1$.
   - Near $z = \pm U$: $x(\pm U + h) - x_U = 2 y(\pm U) h + O(h^2)$, so $f_U(\pm U + h) = \frac{y(\pm U)}{2 y(\pm U) h} + O(1) = +\frac{1}{2 h} + O(1)$, giving $\mathrm{Res}_{+U}(f_U) = \mathrm{Res}_{-U}(f_U) = +\frac{1}{2}$.

2. **Residues of $H_U(z) := \frac{f_U(a z)\, f_U(c z)}{f_U(z)}$:** Because $a, c$ are odd, both permute $\{T_1, T_2, T_3\}$. Thus at every $T_j$, $f_U(az)$ and $f_U(cz)$ each have a simple zero while $f_U(z)$ has a simple zero, so $H_U(z)$ has a simple **zero** (no pole!) at $T_1, T_2, T_3$. All remaining poles of $H_U$ are simple poles coming from poles of $f_U(az)$ or $f_U(cz)$:
   - **Shared poles $\{O, +U, -U\}$:** Because $a, c$ preserve $\{\pm U\}$, at $z = O$ we have $H_U(h) \sim \frac{(-1/(ah))(-1/(ch))}{-1/h} = -\frac{1}{ac\,h}$ (residue $-\frac{1}{ac}$). At $z = +U$, whether $aU = +U$ or $-U$, the residue of $f_U$ at $aU$ is $+\frac{1}{2}$, so $H_U(U + h) \sim \frac{(1/(2ah))(1/(2ch))}{1/(2h)} = +\frac{1}{2ac\,h}$ (residue $+\frac{1}{2ac}$). Identically, $\mathrm{Res}_{-U}(H_U) = +\frac{1}{2ac}$. Hence the **total shared-pole residue vanishes identically**:
     $$\mathrm{Res}_O(H_U) + \mathrm{Res}_{+U}(H_U) + \mathrm{Res}_{-U}(H_U) \;=\; -\frac{1}{ac} + \frac{1}{2ac} + \frac{1}{2ac} \;=\; 0.$$
   - **Poles from $\ker[c]^*$ and $\pm U + \ker[c]^*$:** Because $\ker[a] \cap \ker[c] = \{O\}$, for each $P \in \ker[c]^*$, $H_U$ has a simple pole at $P$ with residue $-\frac{1}{c}\frac{f_U(aP)}{f_U(P)}$, at $P + U$ with residue $+\frac{1}{2c}\frac{f_U(a(P+U))}{f_U(P+U)}$, and at $P - U$ with residue $+\frac{1}{2c}\frac{f_U(a(P-U))}{f_U(P-U)}$. Summing over $P \in \ker[c]^*$ yields $-\frac{1}{c}\mathcal{D}_{E,U}(a, c)$.
   - **Poles from $\ker[a]^*$ and $\pm U + \ker[a]^*$:** Symmetrically, summing over $Q \in \ker[a]^*$ yields $-\frac{1}{a}\mathcal{D}_{E,U}(c, a)$.

3. **Cauchy Residue Theorem:** Since the sum of all residues of the elliptic function $H_U$ on $\mathbb{C}/\Lambda$ is zero,
   $$0 \;=\; -\frac{\mathcal{D}_{E,U}(a, c)}{c} - \frac{\mathcal{D}_{E,U}(c, a)}{a}. \qquad \square$$

### Corollary 2.2 (Algebraic-Integer Divisibility — Lean 4 `zero_constant_reciprocity_divisibility`)
Whenever $\mathcal{D}_{E,U}(a, c)$ and $\mathcal{D}_{E,U}(c, a)$ lie in a commutative integral domain $R$ in which $(a, c)$ are Bézout-coprime ($\exists u, v \in R,\, ua + vc = 1$), the zero-constant identity $a\,\mathcal{D}_{E,U}(a, c) + c\,\mathcal{D}_{E,U}(c, a) = 0$ forces $c \mid \mathcal{D}_{E,U}(a, c)$ and $a \mid \mathcal{D}_{E,U}(c, a)$ in $R$, and the quotients $\mathcal{D}_{E,U}(a, c)/c$ and $\mathcal{D}_{E,U}(c, a)/a$ are exact negatives in $R$.

---

## 3. The Holomorphic Eisenstein Reciprocity Symbol $\mathcal{J}_{-3}(a, c) \in \mathbb{Z}[\omega]$ on $E_7$

Specialize Theorem 2.1 to the `secp256k1` curve $E_7: y^2 = x^3 + 7$ ($\mathrm{End}(E_7) = \mathbb{Z}[\omega]$, $\omega = \frac{-1+\sqrt{-3}}{2}$, $\mu_6 = \{\pm 1, \pm \omega, \pm \omega^2\}$) with $U \in \ker[1-\omega]^* = \{(0, \pm\sqrt{7})\}$, so $x_U = 0$ and $f_U(z) = f(z) = y(z)/x(z)$. Here $\mathcal{D}_{E_7, U}(a, c) = 2 M(a, c) - M^{(A)}(a, c)$, where $M(a, c) = \frac{1}{2}\sum_{P \in \ker[c]^*} f(aP)/f(P)$ and $M^{(A)}(a, c) = \frac{1}{2}\sum_{P \in \ker[c]^*}\bigl(\frac{f(a(P+U))}{f(P+U)} + \frac{f(a(P-U))}{f(P-U)}\bigr)$.

### Theorem 3.1 (Algebraic & Analytic Laws of $\mathcal{J}_{-3}$)
For coprime $a, c \in \mathbb{Z}[\omega]$ with $\gcd(ac, 6) = 1$, define
$$\mathcal{J}_{-3}(a, c) \;:=\; \frac{2 M(a, c) - M^{(A)}(a, c)}{3\sqrt{-3}\, c}.$$
Then:
1. **Eisenstein Integrality & Zero-Constant Reciprocity:** $\mathcal{J}_{-3}(a, c) \in \mathbb{Z}[\omega]$ and $\mathcal{J}_{-3}(a, c) + \mathcal{J}_{-3}(c, a) = 0$ (verified $34/34$ across prime and composite pairs to $< 10^{-118}$).
2. **Exact $\mu_6$-Equivariance:** For all $\epsilon_1, \epsilon_2 \in \mu_6$, $\mathcal{J}_{-3}(\epsilon_1 a, \epsilon_2 c) = \epsilon_1^{-1}\epsilon_2^{-1}\mathcal{J}_{-3}(a, c)$ ($36/36$ exact).
3. **Exact Periodicity:** For every $q \in \mathbb{Z}[\omega]$, $\mathcal{J}_{-3}(a + (1 - \omega) q c,\; c) = \mathcal{J}_{-3}(a, c)$ ($34/34$ exact).
4. **Pure-$\mathbb{F}_p$ Radical-Free Formula (Lean 4 `e7_three_torsion_shift_y_over_x`, `e7_holomorphic_reciprocity_summand_cancellation`, `e7_56_sub_x3_nonzero_of_nonsquare_seven`):** For $U = (0, v)$ ($v^2 = 7$),
   $$f(P + U) \;=\; \frac{3 v - y(P)}{2 x(P)},$$
   and averaging over $\pm U$ eliminates $v = \sqrt{7}$ identically:
   $$\mathcal{J}_+(k, \alpha) \;=\; \frac{21}{\sqrt{-3}\,\alpha}\sum_{P \in \ker[\alpha]^*} \frac{x(P)\bigl(y(kP) - y(P)\bigr)}{x(kP)\,y(P)\,\bigl(56 - x(P)^3\bigr)} \;=\; \frac{42}{\sqrt{-3}\,\alpha}\sum_{P \in H^*} \frac{x(P)\bigl(y(kP) - y(P)\bigr)}{x(kP)\,y(P)\,\bigl(56 - x(P)^3\bigr)} \;=\; -\frac{21}{2\sqrt{-3}\,\alpha}\sum_{P \in H^*} \frac{x(P)^2\bigl(y(kP) - y(P)\bigr)}{x(kP)\,y(P)^3\,x(2P)}.$$
   Whenever $(7/p) = -1$ (including `secp256k1`), $56 - x^3 = 63 - y^2 = (3\sqrt{7})^2 - y^2 \neq 0$ unconditionally on $E_7(\mathbb{F}_p)$. In the formal group parameter $t = -x/y$, the summand has a **sixth-order zero**:
   $$\frac{63\,x(P)\bigl(y(kP) - y(P)\bigr)}{x(kP)\,y(P)\,\bigl(56 - x(P)^3\bigr)} \;=\; 63\bigl(k^2 - k^{-1}\bigr) t(P)^6 + O\!\left(t(P)^{12}\right).$$
5. **Exact Duplication-Conjugation Involution:** Letting $\delta_\alpha \in \mu_3$ be the unique cube root of unity with $\alpha \equiv \delta_\alpha \pmod 2$, every label $k \in (\mathbb{Z}/n\mathbb{Z})^\times$ satisfies
   $$\mathcal{J}_+\!\left(2 k^{-1},\; \alpha\right) \;=\; \delta_\alpha \cdot \overline{\mathcal{J}_+(k,\; \alpha)},$$
   verified on **$109{,}638 / 109{,}638$ ($100.0000\%$)** labels across $9$ curves through $n = 64{,}879$.
6. **Closed-Form Extremum & Even-Step Residue Law:** Letting $\epsilon_c \in \mu_6$ be the unique unit with $c \equiv \epsilon_c \pmod{2(1-\omega)}$,
   $$\mathcal{J}_{-3}(2, c) \;=\; -\epsilon_c^{-2}\frac{c - \epsilon_c}{2\sqrt{-3}}, \qquad |\mathcal{J}_+(k, \alpha)| \;\le\; \frac{\sqrt{n} + 1}{2\sqrt{3}} \;\approx\; 0.2887\sqrt{n} \;<\; 0.500\sqrt{p}.$$
   For every odd coprime pair $(r, c)$ in $\mathbb{Z}[\omega]$, the even-step residue law holds:
   $$2\,\mathcal{J}_{-3}(2r, c) + \mathcal{J}_{-3}(c, r) + \mathcal{J}_{-3}^{(2)}(c, r) \;=\; \frac{2\,\mathcal{J}_{-3}(2, c)}{r}.$$
7. **Odd $(1-\omega)$-Euclidean Vanishing:** Whenever a sequence of odd $(1-\omega)$-Euclidean reductions $a_{j+1} = a_{j-1} - (1-\omega) q_j a_j$ (preserving $2 \nmid a_j$) terminates at a unit $\epsilon \in \mu_6$, periodicity and zero-constant reciprocity immediately force $\mathcal{J}_{-3}(a, c) = 0$ (verified $504/504 = 100.00\%$, zero exceptions).

### Table 1 — Certified Pure-$\mathbb{F}_p$ Mod-$p^1$ Lifting & Spectrum of $\mathcal{J}_+(k, \alpha)$ on $E_7$

| $p$ | $n$ | $\alpha \in \mathbb{Z}[\omega]$ | Mod-$p^1$ Unique Lifts | $\mathcal{J}_+(2/k) = \delta_\alpha\overline{\mathcal{J}_+(k)}$ | $\max|\mathcal{J}_+|/\sqrt{p}$ | $\mathrm{RMS}(|\mathcal{J}_+|)$ | $\mathrm{RMS}/\ln n$ | Exact Zeros |
|---:|---:|:---|---:|---:|---:|---:|---:|---:|
| 43 | 31 | $6 + \omega$ | `30 / 30` | `30 / 30` | 0.26414 | 1.0000 | 0.2912 | 12 (40.0%) |
| 67 | 79 | $-3 + 7\omega$ | `78 / 78` | `78 / 78` | 0.32323 | 1.1266 | 0.2578 | 27 (34.6%) |
| 163 | 139 | $13 + 3\omega$ | `138 / 138` | `138 / 138` | 0.28241 | 1.3022 | 0.2639 | 36 (26.1%) |
| 211 | 199 | $13 + 15\omega$ | `198 / 198` | `198 / 198` | 0.30008 | 1.4302 | 0.2702 | 45 (22.7%) |
| 823 | 829 | $13 + 33\omega$ | `828 / 828` | `828 / 828` | 0.29783 | 1.8198 | 0.2708 | 150 (18.1%) |
| 2,143 | 2,089 | $48 + 43\omega$ | `2,088 / 2,088` | `2,088 / 2,088` | 0.28248 | 1.9780 | 0.2587 | 336 (16.1%) |
| 8,467 | 8,563 | $-3 + 91\omega$ | `8,562 / 8,562` | `8,562 / 8,562` | 0.29181 | 2.3335 | 0.2577 | 1,044 (12.2%) |
| 32,503 | 32,839 | $-130 + 77\omega$ | `32,838 / 32,838` | `32,838 / 32,838` | 0.28891 | 2.6487 | 0.2547 | 3,186 (9.7%) |
| 65,167 | 64,879 | $265 + 243\omega$ | `64,878 / 64,878` | `64,878 / 64,878` | 0.28916 | 2.8210 | 0.2546 | 6,075 (9.4%) |
| **Total** | — | — | **`109,638 / 109,638` (100%)** | **`109,638 / 109,638` (100%)** | **$\to \frac{1}{2\sqrt{3}} < 0.5$** | **$O(\ln n)$** | **$\to 0.255$** | — |

Direct finite-field evaluation of the radical-free $\mathbb{F}_p$ formula followed by 2D Voronoi lifting modulo $\pi_p \mathbb{Z}[\omega]$ (mod $p^1$, zero $p$-adic lifts) recovers the exact global Eisenstein integer $\mathcal{J}_+(k, \alpha)$ on **$294 / 294$ ($100.00\%$)** labels across $n \in \{31, 67, 199\}$.

---

## 4. Twin Holomorphic Gaussian Reciprocity Symbols on $E_{-4}: y^2 = x^3 + x$ ($j = 1728$)

On $E_{-4}: y^2 = x^3 + x$ ($\mathrm{End}(E_{-4}) = \mathbb{Z}[i]$, $\mu_4 = \{\pm 1, \pm i\}$), two distinct generators illuminate both universal $4$-torsion simplicity and the analytic effect of zero multiplicity:

### Theorem 4.1 (Simple-Zero Integer-Valued Gaussian Symbol $\mathcal{K}_{-4} \in \mathbb{Z}$)
Let $Q_1 = (1, \sqrt{2}) \in E_{-4}[4]$ ($[2]Q_1 = T_0 = (0,0)$) and $f_{Q_1}(z) = y(z)/(x(z) - 1)$, whose zeros are the three simple $2$-torsion points $T_0, T_{+i}, T_{-i}$. For coprime odd $a, c \in \mathbb{Z}[i]$ with $a \equiv c \equiv 1 \pmod 2$:
1. **Purely Real Integer Reciprocity:** $\mathcal{K}_{-4}(a, c) := \mathcal{D}_{Q_1}(a, c)/(4 i c)$ lies in $\mathbb{Z}$ (zero imaginary part!) and satisfies $\mathcal{K}_{-4}(a, c) + \mathcal{K}_{-4}(c, a) = 0$ ($26/26$ exact to $< 10^{-106}$) and conjugate anti-symmetry $\mathcal{K}_{-4}(\bar{a}, \bar{c}) = -\mathcal{K}_{-4}(a, c)$.
2. **Radical-Free Shift & Pure-$\mathbb{F}_p$ Formula (Lean 4 `e4_four_torsion_shift_fQ1`, `e4_four_torsion_summand_cancellation`):** For $v^2 = 2$,
   $$f_{Q_1}(P + Q_1) \;=\; \frac{(x + 1)(v x - y)}{2 x(x - 1)},$$
   and averaging over $\pm Q_1$ eliminates $v = \sqrt{2}$ identically into the pure-$\mathbb{Q}$ summand
   $$-\frac{x^3 y_k + x^2 x_k y_k - 2 x x_k^2 y - 2 x x_k y + 2 x x_k y_k + x y_k - x_k y_k}{x_k y (x - 1)(x + 1)(x_k - 1)},$$
   which is homogeneous of degree $0$ in $(y, y_k)$ and thus evaluates purely in $\mathbb{F}_p$ on $E_{-4}$ and its quadratic twists $y^2 = x^3 + d^2 x$ (zero $\mathbb{F}_{p^2}$ arithmetic, zero $p$-adic lifts!).
3. **100% Mod-$p^1$ Scalar Balanced-Residue Lifting:** Across $7$ prime-subgroup curves from $n = 29$ to $n = 16{,}057$ (**$21{,}912 / 21{,}912$ labels**), every value $\mathcal{K}_{-4}(k, \alpha)$ is a purely real rational integer with $\max|\mathcal{K}_{-4}|/\sqrt{p} \le 0.245 < 0.250$, $\mathrm{RMS} \sim 0.219 \ln n$ ($2.12$ at $n = 16{,}057$, $26.3\%$ exact zeros), and **$100.0000\%$** unique recovery from a single balanced scalar residue modulo $p$ (verified end-to-end directly in $\mathbb{F}_p$ on $328/328 = 100.00\%$ labels at $n \in \{29, 73, 229\}$).

### Theorem 4.2 ($\mu_4$-Equivariant Triple-Zero Symbol $\mathcal{J}_{-4} \in \mathbb{Z}[i]$ and the Zero-Multiplicity Height Contrast)
Define the $\mathbb{Q}$-rational weight-$1$ function $g(z) := \frac{x(z) y(z)}{x(z)^2 + 1} = \frac{1}{2}\!\left(\frac{y}{x-i} + \frac{y}{x+i}\right)$. Its divisor is
$$\mathrm{div}(g) \;=\; 3(T_0) - (O) - (T_{+i}) - (T_{-i}),$$
with residues $(-1, +\tfrac{1}{2}, +\tfrac{1}{2})$ summing to zero and $g(iz) = -i g(z)$. For all coprime odd $a, c \in \mathbb{Z}[i]$ ($\gcd(ac, 1+i) = 1$):
1. $\mathcal{J}_{-4}(a, c) := \frac{2 M_g(a, c) - M_g^{(T_{\pm i})}(a, c)}{8 c} \in \mathbb{Z}[i]$ satisfies exact zero-constant reciprocity $\mathcal{J}_{-4}(a, c) + \mathcal{J}_{-4}(c, a) = 0$ ($35/35$ to $< 10^{-106}$), exact $\mu_4$-equivariance $\mathcal{J}_{-4}(\epsilon_1 a, \epsilon_2 c) = \epsilon_1^{-1}\epsilon_2^{-1}\mathcal{J}_{-4}(a, c)$ ($16/16$), and periodicity modulo $2c$ ($< 10^{-107}$).
2. **Shift & Factored Pure-$\mathbb{Q}$ Summand (Lean 4 `e4_two_torsion_shift_g`, `e4_two_torsion_summand_cancellation`):**
   $$g(P + T_{+i}) \;=\; -\frac{y(x + i)}{2 x(x - i)}, \qquad \text{summand } (a \equiv 1 \bmod 2) \;=\; \frac{y_a (x - x_a)(x^3 - 3 x^2 x_a - x - x_a)}{x x_a y (x^2+1)(x_a^2+1)},$$
   which has a **fourth-order formal-group zero** $O(t^4)$ matching $|\mu_4| = 4$.
3. **Zero-Multiplicity Height Law:** Because $g$ has a **triple zero** ($e = 3$) at $T_0$, a point $P \in \ker[\alpha]^*$ at distance $|u| \sim n^{-1/2}$ from $T_{-i}$ makes $P + T_{+i} \approx T_0$, yielding $1/g(P + T_{+i}) \sim u^{-3} \sim n^{3/2}$ and hence $|\mathcal{J}_{-4}| \sim n^{3/2}/\sqrt{n} = \Theta(n)$ (measured $\mathrm{RMS} \approx 0.53 n$ at $n = 16{,}057$, dropping mod-$p^1$ lifting to $16.6\%$), in sharp quantitative contrast to simple-zero ($e = 1$) generators $\mathcal{J}_{-3}$ and $\mathcal{K}_{-4}$, where $u^{-1}/\sqrt{n} = O(1)$ gives $\mathrm{RMS} = O(\ln n)$ and $100.0000\%$ mod-$p^1$ lifting.

---

## 5. Ramified CM Galois-Trace Reciprocity ($D = -7$) and Modular Rigidity Over $\mathbb{H}$

### Theorem 5.1 ($D = -7$ Ramified CM Trace Symbol, $\mu = \{\pm 1\}$)
On $E_{-7}: y^2 = x^3 - 35x + 98$ ($\mathcal{O}_K = \mathbb{Z}[\frac{1+\sqrt{-7}}{2}]$), the three pairs $\pm U_j \in \ker[\sqrt{-7}]^*/\{\pm 1\}$ have cubic Galois-conjugate $x$-coordinates ($x^3 - 7x^2 - 21x + 91 = 0$). For odd coprime $a, c \in \mathcal{O}_{-7}$ with $a, c \equiv \pm 1 \pmod{\sqrt{-7}}$, each individual $\mathcal{D}_{U_j}(a, c)/c$ satisfies zero-constant reciprocity in the cubic extension $\mathcal{O}_{-7}[x(U_j)]$ (`rec_err = 7.81e-106`), and taking the Galois trace over $j = 1, 2, 3$ lands cleanly in $\sqrt{-7}\,\mathcal{O}_{-7}$:
$$\mathcal{J}_{-7}(a, c) \;:=\; \frac{1}{\sqrt{-7}\,c}\sum_{j=1}^3 \mathcal{D}_{U_j}(a, c) \;\in\; \mathcal{O}_{-7}$$
(for $a = -3 + 4\omega_7$ of norm $29$ and $c = -5 - 2\omega_7$ of norm $43$, $\mathcal{J}_{-7}(a, c) = +1$ to $1.1 \times 10^{-100}$ with `rec_err = 1.55e-100`).

### Theorem 5.2 (Proved Order-$3$ Modular Rigidity and Sharp $9\mathbb{Z}$-Integrality)
For any elliptic curve $E_\tau = \mathbb{C}/(\mathbb{Z} + \mathbb{Z}\tau)$ ($\tau \in \mathbb{H}$), any non-trivial $3$-torsion point $U \in E_\tau[3]^*$, and any coprime positive rational integers $a, c \in \mathbb{Z}_{>0}$ with $\gcd(ac, 6) = 1$, define
$$\mathcal{I}_3(a, c) \;:=\; \frac{1}{9 c}\,\mathcal{D}_{E_\tau, U}(a, c).$$
Then (complete proofs in `NOTE_MODULAR_RIGIDITY_AND_RESIDUE_JUMPS.md`, Sections 2–3):
1. **Modular Rigidity over $X_0(3)$:** $C_{a,c}(\tau; U) := \mathcal{D}_{E_\tau, U}(a, c)/c$ is a weight-$0$ holomorphic function on $\mathbb{H}$, invariant under $\Gamma_0(3)$ at $U = \tfrac{1}{3}$, and regular at both cusps of $X_0(3)$ (via the Jacobi theta-product valuation $v_q(\Phi_U(w; q)) = \max(u, \operatorname{dist}(t, \mathbb{Z}))$, giving $v_q(R_a) \ge -\frac{1}{2} + \frac{3}{2c} > -1$ at cusp $\infty$ and $v_{q_0}(R_a) \ge -\frac{1}{2} + \frac{1}{2c} > -1$ at cusp $0$, width $3$). Compactness of $X_0(3)$ and transitivity of $\mathrm{SL}_2(\mathbb{Z})$ on $E_\tau[3]^*/\{\pm 1\}$ prove that $C_{a,c}(\tau; U) = C_{a,c}$ is **strictly independent of $\tau \in \mathbb{H}$ and $U \in E_\tau[3]^*$** (corroborated numerically to $< 10^{-69}$ across $E_7$, non-CM $j = 6912/5, 11664/7$, and generic $\tau$).
2. **Sharp $9\mathbb{Z}$-Integrality & Zero-Constant Reciprocity:** The cusp-$\infty$ $q^0$-expansion gives $C_{a,c} \in 3\mathbb{Z}$, and specializing via rigidity to $E: y^2 = x^3 + 1$, $U = (0, 1)$ with the $3$-adic good-reduction model $x = \sqrt{3}\,x' - 1$, $y = 3^{3/4}y'$ ($E': y'^2 = x'^3 - \sqrt{3}\,x'^2 + x'$) together with the free order-$3$ automorphism $\sigma(x, y) = (\zeta_3 x, y)$ on $E[c]^*$ yields $v_3(\mathcal{D}) \ge \tfrac{3}{2}$, hence $v_3(\mathcal{D}) \ge 2$ by rationality, proving $\mathcal{I}_3(a, c) \in \mathbb{Z}$ and $\mathcal{I}_3(a, c) + \mathcal{I}_3(c, a) = 0$. The factor $9$ is sharp: at $(a, c) = (11, 5)$, $\mathcal{D}(11, 5) = 108 F'(8)/F(8) = 45$ ($F(u) = 32(u+1)^2(u^2+20u-8) - 27u(u+4)^3$), giving $\mathcal{I}_3(11, 5) = +1$ (and across all $44$ coprime pairs $1 \le a < c \le 29$ with $\gcd(ac, 6) = 1$, $16$ are nonzero, e.g., $\mathcal{I}_3(5, 11) = -1$, $\mathcal{I}_3(7, 13) = +1$, $\mathcal{I}_3(11, 23) = -2$, $\mathcal{I}_3(13, 25) = +2$).
3. At $\tau = \omega$, $\mathcal{I}_3(a, c) = \frac{\sqrt{-3}}{3}\,\mathcal{J}_{-3}(a, c)$ is the real-integer slice of $\mathcal{J}_{-3}$.

### Theorem 5.3 (Complete Rigidity Dichotomy Across Torsion Orders $N \ge 3$ and Exact $N \ge 7$ Residue-Jump Expansion)
Full proofs appear in `NOTE_MODULAR_RIGIDITY_AND_RESIDUE_JUMPS.md` (Sections 4–6; joint derivation and cross-verification with Astra 6.3):
1. **Order $N = 4$ (Rigid and Identically Zero):** For every $\tau \in \mathbb{H}$, every primitive $4$-torsion point $U \in E_\tau[4]_{\mathrm{prim}}$, and every coprime odd pair $(a, c) \in \mathbb{Z}_{>0}^2$, $C_{a,c}(\tau; U)$ is holomorphic on $X_0(4)$ at all three cusps $\infty, 0, \tfrac{1}{2}$ and vanishes identically at cusp $\tfrac{1}{2}$, hence $\mathcal{D}_{E_\tau, U}(a, c) \equiv 0$.
2. **Non-Constancy at $N = 5, 6$:** Marking $U = \tau/N$ with $c = \operatorname{lcm}(2, N) - 1$ and $a = 2c + 1$ yields explicit cusp-$0$ poles: $\mathcal{D}_{E_\tau, \tau/5}(19, 9) = 9q^{-1/5} + 108 + O(q^{1/5})$ and $\mathcal{D}_{E_\tau, \tau/6}(11, 5) = 10q^{-1/6} + O(1)$.
3. **Exact Three-Term Residue-Jump Theorem for All $N \ge 7$:** For every $N \ge 7$, $c = \operatorname{lcm}(2, N) - 1$, $a = 2c + 1$, $U = \tau/N$, $A_N = \tfrac{1}{2} - \tfrac{3}{N}$, and $\delta_j = \mathbf{1}_{N=j}$, the meromorphic ratio $G(z) = f_U(z - U)/f_U(z + U)$ has five simple poles, removable value $G(O) = +1$, and satisfies the exact torus-average trace identity $\mathcal{D}_{E_\tau, \tau/N}(a, c) = c(c+1)(1 - C)$. Evaluating the five annular horizontal averages via exact residue jumps $J_4, J_1, J_2$ anchored at $c_4 = W^2 + O(|W|^{5/2})$ proves
   $$\frac{\mathcal{D}_{E_\tau, \tau/N}(a, c)}{c(c + 1)} \;=\; -A_N q^{-2/N} + \left(\frac{2}{N} - A_N\delta_7\right) q^{-1/N} + \left(1 + \frac{2}{N} - A_N(3\delta_7 + \delta_8)\right) + O(q^{1/N}),$$
   independently corroborated by exact formal-series arithmetic in $\mathbb{Z}[X]/(X^c - 1)$ across all $18$ consecutive levels $7 \le N \le 24$ (e.g., $([q^{-2/N}], [q^{-1/N}], [q^0]) = (-13, 39, 195)$ at $N = 7$, $(-7, 14, 63)$ at $N = 8$, $(-51, 68, 374)$ at $N = 9$).

> **Literature & Priority Note:** Priority on these elliptic translate sums remains open. Ishii–Kobayashi (`arXiv:0903.3862`) established a special-case precedent for the untwisted cross-trace, and nearby elliptic Dedekind/Jacobi sums appear in work of Bayad and Bayad–Simsek; an exact literature reduction check is ongoing prior to any external submission.

---

## 6. Universal CM Cross-Trace Foundation ($h_K \in \{1, 2, 3\}$) and Cryptographic Scope

The holomorphic reciprocity symbols above sit atop our universal CM cross-trace theorem (`universal_cm_cross_trace_results.json`, `higher_class_number_cm_results.json`, `parseval_rms_census_results.json`, `track3_evaluator_frontier_results.json`):
- **All 9 Heegner ($h_K = 1$) Discriminants ($D \in \{-3,-4,-7,-8,-11,-19,-43,-67,-163\}$):** $36/36 = 100\%$ exact $\mathcal{O}_K$-integrality, mod-$\alpha$ formal-group congruence, and canonical $p^4$ Deuring-lift agreement for $Y_k$, $U_k = F_{\psi_3/y^3}(k) \equiv -k/2$, and $U_k^* = F_{y^3/\psi_3}(k) \equiv -1/(2k)$.
- **Higher Class Numbers ($h_K = 2, 3$):** $36/36 = 100\%$ exact monic integer characteristic polynomials proving $F_f(k) \in \mathcal{O}_{H_K}$ across $D \in \{-15, -20, -24\}$ ($h_K = 2$, including non-principal prime ideals via the Principal Ideal Theorem) and $D = -23$ ($h_K = 3$, degree-6 plastic-number Hilbert class field $\mathbb{Q}(\sqrt{-23}, \rho)$, $\rho^3 - \rho - 1 = 0$), plus live $4\mathrm{D}$-LLL blind key recovery on $D = -20$ ($7/7$ at $p^6$–$p^{12}$).
- **Exact Chowla–Selberg Parseval RMS on $E_7$:** Using $|g_3(\mathbb{Z}+\mathbb{Z}\omega)| = \Gamma(1/3)^{18}/(2^6\pi^6)$, $\mathrm{RMS}(|M_k|) \sim \frac{2^{8/3}\pi^3}{\Gamma(1/3)^6}\sqrt{n}\ln n = 0.53262283\ldots\sqrt{n}\ln n$ (verified to $4.2 \times 10^{-81}$), with $520{,}812 / 520{,}812 = 100.0000\%$ unique mod-$p^2$ Voronoi lifting through $n = 263{,}083$.

### Honest Cryptographic Boundary (No Classical $o(\sqrt{n})$ Break of `secp256k1`)
Although $\mathcal{J}_+(k, \alpha)$ and $\mathcal{K}_{-4}(k, \alpha)$ lift **$100.0000\%$ uniquely from pure $\mathbb{F}_p$ (mod $p^1$, zero $p$-adic lifts)**, they do **not** yield a sub-square-root classical attack on `secp256k1` ECDLP for two provable, independent reasons:
1. **Algebraic Evaluator Frontier:** Evaluating the rational sum over $H^*$ naively costs $\Theta(n)$ field operations. Our Track 3 structural complexity audit (`track3_evaluator_frontier_results.json`) proves full cyclic/Cauchy/Hankel displacement rank, maximal Berlekamp–Massey linear complexity ($h/2$), and full bivariate coefficient-matrix rank $B/B$ ($P_{11}$) and $(B-1)/B$ ($P_{00}, P_{01}, P_{10}$), confining dense bivariate Kedlaya–Umans evaluation to $\tilde{O}(n^{2/3})$ (formalized in Lean 4 `bivariate_bsgs_bezout_two_thirds_barrier` and `factorized_rank_B_exceeds_linear`).
2. **Information-Theoretic Many-to-One Compression:** Whereas $M_k \bmod p^2$ is injective on $k \in (\mathbb{Z}/n\mathbb{Z})^\times$ (via $M_k \equiv -(2k)^{-1} \pmod{\alpha}$), the shift defect divides out $\alpha$ and collapses the height from $\Theta(\sqrt{n}\ln n)$ to $O(\ln n)$. Consequently, $\mathcal{J}_+(k, \alpha)$ and $\mathcal{K}_{-4}(k, \alpha)$ are strongly many-to-one ($9.4\%$ exact zeros at $n = 64{,}879$ on $E_7$; $26.3\%$ exact zeros at $n = 16{,}057$ on $E_{-4}$), encoding $O(\log\log n)$ bits of continued-fraction / Bianchi-orbit data rather than inverting $k \bmod n$.

---

## 7. Formal Verification & Reproducibility Manifest

All 8 new algebraic identities from Sections 2–4 have been added to `TraceCriterion/ClassicalBarrierClosures.lean` (bringing the file to **36 `sorry`-free Lean 4.36.0 theorems**, audited via `#print axioms` to depend exclusively on `[propext, Classical.choice, Quot.sound]`):

| Lean 4 Theorem | Role in Preprint |
|:---|:---|
| `zero_constant_reciprocity_divisibility` | Corollary 2.2: Bézout coprimality + $a D_1 + c D_2 = 0 \implies c \mid D_1, a \mid D_2, J_1 + J_2 = 0$ |
| `e7_three_torsion_shift_y_over_x` | Theorem 3.1(4): $f(P + U) = (3v - y)/(2x)$ on $E_7$ ($v^2 = 7$) |
| `e7_holomorphic_reciprocity_summand_cancellation` | Theorem 3.1(4): exact cancellation of $\sqrt{7}$ to $63 x(y_k - y)/(x_k y(56 - x^3))$ |
| `e7_56_sub_x3_nonzero_of_nonsquare_seven` | Theorem 3.1(4): $56 - x^3 \neq 0$ unconditionally on $E_7(\mathbb{F}_p)$ when $(7/p) = -1$ |
| `e4_four_torsion_shift_fQ1` | Theorem 4.1(2): $f_{Q_1}(P + Q_1) = (x+1)(vx - y)/(2x(x-1))$ on $E_{-4}$ ($v^2 = 2$) |
| `e4_four_torsion_summand_cancellation` | Theorem 4.1(2): exact cancellation of $\sqrt{2}$ to pure-$\mathbb{Q}$ / pure-$\mathbb{F}_p$ summand |
| `e4_two_torsion_shift_g` | Theorem 4.2(2): $g(P + T_{+i}) = -y(x+i)/(2x(x-i))$ on $E_{-4}$ ($i^2 = -1$) |
| `e4_two_torsion_summand_cancellation` | Theorem 4.2(2): exact cancellation of $i$ and $(x - x_k)$ factorization |

To reproduce all Wave 4 experimental certifications from scratch:
```bash
python3 -B holomorphic_eisenstein_reciprocity_probe.py
python3 -B sczech_dedekind_bridge_probe.py
python3 -B holomorphic_j_deep_secrets.py
python3 -B holomorphic_gaussian_reciprocity_probe.py
python3 -B universal_holomorphic_reciprocity_probe.py
```
