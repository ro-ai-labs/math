# Modular Rigidity, Sharp $9\mathbb{Z}$-Integrality, and Exact Residue-Jump Cusp Expansions for Three-Translate Elliptic Reciprocity Sums

**Status:** Private Pure-Mathematics Research Note (Companion to `PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md`; not submitted or externally published)
**Attribution & Audit Trail:** Joint mathematical derivation and cross-verification (Neon + Astra 6.3). Every theorem below is stated with full analytic/algebraic proofs valid for all parameters in the indicated range, clearly separated from finite exact-arithmetic checks.
**Priority / Literature Caveat:** Priority remains open. The underlying residue mechanism and elliptic Dedekind/translate sums sit adjacent to classical and modern literature including Sczech (1984), Ito (1987), Bayad, Bayad–Simsek, and Ishii–Kobayashi (`arXiv:0903.3862`, special-case precedent for the untwisted cross-trace). A full literature reduction check is still open prior to any public release.
**Scope:** Strictly pure mathematics on complex elliptic curves and modular functions; no cryptographic or key-recovery claims.

---

## 1. Setup and Notation

Let $\tau \in \mathbb{H} = \{\tau \in \mathbb{C} : \operatorname{Im}\tau > 0\}$, $\Lambda_\tau = \mathbb{Z} + \mathbb{Z}\tau$, $E_\tau = \mathbb{C}/\Lambda_\tau$, and $q = e^{2\pi i \tau}$ ($0 < |q| < 1$). Let $U \in E_\tau[N]$ be a primitive $N$-torsion point ($N \ge 3$, so $2U \neq O$). Define the weight-$1$ elliptic function
$$f_U(z) \;:=\; \frac{\wp'(z)}{2\bigl(\wp(z) - \wp(U)\bigr)} \;=\; \frac{y(z)}{x(z) - x(U)},$$
whose divisor is $(T_1) + (T_2) + (T_3) - (O) - (U) - (-U)$ with simple-pole residues $\operatorname{Res}_O(f_U) = -1$ and $\operatorname{Res}_{\pm U}(f_U) = +\frac{1}{2}$ (where $T_1, T_2, T_3$ are the three nonzero $2$-torsion points). For any $a \in \mathbb{Z}_{>0}$, put $R_a(z) := f_U(az)/f_U(z)$.

For coprime odd positive integers $a, c \in \mathbb{Z}_{>0}$ with $\gcd(ac, N) = 1$ (or more generally whenever $aU, cU \in \{\pm U\}$ and $\gcd(c, 2N) = 1$, ensuring $P, aP, P \pm U, a(P \pm U)$ avoid all poles and zeros of $f_U$), define the **three-translate torsion-shift defect**
$$\mathcal{D}_{E_\tau, U}(a, c) \;:=\; \sum_{P \in E_\tau[c]^*} \left(R_a(P) - \frac{R_a(P + U) + R_a(P - U)}{2}\right), \qquad C_{a,c}(\tau; U) \;:=\; \frac{1}{c}\,\mathcal{D}_{E_\tau, U}(a, c),$$
where $E_\tau[c]^* := E_\tau[c] \setminus \{O\}$. Since $f_U$ is odd, $R_a(-z) = R_a(z)$, so pairing $P$ with $-P$ gives the equivalent factor-$\tfrac{1}{2}$-free form
$$\mathcal{D}_{E_\tau, U}(a, c) \;=\; \sum_{P \in E_\tau[c]^*} \bigl(R_a(P) - R_a(P + U)\bigr).$$
Whenever $a, c$ are coprime odd integers preserving $\{\pm U\}$, the universal zero-constant reciprocity theorem (`PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md`, Theorem 2.1) yields
$$C_{a,c}(\tau; U) + C_{c,a}(\tau; U) \;=\; 0.$$

### 1.1 Exact Jacobi Theta-Product and Valuation Lemma

Set $w = e^{2\pi i z}$, $u_{\mathrm{mult}} = e^{2\pi i U}$, and define the Jacobi theta factor
$$\Theta(W; q) \;:=\; (1 - W)\prod_{m \ge 1}(1 - q^m W)(1 - q^m W^{-1}),$$
which obeys $\Theta(qW; q) = -W^{-1}\Theta(W; q)$ and $\Theta(W^{-1}; q) = -W^{-1}\Theta(W; q)$.

**Lemma 1.1 (Theta-Product Representation and Exact $q$-Valuation).**
*Define*
$$\Phi_U(w; q) \;:=\; \frac{w\,\Theta(w^2; q)}{\Theta(w; q)^2\,\Theta(w u_{\mathrm{mult}}^{-1}; q)\,\Theta(w u_{\mathrm{mult}}; q)}.$$
1. *$\Phi_U(e^{2\pi i z}; q)$ is strictly $\Lambda_\tau$-periodic, odd ($\Phi_U(w^{-1}; q) = -\Phi_U(w; q)$), and has the exact same divisor as $f_U(z)$. Hence $f_U(z) = \kappa(\tau, U)\,\Phi_U(e^{2\pi i z}; q)$ for a nonzero constant $\kappa(\tau, U)$ independent of $z$, so*
   $$R_a(z) \;=\; \frac{\Phi_U(w(az); q)}{\Phi_U(w(z); q)}.$$
2. *Suppose $u_{\mathrm{mult}} = e^{2\pi i \alpha_U} q^u$ with $u \in [0, \frac{1}{2}]$, and let $w = e^{2\pi i \alpha} q^t$ lie outside the poles and zeros of $\Phi_U$ (uniformly bounded away from them in phase when $\operatorname{dist}(t, \mathbb{Z}) \in \{0, u, \frac{1}{2}\}$). Then as $q \to 0$,*
   $$v_q\!\bigl(\Phi_U(w; q)\bigr) \;=\; \max\!\bigl(u,\; \operatorname{dist}(t, \mathbb{Z})\bigr).$$

*Proof.*
(1) Under $w \mapsto qw$, $\Theta((qw)^2) = q^{-1} w^{-4}\Theta(w^2)$, so $w\Theta(w^2)$ scales by $w^{-4}$; the denominator $\Theta(w)^2\Theta(w u_{\mathrm{mult}}^{-1})\Theta(w u_{\mathrm{mult}})$ scales by $w^{-2}\cdot (-w^{-1} u_{\mathrm{mult}})\cdot (-w^{-1} u_{\mathrm{mult}}^{-1}) = w^{-4}$, canceling identically. Under $w \mapsto w^{-1}$, $w\Theta(w^2)$ scales by $-w^{-3}$ and the denominator by $w^{-2}\cdot w^{-2} = w^{-4}$, yielding $\Phi_U(w^{-1}; q) = -\Phi_U(w; q)$. The divisor of $\Theta(w^2)/\Theta(w)^2$ is $(T_1)+(T_2)+(T_3)-(O)$, and $\Theta(w u_{\mathrm{mult}}^{\pm 1})$ contribute simple poles at $\pm U$.

(2) By $q$-periodicity and oddness, we may reduce to $t = \operatorname{dist}(t, \mathbb{Z}) \in [0, \frac{1}{2}]$. Then:
- $2t \in [0, 1]$, so $v_q(\Theta(w^2)) = 0$ (away from $E_\tau[2]$);
- $t \in [0, \frac{1}{2}]$, so $v_q(\Theta(w)) = 0$ (away from $O$);
- $t + u \in [0, 1]$, so $v_q(\Theta(w u_{\mathrm{mult}})) = 0$ (away from $-U$; even when $t = u = \frac{1}{2}$, $\Theta(q \zeta) = -\zeta^{-1}\Theta(\zeta)$ has $v_q = 0$ for $\zeta \neq 1$);
- $t - u \in [-u, \frac{1}{2} - u] \subset (-1, 1)$: if $t \ge u$ then $v_q(\Theta(w u_{\mathrm{mult}}^{-1})) = 0$, whereas if $t < u$ then $\Theta(w u_{\mathrm{mult}}^{-1}) = -w u_{\mathrm{mult}}^{-1}\Theta(u_{\mathrm{mult}} w^{-1})$ gives $v_q(\Theta(w u_{\mathrm{mult}}^{-1})) = t - u$.

Summing exponents gives $v_q(\Phi_U(w; q)) = t - \min(0, t - u) = \max(u, t)$. $\square$

---

## 2. Theorem A: Order-$3$ Modular Rigidity and $3\mathbb{Z}$-Integrality

**Theorem 2.1 (Order-$3$ Modular Rigidity).**
*Let $a, c \in \mathbb{Z}_{>0}$ be coprime integers with $\gcd(ac, 6) = 1$. Then for all $\tau \in \mathbb{H}$ and all $U \in E_\tau[3]^*$, the normalized defect $C_{a,c}(\tau; U) = \frac{1}{c}\mathcal{D}_{E_\tau, U}(a, c)$ is a constant $C_{a,c}$ independent of both $\tau$ and $U$, and $C_{a,c} \in 3\mathbb{Z}$ with $C_{a,c} + C_{c,a} = 0$.*

*Proof.*
**Step 1 (Holomorphy, weight $0$, and $\Gamma_0(3)$-invariance).**
Since $\gcd(ac, 6) = 1$, for every $P \in E_\tau[c]^*$, none of $P, aP, P \pm U, a(P \pm U)$ lies in $\{O, \pm U, T_1, T_2, T_3\}$. Thus $C_{a,c}(\tau; U)$ is holomorphic on $\mathbb{H}$. Under $\gamma = \begin{pmatrix} p & q_0 \\ r & s \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ with $\tau' = \gamma\tau$, $\Lambda_{\tau'} = (r\tau+s)^{-1}\Lambda_\tau$, and homogeneity of $\wp, \wp'$ implies $f_{U/(r\tau+s)}(z/(r\tau+s); \Lambda_{\tau'}) = (r\tau+s) f_U(z; \Lambda_\tau)$. The factor $(r\tau+s)$ cancels in $R_a(z)$, and $\gamma$ permutes $E_\tau[c]^*$ as a whole, yielding the weight-$0$ transformation law
$$C_{a,c}\!\left(\gamma\tau;\; \frac{U}{r\tau + s}\right) \;=\; C_{a,c}(\tau; U).$$
Specialize to $U = \frac{1}{3}$ and put $F_{a,c}(\tau) := C_{a,c}(\tau; \frac{1}{3})$. For $\gamma \in \Gamma_0(3)$ ($3 \mid r$, $ps - q_0 r = 1$), we have $3 \nmid p$ and
$$\frac{1}{3(r\tau + s)} \;=\; \frac{p(r\tau+s) - r(p\tau+q_0)}{3(r\tau+s)} \;=\; \frac{p}{3} - \frac{r}{3}\tau' \;\equiv\; \pm\frac{1}{3} \pmod{\Lambda_{\tau'}}.$$
Because $C_{a,c}(\tau; -U) = C_{a,c}(\tau; U)$, it follows that $F_{a,c}(\gamma\tau) = F_{a,c}(\tau)$ for all $\gamma \in \Gamma_0(3)$.

**Step 2 (Cusp regularity on $X_0(3)$).**
The modular curve $X_0(3)$ has exactly two cusps, $\infty$ (width $1$, uniformizer $q$) and $0$ (width $3$, uniformizer $q_0 = q^{1/3}$).

- **Cusp $\infty$ ($U = \frac{1}{3}$, $u = 0$):** For $P = \frac{j}{c} + \frac{k}{c}\tau \in E_\tau[c]^*$ and $z \in \{P, P \pm \frac{1}{3}\}$, we have $t(z) = k/c$.
  - If $k = 0$: $v_q(\Phi_{1/3}(w(z); q)) = 0$ for both $z$ and $az$, so $R_a(z) = O(1)$.
  - If $k \neq 0$: $\operatorname{dist}(k/c, \mathbb{Z}) \in [\frac{1}{c}, \frac{1}{2} - \frac{1}{2c}]$ (as $c$ is odd) and similarly for $ak/c$ (as $\gcd(a, c) = 1$). By Lemma 1.1(2),
    $$v_q(R_a(z)) \;\ge\; \frac{1}{c} - \left(\frac{1}{2} - \frac{1}{2c}\right) \;=\; -\frac{1}{2} + \frac{3}{2c} \;>\; -1.$$
  Since $F_{a,c}(\tau)$ is a meromorphic $q$-series with $F_{a,c}(\tau) = O(|q|^{-1/2 + 3/(2c)}) = o(|q|^{-1})$, it has no pole at $\infty$.

- **Cusp $0$ (via $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$):** By Step 1 and evenness in $U$, $F_{a,c}(-1/\tau) = C_{a,c}(-1/\tau; \frac{1}{3}) = C_{a,c}(\tau; \frac{\tau}{3})$, so $u = \frac{1}{3}$. For every $z \in S_c := E_\tau[c]^* \cup (\pm\frac{\tau}{3} + E_\tau[c]^*)$, its vertical coordinate has the form $t(z) = \frac{k}{c}$ or $\frac{k}{c} \pm \frac{1}{3} = \frac{3k \pm c}{3c}$. Since $\gcd(c, 6) = 1$, $3k \pm c$ and $3c$ cannot satisfy $2(3k \pm c) \equiv 3c \pmod{6c}$ (as $c$ is odd), so $\operatorname{dist}(t(z), \mathbb{Z}) \le \frac{1}{2} - \frac{1}{6c}$. By Lemma 1.1(2), $v_q(\Phi_{\tau/3}(w(z); q)) = \max(\frac{1}{3}, \operatorname{dist}(t(z), \mathbb{Z})) \in [\frac{1}{3}, \frac{1}{2} - \frac{1}{6c}]$. Hence every term satisfies
  $$v_q(R_a(z)) \;\ge\; \frac{1}{3} - \left(\frac{1}{2} - \frac{1}{6c}\right) \;=\; -\frac{1}{6} + \frac{1}{6c} \;>\; -\frac{1}{3}.$$
  In terms of the width-$3$ cusp-$0$ uniformizer $q_0 = q^{1/3}$, $F_{a,c}(-1/\tau) = O(|q_0|^{-1/2 + 1/(2c)}) = o(|q_0|^{-1})$, so $F_{a,c}$ has no pole at cusp $0$.

Being holomorphic on the compact Riemann surface $X_0(3)$, $F_{a,c}(\tau)$ is a constant $C_{a,c}$. Since $\mathrm{SL}_2(\mathbb{Z})$ acts transitively on the four unordered pairs $E_\tau[3]^*/\{\pm 1\}$, $C_{a,c}(\tau; U) = C_{a,c}$ for every $U \in E_\tau[3]^*$.

**Step 3 (Cusp-$\infty$ $3\mathbb{Z}$-integrality).**
Evaluating the constant $\mathcal{D}_{E_\tau, 1/3}(a, c)$ as the $q^0$-coefficient at cusp $\infty$ ($u_{\mathrm{mult}} = \omega = e^{2\pi i/3}$), pair $P$ with $-P$ so that
$$\mathcal{D}_{E_\tau, 1/3}(a, c) \;=\; [q^0]\left(\sum_{j=1}^{(c-1)/2} S_0(\zeta_c^j) \;+\; \sum_{k=1}^{(c-1)/2}\sum_{j=0}^{c-1}\bigl(2R_a(P) - R_a(P + \tfrac{1}{3}) - R_a(P - \tfrac{1}{3})\bigr)\right),$$
where $S_0(w) := 2R_a(w)|_{q=0} - R_a(w\omega)|_{q=0} - R_a(w\omega^2)|_{q=0}$.
- For $k = 0$: at $q = 0$, $\Phi_{1/3}(w; 0) = \frac{w(1+w)}{1 - w^3}$, whose denominator $1 - w^3$ is invariant under $w \mapsto w\omega^{\pm 1}$. A direct algebraic factorization modulo $\omega^2 + \omega + 1 = 0$ gives
  $$S_0(w) \;=\; 3\,\frac{1 - w^3}{1 - w^{3a}}\,\frac{w^{a-1}(w - 1)}{1 + w^3}\cdot \begin{cases} w - w^a & (a \equiv 1 \bmod 3), \\ w^{a+1} - 1 & (a \equiv -1 \bmod 3). \end{cases}$$
  Since $\gcd(c, 6) = 1$ and $\gcd(a, c) = 1$, both $(1 - w^3)/(1 - w^{3a})$ and $1 + w^3 = (1 - w^6)/(1 - w^3)$ are cyclotomic units in $\mathbb{Z}[\zeta_c]^\times$. Hence $\sum_{j=1}^{(c-1)/2} S_0(\zeta_c^j) \in 3\mathbb{Z}[\zeta_c]$.
- For $1 \le k \le \frac{c-1}{2}$: $w = \zeta_c^j q^{k/c}$ has $0 < k/c < 2k/c \le 1 - \frac{1}{c} < 1$, so every factor in $\Phi_{1/3}(w; q)/w$ belongs to $1 + q^{1/c}\mathbb{Z}[\zeta_c, \omega][[q^{1/c}]]$, a unit in $\mathbb{Z}[\zeta_c, \omega][[q^{1/c}]]$. Reducing $ak \equiv \pm k' \pmod c$ with $1 \le k' \le \frac{c-1}{2}$ via periodicity and oddness of $\Phi_{1/3}$ gives $R_a(P) \in q^{(k'-k)/c}\mathbb{Z}[\zeta_c, \omega][[q^{1/c}]]$. Replacing $P \mapsto P + m/3$ ($m \in \{0, 1, -1\}$) multiplies each monomial in the $q^{1/c}$-expansion by $\omega^{mn}$ for some $n \in \mathbb{Z}$, so the linear combination $2R_a(P) - R_a(P+\frac{1}{3}) - R_a(P-\frac{1}{3})$ multiplies every coefficient by $2 - \omega^n - \omega^{-n} \in \{0, 3\}$. Thus its $q^0$-coefficient lies in $3\mathbb{Z}[\zeta_c, \omega]$.

Finally, evaluating on $E: y^2 = x^3 + 1$ with $U = (0, 1)$ (both defined over $\mathbb{Q}$) shows $\mathcal{D}_{E, U}(a, c) \in \mathbb{Q}$, so $\mathcal{D}_{E, U}(a, c) \in 3\mathbb{Z}[\zeta_c, \omega] \cap \mathbb{Q} = 3\mathbb{Z}$. By Bézout coprimality ($\gcd(a, c) = 1$) and $a\mathcal{D}(a, c) + c\mathcal{D}(c, a) = 0$ with $3 \nmid ac$, we obtain $3c \mid \mathcal{D}(a, c)$, i.e. $C_{a,c} \in 3\mathbb{Z}$. $\square$

---

## 3. Theorem B: Sharp $9\mathbb{Z}$-Integrality via $3$-Adic Good Reduction (Astra 6.3, Independently Verified)

**Theorem 3.1 (Factor-$9$ Closure and Sharpness).**
*For all coprime $a, c \in \mathbb{Z}_{>0}$ with $\gcd(ac, 6) = 1$,*
$$C_{a,c} \;\in\; 9\mathbb{Z}.$$
*This divisibility is sharp: for $(a, c) = (11, 5)$, $\mathcal{D}(11, 5) = 45$ and $C_{11, 5} = 9$.*

*Proof.*
By Theorem 2.1, we may evaluate $\mathcal{D}_{E, U}(a, c)$ on the $\mathbb{Q}$-curve $E: y^2 = x^3 + 1$ with rational $3$-torsion point $U = (0, 1)$, so $f_U(P) = y/x$. Let $\varepsilon \in \{\pm 1\}$ be defined by $aU = \varepsilon U$. For $P = (x, y) \in E[c]^*$ and $aP = (X, Y)$, the $3$-torsion translation formula on $y^2 = x^3 + 1$ gives $f_U(P \pm U) = \frac{\pm 3 - y}{2x}$ (proved identically to Lean 4 `e7_three_torsion_shift_y_over_x` with $v = 1$, $b = 1$). Averaging $R_a(P \pm U)$ cancels the odd powers of $\pm 3$ and simplifies the summand to
$$W(P) \;:=\; R_a(P) - \frac{R_a(P+U) + R_a(P-U)}{2} \;=\; 9\,\frac{x}{X}\,\frac{\varepsilon y - Y}{y(y^2 - 9)}.$$

Now work over $K = \mathbb{Q}_3(3^{1/4})$ with normalized valuation $v_3(3) = 1$ and uniformizer $\pi = 3^{1/4}$ ($v_3(\pi) = \frac{1}{4}$). Make the change of coordinates
$$x \;=\; \sqrt{3}\,x' - 1, \qquad y \;=\; 3^{3/4} y'.$$
Substituting into $y^2 = x^3 + 1$ yields $3^{3/2} y'^2 = 3^{3/2} x'^3 - 3 x'^2 + 3^{1/2} x'$, which after dividing by $3^{3/2}$ gives the integral model
$$E' : y'^2 \;=\; x'^3 - \sqrt{3}\,x'^2 + x'.$$
Modulo $\pi$, this reduces to $\widetilde{E'}: y'^2 = x'^3 + x'$ over $\mathbb{F}_3$, which is smooth (supersingular, $\Delta = -64 \equiv -1 \pmod 3$, $\#\widetilde{E'}(\mathbb{F}_3) = 4$).

For any $P \in E[c]^*$:
1. Since $3 \nmid c$, the reduction map $E'(K)[c] \to \widetilde{E'}(\overline{\mathbb{F}}_3)$ is injective (the kernel of reduction is a pro-$3$ formal group). Hence $P$ does not reduce to $\widetilde{O}$, forcing $v_3(x') \ge 0$ and $v_3(y') \ge 0$.
2. Since $2 \nmid c$, the reduced point $\widetilde{P}$ is not $2$-torsion on $\widetilde{E'}$, so $\widetilde{y'} \neq 0$, i.e. $v_3(y') = 0$.
3. Transforming back:
   - $x = \sqrt{3}\,x' - 1 \equiv -1 \pmod{\sqrt{3}} \implies v_3(x) = 0$;
   - $y = 3^{3/4} y' \implies v_3(y) = \frac{3}{4}$;
   - by the same argument applied to $aP \in E[c]^*$, $v_3(X) = 0$ and $v_3(Y) = \frac{3}{4}$;
   - $v_3(y^2 - 9) = \min(v_3(y^2), v_3(9)) = \min(\frac{3}{2}, 2) = \frac{3}{2}$;
   - $v_3(\varepsilon y - Y) \ge \min(v_3(y), v_3(Y)) = \frac{3}{4}$.

Therefore every summand satisfies
$$v_3\bigl(W(P)\bigr) \;=\; 2 + 0 - 0 + v_3(\varepsilon y - Y) - \frac{3}{4} - \frac{3}{2} \;\ge\; \frac{1}{2}.$$

Next, consider the order-$3$ automorphism $\sigma(x, y) = (\zeta_3 x, y)$ of $E$ over $K(\zeta_3)$ ($\zeta_3 = e^{2\pi i/3}$). Because $a \in \mathbb{Z}$ commutes with $\sigma$, we have $\sigma(aP) = (\zeta_3 X, Y)$, so $x/X$ and $y, Y$ are all $\sigma$-invariant; hence $W(\sigma P) = W(P)$. Moreover, the fixed points of $\sigma$ are $E[1 - \zeta_3] = \{O, (0, \pm 1)\} \subset E[3]$. Since $3 \nmid c$, $\sigma$ acts **freely** on $E[c]^*$, partitioning $E[c]^*$ into orbits of size $3$ on each of which $W$ is constant. Choosing a set of orbit representatives $\mathcal{R} \subset E[c]^*$,
$$\mathcal{D}_{E, U}(a, c) \;=\; 3\sum_{P \in \mathcal{R}} W(P) \;\implies\; v_3\bigl(\mathcal{D}_{E, U}(a, c)\bigr) \;\ge\; 1 + \frac{1}{2} \;=\; \frac{3}{2}.$$
Since $\mathcal{D}_{E, U}(a, c) \in \mathbb{Z}$ (by Theorem 2.1), its $3$-adic valuation is an integer, forcing $v_3(\mathcal{D}_{E, U}(a, c)) \ge 2$, i.e. $9 \mid \mathcal{D}_{E, U}(a, c)$. As $3 \nmid c$, we conclude $9 \mid C_{a, c}$.

**Sharpness at $(a, c) = (11, 5)$.**
Here $a = 11 \equiv 1 \pmod 5$ (so $11P = P$, $(X, Y) = (x, y)$) and $a = 11 \equiv -1 \pmod 3$ (so $\varepsilon = -1$). Thus
$$W(P) \;=\; 9\cdot 1 \cdot \frac{-2y}{y(y^2 - 9)} \;=\; \frac{18}{8 - x^3} \qquad (y^2 = x^3 + 1).$$
The $5$-division polynomial of $y^2 = x^3 + 1$ is $\psi_5(x) = F(x^3)$, where
$$F(u) \;=\; 32(u + 1)^2(u^2 + 20u - 8) - 27u(u + 4)^3 \;=\; 5u^4 + 380u^3 - 240u^2 - 1600u - 256.$$
Its $4$ roots $u_1, u_2, u_3, u_4$ are simple and nonzero (as $F(0) = -256$, $\Delta(F) \neq 0$), corresponding to the $4$ free $\mu_6$-orbits of size $6$ in $E[5]^*$ (each root $u_i$ gives $3$ cube roots $x$ and $2$ signs of $y$). Hence
$$\mathcal{D}(11, 5) \;=\; 6\sum_{i=1}^4 \frac{18}{8 - u_i} \;=\; 108\,\frac{F'(8)}{F(8)}.$$
Direct evaluation gives $F(8) = 5\cdot 4096 + 380\cdot 512 - 240\cdot 64 - 1600\cdot 8 - 256 = 186{,}624$ and $F'(8) = 20\cdot 512 + 1140\cdot 64 - 480\cdot 8 - 1600 = 77{,}760$, so
$$\mathcal{D}(11, 5) \;=\; 108 \cdot \frac{77{,}760}{186{,}624} \;=\; 108 \cdot \frac{5}{12} \;=\; 45 \;\implies\; C_{11, 5} \;=\; \frac{45}{5} \;=\; 9. \qquad \square$$

---

## 4. Theorem C: Complete Rigidity Dichotomy ($N \in \{3, 4\}$ vs. $N \ge 5$)

Before turning to the general $N \ge 7$ three-term expansion, we settle the boundary orders $N = 4, 5, 6$.

### 4.1 Order $N = 4$: Modular Rigidity and Identical Vanishing

**Theorem 4.1 (Complete Order-$4$ Vanishing on $X_0(4)$).**
*For every $\tau \in \mathbb{H}$, every primitive $4$-torsion point $U \in E_\tau[4]_{\mathrm{prim}}$, and every coprime odd pair $(a, c) \in \mathbb{Z}_{>0}^2$,*
$$\mathcal{D}_{E_\tau, U}(a, c) \;=\; 0.$$

*Proof.*
As in Theorem 2.1, $F_{a,c}(\tau) := \frac{1}{c}\mathcal{D}_{E_\tau, 1/4}(a, c)$ is holomorphic on $\mathbb{H}$, weight $0$, and $\Gamma_0(4)$-invariant (for $\gamma \in \Gamma_0(4)$, $4 \mid r$ and $2 \nmid p$, so $\frac{1/4}{r\tau+s} = \frac{p}{4} - \frac{r}{4}\tau' \equiv \pm\frac{1}{4} \pmod{\Lambda_{\tau'}}$). We check the three cusps of $X_0(4)$:
1. **Cusp $\infty$ (width $1$, $U = \frac{1}{4}$, $u = 0$):** Exactly as at $N = 3$, $v_q(R_a(z)) \ge -\frac{1}{2} + \frac{3}{2c} > -1$ for $k \neq 0$ and $O(1)$ for $k = 0$, so $F_{a,c}$ is holomorphic at $\infty$.
2. **Cusp $0$ (width $4$, $q_0 = q^{1/4}$, $U = \frac{\tau}{4}$, $u = \frac{1}{4}$):** Every $z \in E_\tau[c]^* \cup (\pm\frac{\tau}{4} + E_\tau[c]^*)$ has vertical coordinate $\frac{k}{c}$ or $\frac{4k \pm c}{4c}$. Because $c$ is odd, $4k \pm c$ is odd while $2c$ is even, so $\operatorname{dist}(t(z), \mathbb{Z}) \le \frac{1}{2} - \frac{1}{4c}$. By Lemma 1.1(2), $v_q(\Phi_{\tau/4}(w(z); q)) \in [\frac{1}{4}, \frac{1}{2} - \frac{1}{4c}]$, giving $v_q(R_a(z)) \ge -\frac{1}{4} + \frac{1}{4c} > -\frac{1}{4}$, i.e. $v_{q_0}(R_a(z)) > -1$, so $F_{a,c}$ is holomorphic at cusp $0$.
3. **Cusp $\frac{1}{2}$ (width $1$, $\gamma_{1/2} = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$, $U = \frac{1}{4} + \frac{\tau}{2}$, $u = \frac{1}{2}$, $u_{\mathrm{mult}} = i q^{1/2}$):**
   - For $t(z) \in (0, \frac{1}{2})$, $\Theta(w/u_{\mathrm{mult}}) = -(w/u_{\mathrm{mult}})(1 + o(1))$ while $\Theta(w^2), \Theta(w), \Theta(w u_{\mathrm{mult}})$ are $1 + o(1)$, yielding $\Phi_U(w; q) = -u_{\mathrm{mult}}(1 + o(1))$; by oddness, for $t(z) \in (-\frac{1}{2}, 0)$, $\Phi_U(w; q) = +u_{\mathrm{mult}}(1 + o(1))$. For every $P \in E_\tau[c]^*$ with $k \neq 0$, none of $t(P), t(aP), t(P \pm U), t(a(P \pm U))$ lies in $\{0, \frac{1}{2}\}$ (as $c$ is odd), and shifting by $\pm\frac{1}{2}$ flips the signs of both $t(P)$ and $t(aP)$ (as $a$ is odd). Hence $R_a(P \pm U) - R_a(P) \to 0$ pointwise for every $k \neq 0$.
   - For $k = 0$ ($w = \zeta_c^j$, $1 \le j \le c - 1$): at $P = j/c$, $\Phi_U(w; q) = -u_{\mathrm{mult}}\frac{1+w}{1-w}(1 + o(1))$. At $P + U$ ($w' = w u_{\mathrm{mult}}$, with $u_{\mathrm{mult}}^2 = -q$), $\Theta(w^2 u_{\mathrm{mult}}^2) = w^{-2}(1 + w^2)(1 + o(1))$, $\Theta(w u_{\mathrm{mult}}^2) = w^{-1}(1 + w)(1 + o(1))$, $\Theta(w) = (1 - w)(1 + o(1))$, and $\Theta(w u_{\mathrm{mult}}) = 1 + o(1)$, giving
     $$\Phi_U(w u_{\mathrm{mult}}; q) \;=\; u_{\mathrm{mult}}\,\frac{1 + w^2}{1 - w^2}\bigl(1 + o(1)\bigr),$$
     and by oddness $\Phi_U(w u_{\mathrm{mult}}^{-1}; q) = -\Phi_U(w^{-1} u_{\mathrm{mult}}; q) = u_{\mathrm{mult}}\frac{1 + w^2}{1 - w^2}(1 + o(1))$ with the same leading sign. Thus for either sign of $a \equiv \pm 1 \pmod 4$,
     $$R_a(P) \;\to\; \frac{(1 + w^a)/(1 - w^a)}{(1 + w)/(1 - w)}, \qquad R_a(P \pm U) \;\to\; \frac{(1 + w^{2a})/(1 - w^{2a})}{(1 + w^2)/(1 - w^2)}.$$
     Since $c$ is odd, $w \mapsto w^2$ permutes $\{\zeta_c^j : 1 \le j \le c - 1\}$, so the $k = 0$ sum converges to $0$ identically.

Therefore $F_{a,c}$ is holomorphic on $X_0(4)$ and vanishes at cusp $\frac{1}{2}$, hence $F_{a,c} \equiv 0$. Transitivity of $\mathrm{SL}_2(\mathbb{Z})$ on $E_\tau[4]_{\mathrm{prim}}/\{\pm 1\}$ completes the proof. $\square$

*(Remark: This gives a second, purely modular proof of the rational-integer vanishing of the real-valued $E_{-4}$ symbol $\mathcal{K}_{-4}(a, c)$ from Theorem 4.1 of the companion preprint.)*

### 4.2 Boundary Non-Constancy at $N = 5$ and $N = 6$

For every $N \ge 5$, set $c := \operatorname{lcm}(2, N) - 1$, $a := 2c + 1$, and mark the curve by $U := \tau/N$ ($u = 1/N$, $W = q^{1/N}$). Then $a, c$ are coprime odd positive integers, $aP = P$ for all $P \in E_\tau[c]$, and $aU = cU = -U$. Setting
$$G(z) \;:=\; \frac{f_U(z - U)}{f_U(z + U)},$$
we have $R_a(P) = 1$ and $R_a(P + U) = G(P)$, $R_a(P - U) = G(-P)$ for all $P \in E_\tau[c]^*$, so
$$\mathcal{D}_{E_\tau, \tau/N}(a, c) \;=\; c^2 - 1 - \sum_{P \in E_\tau[c]^*} G(P).$$
Write $K(V) := V\frac{d}{dV}\log\Theta(V; q) = -\frac{V}{1-V} + \sum_{m \ge 1}\left(-\frac{q^m V}{1-q^m V} + \frac{q^m V^{-1}}{1-q^m V^{-1}}\right)$, which obeys $K(qV) = K(V) - 1$ and $K(V^{-1}) = 1 - K(V)$. Then $F(V) := K(VW) + K(V/W) - 2K(V)$ is $\Lambda_\tau$-periodic, odd ($F(V^{-1}) = -F(V)$), and has the same divisor as $f_U(z)$ ($V = e^{2\pi i z}$), so
$$G(V) \;=\; \frac{F(V/W)}{F(VW)}.$$

**Proposition 4.2 (Exact Cusp-$0$ Poles at $N = 5$ and $N = 6$).**
1. *At $N = 5$ with $(a, c) = (19, 9)$ and $U = \tau/5$:*
   $$\mathcal{D}_{E_\tau, \tau/5}(19, 9) \;=\; 9 q^{-1/5} + 108 + O(q^{1/5}).$$
2. *At $N = 6$ with $(a, c) = (11, 5)$ and $U = \tau/6$:*
   $$\mathcal{D}_{E_\tau, \tau/6}(11, 5) \;=\; 10 q^{-1/6} + O(1).$$

*Proof.*
(1) At $N = 5$ ($W = q^{1/5}$), the $5$ poles of $G$ are still simple and distinct, located at vertical radii $r = \frac{1}{5}$ ($U$), $r = \frac{3}{10}$ ($T_2 - U, T_3 - U$), $r = \frac{2}{5}$ ($2U$), and $r = \frac{4}{5}$ ($T_1 - U$) — note that $T_{2,3} - U$ and $2U$ swap order relative to $N \ge 7$. The trace identity $\mathcal{D} = c(c+1)(1 - C)$ of Section 5.1 holds verbatim because all $5$ poles are simple and satisfy $cb = -b$. The five annuli have lengths $(\frac{1}{5}, \frac{1}{10}, \frac{1}{10}, \frac{2}{5}, \frac{1}{5})$. On $I_4 = (\frac{2}{5}, \frac{4}{5})$, evaluating at $V = q\xi W^{-3/2}$ ($r = \frac{7}{10} \in I_4$) yields $c_4 = O(W^2)$ exactly as in Section 5.2, and $J_4 = c_4 - c_5 = 2W + O(W^2)$ gives $c_1 = c_5 = O(W)$. Across $r = \frac{1}{5}$, $F(W^2) = K(W^3) + K(W) - 2K(W^2) = -W + 2W^2 + O(W^3)$ (the $q/X$ term $+q W^{-3} = +W^2$ in $K(W^3)$ combines with $-W^2$ in $K(W)$ and $+2W^2$ in $-2K(W^2)$ to give $+2W^2$), so $J_1 = -2/F(W^2) = 2W^{-1} + 4 + O(W)$ and $c_2 = -2W^{-1} - 4 + O(W)$. Across $r = \frac{2}{5}$, $J_3 = c_3 - c_4 = 1/F(W^3)$; since $W^3 = q W^{-2}$, periodicity and oddness give $F(W^3) = -F(W^2) = W - 2W^2 + O(W^3)$, so $c_3 = W^{-1} + 2 + O(W)$. Weighting by the annular lengths yields
$$C \;=\; \frac{1}{10}(-2W^{-1} - 4) + \frac{1}{10}(W^{-1} + 2) + O(W) \;=\; -\frac{1}{10}W^{-1} - \frac{1}{5} + O(W),$$
and substituting into $\mathcal{D}(19, 9) = 9\cdot 10\cdot (1 - C)$ gives $9 W^{-1} + 108 + O(W)$.

(2) At $N = 6$ ($W = q^{1/6}$, $c = 5$), the poles $2U = \frac{\tau}{3}$ and $T_2 - U = \frac{\tau}{3}$ collide into a double pole at $V = W^2$, so we sum directly over the $5$ horizontal slices $k \in \{0, 1, 2, 3, 4\}$ ($r = k/5$):
- **$k = 1$ ($r = \frac{1}{5} \in (\frac{1}{6}, \frac{1}{3})$):** Here $|V/W| = |q|^{1/30}$, $|V| = |q|^{1/5}$, $|W^2/V| = |q|^{2/15}$, $|VW| = |q|^{11/30}$, $|q/(VW^2)| = |q|^{7/15}$, so $F(V/W) = 1 + 2\sum_{n=1}^{6}(V/W)^n + W^2 V^{-1} + O(|q|^{1/5})$ and $F(VW) = -V(1 + O(|q|^{1/6}))$. Dividing gives $G(V) = -V^{-1} - 2W^{-1} - 2\sum_{n=2}^{6} V^{n-1} W^{-n} + O(1)$. Summing over $V = \zeta_5^j q^{1/5}$ annihilates all $V^m$ with $5 \nmid m$, leaving $m = 0$ ($-10 W^{-1}$) and $m = 5$ ($-10 q W^{-6} = -10$), hence $-\sum_{j=0}^4 G(\zeta_5^j q^{1/5}) = 10 W^{-1} + O(1)$.
- **$k = 0$:** $G(\zeta_5^j) = O(1)$ for $1 \le j \le 4$.
- **$k \in \{2, 3, 4\}$ ($r \in \{\frac{2}{5}, \frac{3}{5}, \frac{4}{5}\} \subset I_4 = (\frac{1}{3}, \frac{5}{6})$):** $G$ is holomorphic on $I_4$, so $\sum_{j=0}^4 G(\zeta_5^j q^{k/5}) = 5\sum_{m \in \mathbb{Z}} [V^{5m}]G \cdot q^{km}$. For $m = 0$, evaluating on $r' = \frac{1}{2}$ (where $|G(V)| = O(1)$) gives $|[V^0]G| = O(1)$. For $m \ge 1$, integrating on $r' = \frac{1}{3} + \epsilon$ (where $|G(V)| = O(|q|^{-1/3+2\epsilon})$) bounds $|[V^{5m}]G \cdot q^{km}| = O(|q|^{(k - 5/3)m - 1/3 - (5m-2)\epsilon}) = o(|q|^{-1/6})$ (since $k \ge 2$). For $m \le -1$, integrating on $r' = \frac{5}{6} - \epsilon$ (where $|G(V)| = O(|q|^{1/3})$) bounds $|[V^{5m}]G \cdot q^{km}| = O(|q|^{1/3 + (25/6 - k)|m| - 5|m|\epsilon}) \ll 1$ (since $k \le 4$).

Since $\mathcal{D}_{E_\tau, \tau/6}(11, 5)$ is a meromorphic Laurent series in the cusp-$0$ uniformizer $W = q^{1/6}$, every $o(|W|^{-1})$ contribution is $O(1)$, yielding $\mathcal{D}_{E_\tau, \tau/6}(11, 5) = 10 q^{-1/6} + O(1)$. $\square$

Together, Theorems 2.1, 3.1, 4.1, Proposition 4.2, and Theorem 5.3 below completely classify modular rigidity across all torsion orders $N \ge 3$: **$N = 3$ is the unique torsion order producing a non-trivial modular-rigid integer invariant ($C_{a,c} \in 9\mathbb{Z}$, sharp at $C_{11,5} = 9$); $N = 4$ is rigid and identically $0$; and every $N \ge 5$ is non-constant with explicit cusp-$0$ poles.**

---

## 5. Theorem D: Corrected Trace Identity and Exact Three-Term Residue-Jump Expansion for All $N \ge 7$

Throughout this section, let $N \ge 7$, $c = \operatorname{lcm}(2, N) - 1$, $a = 2c + 1$, $U = \tau/N$, $u = 1/N$, $W = q^{1/N}$, $A_N := \frac{1}{2} - \frac{3}{N} > 0$, and $\delta_j := \mathbf{1}_{N=j}$.

### 5.1 Pole Structure and Corrected Trace Identity

**Lemma 5.1 (Simple Poles and Removable Value $G(O) = +1$).**
*For every $N \ge 7$, the meromorphic function $G(z) = f_U(z - U)/f_U(z + U)$ on $E_\tau$ has exactly five poles, all simple and distinct:*
$$\mathcal{P} \;=\; \{U,\; 2U,\; T_1 - U,\; T_2 - U,\; T_3 - U\},$$
*where $T_1 = \frac{1}{2}$, $T_2 = \frac{\tau}{2}$, $T_3 = \frac{1+\tau}{2}$. Every $b \in \mathcal{P}$ satisfies $cb = -b$. The apparent singularity at $z = O$ is removable, with*
$$G(O) \;=\; +1.$$

*Proof.*
Since $\operatorname{div}(f_U) = (T_1) + (T_2) + (T_3) - (O) - (U) - (-U)$, we have
$$\operatorname{div}(G) \;=\; (T_1 + U) + (T_2 + U) + (T_3 + U) + (-2U) - (U) - (2U) - (T_1 - U) - (T_2 - U) - (T_3 - U),$$
with the simple poles of $f_U(z - U)$ at $O$ and of $f_U(z + U)$ at $O$ canceling. Near $z = O$, $f_U(z - U) = f_U(-U + z) = \frac{1}{2z} + O(1)$ and $f_U(z + U) = f_U(+U + z) = \frac{1}{2z} + O(1)$ (because $\operatorname{Res}_{-U}(f_U) = \operatorname{Res}_{+U}(f_U) = +\frac{1}{2}$!), so $G(O) = \lim_{z \to 0} \frac{1/(2z)}{1/(2z)} = +1$.

Because $N \ge 7$, the vertical coordinates of the $5$ poles are $u < 2u < \frac{1}{2} - u$ (multiplicity $2$, at $T_2 - U$ and $T_3 - U$, separated horizontally by $\frac{1}{2}$) $< 1 - u$ ($T_1 - U$), and none of them coincides with any zero $\{T_1+U, T_2+U, T_3+U, -2U\}$ (whose vertical coordinates are $u$ [shifted horizontally by $\frac{1}{2}$ from $U$], $\frac{1}{2} + u$, and $1 - 2u$). Thus all five poles are distinct and simple. Finally, $c = \operatorname{lcm}(2, N) - 1 \equiv -1 \pmod{\operatorname{lcm}(2, N)}$, so $cU = -U$ and $c T_j = T_j = -T_j$, giving $cb = -b$ for all $b \in \mathcal{P}$. $\square$

*(Audit note: An earlier draft stated $G(O) = -1$ and $D = c^2 - c - 2 - c(c+1)C$. Because both $\pm U$ have residue $+\frac{1}{2}$, the correct value is $G(O) = +1$, which shifts the constant term by $+2(c+1)$ and produces the clean factorized identity below.)*

**Proposition 5.2 (Exact Torus-Average Trace Identity).**
*Let $C := \frac{1}{\operatorname{Im}\tau}\iint_{\mathbb{C}/\Lambda_\tau} G(z)\,dx\,dy$ be the normalized Haar average of $G$ on $E_\tau$ (which converges absolutely since all poles of $G$ are simple). Then*
$$\mathcal{D}_{E_\tau, \tau/N}(a, c) \;=\; c(c + 1)(1 - C).$$

*Proof.*
Let $\eta_1, \eta_2$ be the quasi-periods of the Weierstrass zeta function $\zeta(z; \Lambda_\tau)$ satisfying Legendre's relation $\eta_1\tau - \eta_2 = 2\pi i$, and define the completed Weierstrass zeta function
$$Z(z) \;:=\; \zeta(z; \Lambda_\tau) + \left(\frac{\pi}{\operatorname{Im}\tau} - \eta_1\right)z - \frac{\pi}{\operatorname{Im}\tau}\bar{z}.$$
A direct check shows $Z(z + 1) - Z(z) = \eta_1 + (\frac{\pi}{\operatorname{Im}\tau} - \eta_1) - \frac{\pi}{\operatorname{Im}\tau} = 0$ and $Z(z + \tau) - Z(z) = \eta_2 - \eta_1\tau + \frac{\pi}{\operatorname{Im}\tau}(\tau - \bar\tau) = -2\pi i + 2\pi i = 0$. Thus $Z$ is strictly $\Lambda_\tau$-periodic, odd ($Z(-z) = -Z(z)$, hence mean zero over $E_\tau$), has a unique simple pole at $O$ of residue $1$, and satisfies $\partial_{\bar z} Z = -\frac{\pi}{\operatorname{Im}\tau}$.

1. **Partial-fraction decomposition of $G$:** Putting $r_b := \operatorname{Res}_{z=b} G(z)$, the sum $\sum_{b \in \mathcal{P}} r_b = 0$ by the residue theorem, so $\partial_{\bar z}\bigl(G(z) - \sum_{b \in \mathcal{P}} r_b Z(z - b)\bigr) = \frac{\pi}{\operatorname{Im}\tau}\sum_{b \in \mathcal{P}} r_b = 0$. Hence $G(z) - \sum_{b \in \mathcal{P}} r_b Z(z - b)$ is holomorphic and $\Lambda_\tau$-periodic, hence constant; integrating over $E_\tau$ (where $Z$ has mean zero) identifies that constant as $C$:
   $$G(z) \;=\; C + \sum_{b \in \mathcal{P}} r_b\, Z(z - b).$$
2. **Distribution relation for $Z$:** Consider $H(z) := \sum_{P \in E_\tau[c]} Z(z - P) - c Z(cz)$. Both terms are $\Lambda_\tau$-periodic and odd, have simple poles of residue $1$ at every $P \in E_\tau[c]$ (for $cZ(cz)$, near $z = P + h$, $cZ(cP + ch) = cZ(ch) = h^{-1} + O(1)$), and satisfy $\partial_{\bar z} H = c^2(-\frac{\pi}{\operatorname{Im}\tau}) - c^2(-\frac{\pi}{\operatorname{Im}\tau}) = 0$. Thus $H$ is a constant, and oddness ($H(-z) = -H(z)$) forces $H \equiv 0$, i.e.
   $$\sum_{P \in E_\tau[c]} Z(z - P) \;=\; c\, Z(cz).$$
3. **Evaluation of the torsion sum:** Because $O \notin \mathcal{P}$ and $E_\tau[c] \cap \mathcal{P} = \varnothing$ (as $cb = -b$ with $b \neq -b$ for all $b \in \mathcal{P}$, whereas $cP = O$ for $P \in E_\tau[c]$), evaluating at $z = 0$ and using $cb = -b$ and $Z(-w) = -Z(w)$ gives
   $$\sum_{P \in E_\tau[c]} G(P) \;=\; c^2 C + \sum_{b \in \mathcal{P}} r_b \sum_{P \in E_\tau[c]} Z(P - b) \;=\; c^2 C + c\sum_{b \in \mathcal{P}} r_b Z(-cb) \;=\; c^2 C + c\sum_{b \in \mathcal{P}} r_b Z(b).$$
   On the other hand, evaluating $G(z) = C + \sum_{b \in \mathcal{P}} r_b Z(z - b)$ at $z = 0$ gives $\sum_{b \in \mathcal{P}} r_b Z(-b) = G(O) - C$, hence $\sum_{b \in \mathcal{P}} r_b Z(b) = C - G(O)$. Substituting yields
   $$\sum_{P \in E_\tau[c]} G(P) \;=\; c(c + 1)C - c\,G(O).$$
   Finally, since $\sum_{P \in E_\tau[c]^*} G(P) = \sum_{P \in E_\tau[c]} G(P) - G(O)$ and $G(O) = +1$,
   $$\mathcal{D}_{E_\tau, \tau/N}(a, c) \;=\; c^2 - 1 - \bigl(c(c+1)C - (c+1)G(O)\bigr) \;=\; c(c + 1)(1 - C). \qquad \square$$

### 5.2 Residue-Jump Proof of the Three-Term Expansion

**Theorem 5.3 (Exact Three-Term Cusp-$0$ Expansion for All $N \ge 7$).**
*Let $N \ge 7$, $c = \operatorname{lcm}(2, N) - 1$, $a = 2c + 1$, $U = \tau/N$, $A_N = \frac{1}{2} - \frac{3}{N}$, and $\delta_j = \mathbf{1}_{N=j}$. Then as $q \to 0$,*
$$\frac{\mathcal{D}_{E_\tau, \tau/N}(a, c)}{c(c + 1)} \;=\; -A_N q^{-2/N} + \left(\frac{2}{N} - A_N\delta_7\right) q^{-1/N} + \left(1 + \frac{2}{N} - A_N(3\delta_7 + \delta_8)\right) + O(q^{1/N}).$$

*Proof.*
By Fubini's theorem (valid since all poles of $G$ are simple, so $G \in L^1(E_\tau)$),
$$C \;=\; \int_0^1 \left(\int_0^1 G(x + r\tau)\,dx\right) dr \;=\; \int_0^1 c(r)\,dr,$$
where for $r$ avoiding the pole radii $\{u, 2u, \frac{1}{2}-u, 1-u\}$,
$$c(r) \;:=\; \frac{1}{2\pi i}\oint_{|V| = |q|^r} G(V)\,\frac{dV}{V}$$
is the constant term of the Laurent expansion of $G(V)$ on the annulus containing $|V| = |q|^r$. Because $G(V)$ is holomorphic on each of the five open annuli bounded by the vertical exponents
$$0 \;<\; u \;<\; 2u \;<\; \tfrac{1}{2} - u \;<\; 1 - u \;<\; 1,$$
$c(r)$ takes constant values $c_1, c_2, c_3, c_4, c_5$ on the five intervals $I_1, \dots, I_5$ of lengths
$$u, \qquad u, \qquad A_N = \tfrac{1}{2} - 3u, \qquad \tfrac{1}{2}, \qquad u.$$
Since $|q| < 1$, increasing $r$ decreases $|V|$, so the circle $|V| = |q|^{r_j}$ surrounds $|V| = |q|^{r_{j+1}}$. By Cauchy's Residue Theorem, each jump $J_j := c_j - c_{j+1}$ equals the sum of residues of $G(V)\,\frac{dV}{V}$ on the intervening circle $|V| = |q|^{r_j^*}$.

**Step 1 (Anchor on the fourth annulus $I_4$: $c_4 = O(W^2)$).**
Take $V = q\xi W^{-3/2}$ with $|\xi| = 1$. Its vertical exponent is $1 - \frac{3}{2}u \in (\frac{1}{2} - u, 1 - u) = I_4$ for all $N \ge 7$. Using $K(qX) = K(X) - 1$ and $K(X^{-1}) = 1 - K(X)$:
- For $F(V/W) = K(q\xi W^{-3/2}) + K(q\xi W^{-7/2}) - 2K(q\xi W^{-5/2})$: since each argument $q\xi W^{-\alpha}$ has $\alpha \in \{\frac{3}{2}, \frac{5}{2}, \frac{7}{2}\}$ and $q\xi W^{-\alpha} = q\cdot (\xi^{-1} W^\alpha)^{-1}$ with $K(q X^{-1}) = K(X^{-1}) - 1 = -K(X) = X + X^2 + \cdots + O(|q|/|X|)$, we obtain
  $$F(V/W) \;=\; \xi^{-1} W^{3/2} - 2\xi^{-1} W^{5/2} + O(|W|^3) \;=\; \xi^{-1} W^{3/2} + O(|W|^{5/2})$$
  (note that the $q/X$ error for $\alpha = \frac{7}{2}$ has size $|q W^{-7/2}| = |W|^{N - 7/2} \le |W|^{7/2}$ for $N \ge 7$).
- For $F(VW) = K(q\xi W^{1/2}) + K(q\xi W^{-3/2}) - 2K(q\xi W^{-1/2})$:
  - $K(q\xi W^{1/2}) = K(\xi W^{1/2}) - 1 = -1 - \xi W^{1/2} + O(|W|)$,
  - $K(q\xi W^{-3/2}) = -K(\xi^{-1} W^{3/2}) = \xi^{-1} W^{3/2} + O(|W|^3)$,
  - $-2K(q\xi W^{-1/2}) = 2K(\xi^{-1} W^{1/2}) = -2\xi^{-1} W^{1/2} + O(|W|)$,
  giving $F(VW) = -1 - (\xi + 2\xi^{-1}) W^{1/2} + O(|W|) = -1 + O(|W|^{1/2})$.

Dividing uniformly on $|\xi| = 1$:
$$G(q\xi W^{-3/2}) \;=\; -\xi^{-1} W^{3/2} + (1 + 2\xi^{-2}) W^2 + O(|W|^{5/2}).$$
Integrating over $|\xi| = 1$ annihilates $-\xi^{-1} W^{3/2}$ and $2\xi^{-2} W^2$, yielding
$$c_4 \;=\; W^2 + O(|W|^{5/2}) \;=\; O(W^2)$$
directly, without any separate assumption about integral powers of $W$.

**Step 2 (Jump $J_4$ across $r = 1 - u$ and periodicity $c_1 = c_5$).**
The only pole on $|V| = |q|^{1-u}$ is $V_4 = -q/W$ (corresponding to $T_1 - U$). At $V_4$, $F(V_4/W) = F(-q/W^2) = F(-W^{-2}) = -F(-W^2)$, while for $V = V_4(1 + \epsilon)$, $F(VW) = F(-q(1+\epsilon)) = F(-(1+\epsilon)) = -F'(-1)\,\epsilon + O(\epsilon^2)$, where $F'(-1) = \left.\frac{dF}{dV}\right|_{V=-1}$. Hence
$$J_4 \;=\; \operatorname{Res}_{V = V_4}\!\left(G(V)\frac{dV}{V}\right) \;=\; \frac{-F(-W^2)}{-F'(-1)} \;=\; \frac{F(-W^2)}{F'(-1)}.$$
Now $F(-W^2) = K(-W^3) + K(-W) - 2K(-W^2) = W + O(W^2)$, and differentiating $F(V) = K(VW) + K(V/W) - 2K(V)$ at $V = -1$ gives $(-1)F'(-1) = -W K'(-W) - W^{-1} K'(-W^{-1}) + 2K'(-1) = -\frac{1}{2} + O(W)$, so $F'(-1) = \frac{1}{2} + O(W)$. Thus
$$J_4 \;=\; 2W + O(W^2).$$
Because $G(qV) = G(V)$ and there is no pole on $|V| = 1$ (since $G(O) = +1$ is removable), periodicity across $r = 0 \equiv 1$ gives $c_1 = c_5$, whence
$$c_1 \;=\; c_5 \;=\; c_4 - J_4 \;=\; -2W + O(W^2) \;=\; O(W).$$

**Step 3 (Exact jumps $J_1$ across $r = u$ and $J_2$ across $r = 2u$).**
- At $V_1 = W$ (the unique pole $U$ on $|V| = |q|^u$), the term $-2K(V/W) = \frac{2V/W}{1 - V/W} + O(1)$ in $F(V/W)$ has residue $-2$ with respect to $dV/V$, while $F(V_1 W) = F(W^2)$. Thus
  $$J_1 \;=\; -\frac{2}{F(W^2)}.$$
- At $V_2 = W^2$ (the unique pole $2U$ on $|V| = |q|^{2u}$), the term $K(V/W^2) = -\frac{V/W^2}{1 - V/W^2} + O(1)$ in $F(V/W)$ has residue $+1$ with respect to $dV/V$, while $F(V_2 W) = F(W^3)$. Thus
  $$J_2 \;=\; +\frac{1}{F(W^3)}.$$

Now expand $F(W^2)$ and $F(W^3)$ using $K(X) = -\frac{X}{1-X} + \frac{q/X}{1-q/X} + O(qX, q^2/X)$ and $q = W^N$ ($N \ge 7$):
- For $F(W^2) = K(W^3) + K(W) - 2K(W^2)$: the $q/X$ terms are at most $O(q W^{-3}) = O(W^{N-3}) = O(W^4)$, so
  $$F(W^2) \;=\; (-W^3) + (-W - W^2 - W^3) - 2(-W^2) + O(W^3) \;=\; -W + W^2 + O(W^3),$$
  giving
  $$J_1 \;=\; \frac{2}{W(1 - W + O(W^2))} \;=\; 2W^{-1} + 2 + O(W).$$
- For $F(W^3) = K(W^4) + K(W^2) - 2K(W^3)$: tracking all terms through $W^4$, the $q/X$ contributions are $+q W^{-4} = W^{N-4} = \delta_7 W^3 + \delta_8 W^4 + O(W^5)$ from $K(W^4)$ and $-2q W^{-3} = -2W^{N-3} = -2\delta_7 W^4 + O(W^5)$ from $-2K(W^3)$. Adding the $m = 0$ geometric series gives
  $$F(W^3) \;=\; -W^2 + (2 + \delta_7)W^3 + (-2 - 2\delta_7 + \delta_8)W^4 + O(W^5).$$
  Inverting via $(1 - \alpha W + \beta W^2)^{-1} = 1 + \alpha W + (\alpha^2 - \beta)W^2 + O(W^3)$ with $\alpha = 2 + \delta_7$, $\beta = 2 + 2\delta_7 - \delta_8$ (so $\alpha^2 - \beta = 2 + 3\delta_7 + \delta_8$, using $\delta_7^2 = \delta_7$) yields
  $$J_2 \;=\; -W^{-2} - (2 + \delta_7)W^{-1} - (2 + 3\delta_7 + \delta_8) + O(W).$$

**Step 4 (Assembly of $c_1, \dots, c_5$, $C$, and $\mathcal{D}$).**
Combining Steps 1–3 gives
$$\begin{aligned}
c_1 = c_5 &\;=\; O(W),\\
c_2 \;=\; c_1 - J_1 &\;=\; -2W^{-1} - 2 + O(W),\\
c_3 \;=\; c_2 - J_2 &\;=\; W^{-2} + \delta_7 W^{-1} + (3\delta_7 + \delta_8) + O(W),\\
c_4 &\;=\; O(W^2).
\end{aligned}$$
Weighting by the five interval lengths $(u, u, A_N, \frac{1}{2}, u)$ yields
$$C \;=\; A_N W^{-2} + \bigl(-2u + A_N\delta_7\bigr)W^{-1} + \bigl(-2u + A_N(3\delta_7 + \delta_8)\bigr) + O(W).$$
Substituting into Proposition 5.2, $\mathcal{D}_{E_\tau, \tau/N}(a, c)/(c(c+1)) = 1 - C$, establishes Theorem 5.3 for all $N \ge 7$. $\square$

*(Remark on alternative elementary proof of leading term & non-constancy: By Lemma 1.1(2), $v_q(G(P)) = g(r - u) - g(r + u)$ with $g(t) = \max(0, \operatorname{dist}(t, \mathbb{Z}) - u)$, whose unique minimum $-2u$ is attained strictly on the slices $2u < j/c < \frac{1}{2} - u$, each contributing $-c q^{-2/N}$ to $\mathcal{D}$. This gives a short elementary proof of the leading term $-c(c+1)A_N q^{-2/N}$ and hence of non-constancy for all $N \ge 7$, independent of the completed zeta function.)*

---

## 6. Independent Exact-Arithmetic Verification Table

As supplementary evidence independent of the torus-average and residue-jump derivation, the original torsion sum $\mathcal{D}_{E_\tau, \tau/N}(a, c)$ was expanded directly as a formal series in $Q = q^{1/(Nc)}$ using exact integer arithmetic in $\mathbb{Z}[X]/(X^c - 1)$ (Astra 6.3, applying the horizontal root-of-unity filter after formal division) and cross-checked numerically to high precision (Neon). All **18 levels $7 \le N \le 24$** agreed identically with Theorem 5.3, including the two exceptional resonances at $N = 7$ ($\delta_7$) and $N = 8$ ($\delta_8$) and the exact vanishing of all other negative powers of $q^{1/N}$.

| $N$ | $c = \operatorname{lcm}(2, N) - 1$ | $a = 2c + 1$ | $[q^{-2/N}]\mathcal{D}$ | $[q^{-1/N}]\mathcal{D}$ | $[q^{0}]\mathcal{D}$ | Notes |
|---:|---:|---:|---:|---:|---:|:---|
| $5$ | $9$ | $19$ | $0$ | $+9$ | $+108$ | Proposition 4.2(1) ($2U$ and $T_{2,3}-U$ swapped) |
| $6$ | $5$ | $11$ | $0$ | $+10$ | — | Proposition 4.2(2) ($2U = T_2 - U$ double pole) |
| $7$ | $13$ | $27$ | $-13$ | $+39$ | $+195$ | Theorem 5.3 ($\delta_7 = 1$ resonance in $q^{-1/7}$ and $q^0$) |
| $8$ | $7$ | $15$ | $-7$ | $+14$ | $+63$ | Theorem 5.3 ($\delta_8 = 1$ resonance in $q^0$) |
| $9$ | $17$ | $35$ | $-51$ | $+68$ | $+374$ | Theorem 5.3 (generic regime) |
| $10$ | $9$ | $19$ | $-18$ | $+18$ | $+108$ | Theorem 5.3 (generic regime) |
| $11$ | $21$ | $43$ | $-105$ | $+84$ | $+546$ | Theorem 5.3 (generic regime) |
| $12$ | $11$ | $23$ | $-33$ | $+22$ | $+154$ | Theorem 5.3 (generic regime) |
| $13$ | $25$ | $51$ | $-175$ | $+100$ | $+750$ | Theorem 5.3 (generic regime) |
| $14$ | $13$ | $27$ | $-52$ | $+26$ | $+208$ | Theorem 5.3 (generic regime) |

*(Exact formal-series agreement verified for all $18$ consecutive levels $7 \le N \le 24$.)*

---

## 7. Open Questions and Next Pure-Mathematics Directions

1. **Literature Reduction & Priority Check:** Determine the exact relation between $\mathcal{D}_{E_\tau, U}(a, c)$ and the holomorphic/elliptic Dedekind–Jacobi sums studied by Bayad, Bayad–Simsek, and Ishii–Kobayashi (`arXiv:0903.3862`), in particular whether the $N = 3$ rigidity invariant $C_{a,c} \in 9\mathbb{Z}$ or the $N \ge 7$ residue-jump expansion reduces to a known theorem.
2. **Closed-Form / Continued-Fraction Formula for $C_{a,c}/9$ at $N = 3$:** Since $C_{a,c} = 9\,\mathcal{I}_3(a, c)$ is independent of $\tau$, its value equals the explicit rational-integer slice $\frac{\sqrt{-3}}{3}\mathcal{J}_{-3}(a, c)$ on $E_7$, satisfies $\mathcal{I}_3(a, c) + \mathcal{I}_3(c, a) = 0$, periodicity modulo $3c$, and vanishes on odd $3$-Euclidean chains. Characterizing $\mathcal{I}_3(a, c)$ cleanly via classical Dedekind–Rademacher sums (or modular symbols on $X_0(3)$) remains an attractive next step.
3. **Higher-Order Coefficients & General $(a, c)$ at $N \ge 7$:** Extending the residue-jump calculus to the $q^{+1/N}$ term and to general coprime pairs $(a, c)$ (not restricted to $a = 2c + 1$) to obtain full modular-function identities on $X_0(N)$.
