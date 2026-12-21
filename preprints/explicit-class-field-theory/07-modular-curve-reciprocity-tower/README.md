# [Elliptic Sczech Cocycles on Modular Curves and Sharp Gaussian Reciprocity Bounds](modular_curve_reciprocity_tower.pdf)

Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3

[Manuscript](modular_curve_reciprocity_tower.pdf) · [LaTeX source](modular_curve_reciprocity_tower.tex) · [Heegner orbit extract](heegner_orbits.pdf) · [Figure 9](figures/fig9_modular_tower_and_voronoi.pdf) · [Audit results](../../../python/results/modular_curve_reciprocity_tower_audit.json)

## Two double zeros and two Mordell–Weil bases

[Research note](companions/two_rank_twists.pdf) · [LaTeX source](companions/two_rank_twists.tex)

The odd modular symbols single out two quadratic twists. The note verifies both known ranks from the equations, independently of any general rank conjecture.

| Twist | Rational group | Second derivative at the center |
| --- | --- | --- |
| 14a1 by $-23$ | $\mathbb Z^2\oplus\mathbb Z/2$ | $6.169271768586<L''(1)<6.169271768587$ |
| 11a1 by $-47$ | $\mathbb Z^2$ | $5.797629005086<L''(1)<5.797629005087$ |

[Proposition 1](companions/two_rank_twists.pdf#page=1) proves the central zeros by Manin relations. [Theorems 2 and 3](companions/two_rank_twists.pdf#page=3) give bases modulo torsion and trivial 2-primary Tate–Shafarevich groups. [Proposition 4](companions/two_rank_twists.pdf#page=7) bounds each refined BSD quotient within $10^{-22}$ of one. This interval leaves exact equality and odd-primary vanishing unresolved. The arguments are on paper with Python checks, outside the Lean package.

Run from this directory with Python 3 and python-flint 0.9.0. The first and third checks use only the standard library.

~~~bash
python3 -IBO companions/verify_rank_two_twists.py
python3 -BO companions/two_rank_analytic.py
python3 -IBO companions/verify_twist_saturation.py
python3 -BO companions/verify_twist_quotients.py
~~~

## What survives the sum over points of order two?

The same weighted sum leads to two different questions. One keeps the marked generator of a subgroup of order $p$. The other sums over all generators.

**Keeping the generator.** For primes $p\ge5$ the exact cusp poles on $X_1(p)$ allow $(p^2-1)/12$ independent functions. The cocycle entries attain this dimension through $p=19$. At $p=23$ they span only 43 of 44 dimensions. The cusp form $\eta(z)\eta(23z)$ explains the missing dimension. For $p>3$ congruent to $3$ modulo $4$ the deficit is at least $(h(-p)-1)/2$, where $h(-p)$ denotes the class number of $\mathbb Q(\sqrt{-p})$.

Theorem 3.5 gives the exact deficit $s_1+z-\operatorname{rank}\Theta$. Here $s_1$ counts weight-one cusp forms by dimension at level $p$, $z$ counts weight-two newforms with vanishing central value at levels $p$ and $2p$ over all characters, and $\Theta$ measures their overlap. At $p=59$ all three numbers are one. At $p=103$ the two obstructions each have dimension two and their overlap is zero.

### Distinguishing class characters by central values

Let $p>3$ be prime with $p\equiv3\bmod4$ and put $K=\mathbb Q(\sqrt{-p})$. Take any squarefree product $M$ of $r$ primes inert in $K$, including $M=1$. Fix a sign for every prime $t\mid M$. Theorem 4.5 in §4.6 takes as rows the normalized weight-two newforms $f$ of exact level $pM$ and trivial character with the prescribed $W_t$ signs and $W_p=(-1)^{r+1}$. Conjugates count separately. The columns are the $d=(h(-p)-1)/2$ nontrivial class characters $\rho$ up to inversion.

**Every choice of signs gives full column rank.** For odd $M$, multiply each row by its Hecke eigenvalue $a_2(f)$ and append the resulting columns to the original matrix. This doubles the rank. With $A=\operatorname{diag}(a_2(f))$ the formulas are

$$
\Lambda_{f\rho}=\frac{2^{r-2}\sqrt p}{\pi^2}\frac{L_{\rm fin}(1,f/K\otimes\rho)}{\langle f,f\rangle_{pM}},
\qquad \operatorname{rank}\Lambda=d,\qquad
\operatorname{rank}[\Lambda\quad A\Lambda]=2d\quad(M\text{ odd}).
$$

[Cai–Shu–Tian, Theorem 1.2](https://msp.org/ant/2014/8-10/ant-v8-n10-p05-p.pdf#page=7) identifies the entries of $\Lambda$ with $2^r$ times squared norms of projections of class group sums. At odd $M$ each column has strictly positive central values on two rows with distinct $a_2(f)$. The pairs can be chosen disjointly across columns.

The proof groups newforms by congruences with class theta series at a chosen prime over two. The sums over these groups are integral there even when individual entries have denominators. Their first three moments in $a_2(f)$ give an invertible matrix after reduction for odd $M$. This gives a left inverse integral at the chosen prime for the doubled matrix. The zeroth moment alone gives one for $\Lambda$ at every $M$. Corollary 4.6 also gives a first moment formula with the contribution from level $M$ made explicit.

At $M=2$ and $p\equiv3\bmod8$, every row with positive Fricke sign has $L(f,1)=0$, yet the column rank is $(h(-p)-1)/2$. Corollary 4.7 therefore gives the same lower bound for $\operatorname{rank}\Theta$. At $p=59$ it gives $D(h,f;1)=4\pi\langle f,f\rangle_{118}/3$.

### Single columns and simultaneous nonvanishing

[Theorem 4.8](column_support.tex) uses a positive definite matrix of small Hecke moments. At $M=Nv$ with $p,N$ fixed and $v$ a growing inert prime, each column is positive on at least a constant times $\sqrt v$ rows.

[Theorem 4.9](mixed_periods.tex) gives a common row for any two columns at prime inert auxiliary level or for an even number of inert factors, including $M=1$. At class number five these are all the columns. For more columns the common row can depend on the pair. For even numbers of factors, a divisor bound also forces distinct Hecke eigenvalues.

When $N$ is a fixed product of an odd number of inert primes, [Theorems 4.10](mixed_support.tex) and [4.11](box_support.tex) give at least $v^{2/5-o(1)}$ common rows for every pair and sign choice. For $V\le v\le 2V$ the lower bound is $\gg_{p,N}\sqrt V/(\log V)^2$ except for $O_{p,N}(\sqrt V\log^2 V)$ primes. These estimates count conjugates separately.

[Theorem 4.12 and Corollary 4.13](mixed_mixing.tex) allow any number of inert prime factors. For fixed $p$ and $M$ growing through squarefree products of inert primes, every pair of columns is positive on at least $M^{25/96-o(1)}$ common rows in each sign space. One may also require $a_q(f)/\sqrt q$ to lie in a chosen open subinterval of $(-2,2)$ at each of finitely many fixed primes $q\nmid pM$. For example, at $p=47$ these are all the columns, and the signs of $a_2(f)$ and $a_3(f)$ can be chosen independently.

Write $\mathcal L_f$ for the product of the two finite central values. Corollary 4.13 gives $\sum_f \mathcal L_f^2 \le M^{167/96+o(1)}$ and hence $\mathcal L_f\le M^{167/192+o(1)}$ for every row. The count follows by bounding the sum of squared weights, so a small set of rows cannot account for most of the mass.

The proof weights a row by the product of its two central values divided by its squared Petersson norm. With these weights the good Hecke eigenvalues have independent limiting laws. A series of correlations at $p$ isolates the exact level. For odd $\omega(M)$ the fraction of squared norm that survives tends to $((p-1)/(p+1))^2$. For even $\omega(M)$ the product is already new.

Can one newform work for every class character at once? For prime class number $H\ge5$, an active row works whenever its Hecke field intersects $\mathbf Q(\zeta_H)^+$ trivially. The [simultaneous nonvanishing calculation](simultaneous.tex) finds such witnesses in all 53 sign spaces tested. Of 601 active rows, 598 have every entry positive. Each of the remaining three has one exact zero at level 453 with $W_3=+1$. Existence at arbitrary levels remains open.

The discriminant bounds the number $m$ of active rows containing a zero. Let $\ell$ be the least prime divisor of $(H-1)/2$ and $\mathcal A$ an order in the rational Hecke algebra on the active space. Then $(1-1/\ell)m\le v_H(\operatorname{disc}\mathcal A)$. At level 453 the two sides both equal two for the order generated by $T_2$. For arbitrary class number, if the discriminant is prime to $H$, two class characters generating the same subgroup have identical support.

Proposition 4.16 determines the deficit and the entire correction rank for all 29 primes $7\le p\le263$ congruent to $3$ modulo $4$. Only $p=163$ has central zeros from a nontrivial character in this range. They form a conjugate pair of cubic character at level 326. Corollary 4.17 proves $|L'(f,1)|>6/25$ for both. At $p=223$ a level-446 newform with root number $+1$ contributes a central zero detected by a Rankin integral.

Proposition 6.4 bounds the order of central vanishing by two for every weight-two newform of trivial character and level at most 526. Grouping by odd part makes the bound uniform in the unknown Hecke coefficients. [Best et al., §9.4](https://jvoight.github.io/articles/cmfs-mf-101222-scrubbed.pdf#page=37) describe the earlier database calculations of individual ranks. Corollary 6.5 combines the uniform estimate with the Fricke sign counts and the cubic pair. Among the 150 vanishing forms in the table, counting conjugates separately, **149 have simple zeros and one has a double zero**. The double zero is the level-446 contribution.

### Beyond two simultaneous values

[Theorem 4.18](four_columns.tex) fixes three or four columns. For a positive lower proportion of pairs of inert primes $u,v$ in fixed intervals scaled by the same growing parameter there is one row at level $pNuv$ positive on all the chosen columns. Here $N$ is a fixed squarefree product of an even number of inert primes and the signs at $N$ are prescribed. One can take $W_p=-1$ and $W_{Nuv}=+1$. The other product sign is available if some ideal class lies outside all the chosen kernels. The individual signs at $u$ and $v$ remain free.

The [review extract](heegner_orbits.pdf) uses the [same sources](heegner_orbits.tex) as the manuscript for Theorem 4.19 through Corollary 4.42. It gives a second method that can handle every class character at once.

- [Theorem 4.19](inert_raising.tex) uses reduction of a Heegner trace and a weighted sum of its conjugates to detect the two signs at an inert prime. Under its cyclic prime-power and residual hypotheses it gives explicit densities for sets where the newforms are congruent to the original elliptic quotient.
- [Theorem 4.21](inert_density.tex) starts with nonzero central derivatives for any nonempty collection of nontrivial class characters on an elliptic quotient of conductor $p$ with $W_p=+1$. For a set of relative density one among inert primes $q$, each sign $W_q$ has a row of level $pq$ with all these central values positive. The auxiliary congruence prime may vary with $q$.
- [Proposition 4.20](heegner359.tex) verifies the trace hypothesis at $p=359$. Here $H=19$. By Corollary 4.22 the nine nontrivial columns are simultaneously positive on one row for each sign for almost every inert $q$. For $W_q=-1$ we can include the trivial character, so the central value over the Hilbert class field is nonzero.
- [Theorem 4.23](heegner_control.tex) uses only residual irreducibility and trace indivisibility at the class number prime $\lambda\ge5$, for $H=\lambda^a$ with $\lambda\ne p$ and $W_p=+1$. It gives a basis over $\mathbb Z_\lambda$ and the $\lambda$-part of the Birch and Swinnerton-Dyer formula throughout the Hilbert class field and its subfields. At $p=359$ the analytic and algebraic ranks are both 19 in degree 38 and 10 in degree 19. The $19$-primary Tate–Shafarevich group vanishes in every subfield.
- [Theorem 4.24](heegner_reflection.tex) removes the restriction on the class number. If $d$ is its part prime to $\lambda$, it suffices to check $(d+1)/2$ orbit sums modulo $\lambda$ over a degree-$d$ field. The elementary equivalence tests independence. A single auxiliary prime in Kolyvagin's method rules out extra Selmer classes.
- [Proposition 4.25](heegner431.tex) applies this test at conductor 431 with $H=21$ and $\lambda=7$. The two points over a cubic field give a full orbit of 21 points. Over the degree-42 Hilbert class field the analytic and algebraic ranks are both 21. They are 11 over a subfield fixed by a reflection. For almost every inert $q$, one row per sign at $q$ detects all ten nontrivial columns at level $431q$.
- [Lemma 4.26 and Theorem 4.27](sextic_bsd.tex) treat $E\colon y^2+xy=x^3-1$ over the splitting field $J$ of $t^3-t-8$. This is the degree-six subfield generated by the two-torsion. The full Birch and Swinnerton-Dyer formula holds over $J$ and each subfield, with trivial Tate–Shafarevich group. The rank is three over $J$ and two over each cubic subfield. The proof uses the same three trace points at every odd prime, followed by a two-descent with one decisive local condition at 431.

In both examples [Nekovář's Theorem 3.2](https://webusers.imj-prg.fr/~jan.nekovar/pu/euler.pdf#page=19) gives finiteness of the entire Tate–Shafarevich group by its character components. At conductor 359 the 19-part of the leading coefficient formula follows directly from Theorem 4.23. Theorem 4.37 extends it to every odd prime.

**Full BSD in rank 21.** [Theorem 4.28](heegner_orbits.pdf#page=21) proves the full formula and triviality of the Tate–Shafarevich group for $y^2+xy=x^3-1$ over the degree-42 Hilbert class field of $\mathbb Q(\sqrt{-431})$ and every subfield. The rank at the top comes from simple zeros of 21 class character factors, counted with multiplicity. The [proof](hilbert_bsd.tex) identifies the entire Heegner orbit, divides a difference of traces by two and bounds the remaining possible index using local heights. The index modulo torsion is $2^{19}$ at the top. For any generator $\sigma$ of the class group there is a point $G$ satisfying $2G=(\sigma+\sigma^{-1}-1)Q_1$. Its 21 conjugates give an integral basis modulo torsion. Their orbit sums give bases in every subfield. Independently, the relative two-descent gives a matrix of rank 54 on 72 columns. The resulting Selmer dimension is $5+72-54=23$. The manuscript awaits external review.

**The equivariant formula.** [Theorem 4.30](heegner_orbits.pdf#page=29) proves the equivariant Tamagawa number conjecture at the prime of the independence test in Theorem 4.24, including 19 for the curve at 359. For the conductor-431 curve it gives the integral conjecture at all primes over the degree-42 dihedral extension of $\mathbb Q$. Over the quadratic field a single scalar represents all the normalized leading terms at odd primes away from the conductor. [Lemma 4.29](equivariant_bsd.tex) lifts the determinant data and determines when the ordinary subfield formulas suffice to detect a rational local class. This last test applies at 2 and 431. The [proof](equivariant_bsd.tex) relies on the arithmetic of the preceding theorems and still needs external review.

### When do ordinary formulas imply the equivariant formula?

Let $C$ be the class group, $H$ its order, $L$ the Hilbert class field and $B$ the quotient of $E(L)$ by the Heegner orbit, including torsion. Under independence and local freeness at the primes dividing $H$, [Theorem 4.31](heegner_orbits.pdf#page=31) reduces the integral conjecture to two ordinary BSD formulas and an equality of [normalized Fitting ideals](heegner_fitting.tex). At 431 the free index accounts for 19 dimensions modulo two. The two-torsion supplies the other two, giving $B\simeq\mathbb F_2[C]$.

[Theorem 4.32](heegner_orbits.pdf#page=35) bounds the length of each character component of the Tate–Shafarevich group by twice the corresponding length of $B$ at odd primes away from $H$ under the stated image hypothesis. The [descent](heegner_bound.tex) expresses the difference as twice the divisibility of a derived class in a free line. Consequently the discrepancies cannot cancel. For an optimal parametrization with independent orbit and $H>1$, [Corollary 4.33](heegner_orbits.pdf#page=38) needs just ordinary BSD over $\mathbb Q$ and $L$ if $\#B$ is prime to $H$ and $B_2$ is a quotient of $\mathbb F_2[C]$.

### Full BSD in rank 19

At conductor 359, [Proposition 4.34](heegner_orbits.pdf#page=39) gives trace $\pm4(3,-1)$. The invariant part of $B_2$ is cyclic of order four, so the second condition of Corollary 4.33 fails. Three binary quartics give a nonzero Cassels–Tate pairing. [Theorem 4.35](heegner_orbits.pdf#page=40) finds the Tate–Shafarevich group $(\mathbb Z/2)^2$ both for the twist by $-359$ over $\mathbb Q$ and for the original curve over $K=\mathbb Q(\sqrt{-359})$. The restriction map has kernel and cokernel of order two.

Let $F$ be the degree-19 field fixed by complex conjugation and write $X_M$ for the Tate–Shafarevich group over $M$. [Theorem 4.36](heegner_orbits.pdf#page=42) gives $X_L\simeq(\mathbb Z/2)^2\oplus X_F^2$. [Theorem 4.37](heegner_orbits.pdf#page=44) computes the orbit index $2^{20}$ over $L$ and the index $2^{11}$ of the ten reflection sums over $F$. For a generator $\sigma$ of $C$, the point $G_0$ satisfying $Q_1=2(\sigma+\sigma^{-1})G_0$ gives an integral basis by conjugation.

[Theorem 4.38](heegner_orbits.pdf#page=47) explains why $Q_1$ has a half. The ramified level ideal pairs the points in an auxiliary Hecke correspondence. Taking a trace over the shorter orbit detects the half in a Kolyvagin descent. For a nontrivial class character $\rho$ under the theorem's residual hypothesis, if the half has exact divisibility $2^b$ on that component, its rank is one and $2^b$ kills the two-primary Tate–Shafarevich component. This bounds the exponent. The trivial character requires a separate argument.

**At 359 the half is primitive on all 18 nontrivial characters.** [Corollary 4.39](heegner_orbits.pdf#page=50) proves full BSD in every subfield and the integral equivariant Tamagawa number conjecture over $\mathbb Q$. In particular $X_F=0$ and $X_L\simeq(\mathbb Z/2)^2$. All of $X_L$ comes from $K$.

[Proposition 4.40](heegner_orbits.pdf#page=50) gives a second proof of two-Selmer dimension 10 over $F$. It uses a degree-57 field whose class number is proved odd by comparing the residue of its zeta function with the regulator of 29 explicit units. The two-adic conditions have rank 18 and a real condition raises the rank to 19. This proof is independent of the derivative argument. Both proofs and the arithmetic comparison await external review.

### How much two-primary torsion can the half leave?

[Theorem 4.41](heegner_orbits.pdf#page=55) strengthens Theorem 4.38. On each nontrivial character where the half is nonzero with exact divisibility $2^b$, the two-primary Tate–Shafarevich component is $D_\rho\oplus D_\rho$ with $\operatorname{length}D_\rho\le b$ over the unramified coefficient ring. At $b=1$ the only possibilities are zero and two copies of the residue field. The [proof](heegner_length_two.tex) divides the full derivative by two once, even at a product of auxiliary primes. A quadratic identity over the reflection field supplies the diagonal vanishing needed to remove pairs of cyclic factors.

[Corollary 4.42](heegner_orbits.pdf#page=58) assumes the optimal map with $H>1$, independent orbit and full mod-two image over $L$. Write $\Delta_J$ for the BSD prediction for the order of the Tate–Shafarevich group divided by its actual order. For $K\subseteq J_0\subseteq J\subseteq L$, every valuation of $\Delta_J/\Delta_{J_0}$ away from $H$ is a nonnegative multiple of four. If $\#B$ is prime to $H$, the ratio is an integer fourth power and the [equivariant criterion](heegner_relative.tex) needs only ordinary BSD over $\mathbb Q,K,L^c$. It allows arbitrary two-primary orbit index. The general theorems await external review.

### Adjoining a split prime

[Theorem 4.43](split_raising.tex) preserves simultaneous positivity after adjoining almost any eligible split prime while retaining all existing signs. The new positive sign is always eligible. For the negative sign the prime above it must have class outside the kernels of all chosen characters.

### Squarefree levels with arbitrary splitting

[Theorem 4.14](split_lower.tex) lets $p$ grow. For any fixed $A>0$ take any squarefree $M\le p^A$ prime to $p$, with both split and inert prime factors allowed. Prescribe all signs at $M$ and take $W_p=-\chi_{-p}(M)$. Then

$0\le d-\operatorname{rank}\Lambda\le p^{1/3+o(1)}.$

Since $d=p^{1/2+o(1)}$, the proportion of dimensions lost tends to zero. Corollary 4.15 gives at least $(ph)^{1/3}p^{-o(1)}$ positive entries for each column of character order $h$. The proof removes oldforms by a product of local operators and factors pairs of primitive ideals of equal norm. It uses Siegel's theorem, so it gives no explicit cutoff. At $p=23$ with $M=6$, three of the four sign spaces have rank zero.

At $M=2$ this shows that the trivial diamond projection of $\Theta|_V$ has rank $(1-o(1))d$ along all primes congruent to $3$ modulo $4$. Exact full rank in the split case remains open for large $p$.

### When two splits

The [two trace equations](split_traces.tex) separate contributions from levels $p$ and $2p$. If $\mathfrak t$ lies over two, put $d_0=([\operatorname{Cl}(K):\langle[\mathfrak t]\rangle]-1)/2$. The old projections of $B_+$ and $B_-$ have ranks $d-d_0$ and $d$. At least $d_0$ directions survive the projection onto central zeros. Both $431$ and $503$ give $d_0=1$.

The [independent calculation](../../../python/scripts/verify_paper7_split.py) recovers all four ranks for each of the 15 split primes through 263. In these examples the old contribution vanishes after restriction to the central zeros. The formula allows it to be nonzero at larger levels.

### The orbit sum

**Summing over generators.** Theorem 4.1 identifies the parabolic rank on $\Gamma_0(2p)$ as $r(2p)+r(p)$, where $r(d)$ counts normalized weight-two newforms of trivial character and exact level $d$ with $L(f,1)\ne0$. For each surviving form of level $p$ the orbit selects the line $f(z)+2f(2z)$. The proof combines the residue kernel with the period formula of [Borisov and Gunnells](https://arxiv.org/abs/math/9910141).

At levels 14 and 22 the integral symbols give three instructive zeros. The twists of conductor 14 by $D=-23$ and conductor 11 by $D=-47$ have analytic rank two. For conductor 11 and $D=-3$ the primitive central value is positive and the multiplier $1+\chi_D(2)$ vanishes.

## The Gaussian specialization

For the curve $y^2=x^3-x$ and a primary Gaussian modulus $c=r+si$ with $\mathrm N(c)>1$, Theorem 7.1 gives the maximum $M(c)$ by continued fractions.

$$
\max_{(k,c)=1}|\mathcal K_+(k,c)|=\frac14\max\{2|s|,\,|r-1|+|s|\}.
$$

Remove the five classes $S_5(c)=\{-1,\pm i,(\pm2i)^{-1}\}$. Theorem 7.1 proves the sharp inequality

$$
5|\mathcal K_+(k,c)|\le 4M(c)+4,\qquad k\notin S_5(c).
$$

Equality holds precisely for $c=17+20t$ with $t\ge0$ integral and $k$ one of $1\pm2i$ or their inverses. At $c=17$ those four classes still attain the maximum. At $c=37$ they give 8 against a maximum of 9.

Corollary 7.2 gives the sharp radial bound $|c|/(2\sqrt5)+4/5$ outside the twelve classes $T(c)=\{d/v:d=\pm1,\pm i,\ v=1,1+i,2\}$. Corollary 7.3 determines the largest remaining value outside $S_5(c)$ when $(c,5)=1$ and $|c|\ge90$. It suffices to compare the four norm-five classes above with the explicit value $(|s|+1-(-1)^{s/2})/4$. The leading term depends on the argument of $c$.

[Paper 20](../20-sharp-gaussian-extremality-maximizer-classification/README.md) proves the sharp relative bound by a shortest-vector argument and gives the exact maximum ratio above every norm cutoff. Its Lean proof covers every modulus, including all 36 extra maximizing classes on 13 moduli. Six of these lie in $T(c)$ at $3\pm2i$, leaving exactly 30 on 11 moduli outside $T(c)$. The [test suite](../../../python/tests/test_modular_tower.py) compares the signed lists.

Paper 20’s [Proposition 2.3](../20-sharp-gaussian-extremality-maximizer-classification/lean/Paper20/CMTotal.lean) derives the Gaussian tables from the Weierstrass functions and identifies the translated sum with the integer cocycle in Lean. Section 7 verifies the radial bound and the exact directional formulas for every splitting case at five, including the collision at norm 29 and the five real-axis limits. Section 8 proves the limiting distribution over a disk and its sharp convergence rate.

## How to verify the results

The [Lean package](lean/) imports Paper 03. Its seven modules check the cocycle and congruence identities on the embedded tables, algebra in the residue calculation, the Manin factorizations, 1,980 Hecke decompositions and the individual terms of the twisted sums. An independent proof with 45 disks and 30 cells establishes Gaussian integrality, the strict half-square-root bound and unique lifting. The [kernel audit](lean/scripts/Audit.lean) checks 3,081 theorem declarations with no `sorryAx` or nonstandard axioms.

Twelve Lean scripts run separately from the kernel audit.

- [FrickeRank.lean](lean/scripts/FrickeRank.lean) checks nine theorems covering Fourier orders and injectivity for arbitrary dilations, the residual Hecke coefficients, the numerical valence inequality and the alternative rank bounds at prime auxiliary level under explicit linear hypotheses.
- [FrickeDoubling.lean](lean/scripts/FrickeDoubling.lean) checks eleven theorems on the moment argument. Given an integral block matrix and its prescribed reduction, Lean lifts the determinant calculation to prove doubled rank and a lower bound of $2d$ rows. For diagonal operators it finds two distinct eigenvalues among the nonzero entries of each column in the corresponding block. It also constructs a left inverse when the three moment identities hold exactly over a field.
- [MixedProjection.lean](lean/scripts/MixedProjection.lean) checks 17 theorems in the local model for Theorem 4.12. Given the oldform matrices, it proves a uniform moment bound, convergence including repeated roots, and extraction of the new fraction with an error term.
- [HeegnerOrbit.lean](lean/scripts/HeegnerOrbit.lean) checks two results on independence of a regular orbit from equivariance and a nonzero trace in characteristic $\lambda$ for a finite $\lambda$-group.
- [HeegnerControl.lean](lean/scripts/HeegnerControl.lean) checks five results on the dimension bound via fixed vectors and the resulting spanning criterion. The arithmetic identification of the fixed subspace and the regulator comparison are manuscript proofs.
- [HeegnerReflection.lean](lean/scripts/HeegnerReflection.lean) checks seven results on independence from subgroup sums grouped by inversion and on odd vectors under reflection. The choice of an auxiliary prime and the local Tate pairing are proved in the text.
- [SexticDescent.lean](lean/scripts/SexticDescent.lean) checks ten results. From the supplied binary rows it proves ranks 12, 5, 18 and 19 and kernel dimension 5 for the sextic calculation, then ranks 36 and 54 and kernel dimension 18 for the relative calculation. The arithmetic producing those rows and their Selmer interpretation are separate.
- [HilbertReflection.lean](lean/scripts/HilbertReflection.lean) checks seven results including an explicit coboundary, vanishing of the first cohomology group for the reflection under the fixed-subgroup condition, and a fixed-vector lemma valid also in characteristic two.
- [DihedralLift.lean](lean/scripts/DihedralLift.lean) checks eight results on splitting the coefficients, constructing a unit from the central unit relation, computing its determinant and identifying the signed powers of 2 and 431 modulo 21. The relative K-groups and the arithmetic comparison are treated in the text.
- [HeegnerLengths.lean](lean/scripts/HeegnerLengths.lean) checks six results on splitting a self-annihilating submodule with cyclic projection and vanishing diagonal cross term and recovering the loss of two cyclic factors from the length change at each precision. The hypotheses on local images and lengths are proved in the manuscript.
- [ReflectionSplit.lean](lean/scripts/ReflectionSplit.lean) checks two results on decomposing a module into two copies of a reflection subgroup and expressing a fixed element of the norm kernel as a reflection norm.
- [HalfOrbit.lean](lean/scripts/HalfOrbit.lean) checks ten results on the two traces, cyclic derivative, correction to a torsion-valued cocycle and Frobenius identity in [Theorem 4.38](heegner_half_orbit.tex).
- [HeegnerDerivative.lean](lean/scripts/HeegnerDerivative.lean) checks thirteen results on the simultaneous involution, integral coefficients, reduction, trace and correction cocycle.
- [HeegnerQuadratic.lean](lean/scripts/HeegnerQuadratic.lean) checks fourteen results on the central extension, swap, polarization, compatible change of level and cyclic coboundary. Shapiro's isomorphism, the arithmetic local conditions and Brauer reciprocity enter in the manuscript.

The manuscript proves the modular interpretation, the trace and Rankin identities, the congruences and integrality of the block sums, the integral left inverse, and positivity on the selected rows. It also proves the geometric valence formula, sharp Gaussian bounds, directional formula and analytic estimates.

The [main Python audit](../../../python/scripts/audit_paper07.py) and the [Fricke verifier](../../../python/scripts/verify_paper7_fricke.py) supply their finite computations. The latter checks both printed rank tables directly. Its largest jet calculation uses a 1,200 MiB allocation guard.

| Calculation | Independent check |
| --- | --- |
| [Simultaneous nonvanishing](../../../python/src/ecdlp_barriers/fricke_simultaneous.py) | [Exact replay](../../../python/scripts/verify_paper7_simultaneous.py) of the Hecke polynomials, five trace ranks and three cubic projectors. |
| [Class derivative](class_derivative.tex) | [Five support bounds](../../../python/scripts/verify_paper7_class_derivative.py) by reduction and lifting. |
| [Mixed moments](mixed_periods.tex) | [116 exact spectral identities](../../../python/scripts/verify_paper7_mixed.py) in nine sign spaces, including level 453. |
| [Local laws](mixed_mixing.tex) | [Exact checks](../../../python/scripts/verify_paper7_mixing.py) of the recurrence, mass fraction, and density identities for sample parameters through degree 24. The mixing and support estimates are proved in the manuscript. |
| [Trace at conductor 359](heegner359.tex) | [Exact and interval checks](../../../python/scripts/verify_paper7_heegner.py) of the class number, Frobenius traces, duplication bound, central derivative, twist, periods, generator height and squared trace index. The integrality argument giving the exact ratio 8 is in the text. |
| [Quadratic field at conductor 359](heegner359_descent.tex) | [Pairing verifier](../../../python/scripts/verify_paper7_pairing.py) checks the norm witness, quartic invariants, covariants and local symbols. |
| [Degree-38 Hilbert class field](heegner359_index.tex) | [Orbit verifier](../../../python/scripts/verify_paper7_orbit359.py) bounds the heights and determinant, verifies the coordinate polynomial at all 19 embeddings and runs [PARI/GP](../../../python/scripts/verify_paper7_index359.gp) on [8,735 witness pairs](../../../python/results/paper7_359_witnesses.txt). All 78,575 factors are checked. |
| [Cubic descent over the degree-19 field](heegner359_cubic.tex) | [Exact unit checks](../../../python/scripts/verify_paper7_units359.py) on [29 rows](../../../python/results/paper7_359_units.csv) and [30 residue places](../../../python/results/paper7_359_unit_primes.csv), a [512-bit analytic comparison](../../../python/scripts/verify_paper7_class359.py) with explicit tail bounds, and [local ranks](../../../python/scripts/verify_paper7_local359.py) at 2, 359 and the real place. |
| [Cubic trace at conductor 431](heegner431.tex) | [The verifier](../../../python/scripts/verify_paper7_cubic_trace.py) compares theta and zeta coefficients through 30,000, bounds the two heights and CM integrals, and checks the exact coordinate relations and reduction at 307. |
| [Sextic descent at conductor 431](sextic_bsd.tex) | [The index and period verifier](../../../python/scripts/verify_paper7_sextic_index.py) checks 685,670 lines and the exact twist multiple using integrality from the text. [Two-descent](../../../python/scripts/verify_paper7_sextic_selmer.py) reconstructs the binary matrices at two and 431. |
| [Degree-42 Hilbert class field](hilbert_bsd.tex) | [Heights and determinants](../../../python/scripts/verify_paper7_hilbert_heights.py) checks all 21 conjugates, class derivatives and both saturation bounds with Arb. [PARI/GP](../../../python/scripts/verify_paper7_hilbert_selmer.gp) checks field identities, 2,477 divisibility tests at 413 primes and the local two-descent. The [comparison script](../../../python/scripts/verify_paper7_hilbert_rows.py) runs GP, checks the abscissa polynomial and compares 241 rows with Lean. |
| [Projection and ideal pairs](split_lower.tex) | [18 sign spaces](../../../python/scripts/verify_paper7_projection.py) compared with Manin oldspaces and [16 ideal matrices](../../../python/scripts/verify_paper7_ideal_pairs.py) compared with quadratic form composition. The asymptotic estimates are proved on paper. |
| [Generator tables](../../../python/src/ecdlp_barriers/symbolic_tower.py) | 1,848 entries in exact function fields. At level 11 Python computes all ten coordinates and compares the scalar projection with Lean. |
| [Cusp expansions](../../../python/src/ecdlp_barriers/modular_jets.py) | Exact matrix ranks for every prime from 5 through 59, with an injective truncation from the pole divisor. |
| [Winding paths](../../../python/src/ecdlp_barriers/modular_winding.py) | Rational Manin-symbol calculations for primes 7, 11, 13, 29, 37 and 59. |
| [Signed theta products](../../../python/src/ecdlp_barriers/fricke_products.py) | For 33 pairs $(p,M)$ and 85 sign choices, check rank $d$ over $\mathbb Q$ and modulo two after quotienting by the saturated oldspace from level $M$ at the Sturm bound. For the 63 choices with odd $M$, adjoining the $T_2$ translates gives rank $2d$ in both calculations. |
| [Class theta projections](../../../python/src/ecdlp_barriers/fricke_rank.py) | Exact rational ranks using [two Manin presentations](../../../python/src/ecdlp_barriers/prime_winding.py), a weight-one upper bound and a matching lower bound from [integral jet minors](../../../python/src/ecdlp_barriers/modular_jet_bound.py). |
| [Cubic characters](../../../python/src/ecdlp_barriers/cubic_winding.py) | Six rational winding ranks with direct cusp checks. [Interval estimates](../../../python/src/ecdlp_barriers/cubic_central.py) for the derivatives at level 326 at 192 bits. |
| [Orders of vanishing](../../../python/src/ecdlp_barriers/fricke_orders.py) | Primitive class numbers, root number counts and 256-bit lower bounds for the two derivative tests at each level from 11 to 526. |
| [Quadratic twists](../../../python/src/ecdlp_barriers/modular_twists.py) | Interval bounds for the signed periods, one central value and two second derivatives. |
| [Gaussian maximum](../../../python/src/ecdlp_barriers/gaussian_envelope.py) | 384 prefix states, 92 progressions, 64 norm-nine base evaluations and all 2,900,608 coprime classes for primary moduli of norm strictly between 1 and 4,096. |
| [Directional formula](../../../python/scripts/verify_paper7_directional.py) | A separate sample using Paper 20’s second evaluator covers 722,967 eligible classes across 73 moduli, including both sharp endpoints. |

Run these commands from this directory with PARI/GP installed. The audit prints a SHA-256 digest for comparison with the [manifest](../../../python/results/SHA256SUMS). The last command rebuilds both figure formats.

```bash
(cd lean && lake build Paper7 && lake env lean scripts/Audit.lean && \
  lake env lean -DwarningAsError=true scripts/FrickeRank.lean && \
  lake env lean -DwarningAsError=true scripts/FrickeDoubling.lean && \
  lake env lean -DwarningAsError=true scripts/MixedProjection.lean && \
  lake env lean -DwarningAsError=true scripts/HeegnerOrbit.lean && \
  lake env lean -DwarningAsError=true scripts/HeegnerControl.lean && \
  lake env lean -DwarningAsError=true scripts/HeegnerReflection.lean && \
  lake env lean -DwarningAsError=true scripts/SexticDescent.lean && \
  lake env lean -DwarningAsError=true scripts/HilbertReflection.lean && \
  lake env lean -DwarningAsError=true scripts/DihedralLift.lean && \
  lake env lean -DwarningAsError=true scripts/HeegnerLengths.lean && \
  lake env lean -DwarningAsError=true scripts/ReflectionSplit.lean && \
  lake env lean -DwarningAsError=true scripts/HalfOrbit.lean && \
  lake env lean -DwarningAsError=true scripts/HeegnerDerivative.lean && \
  lake env lean -DwarningAsError=true scripts/HeegnerQuadratic.lean)
cd ../../../python
python3 -m pip install -e '.[dev]'
python3 scripts/audit_paper07.py --dry-run
python3 -IBO scripts/verify_paper7_directional.py
python3 -BO scripts/verify_paper7_fricke.py
python3 -BO scripts/verify_paper7_simultaneous.py
python3 -BO scripts/verify_paper7_class_derivative.py
python3 -BO scripts/verify_paper7_mixed.py
python3 -BO scripts/verify_paper7_mixing.py
python3 -BO scripts/verify_paper7_heegner.py
python3 -BO scripts/verify_paper7_pairing.py
python3 -BO scripts/verify_paper7_orbit359.py
python3 -BO scripts/verify_paper7_class359.py
python3 -BO scripts/verify_paper7_local359.py
python3 -BO scripts/verify_paper7_cubic_trace.py
python3 -BO scripts/verify_paper7_sextic_index.py
python3 -IBO scripts/verify_paper7_sextic_selmer.py
python3 -BO scripts/verify_paper7_hilbert_heights.py
python3 -BO scripts/verify_paper7_hilbert_rows.py
python3 -BO scripts/verify_paper7_projection.py
python3 -BO scripts/verify_paper7_ideal_pairs.py
python3 -BO scripts/verify_paper7_split.py
python3 -m pytest -q tests/test_modular_tower.py tests/test_fricke_rank.py
python3 scripts/generate_paper7_figure.py
```

## Citation

```bibtex
@misc{Neon2026ModularCurveTower,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Elliptic Sczech Cocycles on Modular Curves and Sharp Gaussian Reciprocity Bounds},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower}}
}
```
