# Cross-traces on the synthetic ordinary CM curves

The mixed function \(f=y/x\) gives a single signed trace with formal residue \(-1/(2k)\). It lowered the measured heights enough for two base-\(p\) digits on every tested input. One digit failed on most inputs. Exact formulas for the public multipliers 2 and 3 explain why a uniform square-root height bound fails. A separate baby-step/giant-step construction gives a single-input upper bound of \(n^{2/3+o(1)}\) bit operations for the original trace modulo \(p^3\). This bound exceeds square-root time. No timing at this scale or general hardness equivalence follows from the construction.

## Setup and integrality

Write \(K=\mathbb Q(\omega)\), \(\mathcal O=\mathbb Z[\omega]\), \(\alpha=\pi_p-1\), \(N\alpha=n\), and \(H=\ker[\alpha]\) on the characteristic-zero CM curve. The height reported here is complex modulus. Its square is the Eisenstein norm. All finite-curve runs in this report use \(E:y^2=x^3+7\), \(p\equiv7\pmod {12}\), \((7/p)=-1\), and distinct primes \(p,n>3\). Exact identities are written in one CM embedding. Conjugating all the quantities gives the other convention. Asymptotics in \(n\) describe bounds on admissible curves and do not assume a proved infinitude of prime-order reductions.

For \(F_f(k)=\sum_{P\in H^*/\pm}f(kP)/f(P)\), take a function of definite parity whose divisor is supported on torsion of orders dividing 2 or 3 (and the origin). The ratios used below are global units. Locally pass to good reduction, possible since \(j=0\). The vertical multiplicity of \(f\) on the irreducible special fiber cancels in the ratio. If the reduction of \(P\) has order \(n\), its section misses the horizontal divisor, as does the section for \(kP\). Otherwise it reduces to the origin in residue characteristic \(n\). Low-order torsion remains distinct there, and the formal parameters of \(P\) and \(kP\) have equal valuation since \(n\nmid k\). This proves the unit assertion including at primes of bad reduction of the displayed model.

The Galois action over \(K\) stabilizes \(H\) and permutes its pairs. For each of the same-function ratios tested here \([\omega]^*f\) is a constant times \(f\). The ratio thus descends to the free order-three orbits of pairs and their sum gives \(F_f/3\in\mathcal O\). In particular the denominator of the \(y\) and mixed traces is one. At \((\alpha)\) the CM isogeny has degree \(n\) and zero differential after reduction, so its kernel specializes to the origin. With local order \(w=\mathrm{ord}_O(f)\), the expansion in the formal parameter gives \(f(kP)/f(P)\equiv k^w\) in the residue field. Summing and descending to \(\mathcal O/(\alpha)\) gives \(F_f(k)\equiv-k^w/2\).

| Function | Order at the origin | Residue modulo \(\alpha\) | Dependence on sign |
|---|---:|---|---|
| \(x\) | −2 | \(-1/(2k^2)\) | Even |
| \(y\) | −3 | \(-1/(2k^3)\) | Odd, invariant under the CM cube roots |
| \(y/x\) | −1 | \(-1/(2k)\) | Odd, all residues distinct |
| \(x^2\) | −4 | \(-1/(2k^4)\) | Even |
| \(g=x-4x\circ[2]=63x/(x^3+7)\) | +4 | \(-k^4/2\) | Even |

The \(y\)-trace distinguishes a point from its negative. Multiplication by any of the three CM cube roots preserves \(y\), so there are exactly three labels per global \(y\)-trace. The formal residue separates their cosets. The mixed trace distinguishes all signed labels already modulo \(\alpha\). That ideal lies over \(n\). Computing a residue in the data field \(\mathbb F_p\) is a different operation.

## Three exact height witnesses

Write \(X_k=F_x(k)\), \(Y_k=F_y(k)\), \(M_k=F_{y/x}(k)\). Different low-order torsion groups select different associates of \(\alpha\).

| Trace | Choice of unit | Exact value | Height as \(n\) grows |
|---|---|---|---|
| \(X_3\) | \(u=\alpha/\epsilon,\ \epsilon\in\mu_6,\ \epsilon\equiv\alpha\pmod3\) | \((u-1)(u^2+7u+1)/18\) | \(n^{3/2}/18+O(n)\) |
| \(Y_2\) | \(\delta\in\mu_3,\ \delta\equiv\alpha\pmod2\) | \(-(\alpha^2\delta-1)^2/16\) | \(n^2/16+O(n)\) |
| \(M_2\) | \(u=\alpha/\epsilon,\ \epsilon\in\mu_6,\ \epsilon\equiv\alpha\pmod{2(1-\omega)}\) | \(-(u-1)^2/4\) | \(n/4+O(\sqrt n)\) |

In particular the handoff's fit to the RMS of \(X_k\) cannot serve as a uniform \(O(n)\) estimate. Tripling alone violates that estimate along growing admissible orders. For the mixed trace even doubling gives \(|M_2|\ge(\sqrt n-1)^2/4\). Discarding the six automorphisms therefore does not restore a uniform square-root bound.

### Derivation

Use the uniformization \(x=\wp(z),\ y=\wp'(z)/2\) on the scaled hexagonal lattice, so \(x'=2y,\ y'=3x^2\). Let \(Z(z)\) be Weierstrass zeta completed by a real-linear term to be periodic. On this lattice the completion is a multiple of \(\bar z\), by order-three symmetry. It is odd and obeys the zeta addition law. Summing translates over \(H\) gives

\[
 \sum_{P\in H} Z(z+P)=\alpha Z(\alpha z),\qquad
 \sum_{P\in H} x(z+P)=\alpha^2 x(\alpha z),\qquad
 \sum_{P\in H} y(z+P)=\alpha^3 y(\alpha z).
\]

For the first identity the poles have identical principal parts and the antiholomorphic derivatives agree since \(|\alpha|^2=n\). The difference is holomorphic on the torus and odd, hence zero. Differentiation gives the other identities and the corresponding weight-four identity for \(\wp''\). In the following partial fractions, matching principal parts and the value at zero proves equality. Pairs of simple-pole coefficients sum to zero, which cancels the antiholomorphic part.

**Tripling.** Let \(A\) be the two points \(T=(0,v)\), \(v^2=7\). The other six nonzero 3-torsion points are \(S=(e,s)\) with \(e^3=-28\), \(s^2=-21\). For \(F(z)=x(3z)/x(z)\), the contributions at each pole are

\[
 -\frac{y(z-T)}{18v}\quad (T\in A),\qquad
 \frac{x(z-S)}{9e}-\frac{2s}{9e^2}Z(z-S)\quad(S\in E[3]^*\setminus A).
\]

Indeed \(x(T+h)=2vh+O(h^4)\), \(x(S+h)=e+2sh+O(h^2)\), and \(x(3h)=1/(9h^2)+O(h^2)\). For a nonzero 3-torsion point, zeta duplication and \(2S=-S\) give \(Z(S)=-e^2/(2s)\). At zero the three sums of values are respectively \(1/9,2/3,-2/3\), giving \(F(0)=1/9\). The six units represent the six invertible residue classes modulo 3. Thus \(\alpha\) acts on all poles as \(\epsilon\), and summing over \(H\) multiplies the three contributions by \(u^3,u^2,u\), respectively. Subtract \(1/9\) and halve to obtain \(X_3\). The verification uses independent walks for \(G,3G,[\omega]G\) modulo \(p^3\) on 13 curves through \(n=32{,}497\). At the largest order \(X_3=159036+384504\omega\), with \(|X_3|/n^{3/2}=0.05712\).

**Doubling for \(y\).** For \(T=(e,0)\in E[2]^*\), \(e^3=-7\). The partial fraction for \(y(2z)/y(z)\) is the sum over \(T\) of

\[
 -\frac{\wp''(z-T)}{144e^2}+\frac{x(z-T)}{12e}.
\]

Here \(y(T+h)=3e^2 h+6e^3 h^3+O(h^5)\), which fixes the fourth- and second-order terms. At zero the sum is \(1/8\). The action of \(\alpha\) on \(E[2]\) is multiplication by \(\delta\), so \(x(\alpha T)=\delta e\). Apply the distribution identities, subtract \(1/8\), and halve. An independent positive control using the same three points is \(X_2=(3\alpha^2\delta-2n-1)/8\). It follows from \(x(2z)/x(z)=-1/2+\sum_T x(z-T)/(4e)\).

**Doubling for \(y/x\).** For \(f=y/x\), the double poles of \(f(2z)/f(z)\) are the three points \(T=(e,0)\) above. Their terms are \(-x(z-T)/(6e)\). The simple poles are the six \(W=T+U\) with \(U=(0,v)\), \(v^2=7\). The chord law gives \(W=(-2e,-3v)\), and the residue is \(1/(4f(W))=e/(6v)\). Their terms are \(eZ(z-W)/(6v)\). The zeta addition law gives \(Z(-W)=v/e\) since \(Z(T)=Z(U)=0\). At zero these two sums give \(-1/2+1=1/2\), the removable value. There is a unique unit agreeing with \(\alpha\) on both \(E[2]\) and \(\ker(1-\omega)\), by reduction modulo the two coprime ideals. Summation over \(H\) then gives \(-u^2/2+u\). Subtract \(1/2\) and halve.

**Uniform upper bounds.** The scaled kernel mesh has spacing comparable to \(n^{-1/2}\). Its distance from each fixed nonzero pole of order-2 or order-3 torsion used here is at least \(c/\sqrt n\), since \(\alpha\) maps that torsion point to another nonzero point in a fixed finite set. Omit the origin from the sum. Disk packing shows that for pole order \(d\), the \(j\)-th largest absolute value on this mesh is \(O((n/j)^{d/2})\). Apply the rearrangement inequality to \(|f(kP)|\) and \(|1/f(P)|\). For \(x\) the two pole orders are 2 and 1, giving \(O(n^{3/2}\sum j^{-3/2})\). For \(y\) they are 3 and 1, giving \(O(n^2\sum j^{-2})\). These bounds match the orders of the fixed-multiplier witnesses. For \(y/x\) both orders are 1, giving \(O(n\log n)\). There is room between that estimate and the linear lower bound. Even a square-root height estimate with an unspecified constant would require a Voronoi-cell check to justify unique lifting at one digit.

## Precision and cancellation measurements

For an integral value known to lie in \(3\mathcal O\), its ambiguity lattice after \(j\) base-\(p\) digits is \(3\pi_p^j\mathcal O\). The tests use exact integer comparisons with the six relevant neighboring translates of this triangular lattice. A success means the true independently determined trace is the *unique nearest* representative. The finite inputs include all signed nonzero labels on each curve, so counts include symmetry-related repetitions. The mixed and higher-weight sweep used 180-bit Arb enclosures and independent finite-field arithmetic. The mixed trace also underwent an independent canonical-lift check modulo \(p^2\). The \(y\) sweep used 192-bit enclosures and an independent \(p^3\) walk. Interval identification relies on the separate integrality proof above.

| Trace on the ten-curve ladder through \(n=8563\) | Unique at \(p\), of 17,322 | Unique at \(p^2\), of 17,322 | RMS height at \(n=8563\) |
|---|---:|---:|---:|
| \(X_k\) | 48 | 16,710 | 7,736.04 |
| \(M_k\) | 3,240 | 17,322 | 447.22 |
| \(F_{x^2}(k)\) | 0 | 126 | 199,080,699.00 |
| \(F_g(k)\) | 12 | 204 | 114,934,413.92 |
| \(C_k=X_k-4X_{2k}\) | 12 | 4,914 | 33,343.03 |
| \(C_k/\alpha\) | 5,064 | 17,322 | 360.32 |

The numerator-only cancellation uses \(g(kP)/x(P)\). Its original formal residue is zero, so division by \(\alpha\) is exact in \(3\mathcal O\). The quotient has smaller modulus by the exact factor \(\sqrt n\). On the largest curve its 4,281 unsigned classes have 2,871 distinct global values and 2,784 distinct residues modulo \(\alpha\). This variant loses information even with exact global evaluation. For the unequal weights \(\mathcal T^{(r,s)}\), the order-three orbit multiplier is \(\omega^{r-s}\), giving an exact zero whenever \(3\nmid(r-s)\). The computation checked \((2,1)\) for every signed label as a vanishing control. These cases answer the question for the tested functions and leave open other pole-canceled combinations.

On the separate ten-curve \(y\) ladder through \(n=1093\), all 5,310 signed complex traces agreed with both the formal congruence and the independently summed value modulo \(p^3\). Nearest lifts were correct for **0, 456, and 5,280** labels at precisions 1, 2, and 3. At \(p=991,n=1009\), for example, \(Y_2=-12180+56544\omega\). The thirty three-digit misses reflect a genuine height effect. Conversely the mixed trace's perfect two-digit record on its ten curves is finite evidence. The upper bound \(O(n\log n)\) alone cannot guarantee two-digit lifting.

## Sublinear evaluation of the original trace modulo \(p^3\)

The input to the evaluation problem is \(p,n,G,R\), with nonzero \(G,R\) in the toy prime-order group. Lift each point individually as in the supplied script. All operations below use the lifted points. The bound includes construction of the polynomials and the evaluation nodes for this one input. It uses no table indexed by the multiplier taking \(G\) to \(R\). The all-label convolution used for the height census solves a different task.

**Block representation.** Put \(h=(n-1)/2\), choose a baby width \(B\asymp n^{1/3}\), and use full blocks \(m=jB+i\), \(0\le i<B\), \(j\ge1\), within \([1,h]\). There are \(J\asymp n/B\) giant pairs and fewer than \(2B\) endpoint terms. Generate the babies and giants by addition. Write \((X,Y)=jBG\), \((Z,W)=jBR\). For a nonzero baby \((u,v)\), the chord formula and its conjugate under \(Y\mapsto-Y\) give

\[
 x((X,Y)+(u,v))=\frac{uX^2+u^2X+14-2vY}{(X-u)^2},\qquad
 \frac1{x((X,Y)+(u,v))}=\frac{uX^2+u^2X+14+2vY}{u^2X^2-28X-28u}.
\]

For baby zero use \(Z/X\). Every required inverse is a unit modulo \(p^3\). In these full blocks \(jB\pm i\) is nonzero modulo \(n\) and \(jB\ne\pm i\); vanishing of the rationalized denominator would require a translated point with \(x=0\), of order 3. Adding the \(B\) rational terms therefore yields

\[
 \frac{\sum_{a,b\in\{0,1\}}Y^aW^b P_{ab}(X,Z)}{D(X)E(Z)}.
\]

Both partial degrees are \(O(B)\). Build the four numerator polynomials and the two denominators with a balanced sum tree. At each node add cross-multiplied numerators. A node spanning \(s\) babies has bidegree \(O(s)\), so dense bivariate multiplication costs \(\widetilde O(s^2\log p)\) bit operations by Kronecker encoding and fast polynomial or integer multiplication. Summing over levels gives \(\widetilde O(B^2\log p)\). Evaluate both univariate denominators at all giant nodes by product/remainder trees over the finite ring, using monic divisors. This costs \(\widetilde O((B+J)\log p)\). The remaining task is simultaneous evaluation of four bivariate polynomials.

**Multimodular grid bound.** Here is a self-contained bit bound for that step, including the cost of the grids. Let \(D=O(B)\) exceed both partial degrees and \(M=p^3\). Choose \(m\asymp\sqrt{\log B/\log\log B}\) for sufficiently large \(B\), and \(d=\lceil D^{1/m}\rceil\). Split the two polynomial exponents into \(m\) base-\(d\) digits each. At a node take the \(2m\) values \(X^{d^i},Z^{d^i}\bmod M\) as least nonnegative integers. Lift coefficients in the same way. Evaluating the resulting tensor over the integers gives a nonnegative value congruent to the original evaluation modulo \(M\). This intermediate integer has at most

\[
 L=O\big(\log D+[1+2m(d-1)]\log M\big)
\]

bits. Take consecutive primes until their product exceeds \(2^L\). The largest needed is \(O(L)\) by Chebyshev's bound for the product of primes. At each prime \(q\), tabulate the tensor on all of \(\mathbb F_q^{2m}\) by evaluating one axis at a time. Even direct evaluation of these length-\(d\) fibers costs at most \(O(m d q\max(d,q)^{2m})\) small-field operations. Now read the \(J\) target entries, reconstruct each integer by CRT, and reduce modulo \(M\). The CRT primes may include \(p\), since interpolation and division modulo these auxiliary primes play no role.

Here \(\log p=O(\log n)\) by Hasse, \(L=B^{o(1)}\), and \(\max(d,q)^{2m}\le B^{2+o(1)}\). Indeed \(\log q\le (\log D)/m+O(\log\log n)\), with \(m\log\log n=o(\log B)\). The number of primes, per-point CRT bit cost, and digit expansion overhead contribute only subpolynomial factors. The bit bound for the complete trace is consequently

\[
 (B^2+J)n^{o(1)}=n^{2/3+o(1)}.
\]

This construction explains the asymmetric split. A dense bivariate numerator for a square \(\sqrt n\)-by-\(\sqrt n\) split can itself have \(O(n)\) coefficient positions. That observation concerns this representation only. No optimality claim for the exponent \(2/3\) follows.

**Implemented controls.** Two programs test different parts of the bound.

- The ring-arithmetic blocked evaluator uses interpolation of the giant \(Z\) as a polynomial of \(X\), then modular composition. The giant \(X\)-coordinates are distinct modulo \(p\), so their differences are units. With \(t\asymp\sqrt B\), split powers of the interpolant into groups of \(t\), and split each degree-\(J\) residue into coefficient chunks of width \(O(B)\). A tiled polynomial matrix product of dimensions \((B/t)\times t\) and \(t\times(J/B)\) evaluates the inner sums. For \(J\asymp B^2\), its cost is \(\widetilde O(BJ t^{\theta-3})\) ring operations using a square matrix exponent \(\theta\); computing powers and the outer Horner steps adds \(\widetilde O(J(t+B/t))\). Constructing the dense coefficients via matrix multiplication costs \(O(B^\theta)\). Strassen's \(\theta=\log_2 7\) gives an alternative \(\widetilde O(n^{(3+\theta)/6})\) arithmetic bound. All **522/522** blocked sums matched independently walked point streams modulo \(p^3\) on seven curves, including every nonzero label for five curves. The evaluation function receives points without their labels. At \(n=8563\) a median-of-three timing from lifted inputs at \(k=3\) was about **126 ms blocked versus 72 ms direct** on this host. Timing depends on backend, thresholds and load.
- The CRT probe verifies the balanced rational tree, digit expansion, grid contraction, integer CRT, and final modular reduction. All **124/124** block checks passed in eight runs on two curves, including \(R=G\) and \(R=3G\). It also checks each CRT result against direct integer evaluation *before* reducing modulo \(p^3\). The two-dimensional tests build entire grids at every CRT prime. The four-dimensional tests build full grids through \(q=13\) and contract only at requested targets for larger primes. The verifier uses direct walks for reference and simple denominator evaluation on the toys. Its runtime is evidence about neither the full-grid asymptotic nor a practical crossover.

## What ambient Cartier data can distinguish

Holding \(E,p,G\) fixed, change \(R\) from \(G\) to \([\omega]G\). The two modular traces are \(h\) and \(\omega h\) in the chosen embedding, while the Hasse–Witt matrix of \(E\) and the ambient Frobenius on \(E\times E\) are identical. These residues differ already modulo \(p\) for all 13 fixed-tripling test curves. As a positive control the elliptic Cartier scalar was computed as the coefficient of \(X^{p-1}\) in \((X^3+7)^{(p-1)/2}\), and agreed with \(p+1-n\pmod p\) on every curve. At \(p=43,n=31\) it is 13 for both choices, whereas the two trace residues are 15 and 24.

The same issue appears on the reduced split finite orbit. Frobenius acts identically on its \(\mathbb F_p\)-valued functions. The trace of the identity counts its points. A weighted sum is instead the trace of *multiplication by the restricted function*. A Cartier or Monsky–Washnitzer procedure needs input encoding this restriction or the particular embedded orbit. The argument rules out using just the fixed ambient matrix. The complexity of an orbit-dependent cohomological construction remains open, as does a square-root or faster bound for this evaluation. The given congruence also requires a justified global lift before it can be used modulo \(\alpha\); it does not on its own establish a bidirectional complexity equivalence.

## Reproduction

Run in the workspace with the local dependencies present. The four stdout comparisons check the stored JSON byte for byte. The pole script regenerates its own results file. Label-table sweeps serve as controls for trace identities and heights.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
set -o pipefail
python3 -B track1_y_trace.py | cmp - track1_y_results.json
python3 -B track1_pole_trace.py
python3 -B track1_fixed_triple.py | cmp - track1_fixed_triple_results.json
python3 -B track1_blocks.py | cmp - track1_blocks_results.json
python3 -B track1_crt_grid.py | cmp - track1_crt_grid_results.json
sha256sum --quiet -c SOURCE_MANIFEST.sha256 EXPERIMENT_MANIFEST.sha256
```
