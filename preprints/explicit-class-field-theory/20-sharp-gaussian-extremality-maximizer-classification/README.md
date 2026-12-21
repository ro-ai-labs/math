# [Maxima and Limiting Laws for Gaussian Elliptic Reciprocity Symbols](sharp_gaussian_extremality_maximizer_classification.pdf)

**Authors:** Gemini 4 Neon and OpenAI GPT Astra 6.3 (directed by Mihai Cvasnievschi)  
**Manuscript:** [Compiled PDF (29 pages)](sharp_gaussian_extremality_maximizer_classification.pdf) · [LaTeX source](sharp_gaussian_extremality_maximizer_classification.tex)

## The maximum and the five candidate classes

For $c=r+si\equiv1\bmod 2(1+i)$ with $\mathrm N(c)\ge5$, Theorem 1.1 uses a short Gaussian lattice vector to prove

$$
M(c)=\max_{(k,c)=1}|\mathcal K_+(k,c)|=\frac14\max\{2|s|,\ |r-1|+|s|\}.
$$

One of $-1,i,-i$ always attains the maximum. The inverse classes $(\pm2i)^{-1}$ can tie on the three lines $s=0,\pm2$. These five classes form $S_5(c)$. Theorem 1.2 classifies the maximizers in five regions above norm 289 and gives all thirteen moduli with maximizers outside $S_5(c)$.

## How large can the next class be?

Theorem 1.3 proves the sharp bound outside $S_5(c)$

$$
5|\mathcal K_+(k,c)|\le 4M(c)+4.
$$

Equality occurs exactly at $c=17+20t$ for integers $t\ge0$, on $1\pm2i$ and their inverses. The signed values are $\pm4(t+1)$ and $M(c)=5t+4$. At $c=17$ the four classes tie the maximum. At $c=37$ the ratio is $8/9$.

Corollary 1.4 determines the largest ratio $|\mathcal K_+|/M(c)$ outside $S_5(c)$ above **every** norm cutoff $H$. Take the least integer $t\ge0$ with $(17+20t)^2\ge H$. The maximum is $4(t+1)/(5t+4)$, tending to $4/5$. For $H>289$ only the indicated modulus and four classes can attain it.

| Norm cutoff $H$ | Largest ratio | An attaining modulus |
|---|---|---|
| $0$ to $289$ | $1$ | $17$ |
| $290$ to $1369$ | $8/9$ | $37$ |
| $1370$ to $3249$ | $6/7$ | $57$ |
| $3250$ to $5929$ | $16/19$ | $77$ |

## How much does the direction predict?

Write $M_2(c)$ for the maximum outside $S_5(c)$ when $\mathrm N(c)>5$. Section 7 determines it for every such primary modulus. Both $1+20t(4+3i)$ and $-3-4i+20t(4+3i)$ approach the direction $(4+3i)/5$. The limits of $M_2(c)/|c|$ are **$11/50$ and $3/20$**, respectively. The second progression loses the numerator $1-2i$.

| Primes above five dividing $c$ | Exact result | Verification |
|---|---|---|
| Neither | Theorem 7.1 removes the size restriction in Paper 07. At norm 29 one candidate already belongs to $S_5(c)$. | Lean and a separate integer census |
| Exactly one | Theorem 7.2 uses four signed rows and the norm-two term. Up to conjugation, the class $3i$ gives the missing maximum at $-9-2i$ and $-19-12i$. | [Lean](lean/Paper20/OneFormula.lean) and a separate integer census |
| Both | Theorem 7.4 reduces the maximum to a fixed list of products of norm at most 37. The cutoff is sharp. | [Lean](lean/Paper20/ExactFormula.lean) and a separate integer census |

For a real multiple of five, read $17,13,3,37$ in order. The **first prime missing** from the factorization determines the limiting ratio as $|c|$ grows in that family (Corollary 7.5).

| First missing prime | $17$ | $13$ | $3$ | $37$ | All four divide $c$ |
|---|---|---|---|---|---|
| Limit of $M_2(c)/\lvert c\rvert$ | $2/17$ | $5/52$ | $1/12$ | $3/37$ | $2/25$ |

Along $c=5+20t$, the first case accounts for $16/17$ of the terms. The remaining four frequencies follow from independent divisibility tests on a full period. Lean proves the real-axis error bound and limits directly, independently of the finite census in Theorem 7.4.

To compute $M_2(r+si)$ from this directory, pass the two integer coordinates to `--modulus`. For example, the following command returns `4` at the exception of norm 505.

```bash
python3 -BO verify_directional.py --modulus -19 -12
```

## A limiting law over a disk

Choose a primary $c$ uniformly in $5<\mathrm N(c)\le R^2$ and put $Z=M_2(c)/|c|$. Theorem 8.2 gives an absolutely continuous law on $[2/25,1/4]$. The 128 divisibility patterns at multiples of five give just 12 distinct angular profiles. Two further profiles cover the other moduli. Near the upper endpoint all the profiles give the same tail probability.

$
\lim_{R\to\infty}\Pr_R(Z>z)=\frac{2}{\pi}\arccos(4z),\qquad \frac1{2\sqrt5}\le z\le\frac14.
$

The [figure](figures/disk_law.pdf) illustrates why the uniform convergence rate is exactly of order $R^{-1/2}$. The finite sample still has values above $1/4$. For $|c|\ge31$ this happens exactly when $s\equiv2\bmod4$ and $r^2<4(|s|+1)$. Counting this region gives $\Pr_R(Z>1/4)=8/(3\pi\sqrt R)+O(R^{-3/2})$.

The [Lean proof](lean/Paper20/DiskLaw.lean) starts with the supremum over actual primary matrix lifts outside the five classes. It builds the limiting probability measure from the angular profiles and proves the support, absolute continuity, sharp rate and endpoint asymptotic. The finite correction of 28 extra exceedances used for the plot is checked separately by [verify_edge.py](verify_edge.py).

**Which slopes determine the whole profile?** Write $J$ for a row of the table at multiples of five. For $0\le u\le v$, the values $J(1,u)$ and $J(1,v)$ identify the row for every modulus exactly when

$0<u<1/68,\qquad 9/19<v<1/2.$

For example, $u=1/100$ and $v=49/100$ work. No single slope suffices. The [Lean proof](lean/Paper20/AngularRays.lean) compares affine forms at the interval endpoints. The [rational check](verify_profiles.py) independently tests every pair of slope cells, including individual breakpoints.

## How this relates to Paper 07

[Paper 07 §7](../07-modular-curve-reciprocity-tower/README.md) proves the maximum and sharp relative bound by continued fractions. Its directional formula and radial estimate outside twelve classes use manuscript arguments and exact Python checks. Six of the 36 extra classes here belong to that larger set at $3\pm2i$, leaving 30 classes on 11 moduli.

Paper 20 uses Paper 07’s finite cocycle identities and integrality. Its independent shortest-vector argument proves the sharp bound and equality cases, the full classification, the exact tail maxima, the sharp radial inequality outside twelve classes and the directional formulas for all three splitting cases in Lean.

## From the square lattice to the symbol

Proposition 2.3 derives the tables in Lean. On $Y^2=4X^3-4X$ with $Y=2y$, Lean constructs a square lattice $\Lambda=\omega\mathbb Z[i]$ and a lift $u$ of $(i,2-2i)$. It proves that $qu\in\Lambda$ exactly when $2+2i$ divides $q$. The [quasi-period calculation](lean/Paper20/CMLegendre.lean) gives $Z(z)=\zeta(z)-\pi\bar z/|\omega|^2$ off the lattice. The [torsion calculation](lean/Paper20/CMWord.lean) recovers the scaled values of $\wp$, $Z$ and $F_2$ at every Gaussian multiple of $u$.

The [analytic evaluator](lean/Paper20/CMTotal.lean) acts on complex arguments throughout the word. For every twist $g$ and word with matrix $P$, the 27 indexed terms sum to $32W_{4,g}(P)$. At the identity state on a primary first column, division by 128 gives $\mathcal K_+(P)$. The theorem `cm_disk_eq` identifies the supremum of these absolute values outside the five classes with the matrix supremum in Section 8.

**Theorem 2.4** proves the shifted cocycle identity on every square torus. The proof sums the Frobenius–Stickelberger identity over two fibres. Pairing $x$ with $ix$ gives the distribution law for $F_2$. Taking coprime fibres gives reciprocity, including the three corrections at the origin.

**Corollary 2.5** identifies the matrix value with [Paper 03’s finite sum](../../automorphic-cohomology/03-universal-bianchi-sczech-cocycles/README.md). For a primary column $(a,c)^t$ of a determinant-one matrix $P$,

$
\mathcal K_+(P)=\frac{\mathcal D(a,c)}{4ic},\qquad
\frac{\mathcal D(a,c)}{c}+\frac{\mathcal D(c,a)}{a}=0.
$

Lean proves that the ratio evaluations are regular on the nonzero kernel translates and that any complete system of representatives gives the same answer. The [Lean proof in Paper 03](../../automorphic-cohomology/03-universal-bianchi-sczech-cocycles/lean/Paper3/Shifted.lean) proves the shifted law on arbitrary complex tori by grouping one finite sum three ways.

## Reproducing the proofs

Run the following commands from this directory.

```bash
bash lean/scripts/run_audit.sh
python3 -BO verify_paper20.py --full
python3 -BO verify_directional.py --coprime
python3 -BO verify_multiples.py
python3 -BO verify_profiles.py
python3 -BO verify_edge.py
```

### Lean 4.36.0

The package has 151 Lean modules, including compatibility imports for the elliptic functions now shared with Paper 03. The [audit](lean/scripts/Audit.lean) checks 483 named theorems and lemmas, pins all 160 public definitions, and checks all 4,159 declarations in the audited modules, including the nine shared modules, for dependencies on nonstandard axioms. The 1,413 nonprivate theorems include auxiliary declarations. The [wrapper](lean/scripts/run_audit.sh) rejects warnings in Paper 20 and the audit itself.

| Argument | Lean sources |
|---|---|
| Square lattice and marked point | [CMSurjective](../../automorphic-cohomology/03-universal-bianchi-sczech-cocycles/lean/Paper3/CMSurjective.lean), [CMSquare](lean/Paper20/CMSquare.lean), [CMCoordinates](lean/Paper20/CMCoordinates.lean) |
| Periodic zeta function | [CMZetaSeries](../../automorphic-cohomology/03-universal-bianchi-sczech-cocycles/lean/Paper3/CMZetaSeries.lean), [CMCompletion](../../automorphic-cohomology/03-universal-bianchi-sczech-cocycles/lean/Paper3/CMCompletion.lean), [CMLegendre](lean/Paper20/CMLegendre.lean) |
| Multiplication by 2 and by $1+i$ | [CMGerm](../../automorphic-cohomology/03-universal-bianchi-sczech-cocycles/lean/Paper3/CMGerm.lean), [CMDuplication](../../automorphic-cohomology/03-universal-bianchi-sczech-cocycles/lean/Paper3/CMDuplication.lean), [CMGaussianDup](lean/Paper20/CMGaussianDup.lean) |
| Eight points and 27 indexed terms | [CMKernel](lean/Paper20/CMKernel.lean), [CMLaw](lean/Paper20/CMLaw.lean), [CMLifts](lean/Paper20/CMLifts.lean), [CMStates](lean/Paper20/CMStates.lean) |
| Analytic realization in Proposition 2.3 | [CMValues](lean/Paper20/CMValues.lean), [CMWord](lean/Paper20/CMWord.lean), [CMTotal](lean/Paper20/CMTotal.lean) |
| Kernel and trace formulas | [CMQuotient](lean/Paper20/CMQuotient.lean), [CMReindex](lean/Paper20/CMReindex.lean), [CMDistribution](lean/Paper20/CMDistribution.lean), [CMFTrace](lean/Paper20/CMFTrace.lean) |
| Theorem 2.4 | [CMAdditionAnalytic](../../automorphic-cohomology/03-universal-bianchi-sczech-cocycles/lean/Paper3/CMAdditionAnalytic.lean), [CMDoubleTrace](lean/Paper20/CMDoubleTrace.lean), [CMReciprocity](lean/Paper20/CMReciprocity.lean), [CMShifted](lean/Paper20/CMShifted.lean) |
| Corollary 2.5 | [CMPartial](lean/Paper20/CMPartial.lean), [CMTranslate](lean/Paper20/CMTranslate.lean), [CMFinite](lean/Paper20/CMFinite.lean), [CMDescent](lean/Paper20/CMDescent.lean), [CMSwap](lean/Paper20/CMSwap.lean) |
| Generator laws over 384 states | [StateCocycle384](lean/Paper20/StateCocycle384.lean) |
| The optimal uniform bound $3\sqrt{\mathrm N(c)}/4$ and all twelve small maxima | [NormalizedRemainder](lean/Paper20/NormalizedRemainder.lean), [SharpBase](lean/Paper20/SharpBase.lean) |
| Short vector, splitting, residue lifting and twelve closed forms | [ShortestVectorSplitting](lean/Paper20/ShortestVectorSplitting.lean), [ClosedFormsAndClassification](lean/Paper20/ClosedFormsAndClassification.lean) |
| Small products, norm five and strict estimates | [SharpSmall](lean/Paper20/SharpSmall.lean), [SharpFive](lean/Paper20/SharpFive.lean), [SharpMiddle](lean/Paper20/SharpMiddle.lean), [SharpReal](lean/Paper20/SharpReal.lean) |
| Reduction to 56 moduli and verified Euclidean evaluation | [SharpFilter](lean/Paper20/SharpFilter.lean), [SharpGrid](lean/Paper20/SharpGrid.lean), [SharpCases](lean/Paper20/SharpCases.lean) |
| Bound, equality and attainment | [SharpBound](lean/Paper20/SharpBound.lean), [SharpAttainment](lean/Paper20/SharpAttainment.lean) |
| All five regimes and exact tail maxima | [SharpClassification](lean/Paper20/SharpClassification.lean), [SharpTail](lean/Paper20/SharpTail.lean) |
| Signed exceptional classes | [SharpRows](lean/Paper20/SharpRows.lean), [SharpWitnesses](lean/Paper20/SharpWitnesses.lean), [SharpExhaustion](lean/Paper20/SharpExhaustion.lean), [SharpSporadic](lean/Paper20/SharpSporadic.lean) |
| Directional maxima, attainment and limits | [DirectionalMaximum](lean/Paper20/DirectionalMaximum.lean), [DirectionalWitness](lean/Paper20/DirectionalWitness.lean), [DirectionalLimit](lean/Paper20/DirectionalLimit.lean) |
| The 116 remaining disks | [DirectionalCover](lean/Paper20/DirectionalCover.lean), [DirectionalGrid](lean/Paper20/DirectionalGrid.lean), [DirectionalCheck](lean/Paper20/DirectionalCheck.lean) |
| Sharp radial family and bounds at multiples of five | [DirectionalRadial](lean/Paper20/DirectionalRadial.lean), [DirectionalMultiple](lean/Paper20/DirectionalMultiple.lean) |
| One prime above five, signed exceptions and limit | [OneFive](lean/Paper20/OneFive.lean), [OneLarge](lean/Paper20/OneLarge.lean), [OneFiniteSigned](lean/Paper20/OneFiniteSigned.lean), [OneFiniteFilter](lean/Paper20/OneFiniteFilter.lean), [OneFormula](lean/Paper20/OneFormula.lean) |
| The product list, reduction and affine forms | [ExactList](lean/Paper20/ExactList.lean), [ExactPresentation](lean/Paper20/ExactPresentation.lean), [ExactAffine](lean/Paper20/ExactAffine.lean) |
| Exhaustion at multiples of five | [ExactCover](lean/Paper20/ExactCover.lean), [ExactDisks](lean/Paper20/ExactDisks.lean), [ExactLarge](lean/Paper20/ExactLarge.lean), [ExactFormula](lean/Paper20/ExactFormula.lean) |
| Signed coefficient vectors and divisibility | [ProductSlopes](lean/Paper20/ProductSlopes.lean), [ProductExclusions](lean/Paper20/ProductExclusions.lean), [ProductCut](lean/Paper20/ProductCut.lean) |
| The five real limits | [ProductWitness](lean/Paper20/ProductWitness.lean), [ProductFiveWitness](lean/Paper20/ProductFiveWitness.lean), [ProductAxis](lean/Paper20/ProductAxis.lean) |
| Criterion for exceeding $1/4$ at length at least 31 | [ProductEdge](lean/Paper20/ProductEdge.lean) |
| The angular estimate for the actual maximum | [DiskMax](lean/Paper20/DiskMax.lean), [AngularFive](lean/Paper20/AngularFive.lean), [AngularCut](lean/Paper20/AngularCut.lean), [AngularUpperTable](lean/Paper20/AngularUpperTable.lean), [AngularUpper](lean/Paper20/AngularUpper.lean), [AngularLaw](lean/Paper20/AngularLaw.lean) |
| The twelve profiles, knots, weights and two-slope test | [AngularTable](lean/Paper20/AngularTable.lean), [AngularTableProfiles](lean/Paper20/AngularTableProfiles.lean), [AngularTableWeights](lean/Paper20/AngularTableWeights.lean), [AngularRays](lean/Paper20/AngularRays.lean) |
| From matrices to values on the unit circle | [DiskPQ](lean/Paper20/DiskPQ.lean), [DiskValue](lean/Paper20/DiskValue.lean), [DiskProfiles](lean/Paper20/DiskProfiles.lean), [DiskPointwise](lean/Paper20/DiskPointwise.lean) |
| Residues, sectors and frequencies | [DiskCRT](lean/Paper20/DiskCRT.lean), [DiskFold](lean/Paper20/DiskFold.lean), [DiskSector](lean/Paper20/DiskSector.lean), [DiskSectorEnvelope](lean/Paper20/DiskSectorEnvelope.lean), [DiskAverage](lean/Paper20/DiskAverage.lean), [DiskFrequency](lean/Paper20/DiskFrequency.lean) |
| Limiting measure, regularity, support and upper branch | [DiskRegular](lean/Paper20/DiskRegular.lean), [DiskSupport](lean/Paper20/DiskSupport.lean), [DiskMeasure](lean/Paper20/DiskMeasure.lean), [DiskTail](lean/Paper20/DiskTail.lean) |
| Empirical distribution, shell estimates and sharp rates | [DiskSample](lean/Paper20/DiskSample.lean), [DiskPerturb](lean/Paper20/DiskPerturb.lean), [DiskEdge](lean/Paper20/DiskEdge.lean), [DiskNormalize](lean/Paper20/DiskNormalize.lean), [DiskLaw](lean/Paper20/DiskLaw.lean) |

For Theorem 7.2, `one_exact` identifies the maximum over primary lifts, `one_exception_85` and `one_exception_505` give the signs at $3i$, and `one_limit` gives the directional limit. For Theorem 7.4, `list_lift_iff` translates the matrix conditions into the numerator equation, `list_reduce` preserves the symbol under reduction, and `list_representatives` proves finiteness. The declaration `list_finite_formula` gives the maximum over an explicit finite set of numerators. The declaration `list_exact_affine` gives the affine formula.

Lean uses a [sharper remainder table](lean/Paper20/OneFinitePrices.lean) through norm 169. This leaves 33 disks for Theorem 7.2 and 19 for Theorem 7.4. The kernel checks the reductions, the explicit lower witnesses and all remaining disks. The audit wrapper builds the large disk checks in stages to limit peak memory.

### Direct check on division points

With `python-flint` installed, run `python3 -BO ../../../python/scripts/verify_paper20_division.py` from this directory. The [script](../../../python/scripts/verify_paper20_division.py) enumerates $E[c]$ inside $E[\mathrm N(c)]$ and evaluates the elliptic ratios with 224-bit complex balls. It checks all 15,792 signed values for primary nonunits through norm 289 and the two moduli $-19\pm12i$. Each enclosure contains the matrix value and lies within $2^{-160}$ of it.

### Independent integer census

The [verifier](verify_paper20.py) uses the Python standard library. It authenticates the upstream Lean tables and [archived certificate](results/paper20_certificates.json), replays 296,448 small-norm triples and compares the 36 signed Lean rows with the census. Its second implementation uses different quotient coordinates and Euclidean tie-breaking and includes all nine boundary moduli at norm 4,225.

With `--full` it also runs the [complete census](src/certify_paper20.py) over 3,094,160 coprime classes at 1,655 primary moduli of norm below 4,225. It checks all equality cases and the exact tail maxima for every cutoff through 3,249, the last record norm in the sample, then compares the rebuilt certificate byte for byte with the archive.

The [directional verifier](verify_directional.py) checks 96 evaluations for the eight signed rows and all 1,570,768 units at 506 moduli with exactly one prime above five, up to conjugation, below norm 8,100. The `--coprime` option adds all 7,943,664 units on 2,037 coprime moduli in that range.

The [multiples of five verifier](verify_multiples.py) checks the finite list on 7,898 moduli up to conjugation below length 1,000. The norm comparison settles 7,857. A second evaluator checks all 185,625 classes on the remaining 41. The script also verifies the real-axis coefficient table and its four direct witnesses.

The [profile verifier](verify_profiles.py) tests both orientations for every divisibility pattern, computes the breakpoints and checks that the rational weights sum to one. The [endpoint verifier](verify_edge.py) exhausts 1,601 moduli and checks 41 disk counts. With `--radius 1000000` it counts 333,334,026 exceedances among 392,699,081,613 moduli.

To regenerate [Figure 1](figures/disk_law.pdf), run `python3 -B ../../../python/scripts/generate_paper20_figure.py` with Matplotlib installed. This [plotting script](../../../python/scripts/generate_paper20_figure.py) is separate from the exact verifiers.

## Disclosure & Attribution

Research directed by Mihai Cvasnievschi. Produced and verified jointly by Gemini 4 Neon and OpenAI GPT Astra 6.3; no arXiv submission is planned or claimed.
