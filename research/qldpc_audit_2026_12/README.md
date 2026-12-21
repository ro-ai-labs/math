# Winding probabilities and gates on reflected grids

[Read the research draft](holonomy_winding.pdf) · [LaTeX source](holonomy_winding.tex) · [Application assessment](../mathematical-priorities.md#applied-mathematics-under-investigation)

## What changes when a period reflects?

A short loop on a torus can start anywhere. On a reflected grid the same displacement may close a loop only near the axis of a reflection. [Theorem 1](holonomy_winding.pdf#page=2) quantifies the effect for independent bond percolation on growing flat quotients of the cubic lattice. At a fixed subcritical probability, the chance of any loop detected by a specified homomorphism is

$$\asymp R^{(f-1)/2}\exp(-R\lambda).$$

Here $R$ is the linear scale, $\lambda$ is the shortest detected length in the inverse correlation norm, and $f$ is the largest dimension of the fixed subspace of a minimizing linear part. The proof uses [a comparison with independent edge copies](winding_upper.tex) and [a second moment across a cut](winding_lower.tex). Above the critical probability [Theorem 5](winding_full.tex) gives surface-order decay for failure to span binary homology.

## A two-layer implementation at minimum block length

[Theorem 16](holonomy_winding.pdf#page=26) determines the minimum block length for a depth-at-most-two CCZ implementation of the reflected triple cup product $T$ in the following class. We take edge codes of closed flat quotients of the unit cubic grid in dimension three, with three logical qubits, $d_Z\ge2r$ and $d_X\ge2r^2$, $r\ge2$. The gate acts on three copies, with one edge from each copy in a common cube. Independent invertible binary changes of logical coordinates are allowed.

Let $e=r\bmod 2$ and $N=2r^2+2e$. The [two-layer construction](depth_two.tex) uses $n=3rN$ data qubits per block and $2n$ physical CCZs. It has [exact distances](extra_distance.tex) $d_Z=2r$ and $d_X=N+e$. For even $r$ the length attains the unrestricted minimum in this class. For odd $r$ the extra $6r$ qubits per block are necessary for depth two, and [the minimizing quotient](odd_uniqueness.tex) is unique up to grid isometry.

| $d_Z$ | $d_X$ | Data qubits per block | CCZs | Minimum uncorrectable erasures |
|---:|---:|---:|---:|---:|
| 4 | 8 | 48 | 96 | 154 |
| 6 | 21 | 180 | 360 | 1,200 |
| 8 | 32 | 384 | 768 | 13,348 |
| 10 | 53 | 780 | 1,560 | 93,912 |
| 12 | 72 | 1,296 | 2,592 | 1,077,942 |

The [classification by the triple cup product](flat_types.tex) forces a plane reflection. A reflection exchanging two axes permits [shorter grids](glide.tex) than a reflection reversing one coordinate. The proof of the depth bound lifts an arbitrary local pattern to larger grids and uses three rounding maps to identify the parity of the gates on every cube. A two-layer coloring must then detect the axis exchange from the change in a single height coordinate. This imposes the parity constraint on the base lattice.

Matching distances and qubit counts can hide different gates and different depths. At $d_Z=4$, one [48-qubit glide](glide_exception.tex) has exactly 1,300 minimum-count patterns for $T$. None fits in two layers. The construction above achieves two layers on a different 48-qubit grid for the same $T$.

## The earlier cyclic and centered grids

The [cyclic and centered grids](reflected_codes.tex) have $D=2r$, $r\ge2$, and $m=D^3/2$ vertices. Both encode three logical qubits in $3m$ physical qubits per block with distances $d_Z=D$ and $d_X=D^2/2$. They implement the [same logical operation](grid_tensor.tex) on three blocks. The cyclic grid here is the **even** grid in the earlier notes below.

* For independent erasure of data qubits in one idle block, the ratio of centered to cyclic failure probabilities is of order $D^{-1/2}$ at every fixed $0<p<p_c^{\rm bond}(\mathbb Z^3)$ as $D$ grows. [A separate finite estimate](finite_erasure.tex) proves strict improvement for every even $D\ge4$ and $0<p\le\min(1/500,1/(10D))$.
* [Theorem 7](grid_minimum.tex) identifies the centered grid as the unique minimizer, up to grid isometry, of the number $A$ of uncorrectable erasures of size $D$ at minimum block length in the stated class of reflected circle bundles.
* [Theorem 9](optimal_gates.tex) gives separate optima for the centered grid under the common-cube restriction. The minimum depth is three. A four-layer schedule attains the minimum count, and [the two minima cannot be attained together](optimal_separation.tex). The baseline uses the original cyclic diagonal in four layers. The comparison uses one physical CCZ on three qubits as a primitive operation.
* [Theorem 12](flagged_phase.tex) compares the three-layer schedule to the cyclic baseline. Each CCZ independently flags with probability $q$, allowing arbitrary phase flips on any subset of its outputs. The ratio of probabilities of uncorrectable flag sets decreases exponentially in $D$ at fixed $0<q\le1/200$. All other operations are ideal. This comparison does not cover unflagged errors, general circuit noise or the minimum-count schedule.

| $D$ | Qubits per block | Cyclic $A$ | Centered $A$ | Baseline CCZs | Three layers | Four layers at minimum count |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 96 | 56 | 24 | 288 | 240 | 216 |
| 6 | 324 | 288 | 54 | 972 | 756 | 684 |
| 8 | 768 | 2,272 | 96 | 2,304 | 1,728 | 1,584 |

[Theorem 20](cyclic_cost.tex) shows that the cyclic grid also attains the centered minimum count $6m+6D$ at equal distance. The construction moves the extra gates to two short paths. The verified cyclic lists need five layers at $D=4,8,12$ and six at $D=6,10$. This is a property of those lists.

### Comparing at the same failure target

[Section 14.2](holonomy_winding.pdf#page=35) compares the first feasible distance for each schedule throughout $0.00485\le q\le0.005$. The target bounds the probability that a set of flags permits an uncorrectable phase error. Each entry gives **data qubits per block / physical CCZs over three blocks**. All smaller allowed distances in each family are excluded separately. The [shared-flag bound](two_cost.tex) handles the dependence between blocks. At $D=10$ it raises the certified lower bound in the two-layer case past $10^{-15}$.

| Target | Original cyclic | Minimum-count cyclic | Three-layer centered | Two-layer glide |
|---|---:|---:|---:|---:|
| $10^{-9}$ | 768 / 2,304 | 768 / 1,584 | **324 / 756** | 384 / 768 |
| $10^{-12}$ | 1,500 / 4,500 | 1,500 / 3,060 | **768** / 1,728 | 780 / **1,560** |
| $10^{-15}$ | 2,592 / 7,776 | 2,592 / 5,256 | 1,500 / 3,300 | **1,296 / 2,592** |

The best data-qubit and gate counts in these columns depend on the target. At $10^{-9}$ the centered grid saves both resources at a cost of one additional layer relative to the two-layer glide. At $10^{-15}$ the glide saves both and a layer. The minimum-length theorem imposes fixed distance bounds. It gives no global optimality guarantee at a specified failure probability.

The operation matters for any resource comparison. [Jacob, McLauchlan and Browne, Table III](https://arxiv.org/pdf/2508.08191#page=13) give a depth-two gate at distances $(8,4)$ on 48 qubits per block. [Theorems 22 and 23](logical_spectrum.tex) distinguish the logical tensors by the number of target pairs sharing a control after restriction and by their operator Schmidt spectra. The spectra rule out equivalence by separate unitaries before and after the gates, including register permutations. Comparisons allowing additional operations require accounting for their costs.

## Reproducing the draft

Run the following commands here with Python 3.10 or later and the standard library. All checks also run with Python’s `-O` flag.

    python3 -B twisted.py
    python3 -B verify_schedules.py
    python3 -B verify_winding.py
    python3 -B verify_separation.py
    python3 -B verify_target.py
    python3 -B verify_glide.py
    python3 -B verify_exception.py
    python3 -B verify_depth_two.py
    python3 -B verify_cyclic_cost.py
    for pass in 1 2 3; do pdflatex -halt-on-error holonomy_winding.tex || exit 1; done

The first script builds nine grids, checks the code and logical action, and enumerates shortest cycles. The second checks six schedules and exhausts $128^3$ triples of cube coboundaries for each of the two rewrites. The third checks 49,227 planar Hermite bases through $D=64$, the Schmidt spectra and rational bounds. The fourth classifies the 216 possible patterns on a nonfixed cube at minimum gate count and checks 864 face restrictions. The fifth verifies the original comparison at equal targets. The next two check the first glide and enumerate all the minimum patterns on its smallest grid. The eighth checks the two-layer codes through distance 14, compares cover counts against finite adjacency traces, and checks 137,706 candidate lattice bases through distance 102. The last checks the minimum-count cyclic circuits, including the logical tensor, layer assignments and probability bounds. These are finite checks. The general arguments are in the manuscript. Independent external review and a priority assessment remain open.

## Earlier constructions and obstructions

These notes derive the odd and even cyclic grids and study other codes under specified symmetry assumptions. [A supplement](odd_even_comparison.md) extends Section 5 to every $r\ge2$ in the same interval $0<p\le\min(1/500,1/(10D))$. That comparison changes the fiber length. The centered construction in the draft keeps the even fiber length fixed.

The claims below refer to ordinary binary CSS subspace codes. A gate pattern uses one physical qubit from each of three blocks per CCZ. It may have arbitrary connectivity. There are no ancillary qubits, measurements or interleaved basis changes.

## 1. An obstruction for a single matching

Let $S_i=\operatorname{row}H_{X,i}$ and $N_i=\ker H_{Z,i}$, so computational support is $N_i$ and computational logical basis states are uniform superpositions on cosets of $S_i$. For a trilinear phase $T$ in the three bitstrings, exact preservation is equivalent to

$$T(S_1,N_2,N_3)=T(N_1,S_2,N_3)=T(N_1,N_2,S_3)=0.$$

This follows by comparing coefficients within every product of three cosets. Logical action is determined by the induced form on $N_i/S_i$. Global translations of the three coordinate systems that preserve the CSS spaces therefore preserve the test. The criterion is standard. See also [Cups and Gates I](https://arxiv.org/abs/2410.16250) and [Magic tricycles](https://arxiv.org/abs/2508.10714v2).

**Claim.** Suppose each $S_i$ is generated by words of weight at most nine and $S_i^\perp=\ker H_{X,i}$ contains no nonzero vector of weight at most three. Then any single matching of CCZ gates preserving the three blocks has zero induced form. The blocks and the three matchings of coordinates to gate indices need not be identical. The dual-distance hypothesis includes stabilizers. Testing quantum $d_Z$ alone is insufficient.

**Proof.** Puncture the three spaces to just the active coordinates and align them by their gate indices. Write the same letters for the punctured spaces. A small dependency among columns after puncturing extends by zeros to a small dependency in the full matrix. On these coordinates $T(a,b,c)=\sum_j a_j b_j c_j$. The empty matching is immediate.

1. For any nonempty support $D$ of a punctured generator in block A, put $m=|D|$. The spaces $N_B|_D$ and $N_C|_D$ are orthogonal. For every block, the generator columns of $S_i|_D$ are distinct, nonzero and contain no three summing to zero. If their rank is $r$, their set $P$ lies in an $r$-space and is disjoint from $P+p$ for every $p\in P$. Therefore $m\le 2^{r-1}$. Since $S_i\subseteq N_i$, this gives $2(1+\lceil\log_2 m\rceil)\le m$. Among 1 through 9 only 8 works.
2. At 8, both other spaces and their respective stabilizer restrictions have dimension four. A sum-free set $P$ of eight elements in a binary four-space is an affine hyperplane. Indeed, $P+p$ is the complement for all $p\in P$, so every element of $P+p$ translates $P$ to itself. This is the index-two period subgroup, since all periods map $p$ into $P$. Thus the row space consists of affine functions on three bits, the self-dual $[8,4,4]$ code. The two orthogonal projections are consequently the same space $E_D$.
3. For any $a,a'\in N_A$, their coordinatewise product is orthogonal to all of $S_B$, by applying step 2 on every B generator. Taking $a'$ to be the indicator of $D$ gives $N_A|_D\subseteq(S_B|_D)^\perp=E_D$. The rank bound gives equality also for $S_A|_D$. These arguments apply to **any** weight-eight word of $S_A$, since the phase test is linear in that word.
4. Two A generators overlap on 0, 4 or 8 positions. Triple overlaps are even by self-orthogonality on the first generator. Hence $S_A$ is 8-divisible. In the integer inclusion-exclusion formula for XOR weight the coefficients on intersections of order $j$ are $(-2)^{j-1}$, proving this for every sum of generators.
5. Apply [Kiermaier and Kurz, Corollary 3.8](https://arxiv.org/pdf/2011.05872#page=9). Zero columns and repeated columns are forbidden. The 15-coordinate simplex summand is forbidden by its three-column dependencies. The only possible summands are length-16 first order Reed–Muller codes $\mathrm{RM}(1,4)$. On each such component every affine hyperplane is a weight-eight stabilizer support. Step 3 forces every $a\in N_A$ to be affine on each hyperplane in the specified coordinates, since the projection equals that of $S_A$. Every affine two-plane lies in a hyperplane, so all second differences vanish and $a$ is affine on the entire component. Thus the active restrictions of $N_A$ and $S_A$ coincide. The phase vanishes on all three normalizers. This proves the claim.

The two other blocks enter cyclically. The proof does not require the $Z$ generators to be light. It excludes a nonzero cubic cross-block phase even with a diagonal Clifford correction, since the mixed third differences of that correction vanish. The claim does not exclude circuits with reuse of a physical qubit, gauge fixing, restricting the input logical space, or arbitrary local-unitary conjugations. Zero-syndrome weight-three words are a real exception, even if they are stabilizers.

## 2. A finite lower bound beyond depth one

Run both checks here with Python 3.10 or later.

    python3 -B verify_ccz.py
    python3 -B involution.py

The scripts use the standard library. The first takes the first five triples of polynomials in [Menon et al., Table 2, version 2](https://arxiv.org/html/2508.10714v2) and a positive control from [Menon et al., Table II](https://arxiv.org/pdf/2610.10731#page=15). The first five have $k=6$. The control has $k=3$. The code constructs both check matrices and verifies the no-small-dependency condition in Section 1. It does not recompute the distances of these published examples.

**Finite claim.** On each of the five $4+2+2$ examples, there is no nonempty binary CCZ pattern on three copies invariant under simultaneous translations by the displayed group with at most three incidences at every physical qubit that preserves the full codespace. Thus the CCZ depth is at least four under this symmetry, including when the individual layers may break symmetry. The bound concerns net CCZ patterns after identical pairs cancel. It leaves open arbitrary patterns of depth two or three. It does not certify that the published upper bound of eight is tight.

| Block length | Rank $H_X$ | Rank $H_Z$ | Normalized tuples tested after pruning | Preserve code | Nonzero logical form |
|---:|---:|---:|---:|---:|---:|
| 48 | 14 | 28 | 319 | 0 | 0 |
| 84 | 26 | 52 | 784 | 0 | 0 |
| 108 | 34 | 68 | 1,298 | 0 | 0 |
| 240 | 78 | 156 | 6,400 | 0 | 0 |
| 480 | 158 | 316 | 25,600 | 0 | 0 |
| 81 control | 26 | 52 | 729 | 8 | 8 |

**Why the enumeration covers the specified search.** The coordinate $q=(i,g)$ has sector $i$ and group element $g$. If $P_i$ is polynomial support, an X check at zero has coordinates $(i,-p)$ for $p\in P_i$. Invariance partitions a pattern into orbits

$$((i,g),(j,g+u),(k,g+v)),\qquad g\in G.$$

An orbit contributes one incidence to every qubit of each of the three participating sectors. Identical orbits cancel in pairs. A sector in a block can occur at most three times. Independent translations of blocks two and three let us normalize the first chosen orbit to $u=v=0$. Repeated types can lead to multiple representations. Counts are search tuples, not numbers of equivalence classes.

Each single-sector constant belongs to $N$ since all three polynomials have even weight. Let $V_{i,g}$ be the column evaluating a basis of $N$ on $(i,g)$. Contract the gate with a constant on the third sector, the zero X check on the first block and a general vector of $N$ on the second, and then exchange the first two blocks. The combined signature of the other pair is

$$\sigma(i,j,u)=\left(\sum_{p\in P_i}V_{j,u-p},\ \sum_{p\in P_j}V_{i,-u-p}\right).$$

For each sector of each block, its incident signatures must XOR to zero. The relevant differences are $v-u,v,u$ for the three possible fixed blocks. The program checks that no signature is zero on these inputs. Thus an active sector has either two equal signatures or three distinct ones summing to zero. It generates every compatible multiset of pairs of sector labels and intersects the three sets of incidence constraints. Two identical type triples at two shared vertices of degree two with injective shift signatures are forced to be identical orbits, since any two relative differences determine the third. Such repetitions are removed. A backtracking search assigns the two shifts per orbit, testing whether each partially specified signature sum can still vanish. No metric, routing or gate-coloring assumptions are used.

For each remaining pattern the program contracts the zero X check in each slot separately against two full bases of $N$. The other checks follow by translation. A second implementation expands physical hits at that check, contracts with a separately assembled basis of X stabilizers and logical representatives, and checks membership of the output in $\operatorname{row} H_Z$. The script stops if the two tests disagree. Only surviving patterns are evaluated on a logical basis. The positive control has one orbit for each permutation of the three sectors. Even and odd permutations give two disjoint physical layers.

## 3. The balanced product can erase the classical short word

Over $\mathbb F_2[x]/(x^{16}-1)$ use

$$A=(1+x^8)(1+x^2),\quad B=1+x,\quad C=1+x^5.$$

Use the degree-one Koszul code. The classical word $1+x^8$ lies in $\ker A$. It gives a quantum boundary since $p=\sum_{i=0}^7x^i$ satisfies $Bp=1+x^8$ and $Ap=(1+x^2)\sum_{i=0}^{15}x^i=0$. Thus $\partial_2(p e_{AB})=(1+x^8)e_A$. In fact $B$ divides both other entries, so invertible elementary row operations over the ring change the tuple to $(0,B,0)$ and give $k=3$. These operations do not preserve distance.

The second script proves $d_X=8,d_Z=4$ by exhaustive syndrome collisions. For each half of a prospective logical operator it stores the syndrome and parities against the full opposite normalizer. Equal syndrome and different parities characterize a nontrivial logical difference. Storing only the first minimum-weight entry at each syndrome suffices. For any pair with different tags at least one differs from that entry, and the replacement cannot increase total weight. The first and second radii are four and two, so witnesses at eight and four finish the proof. Qubits are numbered from zero in sector-major order. Witnesses are $X$ on $\{0,3,8,11,18,23,29,40\}$ and $Z$ on $\{0,2,4,6\}$.

The script tests both displayed offsets 8 and 2 for the symmetric formula of [Menon et al., Appendix D, Proposition 5](https://arxiv.org/html/2508.10714v2). Both yield zero phase on $N^3$. For offset 8 this also follows algebraically. Write $t=x^8$ and let $f$ be a cocycle. From $B^* f_A=A^* f_B$ one has $f_A=(1+x^{-1})(1+t)f_B$ up to a constant word. Therefore $tf_A=f_A$. In each permutation the two non-A slots are filtered by translates of $1+t$, and the A slot is already fixed by $t$. The sum over $G$ cancels in $t$-pairs. This example tests a possible extension of the classical distance bound in [Tiew and Breuckmann, Theorem IV.3](https://arxiv.org/pdf/2602.23307#page=24). It does not contradict their classical theorem or exhibit a logical CCZ.


## 4. A family of twisted cubulations with a four-layer gate

For every integer $r\ge2$ set $b=2r^2$, $d=2r-1$ and choose $a=2r$ or $2r+1$. The construction gives binary CSS codes with

$$n=3ab,\qquad k=3,\qquad d_X=2r^2,\qquad d_Z=2r.$$

The X and Z checks have weights six and four. On three copies the gate below has $9ab$ physical CCZs in four disjoint layers with the same nine logical tensor entries throughout the family. The proof uses all translates of two short base loops. This avoids enumerating subsets of the base.

Run `python3 -B twisted.py` for the six cyclic cases at $r=2,3,4$ and the three centered cases from the manuscript. The counts below compare the two constructions at fixed distances and logical operation. Qubits are per block and CCZ counts are for the full three-block operation.

| $r$ | $(d_X,d_Z)$ | Qubits, odd → even | Physical CCZs, odd → even | Reduction |
|---:|:---:|---:|---:|---:|
| 2 | (8,4) | 120 → 96 | 360 → 288 | 20.0% |
| 3 | (18,6) | 378 → 324 | 1,134 → 972 | 14.3% |
| 4 | (32,8) | 864 → 768 | 2,592 → 2,304 | 11.1% |

The relative reduction is $1/(2r+1)$ and tends to zero. The even version attains $n=3d_Xd_Z$, a lower bound **within this grid construction** since a fiber cycle costs $a$ and its dual section costs $b$. There is no comparison here with the best available implementations at matched logical failure rate. The count excludes routing, state preparation, syndrome extraction, decoding, and recovery. No economic value follows from these counts alone.

**The two grids.** For odd $a$ use $G=C_a\rtimes C_b$ with generators $R,s$ of orders $a,b$ and $sRs^{-1}=R^{-1}$. Use $A=R+R^{-1}$, $B=1+s$ on the left and $C=1+s^d$ on the right. The first two commute by inversion symmetry. The underlying group-algebra terms on the left do not commute pairwise. A vertex $(x,j)$ represents $R^{2x}s^j$. The horizontal edge with endpoints $x,x+1$ has group label $R^{2x+1}s^j$.

For even $a$, doubling the first coordinate is no longer bijective. Instead define the cubical complex directly and shift the reflection by one step so it still fixes an edge midpoint. In both cases the vertices are in $\mathbb Z/a\times\mathbb Z/b$. Write $\epsilon=0$ for odd $a$ and $\epsilon=-1$ for even $a$. The edge maps are

$$h(x,j)=(x+1,j),\quad v(x,j)=(\epsilon-x,j+1),\quad w(x,j)=(x,j+d).$$

The $hv$ square has reversed top edge because $v h=h^{-1}v$. The other two squares are ordinary. For odd $a$ the square boundaries give the degree-two Koszul columns with the $h$ edge relabeled by its center in every cell containing $h$. In both cases the $w$ direction commutes with the maps and preserves the $hv$ faces. Use vertex stars for X checks and face boundaries for Z checks.

The space is a circle bundle over the square torus with period lattice $\Lambda=\{(i,j):i+dj=0\bmod b\}$. A base period reflects the fiber when $i$ is odd. There is a section through the midpoint of the horizontal edge starting at $x=\lfloor a/2\rfloor$ for odd $a$, or at $x=a-1$ for even $a$. Write $F$ for the cochain marking just this edge in every fiber. It is dual to the section and evaluates to one on the fiber. Write $Y,Z$ for the pullbacks of the base classes evaluating a period as $(i+dj)/b$ and $j$ modulo two. The fundamental group is a split extension of the base group by the fiber group, with inversion acting trivially modulo two. Thus $F,Y,Z$ form a basis of degree-one cohomology over the binary field.

**Distances.** The shortest nonzero base period has length $2r$. Indeed $i-j$ is a multiple of $2r$, and if $i=j$ then $j$ is a multiple of $r$. The periods $(-d,1)$ and $(r,r)$ have length $2r$ and determinant $-2r^2$, so they form a basis. A loop with zero integral base winding and nontrivial fiber winding requires at least $a$ horizontal edges by lifting to the untwisted grid over the universal cover of the base. A binary cycle splits into loops, giving $d_Z\ge2r$. For odd $a$ the base loop $(-d,1)$ lifts to a loop at $x=0$ with nonzero $Z$ evaluation. For even $a$ the horizontal fiber already has length $2r$ and nonzero $F$ evaluation. This proves equality.

Every cocycle with nonzero fiber pairing costs at least $b$ by disjoint fibers, and $F$ attains this. Every other nonzero class has a representative of the form $\pi^*u+\delta f$ for a nonzero base class represented by $u$. Let $k$ count the fibers on which the binary function $f$ is nonconstant. Each costs at least two horizontal edges. Choose one of the two basis periods with $u$ evaluation one and a path of length $2r$ spelling it. Translate that path to every base vertex and lift from **every** vertex in the corresponding fiber.

For a constant starting fiber, the endpoint has the same $f$ value even when transport reflects the fiber. The lifted path therefore evaluates to one on the cocycle. This accounts for at least $a(b-k)$ traversals of active base-direction edges. At any fixed step of the word, translation on the base and transport in the fiber together permute all starting vertices. Thus a physical edge can occur at most once at that step, including for a backwards step. Its total multiplicity is at most $2r$. The weight is at least

$$2k+\frac{a(b-k)}{2r}\ \ge\ b.$$

Consequently $d_X=b$ for the whole family. The finite check lifts both words from every vertex, checks endpoint fibers and the two cochain evaluations, and counts the edge traversals.

**Diagonal.** Write $B,R',L,T$ for bottom, right, left and top edges of one reflected square $f$, with $T$ pointing from upper right to upper left. Use the usual interval diagonal $\Delta e=s(e)\otimes e+e\otimes t(e)$ and the square diagonal

$$\Delta f=\mathrm{LL}\otimes f+f\otimes\mathrm{UR}
+B\otimes R'+L\otimes T+T\otimes T.$$

Here LL and UR are the lower left and upper right vertices. The extra term supplies the two endpoint changes for the reversed edge. Applying the boundary directly gives $\Delta\partial f$. The diagonal is carried by the cell closures, so it agrees with the topological diagonal up to chain homotopy by the acyclic carrier argument. Tensor with the $w$ interval and iterate with $(\Delta\otimes 1)\Delta$. For each of the three ordered edge pairs $(e,f')$ in the square formula use the triples

$$\big(W_{s(e)},w e,w f'\big),\quad
\big(e,W_{t(e)},w f'\big),\quad
\big(e,f',W_{\mathrm{UR}}\big),$$

where $W_p$ is the third-direction edge at vertex $p$. There are nine gates per cube. The six edge-type permutations and three permutations of $(w,h,h)$ fit in four layers. Put even permutations of $(h,v,w)$ in one layer. Put odd permutations in the layer indexed by the slot of $h$. Put each exceptional triple in the layer indexed by the slot of $w$. For each ordered type, each participating edge position is the image of the cube index by a permutation of the vertices. In a layer indexed by a slot, its odd permutation uses $h$ there and its exceptional triple uses $w$ there. In the two other slots only the exceptional triple uses $h$. This proves disjointness for every size. The script checks physical disjointness and the full trilinear descent test on all generators.

**Logical action.** The normal line to the midpoint section reverses orientation precisely for periods with odd $i$. Since $b$ is even and $d$ is odd, this is equivalent to odd $j$, so its first Stiefel–Whitney class is the restriction of $Z$. The mod-two self-intersection formula gives $F^2=FZ$. Also $Y^2=Z^2=0$ by pullback from the torus, and $\int FYZ=1$ by evaluating the two base classes on the section. The nonzero entries are precisely the six permutations of $(F,Y,Z)$ and the three of $(F,F,Y)$. In particular $T(F+Y,F+Y,F+Y)=1$. This differs from the alternating triple form of the ordinary three-torus under a common change of basis. [Theorem 23](holonomy_winding.pdf#page=36) strengthens this distinction to arbitrary separate unitaries before and after the operation. Equivalence with additional entangling operations is a separate question. There are nine nonzero entries, with shared logical variables. One can restrict to one CCZ by choosing one direction per block and fixing the spectators. The result is a witness for compatibility of a noncommuting support with a local gate, with no claim of high rate, two-sided single shot or optimal depth. General manifold gates precede this example, including [Zhu et al.](https://arxiv.org/abs/2310.16982). See also [Cups and Gates I](https://arxiv.org/abs/2410.16250) for the cohomological construction of diagonal logical operations.

## 5. Erasure comparison at the same physical error rate

Erase each data qubit of **one idle block** independently with probability $p$, with erasure locations known. Let $P_a(p)$ be the probability that exact recovery is impossible. This is a question about the code, independent of any decoder. It leaves out gate faults and measurement errors. We compare the same $r$ and the same $p$ in both grids.

**Claim.** With $D=2r$, as $p\to0$ at fixed $r$,

$$P_a(p)=A_a p^D+O_r(p^{D+1}),\qquad A_{D+1}-A_D=r\binom{2r+1}{r}>0.$$

For $r=2,3,4$ the even grid has strictly smaller failure probability on the full interval $0<p\le10^{-3}$. The final columns give uniform bounds after dividing both probabilities by $p^D$, rounded outwards.

| $r$ | $A_{D+1}$ | $A_D$ | Odd grid lower bound | Even grid upper bound |
|---:|---:|---:|---:|---:|
| 2 | 76 | 56 | 75.997 | 56.439 |
| 3 | 393 | 288 | 392.922 | 293.052 |
| 4 | 2,776 | 2,272 | 2,772.148 | 2,430.946 |

**Counting the smallest failures.** A known erasure is uncorrectable precisely when the erased set supports a nontrivial logical Pauli. Indeed products of errors span the operators on that set. Compression of each Pauli to the code vanishes for a nonzero syndrome, is scalar for a stabilizer and is nonscalar for a nontrivial logical Pauli. This is the quantum error-correction criterion. For CSS checks the two components separate, as in [Delfosse and Zémor, Proposition 1](https://www.rintonpress.com/xxqic13/qic-13-910/0793-0826.pdf#page=8). Since $d_X=b>D$, a failure on $D$ edges must be a nontrivial Z cycle. Such a cycle is simple, since otherwise splitting off a simple nontrivial component would contradict the minimum distance.

The shortest nonzero base periods, up to simultaneous sign, are

$$ (1-D,1),\qquad (1-r,r+1),\qquad (r,r). $$

Indeed $i-j$ is zero or $\pm D$. In the second case choose the negative sign, so that $0\le j\le D$ and $j\equiv1\bmod r$. All three periods are nonzero modulo $2\Lambda$ by minimality. For each $(i,j)$, a shortest loop projecting to it uses only base edges, with $\binom{D}{|i|}$ orders of the steps. There are $b$ starting base vertices. There are $a$ closing fiber lifts if $i$ is even, and $a\bmod 2$ if $i$ is odd, by the fixed vertices of the chosen reflection. Each support is counted exactly $D$ times by cyclic rotation since the sign already fixes its orientation. At zero base winding only a horizontal fiber can contribute, and only for $a=D$. Hence

$$ A_a=b\,\mathbf 1_{a=D}+\frac bD\sum_{i\in\{1-D,1-r,r\}}\binom{D}{|i|}\begin{cases}a&i\text{ even},\\ a\bmod 2&i\text{ odd}.\end{cases} $$

Every lift count increases by one when passing from even to odd. The first binomial term then cancels the lost $b$ fibers and Pascal's identity gives the claimed difference. The verifier independently enumerates undirected simple cycles through length $D$ and tests all three cohomology pairings.

**Uniform bounds.** Distinct minimum supports have union of size at least $D+2$, since their symmetric difference is a nonempty cycle of even weight in a simple graph. Inclusion-exclusion through pairs gives

$$P_{D+1}(p)/p^D\ge A_{D+1}-\binom{A_{D+1}}2 p^2.$$

On the even grid a nontrivial simple cycle of length $D+1$ must have exactly one horizontal step. With zero base winding the base word has even length, and the number of horizontal steps must also be even since the fiber length is even and transport around a null base word preserves the horizontal orientation. With nonzero base winding at least $D$ base steps are needed, and their number is even since both base steps change the base vertex by an odd number modulo even $b$.

Rotate the single horizontal step to the beginning and choose the base orientation as above. Closing the lift requires odd $i$, and for either horizontal direction the starting position solves $2x\equiv-1\mp1\bmod a$, with two solutions. Hence the number of such cycles is at most

$$ H=4b\sum_{\substack{i\in\{1-D,1-r,r\}\\ i\ {\rm odd}}}\binom D{|i|}.$$

At length $\ell\ge D+2$ at most $6m\,5^{\ell-1}/(2\ell)$ simple cycles exist, by counting nonbacktracking walks from the $m=bD$ vertices and dividing by the choices of root and orientation. For X failures at least $b$ erasures are needed. Summing these upper bounds for $p<1/5$ gives

$$P_D(p)/p^D\le A_D+Hp+\frac{6m\,5^{D+1}p^2}{2(D+2)(1-5p)}+\binom{3m}{b}p^{b-D}.$$

The upper bound increases and the lower bound decreases with $p$. The script compares the two at $1/1000$ in exact rational arithmetic. This proves the interval assertion without sampling. It does not determine a threshold as $r$ tends to infinity.
