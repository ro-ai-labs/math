# Comparing the two reflected grids at every distance

Use the grids and notation of [Sections 4 and 5](README.md#4-a-family-of-twisted-cubulations-with-a-four-layer-gate). Write $D=2r$, $b=2r^2$, $r\ge2$. The fiber has $a=D$ or $D+1$ vertices. Let $P_a(p)$ be the probability that independent erasures of probability $p$ on the data qubits of one idle block, with locations known, make exact recovery impossible.

**Theorem.** For every $r\ge2$,

$$P_D(p)<P_{D+1}(p)\qquad\text{if}\qquad 0<p\le\min\{1/500,1/(10D)\}.$$

This includes $p=0.002$ through distance 50. The interval shrinks with $D$. It gives no fixed threshold or circuit noise comparison.

## Which cycles need comparing?

Put $B=\binom D{D/2}$ and $H=bB/D$. Measure all probabilities below in units of $Hp^D$. By Section 5 the difference in the two sums of minimum Z cycle probabilities, odd minus even, in these units is

$$\frac{A_{D+1}-A_D}{H}=\frac{2r+1}{r+1}\ge\frac53.$$

The difficulty is that both sums are much larger than their difference. We match the largest family of longer cycles across the two grids before taking error bounds.

Consider a simple cycle of length $L=D+t$ with $0\le t\le D-3$. Its base displacement $(i,j)$ is a period in $\Lambda$. For a nonzero period, at least $D$ steps are base steps. As $L<2D$, the period is nonzero modulo $2\Lambda$ and the cycle is logical. Up to sign the possibilities are

$$ (1-D,1),\quad (1-r,r+1),\quad (r,r),\quad (1,D+1). $$

The last needs $t\ge2$. Indeed $i-j$ is $0$ or $\pm D$. In the first case $r\mid j$, and for $i-j=-D$ we have $j\equiv1\bmod r$. The length bound excludes $j=1-r$. Exactly one of the two middle periods has even $i$, and it is the only nonzero period on this list with even $i$.

For even $i$ the fiber transport preserves orientation. A rooted word in the six signed directions closes precisely when the signed horizontal displacement in the transported frame is zero, since there are at most $t<D$ horizontal steps. Simplicity is also independent of the fiber size and starting vertex. Indeed, at any repeated base vertex the two complementary arcs have period displacements adding to $(i,j)$. At least one of the two has zero period since $L<2D$. Its horizontal displacement is again smaller than $D$ in absolute value, and equality of its two endpoints in the grid is equivalent to zero displacement. Thus every such simple closed word has $D+1$ lifts per base vertex in the odd grid and $D$ in the even one. Dividing by $2L$ for rooting and orientation preserves the comparison.

Take as odd-grid witnesses all minimum cycles and all these simple cycles with $1\le t\le D-3$ and even $i$ of nonzero base period. Their probability sum covers the corresponding even-grid terms with the stated margin $5/3$. We next bound the other even-grid failures and the losses from overlaps between odd-grid witnesses.

## Upper bounds for the remaining even-grid failures

Use $x=6p$ and write $W_t=\binom{D+t}t x^t$, $W=\sum_t W_t=(1-x)^{-D-1}$. For a fixed signed displacement of length $D$, mark the first $|i|$ steps in the correct first base direction and the first $|j|$ in the correct second direction. There are at most $\binom{D+t}t$ choices of unmarked positions and $\binom D{|i|}$ orders of marked letters.

**Reflected periods.** Here $i$ is odd. The closing equation on the even fiber has at most two solutions and requires an odd number of horizontal letters, since the reflection is $u\mapsto-1-u$. As both base directions change base parity, $t$ is odd. At most half of the $6^t$ unmarked words have odd horizontal count, by the binomial theorem. The factor two for lifts therefore cancels. For the last period on the list use $D+2$ marked steps and $t-2$ unmarked ones. Counting $b$ base vertices and both orientations, dividing by $2L$, and summing gives an upper bound

$$\left(1+\frac{D}{B}+\frac{D+2}{B}p^2\right)\frac{Q-Q^{-1}}2,\qquad Q=(1-x)^{-D-3}.$$

Indeed the odd part of $(1-x)^{-D-3}$ is at most $(Q-Q^{-1})/2$, and the two reflected periods of length $D$ have binomial coefficients at most $B$ and $D$.

**Zero base period.** A logical loop of zero base winding winds nontrivially in the fiber. Mark $D$ horizontal steps with the same transported sign. Given that sign and the unmarked letters, the marked letters are forced, since the earlier reflection parity is known. Counting the two signs and $bD$ roots, then dividing by $2L$, bounds the terms with $t\ge1$ by $(D/B)(W-1)$.

**Long cycles.** At $t\ge D-2$ use all nonbacktracking walks as in Section 5. Their contribution is at most

$$\frac{3D\,5^{D-1}(5p)^{D-2}}{B(1-5p)}<0.026.$$

At $p=1/500$ the expression decreases with even $D$ starting at four.

**X failures.** In the graph joining edges on a common face, degrees are at most 12. Each connected component of a cocycle support is a cocycle since no face meets two components. A nontrivial cocycle therefore contains a connected set of $b=d_X$ edges. From a given root at most $\binom{12b}{b-1}\le(12e)^b$ such sets occur. To encode one, explore it in breadth-first order, marking which of the 12 neighbor slots of each visited vertex discover a new vertex in the set. Pad missing slots by zeros. Hence for $D\ge6$ the normalized contribution is at most

$$\frac{3Db\,33^b p^{b-D}}H\le 3Db\,\big[500(33/500)^{D/2}\big]^D<0.003.$$

The bracket is below $0.144$ already at six and decreases. At $D=4$ the bound $\binom{96}{8}p^4/12<0.177$ suffices.

## Controlling the odd-grid witnesses

At each $t$ the normalized witness sum is bounded by

$$ (D+1)W_t+\mathbf 1_{t=0}(1+D/B). $$

This follows from the same marking argument for the one unreflected period, allowing all six choices at each unmarked step. The extra term accounts for the two reflected shortest periods, each with a single closing lift per base vertex on the odd grid. Thus the whole sum is at most $3D$ since $W<1.86$ and $D/B\le2/3$. We count only outcomes with exactly one erased witness. For each witness subtract the probability that it and at least one other witness are erased. Vertex-disjoint pairs cost at most $9D^2 H p^D<10^{-6}$ in our units by independence and the union bound, using $B\le2^D$.

Condition on an erased witness of length $D+t$. Any other erased witness meeting it uses either two successive outside edges starting on the given cycle, or a chord. The two-edge paths cost at most $20(D+t)p^2$ by the degree bound six. To count chords, note that the two cycles cut out by a chord add to a nontrivial cycle. At least one has length at least $D$, so the other uses an arc of length $2\le l\le t+1$. The short cycle has length at most $t+2<D$, hence zero base displacement. Mark $D$ forward steps as above. At least $(l-1)/2$ steps in the arc must be unmarked, since its displacement has norm at most one. Among all forward arcs of length $l$ each unmarked edge occurs $l$ times. Thus at most $2t$ arcs work for $l=2$ and at most $3t$ per length for $l\ge3$. Each arc determines at most one chord. This gives a conditional bound

$$20(D+t)p^2+(3t^2-t)p$$

for the existence of another touching witness. Multiply these conditional bounds by the respective witness probabilities to bound the loss.

For clarity, set $\alpha=(D+1)x/(1-x)$ and $\beta=(D+2)x/(1-x)$. The first two factorial moments of $W_t$ are $W\alpha$ and $W\alpha\beta$. The normalized loss from touching witnesses is therefore bounded above by

$$ (D+1)W\big[20p^2(D+\alpha)+p(3\alpha\beta+2\alpha)\big]+20(1+D/B)Dp^2 < 0.85.$$

Indeed $\alpha<0.62$, $\alpha\beta<0.392$, $W\le e^\alpha<1.86$, and $(D+1)p\le0.102$.

## Adding the bounds

For $D\ge10$, $D/B\le0.04$ and $Q\le\exp((D+3)x/(1-x))<1.91$. The reflected and zero-period terms are below $0.723$ and $0.035$. Including long cycles, X failures and witness overlaps gives less than $0.723+0.035+0.026+0.003+0.85+10^{-6}<5/3$. For $4\le D\le8$, $Q<1.15$ and $D/B\le2/3$. The corresponding sum is below $0.235+0.101+0.026+0.177+0.85+10^{-6}<5/3$. In both ranges a positive part of the minimum-cycle margin remains, proving the comparison.
