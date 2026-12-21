# A degree-one period for the complex cubic of discriminant −31

## What the experiment establishes

I propose reconstructing the **trace of a norm-one unit from its archimedean absolute values**, and testing whether the results over the cyclotomic tower form one Coleman power series. The recovery uses the real embedding of a cubic algebra to recover information about its complex pair. The first field recovered is outside $K\mathbf Q^{\rm ab}$. The all-level statement and a direct construction on an arithmetic quotient remain research problems.

The scripts compute Hecke derivatives directly. They do not evaluate elliptic gamma products, assume an identity between their phases and algebraic numbers, or use Paper 13 distributions as inputs. This is an independent benchmark for a future construction. The letter $u$ denotes the choice with positive logarithm at the selected complex place. In the convention with a minus in Stark's formula, use its inverse.

Run the following from this directory with PARI/GP. The first command uses the cached numerical derivatives. The second recomputes them from the cubic field and ray modulus, then runs the same tests. The larger stack is for the Hecke calculations.

~~~sh
gp -q -f -s 512M recover.gp
gp -q -f -s 512M periods.gp recover.gp
~~~

Look for the final PASS and no GP error messages. The cache contains five approximate derivatives and no target units. In the output, the suffixes in T3, b3, T9 and b9 indicate the real cyclotomic degree. The subscripts in $A_n$ count layers starting at zero. PARI/GP 2.13.3 was used. The output of the fast run is in results.txt.

## 1. Four different ranks

For a nontrivial finite order character of a complex cubic field, take $S$ to contain the infinite and ramified places. Write $s$ for the number of unramified finite places in $S$ with character value 1. Tate's formula reads
$$
  \operatorname{ord}_{0}L_S=1+{\bf1}_{\chi_\mathbb R=1}+s.
$$
At a ramified place use decomposition-group invariants. There is no Frobenius Euler zero there for a ramified one-dimensional character. The identity follows as well from the gamma factors and nonvanishing at 1 for the primitive nontrivial character. For odd $\chi$ the regulator has dimension $1+s$ on the $\chi$ part of the $S$-units upstairs. This dimension counts neither the unit rank downstairs nor the degree of an arithmetic group cocycle.

* Ordinary norm-one units downstairs have rank one. After discarding torsion the group is infinite cyclic. Its cohomological dimension is one. Hence an honest degree-two cohomology class restricts to zero with **any** coefficient module. The alternating ordinary-unit torus period has no second independent direction.
* When $p$ has two primes, the full group of $p$-units downstairs has rank three. The norm-one kernel and the quotient by rational $p$-powers have rank two, commensurable up to finite groups. A generator of a single prime power generally has determinant different from one. Use the norm-one torus or specify a projective/GL action and central character.
* The affine building for $\mathrm{PGL}_3$ has dimension two. The torus $(\mathbf Q_p^\times\times \mathbf Q_{p^2}^\times)/\mathbf Q_p^\times$ has split rank one. A valuation direction can translate along the building. In an equivariant double complex a total 2-class needs pieces in bidegrees $(0,2),(1,1),(2,0)$ and compatibility also on the chambers. The finite homotopy identities of Paper 13 do not supply this descent.
* On the torus of $p$-units, a scalar period twisted by a nontrivial finite character can vanish for another reason. A generator acting by a scalar different from one makes the characteristic-zero Koszul complex acyclic. One must check the actual twist and any compensating coefficient action. Passing to the kernel and projecting back can kill the period.

If no finite place contributes, there is a complex first derivative. If just one contributes, write $v$ for it and $S'=S\setminus\{v\}$. For an odd character,
$$
  L_S''(0,\chi)/2=\log Nv\, L_{S'}'(0,\chi).
$$
The mixed regulator is one archimedean row and one valuation row. This equality alone gives no $p$-adic derivative theorem. A second weight derivative remains in group degree two. A scalar second derivative also needs an actual weight family, an obstruction calculation, and a comparison with the determinant. The classical [Dasgupta–Spieß regulator construction](https://arxiv.org/abs/1705.09432) uses local classes for a totally real base. The lifting results of [Pollack–Pollack](https://dpollack.web.wesleyan.edu/papers/OMS.pdf) and [Williams](https://arxiv.org/abs/1602.06110) address overconvergent lifts under operator and slope hypotheses. They supply no such comparison here.

For a finite conductor supported at one degree-one prime of norm $N$ and the residue character of Paper 13, the product of the two values at primes over 3 is the character on $(3)$, up to inversion. It equals 1 at **both** levels 11 and 13, since $3=2^4\bmod13$ and 3 is a square modulo 11. Thus for the full set over 3 these examples have either zero or two split primes, assuming this exact ray character with no other contribution on $(3)$. This is distinct from a Dirichlet character pulled back by the norm. For that pullback the local values would be $\eta(p),\eta(p)^2$.

For example, write $d(t)=d_0+t d_1+t^2d_2+\cdots$ for the cochain differential in a proposed weight family. A lift $\Phi_0+t\Phi_1+t^2\Phi_2$ must solve
$$
 d_0\Phi_1=-d_1\Phi_0,\qquad d_0\Phi_2=-d_1\Phi_1-d_2\Phi_0 .
$$
The right sides present obstructions in degree three. Include the deformed Hecke equation as well. If a family exists, only a leading term whose lower terms have been killed or canonically trivialized defines the intended associated-graded object. In a multidimensional weight space $I^2/I^3$ records symmetric products. It does not impose the alternating law of an exterior regulator. A determinant needs two labelled rows and their compatibility. A one-row contraction at the split finite place is the simplest control.

At the inert prime 3 the fields $-23$ and $-44$ from the question avoid the boundary issue, as seen by reducing $X^3-X-1$ and $X^3-X^2-X-1$ respectively. The fields $-31$ and $-367$ have type $(1,2)$ at 3. In the latter type a proposed rigid meromorphic class needs both a genuine degree-two cycle and a specialization that deals with the boundary. Meromorphicity alone handles neither.

## 2. A no-go result for a natural coefficient module

A Drinfeld point in dimension two has three coordinates linearly independent over $\mathbf Q_p$. An eigenrow from a completion of degree one or two always has a rational kernel. At a quadratic row its kernel is a single projective point and the ratio of conjugate linear forms has no continuous extension there. Blowing up keeps directional data. The quadratic boundary strata are indexed by rational subspaces, and fixing one stratum reduces the acting group to a parabolic. Even at an inert cubic prime, where the point is available, the ordinary unit group still has rank one.

[Gehrmann](https://arxiv.org/abs/2012.07402) identifies invertible rigid functions modulo constants via the dual of the **maximal-parabolic generalized Steinberg** representation, namely total-mass-zero distributions on hyperplanes. At rank two this differs from the full flag Steinberg representation. The familiar degree-two log-rigid construction already has a close precedent in [Roset–Xu](https://arxiv.org/abs/2512.11514) for totally real fields and inert primes. [Darmon–Vonk](https://www.math.mcgill.ca/darmon/pub/Articles/Research/69.DV1/paper.pdf) work in degree one for a different group, and [Darmon–Gehrmann–Lipnowski](https://arxiv.org/abs/2308.14433) use orthogonal geometry and special divisors. Meromorphic functions involve a divisor problem additional to the unit problem.

**Lemma.** Let $\Delta=\Gamma'_0(N)\subset\mathrm{SL}_3(\mathbf Z)$ and $\widetilde\Delta=\Gamma'_0(N;\mathbf Z[1/3])$. Let $\eta$ be either Paper 13 character evaluated on the upper left entry. Let $X$ be the projective plane over $\mathbf Q_3$ or its dual. With $E$ a finite extension of $\mathbf Q_3$ containing the values, let $M$ be bounded $E$-measures on $X$ of mass zero, twisted by $\eta$. Then
$$
 H^1(\Delta,M)=H^1(\widetilde\Delta,M)=0.
$$
The same argument applies to the unrestricted inverse limit of finite-level masses. It also works for the integral subgroup with the additional parahoric at 3.

**Proof.** Project a cocycle to the augmentation subspace of the finite permutation module at each projective level $3^r$, twisted by $\eta$. The action factors through a finite quotient. Its kernel has finite abelianization by property (T), as in [Bekka–de la Harpe–Valette, Corollary 1.7.2](https://metaphor.ethz.ch/x/2017/hs/401-3370-67L/sc/Bekka.pdf#page=73). Thus the additive cocycle vanishes on the kernel. Finite-group averaging in characteristic zero gives a primitive. By the Chinese remainder theorem and surjectivity of reduction there is an element congruent to the identity modulo $3^r$ and to $\operatorname{diag}(-1,-1,1)$ modulo $N$. It acts as $-1$ on this module. Hence the primitive is unique and equals $-1/2$ times the cocycle on this element, in the convention $db(g)=gb-b$. The primitives are compatible. In the bounded case their bounds are uniform since $\Delta$ is finitely generated, acts isometrically, and a nonarchimedean cocycle is bounded on words by its maximum on a finite symmetric generating set.

Subtract this coboundary on the larger group. For $g\in\widetilde\Delta$ the remaining value at $g$ is fixed by $\Delta\cap g\Delta g^{-1}$. This intersection contains the subgroup of $\Delta$ sufficiently close to the identity at 3, since $g$ preserves the tame condition. The same Chinese remainder argument kills the value at every finite level. This proves the lemma.

This argument controls masses on locally constant functions. Derivatives of locally analytic functions, divisors, nontrivial extensions, and other twists require separate arguments. The proof does not establish that the additive class of Paper 13 vanishes on its ambient group.

## 3. The quadratic ray field and a provable base case

Take $f(X)=X^3+X-1$, $\theta$ its real root, $K=\mathbf Q(\theta)$, $\mathfrak q=(11,\theta-9)$, and include the real place in the modulus. The discriminant is $-31$, so $\mathbf Z[\theta]=\mathcal O_K$. The class number is one and $\theta$ generates the positive units. Its residue 9 has order 5 modulo 11. The narrow ray group is cyclic of order two. On ideals with positive generator $\alpha$ coprime to $\mathfrak q$, set
$$
  \chi((\alpha))=\left(\frac{\alpha\bmod\mathfrak q}{11}\right).
$$
The real component is odd. Over 3 the factorization is $(X+1)(X^2-X-1)$. The prime $(1+\theta)$ has norm 3 and value $-1$ since $1+9=10$. The other prime has norm 9 and value $-1$ since $\chi((3))=1$. Both give a factor 2 when omitted at zero.

In the basis $(1,\theta-9,\theta^2-4)$ the multiplication matrix and its ray subgroup are
$$
 G=\begin{pmatrix}9&-77&-44\\1&-9&-5\\0&1&0\end{pmatrix},
 \qquad T=\langle G\rangle,\qquad T_{\mathfrak q}=\langle G^5\rangle .
$$
Thus $G\in\Gamma'_0(11)$ and $\eta(G)=1$. For a literal BCG computation use the positive ray generator at each modulus and the lattice for each ideal class. The periods below are normalized **per ray cycle**, with Fourier sums over ideal classes. They are not raw periods for $G$ obtained by dropping the index 5. At higher modulus the ray generator can change as well.

The base recovery returns $t=\theta+\theta^2$ and
$$
 d^2=t^2-4=-2-\theta,\qquad H=K(d),\qquad u=(t+d)/2.
$$
At the chosen complex embedding take $\operatorname{Im}\theta>0$ and choose $d$ so $|u|>1$. The local embedding chosen below is specified separately. The polynomial is
$$
 P(X)=X^6+2X^5+2X^4+X^3+2X^2+2X+1 .
$$
Indeed $\theta=2-(u+u^{-1})^2$, $c(u)=u^{-1}$ for $c(d)=-d$, and $N_{K/\mathbf Q}(-2-\theta)=-11$. The relative discriminant of the quadratic order is the prime $\mathfrak q$, hence it is maximal. The real place becomes complex. This proves the conductor and identifies the field by ray group uniqueness. Also $H$ is not contained in $K\mathbf Q^{\rm ab}$. The cubic has trivial intersection with $\mathbf Q^{\rm ab}$. A quadratic subextension there would be the base change of a rational quadratic extension. At the unramified rational prime 11, ramification after such a base change would affect all primes over 11, whereas here only $\mathfrak q$ ramifies.

The signatures are $(1,1)$ and $(0,3)$. Both class numbers are one, both roots-of-unity groups have order two, and
$$
  [\mathcal O_H^\times:\langle-1,\theta,u\rangle]=2.
$$
These are certified by the algebraic part of the script, including the determinant of the exact unit exponent vectors. Put $R_K=-\log\theta$ in the real embedding. Using the place over the real embedding and the selected place over the complex embedding, the determinant for $\theta,u$ in $H$ has magnitude $4R_K\log|u|$. Dividing by 2 and applying the analytic class number formula to $\zeta_H/\zeta_K$ gives
$$
 L'(0,\chi)=2\log |u|=0.55778182058681886578\ldots .
$$
This proves the base identity. At the primes over 3 the imprimitive answer is four times this value. An algebraic inverse or a root of unity is invisible to some conventions. Here inversion is fixed by the sign of the log, and the trace sign by $t_\mathbb R>0$. The usual auxiliary abelianity condition follows because $c$ lifts by sending a square root of $u$ to its inverse if the square root is not already in $H$.

**Independent rank-two control.** Replace 3 by 13 in $S$. The root 6 modulo 13 gives a nonsplit degree-one prime as $-8$ is a nonsquare. The degree-two prime splits since $(\frac{-11}{13})=-1$. Put $\pi=2u^3+u^2+1$ and $b=\pi/c(\pi)$. The two principal ideals are coprime of norm 169 and avoid the prime of degree one. They give valuations $+1,-1$ for $b$. With rows $\log|\cdot|_\mathbb C$ (squared modulus) and $\operatorname{ord}_{(\pi)}(\cdot)\log169$, the determinant on $u,b$ is $L'(0,\chi)\log169$. Omitting both primes gives $L_S''(0,\chi)/2=2 L'(0,\chi)\log169$. This comparison uses ordinary coordinates and makes no assertion about an integral equivariant Rubin lattice.

## 4. Recovering a trace without knowing a phase

Let $F$ be totally real, linearly disjoint from $K$, and let $E=KF$. We use $F=\mathbf Q$ or $\mathbf Q(\zeta_{3^{n+1}})^+$, for which $E$ has one real and two complex embeddings over each embedding of $F$. Suppose $z$ is a unit with $c(z)=1/z$ in $E(d)$ and $T=z+z^{-1}\in E$. Write $T_0,T_1,T_2$ for the three conjugates over $F$, with $T_0$ real and $T_2=\overline{T_1}$. At a chosen complex place set $r=\log |z|^2$ and $Y=2\cosh r$.

**Trace lemma.** The quadratic satisfied by $Y$ over the real copy of $E$ is
$$
 Y^2-BY+S-4=0,\qquad S=T_1^2+T_2^2,\quad B=T_1T_2 .
$$
Indeed its two roots are $z\bar z+(z\bar z)^{-1}$ and $z/\bar z+\bar z/z$. The discriminant is $(T_1^2-4)(T_2^2-4)$. If $z\ne\pm1$, this has square class $(-11)/(-2-\theta)$ in the real copy of $E$. In $K$ this is nonsquare by the valuation at the other prime over 11, and it remains so in the odd degree extension $E/K$. Hence this quadratic is minimal and unique. Now $S=\operatorname{Tr}_{E/F}(T^2)-T_0^2$, so
$$
             T_0^2=\tfrac12\operatorname{Tr}_{E/F}(S)-S .
$$
This is an exact inverse on the indicated algebraic locus. Even before identifying the field one can search for the quadratic and recover the square class of $T^2-4$. In this example the nonsquare check proves uniqueness after identifying the field. For a cyclotomic quadratic base change the discriminant can be a square, and uniqueness from this argument is lost.

The numerical step is a simultaneous integer relation. For $m=[F:\mathbf Q]$ put $w=\zeta_{3m}+\zeta_{3m}^{-1}$, or $w=0$ at the base, and use the $3m$ basis elements $\theta^a w^b$ with $0\leq a<3$ and $0\leq b<m$. Let $B_0$ be their values at the $m$ real places, and form the $m$ by $6m+1$ matrix
$$
 [B_0,\ -\operatorname{diag}(Y_j)B_0,\ (Y_j^2-4)_j] .
$$
LLL is applied to an identity matrix stacked above the scaled rounded rows. Require a monic relation, invert the trace, take an **exact** square root in $E$, check the coefficient $B$ again, and test the square class of $T^2-4$. The search does not use a unit basis in the target field. LLL by itself certifies neither minimality nor equality to a transcendental period. A failed search is inconclusive unless accompanied by rigorous bounds.

## 5. Cyclotomic Fourier normalization

Write $F_n=\mathbf Q(\zeta_{3^{n+1}})^+$, $E_n=KF_n$, $H_n=HF_n$, $m=3^n$. Set $\sigma$ to the automorphism induced by raising the root of unity to 2. Let $\psi_m$ be the even character modulo $3m$ with $\psi_m(2)=\exp(2\pi i/m)$, pulled back by the norm. For $m>1$ define
$$
 r_{n,j}=\frac1m\sum_{k=0}^{m-1}D_{n,k}\exp(-2\pi ijk/m),
 \quad D_{n,0}=4L'(0,\chi),\quad
 D_{n,k}=L'(0,\chi\psi_m^k)\quad(k\ne0).
$$
For nonzero $k$ use the primitive conductor of the twist. The factors at 3 are already absent. At $m=9$, $k=3$ thus reuses the conductor-9 derivative. No extra factor of two occurs because the two $c$-conjugates contribute twice the same signed log in the odd projection and the Stark denominator is 2. We use the inverse of the negative-log convention. Each $H_n$ has only the roots of unity $\pm1$. Indeed the quadratic $H_n/E_n$ ramifies selectively at 11, so adjoining a root of unity outside $E_n$ would force that quadratic to be cyclotomic over $K$. The fields $E_n$ have real places.

The analytic input also has a geometric interpretation. [Bergeron–Charollois–García, Theorem 3.2 and §4.2.6](https://arxiv.org/pdf/2311.04110) give the smoothed log-modulus formula and the gerbe background. At ray modulus $\mathfrak f$ take a suitable smoothing ideal $\mathfrak a$. For a character $\xi$ sum the log of the squared modulus of their values over the narrow classes $[\mathfrak b]$ with weights $\xi(\mathfrak b)$. Divide by $\xi(\mathfrak a)^{-1}-N\mathfrak a$. This gives the corresponding imprimitive derivative, by changing variables in the smoothed partial zeta function. The group sum must precede the final division. It is the metric that enters here. The modular transformation polynomial and choices of smoothing cannot be ignored to claim a scalar multiplicative one-cocycle. See also [Cocycle Relations and Elliptic Gamma Values](https://arxiv.org/abs/2610.10365) and [Zhang, Proposition 5.3](https://arxiv.org/abs/2611.33349).

The working conjecture asks for $A_n\in\mathcal O_{H_n}^\times$ with $c(A_n)=A_n^{-1}$ and $\log|\sigma^j A_n|^2=r_{n,j}$. If these signed log identities hold at all places then the norms are forced up to torsion by Fourier projection and Kronecker's theorem. For computation at $n=1,2$ I tried a stronger square ansatz $A_n=V_n^2$ to reduce heights. I used $r_{n,j}/2$ for $V_n$. This is an extra test, not a consequence of the norm law. The first layer also passes the direct test with unhalved logarithms. A failure of the square ansatz would warrant retrying the direct trace.

For $w=\zeta_9+\zeta_9^{-1}$ the recovered first layer is
$$
\begin{aligned}
 T_3&=20-13\theta-22\theta^2+(-1+3\theta^2)w+(-7+5\theta+7\theta^2)w^2,\\
 b_3&=4-19\theta+17\theta^2+(2\theta-3\theta^2)w+(-2+7\theta-6\theta^2)w^2,\\
 A_1&=((T_3+b_3d)/2)^2.
\end{aligned}
$$
The vectors printed for $T_9,b_9$ give the same formula for $A_2$ with $w=\zeta_{27}+\zeta_{27}^{-1}$, in increasing powers of $w$ with triples in the basis $1,\theta,\theta^2$. The exact identity $T_m^2-b_m^2 d^2=4$ and integral $T_m$ prove that $V_n$ and its inverse are integral. The scripts check exactly
$$
   N_{H_2/H_1}A_2=A_1,\qquad N_{H_1/H}A_1=u^4=:A_0 .
$$
The orientations of $b_m$ are selected by the first signed archimedean log, before testing the norms. The nontrivial automorphism tests rule out descent to the preceding layer. The largest numerical Euclidean error in the vectors of signed logs is below $10^{-150}$ in the recorded run. These figures are observed errors, not interval certificates. In particular neither the Stark identities at the two higher levels nor a phase identity for the complex gamma values follow from them.

## 6. The proposed cocycle and what would make it new

Use the prime $\mathfrak p_1=(1+\theta)$ over 3. Complete $H$ there to $L=\mathbf Q_3(i)$, $i^2=-1$, and take $u\equiv i\pmod3$. Denote the unramified Frobenius by $\varphi$, fixing the cyclotomic roots. Put $X=\zeta-1$ and
$$
  \lambda=(1+X)+(1+X)^{-1}-2=X^2/(1+X).
$$
Consider the multiplicative coefficient module of $f\in\mathcal O_L[[X]]^\times$ fixed under $1+X\mapsto(1+X)^{-1}$ and satisfying
$$
 f^\varphi=f^{-1},\qquad
 \prod_{\xi^3=1} f(\xi(1+X)-1)=f^\varphi((1+X)^3-1).
$$
Here $\varphi$ acts on coefficients. The invariant series have the form $F(\lambda)$. This follows also from the quadratic equation $X^2-\lambda X-\lambda=0$ and the basis $1,X$ over $\mathcal O_L[[\lambda]]$. With the trivial action of $T_{\mathfrak q}$ the desired period class lies in $H^1(T_{\mathfrak q},\mathcal C^-)$ for this coefficient module. Give the positive ray cycle $G^5$ the value $f$ and use powers for multiples of the cycle. Prescribe
$$
 F(\zeta_{3^{n+1}}+\zeta_{3^{n+1}}^{-1}-2)=\varphi^{n+1} A_n .
$$
This choice of generator packages periods already normalized as in section 5. It is not a trace formula asserting that the BCG classes themselves at all levels live on the same integral lattice.

An infinite compatible family would give the series by [Coleman's theorem, Sharifi §5.5](https://www.math.ucla.edu/~sharifi/notes/iwasawa.pdf#page=140), upon viewing the plus units in the full local cyclotomic tower. The local degrees in the two towers agree at every step starting with the extension from level 3 to level 9. The symmetries follow by uniqueness. In the branch reducing to 1, the norm relation at $X=0$ yields $F(0)=u^4$, since $F(-3)=u^{-4}$ and $F(0)F(-3)^2=F(0)^{-1}$.

At each finite level the unit gives a canonical Kummer class in $H^1(H_n,\mathbf Z_3(1))^-$, with the superscript referring to $c$. Equivalently this is the twisted group $H^1(E_n,\mathbf Z_3(1)\otimes\chi)$ by restriction and the invertibility of 2. Norm becomes corestriction. This is a genuine degree-one Galois construction. It is separate from the degree of the torus cycle. Shapiro would formally give an arithmetic-group class on $\Delta$ with coinduced coefficients from $T_{\mathfrak q}$. Such a construction by itself only repackages a chosen period. It gives no independent prediction. The research target is to define the series **before** computing $H$ or its units, using geometric data, and to prove the trace and norm conditions for all levels.

### A finite nonzero class and a local test

At level 9 put $\lambda_1=\zeta_9+\zeta_9^{-1}-2$, a uniformizer with polynomial $\lambda_1^3+6\lambda_1^2+9\lambda_1+3$. For $\sigma$ induced by 2, $\sigma\lambda_1=4\lambda_1+\lambda_1^2$. Direct reduction gives
$$
 A_1\equiv1+i\lambda_1+\lambda_1^2,\qquad
 \sigma(A_1)/A_1\equiv1+i\lambda_1^2\pmod{\lambda_1^3}.
$$
Thus $g\mapsto g(A_1)/A_1$ reduced to $U^2/U^3$ is nonzero in $H^1(C_3,U^2/U^3)$ with $U^j=1+\lambda_1^j\mathcal O_{L F_{1,3}}$. Indeed $C_3$ acts trivially on this quotient and the value on its generator is nonzero. The same expression is a coboundary in the full unit group. In addition $A_1$ is not a local cube, since any cube with residue 1 is 1 modulo $\lambda_1^3$. This verifies nonvanishing of its Kummer class independently of an analytic identity.

This leading test has a limitation. Modulo 9, $\theta=2$, $u=3+i$, $u^4=1-3i$. Write $A_1\equiv1+a\lambda_1\bmod\lambda_1^2$. The anti-involution gives $a^3=-a$ in the residue field. The norm is $1+3(a-a^3)$ modulo 9. To see the formula, write the unit as $a_0+a_1\lambda_1+a_2\lambda_1^2$ in the unramified coefficient ring, with $a_0\equiv1\bmod3$. The elementary symmetric functions of the three roots are $-6,9,-3$. All terms involving $a_2$ in the norm vanish modulo 9, and $a_0^3\equiv1$. The norm condition therefore forces $a=i$. Nonvanishing alone is a weak test.

At level 27 the quotient by 3 is $\mathbf F_9[\lambda_2]/(\lambda_2^9)$. The exact candidate there determines a longer required reduction of any interpolation, by applying $\varphi^3$ to $A_2$. With the same embedding one obtains
$$
 F(\lambda)\equiv1+i\lambda+\lambda^2+i\lambda^3+i\lambda^4
 -(1+i)\lambda^5+(-1+i)\lambda^6-\lambda^7-i\lambda^8
 \pmod{(3,\lambda^9)} .
$$
The independently useful logarithm benchmark is
$$
 \log_3 u\equiv259340114436\,i \pmod{3^{24}},\qquad
 \log_3 u\equiv-3i\pmod9 .
$$
The log is calculated by raising $u$ to $4\cdot3^{24}$ modulo $3^{48}$, subtracting 1 and dividing by $4\cdot3^{24}$. The first neglected exponential term vanishes at the stated precision. This is precision for the algebraic target, not for Paper 13 distributions.

### Decisive next checks

1. A direct local construction must have values in the unramified quadratic extension at $\mathfrak p_1$. A $\mathbf Q_3$-valued scalar on the rational eigenrow cannot equal this nonzero anti-invariant log. At $\mathfrak p_2$ the same obstruction is degree four versus degree two. Specify descent and Frobenius action on the coefficient module first.
2. Before matching data, fix the ray cycle, Frobenius convention, generator of the cyclotomic direction, trace sign, smoothing factors, and orientation. Test the displayed reduction through degree eight, with no free scalar. A change of local square-root embedding changes $i$ to $-i$.
3. At conductor 81 use $m=27$, real cyclotomic polynomial obtained by one more composition with $X^3-3X$, and 163 columns for the simultaneous relation. A holdout test is $N_{H_3/H_2}A_3=A_2$ and $\varphi^4 A_3$ agreeing through degree eight, before using that layer to predict coefficients through degree 26. The required precision depends on the heights. Failure to find a relation by LLL alone does not disprove anything.
4. A genuinely new global theory needs to control transport between ray cycles, including principal changes of ideal representatives, and give Hecke identities on a coefficient module with content beyond coinduction. A more immediate theorem would be the exact algebraicity of the pair of period coefficients $B,S$ for the primitive order-six twists at conductor 9. That would already go beyond the numerical match here.

[Zhang's November 2026 preprint](https://arxiv.org/abs/2611.33349) constructs Stark units and compatible systems for cyclotomic extensions of complex cubics under its stated hypotheses. Its Theorem B treats two archimedean rows. Its Corollary D concerns absolute values in a restricted cyclotomic setting. The selective ramification in the present example puts $H_n/K$ outside that cyclotomic family. The data here do not establish priority, an infinite compatible system, an independent rigid construction on the ambient group, or the complex phase conjecture.

## Prior art on numerical recognition

[Dummit, Tangedal and van Wamelen](https://doi.org/10.1090/S0025-5718-03-01586-2) already compute Stark units above complex cubics using quadratic subextensions and lattice enumeration. [Ren and Sczech](https://www.sciencedirect.com/science/article/pii/S0022314X08002382) study a conjectural refinement recovering the unit up to torsion. Numerical Stark-unit recognition over these fields has a long history. The specific proposal to compare against that literature is the joint reconstruction of the quadratic for the squared modulus over the real copy of the cubic algebra, its trace inverse, and compatibility of the resulting series at a nonsplit prime. The experiment is not a priority claim.

## What is already provable about local existence

Write $L_n=L F_{n,3}$ at the chosen prime. **Every finite compatible sequence of principal units in the minus part extends locally.** In particular the computed $A_0,A_1,A_2$ have at least one infinite local Coleman lift. For a proof, the norm quotient
$$
 L_n^\times/N L_{n+1}^\times \simeq \operatorname{Gal}(L_{n+1}/L_n)
$$
has order 3 by [local reciprocity](https://kskedlaya.org/cft/sec_localrecip.html). The involution $c$ acts trivially on the right, since the total local extension is abelian over $\mathbf Q_3$. Equivariance and inversion on the chosen unit imply its image has order dividing 2, hence is trivial. Any preimage $x$ of a principal unit is a principal unit since the extension is totally ramified and cubing is bijective on the residue multiplicative group. The unique principal square root of $x/c(x)$ is then an anti-invariant preimage with the prescribed norm. Iterate and apply Coleman's theorem. There are choices at every subsequent step, for example from ratios of conjugate principal units in the minus part. This gives nonzero local torus classes satisfying the finite tests. It provides no global algebraicity at the next layer. The global normalization by the archimedean periods is the substance of the conjecture.
