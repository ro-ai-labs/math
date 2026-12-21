# Referee report on Paper 18

**Decision requested for FoCM or Mathematics of Computation · 17 December 2026**

I reviewed the 735-line TeX source, the supplied PDF, README, both Python programs, JSON, packed witnesses, all five Lean modules and both audit scripts. Line numbers below are one-based in this snapshot. “Builder” means `src/sl4_certify_paper18.py`, “verifier” means `verify_paper18.py`, and unqualified line numbers refer to the TeX file. I used the companion Paper 17 source, its cold data, and the local Schur snapshot where needed. I made no edits to the reviewed sources or published artifacts. The reviewed TeX SHA-256 is `3c9db21cd555679bc06856ebfae02aefea3446efeb508b0576dc8e2a8dfb179e`.

The finite computations strongly support the proposed numerical conclusions. The paper still contains false intermediate statements, an unverified second route to A1, and a Lean hypothesis that is impossible on the intended lattice. These defects matter for both the proof and the paper's main claim of independent certification. A corrected CPU argument looks sufficient to rescue A1 and A2.

## Blocking findings

### B1 · BLOCKING · The GPU certificate begins after the calculation it is supposed to certify

**Lines 67–74, 91–97, 113–119, 258–278, 324–370, 674. Builder 589–644, 710–759. Verifier 82–99, 134–184.**

The two Schur identities are right. The missing link is the identity of the matrix. The builder reads `U22`, `E22_deg3`, `E22_full` and **already computed** `S_full` from an external file. It never uses the snapshot's `QR` or `E21_X12` to establish the reduction. No verifier mode takes this file, forms the pivoted factorization, checks its residual, applies the seven high-block terms or derives the two feedback blocks. The verifier obtains its small matrix from the NPZ. The finite Lean theorem assumes divisibility of the difference from that matrix by 81.

I found `/tmp/p17_schur_diag.npz` locally. Its SHA-256 is `d142a2099f8c63fd85facf397ae087c7e9cedd074494063ef6550c7ae93b1d97`. It is absent from both packages and Paper 17's 30-file replay archive. I checked the snapshot identity
$$
 S_{\rm full}=U_{22}-E_{22,\rm full}-E_{21}X_{12}\pmod{3^{24}}.
$$
The last two corrections have valuations 2 and 4. The LU metadata puts the three nonunit pivots at zero-based indices 24524, 24532 and 24533, consistent with the leading 24524 unit pivots. These are useful consistency tests. They do not authenticate the factorization or identify the feedback with the stated infinite operator.

For publication, supply a reproducible construction with the pivot choices, normalization, factors or equivalent witnesses, and exact checks through the mod-729 output. Alternatively present the GPU route as a diagnostic and make the repaired CPU argument the proof. In both cases remove the claim at 674 that Python independently verifies the large-to-small Schur derivation. Both routes rely on the same prepared geometry and operator.

### B2 · BLOCKING · The CPU lifts are finite. The displayed infinite witnesses fail on zero extension

**Lines 307–317, 376–395, 427, 578–603. Builder 342–401, 676–705.**

The residual computations concern the first four positive degrees. A degree-five **output** of an input of degree at most four need not be small. This is precisely the asymmetry discussed at 214–223. I padded each stored vector from 35 to 56 coordinates per orbit and evaluated `apply_A_div3` at cutoff 6 modulo 81. On orbit 0, column 35 (the monomial $z_3^5$), the three residuals are **53, 4, 37**. All are units. The input-side comparison at cutoff 6 makes even their reductions modulo 3 decisive. Thus the literal finite witnesses extended by zero fail $Ax_i\in3^iV$ for all three $i$. In particular the assertion about $v_3(Ax_3)=3$ at 395 needs a different vector.

There are two further problems with 395. The 35-coordinate witnesses do not live in the degree-one space. The normalized residuals cannot be extended to a basis of the integral image because $H$ kills that image and is nonzero on each residual. At 427 the compared matrices have different dimensions. A bound on input truncation does not bound the missing lower-left output block.

**A sufficient repair.** Split at $P=P_5$, write $Q=1-P$, and set
$$
 D=1-U_{QQ},\qquad T=A_{PP}-U_{PQ}D^{-1}U_{QP}.
$$
All multipliers in the first Schur step are integral with integral inverses. The tail satisfies $v_3(U_{PQ}),v_3(U_{QQ})\ge4$, hence $T\equiv A_5^D\equiv A_5^S\pmod {81}$. Work in the finite free lattice of rank $2726(35-1)=92684$. The three columns $x_i\bmod 3$ span its mod-3 kernel by the free coordinates and lower identity block. Complete them by columns $y_j$ to a basis. Then the $Ty_j\bmod3$ form a basis of the mod-3 image. Put $r_i=Tx_i/3^i$. The nonsingular pairing shows that $(Ty_j,r_1,r_2,r_3)$ is a basis of the **codomain** modulo 3 and thus over $\mathbb Z_3$. This gives unit entries followed by $3,9,27$, proving surjectivity over $\mathbb Q_3$, the exact cokernel and the sharp norm. The actual ambient witnesses are
$$
 \widehat x_i=(x_i,D^{-1}U_{QP}x_i),\qquad A\widehat x_i=(Tx_i,0).
$$
The added tail does not affect the degree-one boundary modulo 9. Here and below a 3-adic lift of the finite residue vector can be chosen by taking its displayed integer entries. For every larger cutoff perform the same elimination down to $P_5$. All reduced matrices agree modulo 81, so the strict Smith perturbation lemma applies. This short argument also supplies the missing spanning hypothesis in A2.

### B3 · BLOCKING · Python stores the transpose of the pairing required by the paper and Lean

**Lines 389–395. JSON 144–161. Builder 698–701. Verifier 123–127, 158–161. FiniteCertificates 31–44, 86–101.**

Both Python routines append a row per vector. Reapplying the operator to the packed vectors and using the packed $H$ gives
$$
 [H(r_1)\ H(r_2)\ H(r_3)] =
 \begin{pmatrix}0&0&2\\0&1&0\\1&0&0\end{pmatrix},
 \qquad Z_{\rm saved}=
 \begin{pmatrix}0&0&1\\0&1&0\\2&0&0\end{pmatrix}.
$$
The determinant remains 1, but `hM0` and `hM2` in the named Lean instantiation fail for these data. This is a material mismatch for the stated machine-to-proof connection. Keep the existing bytes and explicitly use the transpose in the column theorem, or change all producers, consumers, literals, signatures and digests together. The boundary matrix uses the correct column convention.

### B4 · BLOCKING · The abstract obstruction lemma does not imply surjectivity

**Lines 306–317. NonArchimedeanSchur 288–309.**

The three cancellations and the explicit use of $(a_1/3)r_2$ in the final calculation are valid. The Lean conclusion is exactly $Av\in81V\Rightarrow v\in3V$. Even a complete torsion-free lattice satisfying all hypotheses need not give a surjective operator on rationalization. Take $V=\mathbb Z_3^3\oplus\ell^\infty(\mathbb N,\mathbb Z_3)$, $A=\operatorname{diag}(3,9,27)\oplus R$, with $R$ the right shift inserting zero. Use the first three basis vectors and reduction of the first factor for $H$. All hypotheses hold, yet the shift misses a coordinate. State a divisibility result and, on a separated lattice, a bound for the inverse on its image. Prove surjectivity in the application as in B2.

### B5 · BLOCKING · The Lean boundary theorem cannot apply to the stated lattice

**Lines 113, 596, 651–652. BoundaryImprovementAndTail 40–53, 138–153. FiniteCertificates 68–82. Audit 354–380, 402–413.**

The required map is `B : V →+ (Fin 3 → ℤ)`, and the three columns must equal the displayed integers **exactly**. For any $\mathbb Z_3$-module, every $v$ is divisible by $2^n$ for every $n$. Each coordinate of $Bv$ is therefore an integer divisible by every power of two, hence zero. This contradicts, for example, the top-left entry 1. No continuity assumption is needed. The theorem is meaningful on some abstract abelian groups but its hypotheses are inconsistent on the intended lattice. Choosing integer representatives modulo 9 does not give an additive lift.

Use $\mathbb Z_3^3$ with congruences modulo 9, or prove just the primitivity step into $(\mathbb Z/9)^3$ and separately iterate with the actual 3-adic functional. Prove `hker9` from the preceding data or flag it as an external hypothesis. The inverse bound on cocycles also uses surjectivity on that invariant space. The docstrings' restriction to $\ker(J\delta^3)$ alone has no such invariance proof.

### B6 · BLOCKING · A2 is applied to an error for which the required residual was not bounded

**Lines 532–548, 572–607.**

The paper bounds $P A\iota_P e$ and applies an estimate requiring $A\iota_P e$. The uncontrolled part is $-U_{QP}e$. Its known lower bound at this point is 7. The estimate 11 concerns the opposite block. The word “equivalently” in 603 is unjustified.

Use the graph vector $v=(e,(1-U_{QQ})^{-1}U_{QP}e)$ at cutoff 12. Its norm equals that of $e$, its tail has valuation at least 7 by the seven-digit estimate, and
$$
 Av=(Te,0),\qquad v_3(Te)\ge\min(10,11+7)=10.
$$
The missing exact moments contribute at least $12-1-1=10$ to the selected degree-one boundary rows. The added graph tail contributes at least $11+7$. The measured finite defect has valuation 10, and the degree-zero roundoff is harmless. Hence $v_3(J\delta^3v)\ge10$ and A2 gives nine digits. Another valid repair is to prove the mod-9 primitivity estimate for each finite cutoff first.

### B7 · BLOCKING · Theorem B uses a false integral filling and leaves a domain change implicit

**Lines 435–453, 463–482, 489–524. Paper 17, TeX 140–147, 316 and `src/sl4_build_tau3_p3.py` 88–112.**

The transferred chains are rational. Integral contractibility does not make a rational 3-cycle the boundary of an integral 4-chain. This actually fails on the cached data. With the corrected v1 transfer, form the boundary of `w4.ORBITS[4][0]["key"]`, run `eval_tau(3, ...)`, and select branch 0. I found a coefficient **−1/24** and verified that the resulting 3-chain has zero boundary. No integral boundary has such a coefficient.

Use rational chains branch by branch. For the finite chain $c$, the degree-three chain identity gives $\partial\tau_3^{(r)}\partial c=0$. Exactness over $\mathbb Q$ gives a finite rational filling. Evaluation by a closed $\mathbb Q_3$-valued distribution cochain annihilates it. State the branch covariance
$$
 \tau_3^{(r')}(\gamma c)=\gamma_r\tau_3^{(r)}(c)
 \quad (\gamma\widetilde k_r=\widetilde k_{r'}\gamma_r)
$$
with orientations, then reindex the sum, using $\varepsilon(\gamma_r)=\varepsilon(\gamma)$. This proves invariance for **all** equivariant distribution cocycles. Line 521 applies it to $\Psi$, which need not have zero mass and therefore need not belong to the $Z$ of line 490. Selecting one representative per orbit does not by itself prove equivariance. The corrected argument works for both spaces.

### B8 · BLOCKING · A3 misidentifies the object being integrated and omits the regularization error

**Lines 72, 611–634. README 27. Paper 17 TeX 441–459. Builder 455–508.**

The moments are $\mathbb Q_3$-valued. Frobenius fixes them. Read literally, $(1-\sigma)\Phi_\infty=0$, while all four normalized benchmark vectors are nonzero modulo $3^9$. The intended expression is
$$
 A_\Phi(c)=\sum_w\int (1-\sigma)\log_3\langle\omega,p_w^{-1}D_3v\rangle\,d\Phi(p_wc).
$$
Subtract the alternating face correction $\ell(G_1)w(F_{23})-\ell(G_2)w(F_{13})+\ell(G_3)w(F_{12})$, then divide by the period. Work in the integer ring of the unramified quartic extension, with $v_3(3)=1$. Line 615 proves an estimate only for coefficients in the base ring as written. The same proof works in the extension. The unit constant follows from the mod-3 basis of Paper 17 and a nonzero transported first column. Explain the representative change used in the finite program. The projective scalar over $\mathbb Q_3$ disappears after applying $1-\sigma$ to the logarithm.

The binomial sign and both terms in 629 are correct for the positive-degree raw pairing. A theorem statement with a two-term minimum does not bound the missing face, scalar, period and arithmetic errors. The code at 507 copies a field from the pickle. A high residual valuation alone does not establish exact solvability of a rectangular system. Here is a route I checked.

* Use the rational trace relation of Paper 17. I reconstructed the trace from the exact numerator on the alive orbits, with zeros elsewhere, including the orientation and character signs. The seed denominator is a 3-adic unit. The matrix and its augmentation by the exact trace numerator both have rank 42. The stored trace agrees modulo $3^{24}$, and I measured $v_3(Dw_* - \operatorname{Tr}\Phi_0^*)=23$ directly.
* The nonzero Smith entries have maximum valuation 1. In Smith coordinates the zero rows vanish by exact solvability. Correct $w_*$ to an exact primitive by a vector in $3^{22}\mathbb Z_3^{59}$. Independence of the choice follows from lower-level $H^2=0$ and the face identities in Paper 17. Integral face chains and integral logarithms leave at least 21 normalized digits even before using the extra log valuation.
* The stored mass and the exact seed agree modulo $3^{20}$. The period is known modulo $3^{24}$ with valuation 1, so changing it by that uncertainty affects the reciprocal at valuation at least 22. The raw pairing is integral. Paper 17 computes modulo $3^{15}$ after removing three common powers of 3, with one remaining storage power and a further period power, and publishes 12 digits. Include those bounds before taking the minimum.
* At every exact cutoff specify the same mass and an exact primitive, or require the auxiliary precisions to grow with the cutoff. The infinite convergence claim cannot be made for a fixed finite-precision period and primitive.

### B9 · BLOCKING · The main recognition motivation is contradicted by the companion paper

**Lines 65, 81, 88, 634. Paper 17 TeX 491, 554.**

Paper 17 describes nine as the observed matching **ceiling** for the supplied four vectors. It reports identical recovery at every precision 4 through 9 and zero hits at 10. I reran the exhaustive routine at 4, 7 and 9 in all four fields. In each case its checks for both target polynomials succeeded and there were exactly two classes modulo sign. The result is a two-class fiber for the specified $e=1$ search. The statements “exact threshold required”, “unambiguous ... class recovery” and “uniqueness theorem” misdescribe the evidence. Report the stronger agreement with the infinite integral at the chosen release precision. Remove the assertion that the seven-digit guarantee cannot support recognition. Also distinguish absolute precision modulo $3^9$ from nine significant digits after valuation.

The four-layer table does keep the proposed unit identity, comparison factor, orientation law, identification with the torus-bundle construction, and exact restricted norm separate. I found no use of those conjectures as lemmas in the operator proofs. The two Roset–Xu references are real, and their scopes should remain separate from this benchmark claim. See [the torus-bundle preprint](https://arxiv.org/abs/2512.11514) and [the explicit class field theory preprint](https://arxiv.org/abs/2612.00415).

### B10 · BLOCKING · The audit banner and verifier descriptions promise stronger checks than they perform

**Lines 74, 97, 113–116, 638–674. README 5, 33–37, 54–67. Verifier 53–131, 134–216. Audit 99–149, 463–527.**

The Python verifier is based on removable assertions. I ran `python3 -BO verify_paper18.py --p17-dir /nonexistent`. It printed PASS with exit 0. Even with assertions enabled, an in-memory negative control simultaneously changed the claimed rank to 1, a JSON Schur entry, a diagnostic unit, a boundary valuation and an input fingerprint, and zeroed the NPZ $H$ and lifts. Default mode still printed PASS. It checks selected data, three small witness matrices, a finite tail sample, and the NPZ Schur relation. It never authenticates the two output files, compares the full JSON to the NPZ, or derives the Schur block. The deeper CPU checks do real work. They still do not compare the rebuilt $H,x_i$ to the saved arrays bytewise, and witness mode alone omits the rank and free-coordinate check. The CPU route is mathematically independent of GPU elimination, yet even `--check-cpu` runs the mandatory saved Schur checks first.

Use explicit exceptions or refuse optimized Python, give each mode an accurate scope, bind all duplicated data and inputs, and compare regenerated artifacts in a temporary directory. Add negative controls. Check the trusted cache, compilation and library paths before deserialization. The needed archive, source and library layout should be documented precisely.

The Lean wrapper really waits for both successful exits. Each of the 48 signatures has a typed use. Only **12 of 19** definition checks give explicit defining equalities. Lines 133–134 and 143–148 check only types, covering the conjugation function, the five large matrices and the exponent function. Some properties of these objects are constrained elsewhere. In an isolated rebuild I replaced $S$, $U_{\rm tr}$ and its mod-3 inverse by their negatives modulo the respective moduli, changing $S_{00}$ from 159 to 570. The original audit still passed. That is a valid new Smith identity with different data. Pin exact values or use a generated comparison to the external certificate. Even the literal equality for `coordsMat` is in $\mathbb F_3$, so it cannot pin the higher lifting digits.

The ten entries are a checked list of compiler-generated definitions subject to the filter at 517–520. The 101 and 151 totals are printed, not asserted. Extra theorems are not rejected by the inventory check. The allowed-axiom traversal covers imported Paper18 declarations and rejects local axioms. Axiom hygiene is distinct from a proof that a theorem's hypotheses hold for the prepared operator.

### B11 · BLOCKING for FoCM submission · Authorship and submission metadata

**Lines 12–14, 57–58. README 3–6.** The current author field, running head and PDF metadata list the models. The footnote leaves them there. [FoCM's submission page](https://ems.press/journals/focm/submit) points to the EMS Press process. [EMS Press's AI policy](https://ems.press/ai-policy) requires human authors and disclosure of tools and purposes. Prepare a submission version naming the responsible qualifying human author(s), with a concrete and verifiable AI-use statement. Supply addresses, corresponding author, MSC 2020, keywords and the requested short cover letter. I did not independently verify the model names or attribute an identical publisher rule to Mathematics of Computation.

## Other line-by-line findings

| Severity | Location | Finding and correction |
|---|---|---|
| MINOR | 69, 86, 157, 324 | The 24,534-dimensional block is $M_0=3$. Eliminating degrees at least 9 leaves 447,064 positive coordinates. Distinguish the working cutoff 9 from the low block throughout. |
| MINOR | 70, 463–470 | The comparison gives an isomorphism on cohomology and comparison maps on complexes. The cochain spaces themselves are different. |
| MINOR | 71, 88, 570 | Norm 27 corresponds to a loss of three valuation units. The initial seven comes from $10-3$ for moments. Logarithm and period estimates belong to the subsequent integral calculation. |
| MINOR | 131–153, 165, 223 | Require continuous **linear** duals. Unbounded sequences prevent a finite sup norm. Product-topology completeness is another question. Define the degree-zero section in the affine coset and the projection on the full distribution space where used. |
| MINOR | 171–181 | Index each summand by $(o,r,t)$. The signed weight with $3c$ is the weight for $3U$. The displayed fractional formula is correct with the already conjugated matrix acting on $(1,z)^t$. The unconjugated action uses $(1,3z)^t$. |
| MINOR | 185–211 | Quantify $\mathbf d\in\mathbb N^3$, assume divisibility of the series being inverted, and restrict the inverse recurrence to $\alpha\ne0$. At zero the left side equals 1. Lean handles this correctly at TateActionContraction 108–115. |
| MINOR | 223 | The rank-one example is valid. The assertion of infinitely many moments of valuation −1 needs a proof for this particular lift. It does not follow from a uniform lower bound. Remove it or prove the periodicity argument below. State convergence for exact cutoffs or errors tending to zero. |
| MINOR | 228–232, 406, 427, 487, 540, 559–561 | Use the scale table below, include the mass input for the forcing estimate, and distinguish the invertible systems $I-U_M^\bullet$ from the Hecke matrices. Paper 17 solves a streamed approximate system. Only one composed orbit is explicitly evaluated here. |
| MINOR | 258–270, 324, 336, 346, 363–370 | Say left-right equivalence, specify the unit-pivot hypothesis, use a truncated inverse approximation instead of equality, and define the degree-3 correction after the transformations and bottom-right projection. The bare product at 363 has the wrong dimensions. The last **Smith factor** changes. The raw bottom-right entries are 198 and 711 modulo 729 for $U_{22}$ and $S_{\rm full}$, both of valuation 2. |
| MINOR | 348–370, builder 598–604 | FLINT computes the integral SNF of least nonnegative representatives modulo $3^{12}$. Define the unit diagnostic from this lift. The units are not canonical local Smith invariants. |
| MINOR | 386–389, 427, builder 342–401 | The parameter array contains integer lifting digits, with invertible reduction. The algorithm is successive obstruction lifting over $\mathbb F_3$, not integer Smith/Hermite elimination. “Composed” uses the low projection of streamed cutoff 5, which suffices modulo 81. Calculations modulo 729 do not give six certified digits of the composed action. The loop only needs levels 1–3. |
| MINOR | 435–453, README 18 | Cite Paper 17 Theorem 1.1(2), not 1.2 on signatures. State $g'\equiv g\pmod2$ separately and use the character on its actual domain. Replace the undefined “twist” by 1 for the chosen representatives, all identity modulo 2. Define $r_0=r$ when $q=0$. |
| MINOR | TateActionContraction 259–262, 279–318 and Audit 126–128, 340–351 | `InGamma0dbl3Mat` constrains the first **row**. Paper 17 requires the first **column** below the top entry to vanish modulo 3. For example $I+2E_{01}$ is in the actual group and fails the Lean hypothesis. The chart proof uses only a unit in position (0,0). This is a genuine mismatch in the group hypothesis, although the proof extends immediately. Weaken the hypothesis accordingly or correct the indices. The counterexample matrix satisfies both conditions. State the mod-2 and inverse checks explicitly if claiming fully formal membership. |
| MINOR | TateActionContraction 203–246 | The series uses $3\lfloor M_{ij}/3\rfloor$ in linear coefficients. These coincide with the desired entries by the divisibility hypothesis. The formal theorem does not explicitly identify them with the raw chart entries. Add that equality for a literal bridge. |
| MINOR | 468–470, 478–482 | For $gf$, recursively fill on bar generators using the integral contraction, then extend equivariantly. For $fg$, use rational projectivity and finitely many cellular orbits. The bar contraction does not fill a cellular cycle. Specify Hecke compatibility via the inclusion into unrestricted bar cochains, the induced branch action and uniqueness of comparison maps there. At $q=0$ take the preceding group zero. For generalized invariants repeat the argument with $(1-U)^n$, then take the union. Lean proves the fixed part. |
| MINOR | 500–516 | Failure of $P_J$ to preserve a space does not imply failure of $UP_J$ to do so. Say “need not preserve”. For the last surjectivity step solve $(1-G)w=Gz$ in $\operatorname{im}G$ with $z=S^{-1}b$, and take $z+w$. |
| MINOR | 532–548, 562, JSON 13–40, 870–904 | Write the reduced forcing as $Pb+PUQ(QAQ)^{-1}Qb$. Separate exact mass from the stored approximation. The cap of 24 and the derived 20 for zero residues are lower bounds. The measured inter-cutoff differences 4, 4, 6 exceed or meet the bounds 3, 4, 5. |
| MINOR | 572–600 | $J$ acts on 1,719 four-cell outputs. The 2,726 count is for the input. Qualify “vanish modulo 9” by integrality. Use the second and third columns or explicitly announce zero-based indexing. Derive the mod-9 span as below. |
| MINOR | 638–652, module docstrings | NonArchimedeanSchur 34–39 proves a series identity, not its norm. Its block identities are over a common ring. The valuation bound is one-sided. FredholmControlAndClosedness 120–142, 240–251 assumes exactness, equivariance and the indicated existence/surjectivity inputs. FiniteCertificates 4–13 does not prove the 8,178-rank or the small-cutoff table. BoundaryImprovementAndTail 264–266 checks constant arithmetic. Give the boundary of each formal claim explicitly. |
| MINOR | README 5, 33–37, 51–67, verifier 53–61, 202–209 | “Standalone” still requires Paper 17's array, NumPy and python-flint. Its archive unpacks flat. This program expects a parent with `cache/` and `lib/libsl4_fast_mod3k.so`. Paper 17's documented build puts the library in `src/`. Provide the directory layout, build command and dependency versions. The local Lake override is ignored by Git. The tracked mathlib revision is pinned. |
| MINOR | README 36, builder 455–460, 511–516, 589–591, 710–759 | The NPZ contains lifted vectors, not residual arrays. Missing inputs can generate null sections and a partial NPZ with a success message. Require complete inputs for release regeneration. |
| MINOR | 703–706 | I could not verify the McConnell 1995 CIRM slides from the citation. Give an accessible record or use a published reference such as [Ash–McConnell on the well-rounded retract](https://doi.org/10.1215/S0012-7094-97-09015-3). |
| COSMETIC | 264, 268, 317, 518–525, 544, 607, 611, 627 | Remove editorial exclamations and revision asides. Five items follow “six”. Replace literal Markdown emphasis and backticks with LaTeX. |
| COSMETIC | 693–696, 723–726, README 14, 23 | Remove or cite the unused Charollois–Dasgupta reference, give Serre's pages 69–85, and use portable matrix markup in the README. |
| COSMETIC | Builder 311–339, verifier 23, Lean source | Delete the unused duplicate `run_small_cutoffs` ending in a reachable exception if called. Remove unused imports and clean up linter and deprecation warnings. |

## Mathematical checks that survive scrutiny

**Distribution and chart estimates, 131–232.** Continuous linear forms on the integral Tate algebra are determined by their bounded moments. The series converges because coefficients tend to zero. After localization, the boundedness is uniform over all indices. For the conjugated matrix the denominator exponent is $-\sum_r d_r$ and the numerator factors have exponents $d_r$. Precisely the input degree controls the power of 3. The mass row has no positive-input contribution. Input truncation gives $v_3(U-UP_M)\ge M-1$. Its rank-one output-truncation counterexample is sound.

The stronger claim in 223 can be proved after the finite estimate. For a chart write $T_M(z_r)=a+3L(z)+\cdots$, where $L$ is the linear part after removing 3. In $3\Phi_\infty=3U\Phi_\infty$ modulo 3, input degrees at least two disappear by the uniform bound. For pure output $z_r^d$ the two surviving terms depend on $a^d$ and $d a^{d-1}L$ modulo 3. They repeat under $d\mapsto d+6$ for $d\ge2$, including $a\equiv0$. Some pure moment of degree at least two must be checked to be a unit after scaling, or one can use any degree-four unit moment and increase an exponent already at least two by six. The latter follows from the degree-four profile and the pigeonhole principle. The identical product-rule argument applies to the mixed monomial.

**Scaled versus unscaled comparison.** Let $S_M=3U_M^S$, $D_M=3U_M^D$ as in Paper 17, lines 371–397. With $R=\iota_MP_M$, the omitted terms in one composed-minus-streamed summand are
$$
 P_M\big( A(OB)(1-R)A(C)+A(O)(1-R)A(B)R A(C)\big)\iota_M.
$$
I checked the required unit corners and divisibility in 73,602 outer, 942,283 transfer and 16,800 state charts. Both downstream actions contract omitted input of degree at least $M$ by at least $M$ before division by 3. This also handles a nonzero mass.

| Input | Lower bound for the unscaled operator difference | Lower bound for Paper 17's scaled difference |
|---|---:|---:|
| Integral input of valuation 0 | $M-1$ | $M$ |
| $X=3^4\Phi$, $v_3(\Phi)\ge0$ | $M+3$ | $M+4$ |
| $X=3^4\Phi$, $v_3(\Phi)=-1$ | $M+2$ | $M+3$ |

Line 232's pair of exponents is correct for **unscaled** operators. Read in Paper 17's symbols both are weaker lower bounds by one, and the claimed equivalence fails. At 12 the scaled streamed residual has valuation 22, hence the composed residual has valuation at least 15 everywhere. Orbit 1379 attains 15 in every positive degree. The global unscaled minimum is $15-4-1=10$. For streamed residuals it is $22-4-1=17$. The measured finite minimum and the deduction of the global bound should be labeled separately.

**Schur and perturbation, 240–302, 324–346.** Both first-stage triangular multipliers have positive off-diagonal blocks. The result is $A_{LL}-U_{LH}D^{-1}U_{HL}$. After the two changes of basis use $E=F\Delta R$ throughout. The second correction subtracts $E_{21}(1-E_{11})^{-1}E_{12}$ in that order. The sign of the resolvent difference is correct. The four lower bounds are 8, 8, 16 and 6. Indeed the first return from an omitted high input costs 8, the resolvents are integral, the first neglected iterate costs $2+2\cdot7$, and the first omitted cross-term costs $2+2+2$. The whole cross-term has valuation at least 4. Thus the precision budget is sufficient **if** the corresponding matrix was formed. Strict perturbation and right correction $V'=VW^{-1}$ are correct. Unit multipliers and their inverses are isometries. Choosing a coordinate with exponent 3 proves equality of the inverse norm once the Smith equivalence is established.

**Bar comparison and Fredholm, 435–526.** The balanced left-coset recursion runs from right to left. At the identity the reverse product has lower-left column $6(r-s)$, so all reversed representatives lie in one coset. The sum without averaging contracts the bounded mass-zero complex in every degree including zero. Uniform per-degree denominator bounds suffice since the ultrametric estimate is independent of the number of summands. Finite-dimensionality of the preceding scalar image gives surjectivity of $1-U$ there from injectivity. The correction to lift the exact mass may use finite stabilizer averages over the rational field.

[Serre, Proposition 2, p. 70](https://www.numdam.org/item/PMIHES_1962__12__69_0.pdf) does supply the projection. Condition (N) holds because a nonzero bounded family of 3-adic values has a maximum absolute value in the value group. The projected finite-rank approximants converge, and $S(1-S^{-1}F)=1-U|_Z$ has the correct sign. No extra compactness of the coordinate projections or integral averaging on the bar side is needed.

**Boundary and tail, 532–634.** Elimination gives the seven-digit lower bound before assuming anything about the true tail. The solved tail then has valuation at least −1. For exact finite systems, test the projected exact solution using its known tail and the streamed comparison. The residual is at least $M-2$, and the inverse loses at most three units. This gives $M-5$ for $M\ge5$. An approximate residual $r_M$ gives $\min(r_M,M-2)-3$ with exact mass.

For the mod-9 span, write $v=a_1\widehat x_1+a_2\widehat x_2+a_3\widehat x_3+3u$. If $Av\in9V$, divide by 3 and apply $H$. Independence gives $3\mid a_1$, and the same equation shows $Au\in3V$. Expand $u$ modulo 3 once more. This yields exactly the required span. Since the third column reduces to $(1,1,1)^t$, $c=3c'$ follows. Dividing by 3 gives the reduced matrix acting on $(a,b,c')$. I also enumerated all 243 triples $(a\bmod3,b\bmod9,c\bmod9)$. Only $(0,0,0),(0,3,0),(0,6,0)$ survive. This verifies the primitivity argument independently of the Lean target error.

For $v=v_3(d)$, $3^v\le d$ and $3^v\ge v+1$. For $d\ge12$ the cases $v=0,1$ are immediate, $v=2$ forces $d\ge18$, and $v\ge3$ gives $3^v\ge v+11$ by induction. Equality at 12 and the coefficient minimum at 1 are correct. The multinomial adds a nonnegative valuation. Frobenius is isometric, so its difference from the identity is nonexpanding. The two positive-degree budgets are $11-1-1=9$ and $9+1-1=9$. For exact systems the stated all-cutoff minimum follows once the auxiliary choices in B8 are fixed.

## Reproduction record

The default verifier, combined `--check-witness --check-cpu --small --full` replay, generator against the local inputs, and `bash lean/scripts/run_audit.sh` all exited 0. I regenerated both outputs in a fresh directory and compared each with `cmp`. Both files were identical. I also compiled every Lean module from source in a separate directory and reran the inventory before the mutation test.

| Check | Result |
|---|---|
| PDF | 15 pages. Three fresh pdflatex passes, no final warnings or box defects. Extracted text and rendered pixels agree on every page. |
| Lean | 4.36.0, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Modules in manuscript order have 8, 4, 14, 7, 15 public theorems/lemmas. 48/48 listed statements, 19/19 listed definitions, 10/10 listed auxiliaries, 101 namespace theorems, 151 imported declarations. No forbidden dependency found. |
| Cross-file matrices | I parsed and compared all 527 literal entries of the three 3×3 and five 10×10 arrays. All shared entries agree. The orientation problem B3 persists because the same array was copied consistently. |
| CPU | Independent FLINT rank of the 8,175 nonfree columns is 8,175. The three stored degree-one kernel vectors have independent free coordinates at 8161, 8176, 8177. I checked $BX=0$, rank $H=3$, $HB=0$ modulo 3 and the full free-coordinate array. Residual valuations are 1, 2, 3. |
| Small determinants | Coordinates 1, obstruction 1, reduced boundary 2 modulo 3. The selected rows are 0, 2, 5 in degree-one order $(z_3,z_2,z_1)$. $J=[[1,3,1],[0,3,1],[5,6,7]]$ modulo 9. Reduced $[[1,1,1],[0,1,1],[2,2,1]]$ modulo 3. |
| Schur | $U_{22}$ has seven zeros followed by 1,2,2. The three corrections give seven zeros followed by 1,2,3. Units on the four integral lifts in table order are 7, 11, 23, 19. The transform determinants are 2, 2 modulo 3. Both inverse matrices and the mod-729 diagonal identity pass. |
| Cutoffs | Composed at 2,3,4 gives (1,1,1), (1,2,2), (1,2,3). Streamed gives (1,1,2), (1,2,3), (1,2,3). The positive space at 1 is zero. |
| M=12 | Scaled moment minima 4 then eleven 3s. Streamed residual ≥24 then eleven 22s. Composed orbit 1379 ≥24 then eleven 15s. Selected scaled and unscaled boundary rows (14,14,14) and (10,10,10). |
| Full boundary | Scaled (≥24,14,13,12,12,11,10,9,8,7,5,4). Unscaled (≥20,10,9,8,8,7,6,5,4,3,1,0). |
| Inter-cutoff | 8→9 gives ≥20 then seven 4s. 9→10 gives ≥20 then eight 4s. 10→12 gives ≥20 then nine 6s. The cached M=12 array equals the published array. |
| Scalar data | $79\times59$, rank 42, nonzero factors $1^{40},4,48$. Direct defect 23. Exact period numerator divided by denominator gives 269510577936 modulo $3^{24}$, valuation 1. |

All five manifest values agree across the locations where they are actually supplied. I recalculated the structural fingerprint with Paper 17's routine and hashed all four files. The structural fingerprint is distinct from a file hash.

| Item | SHA-256 |
|---|---|
| prep_v1 | `26cf6ab64886c0d3885f87a31a9b57377a9b41124e06b5dee6ef35d36024e2d1` |
| prep_v1_fp | `3c4bf64b432eb8a3661ae8cd607976c93d11d60b767e0609799f1a37ecb8ca6d` |
| Phi_M12_cert.npz | `de49f3bb623cad8da9f47711dcc66b9171a5d9d61250ea20b2c596bba31134ef` |
| paper18_certificates.json | `df1045d675d50abaf4877e1551cb9a9afac2e70686668c845c8fe20ddee10da5` |
| paper18_cpu_witness.npz | `4a44fec8f3938cc46603209072f290ec88341a7d5f0bf18462333fbd1e52326c` |

### Independent check of the four normalized finite integrals

I used a separate temporary Python/C evaluator, the same Paper 17 chart and chain data and its field/Frobenius utilities. It evaluated the signed sums for $3\Phi^{(12)}$ modulo $3^{11}$, including the constant logarithm via the 80th power, all retained monomials, and the three regularizing face terms. Removing the remaining storage factor and the period leaves nine digits. These residues agree with all four Paper 17 published vectors reduced modulo 19683.

| Order | Chart contributions | Four coordinates modulo 19683 |
|---|---:|---|
| D16448 | 429,600 | 3792, 17676, 2247, 14139 |
| D99584 | 1,516,160 | 12522, 3357, 19611, 6744 |
| D80672 | 3,010,680 | 9423, 10062, 1989, 18261 |
| D50432 | 4,439,720 | 17064, 9810, 14904, 9507 |

The optional slower Paper 17 eight-torus replay was stopped after the separate four-benchmark check completed. I do not claim a fresh full eight-torus or GPU run. A finite match cannot establish the comparison with an infinite cocycle on its own.

### Phase-2 traceability and editorial judgment

I found no separate Phase-2 report or earlier tracked revision of this package in the supplied workspace. I checked the requested fixes by substance. The chart formula, the signs and order in both eliminations, the strict perturbation threshold, the left-coset direction, the Serre projection, the mod-9 arithmetic, the uniform log bound and the exit-code gate are sound subject to the distinctions above. The normalization, boundary codomain, lifting, comparison, and trust claims still need revision. A historical claim that every prior fix was implemented would exceed the available evidence.

For Mathematics of Computation, the strongest revision would give a single complete CPU proof, a reproducible certificate checker and a precise statement of the finite input assumptions. For FoCM, isolate a reusable certification theorem and explain the original contribution beyond this example. In either version, retain the nine-digit analytic result only with the missing arguments supplied, and reserve “dual certification” for a release with a verifiable second derivation.

**Referee recommendation — REVISE**
