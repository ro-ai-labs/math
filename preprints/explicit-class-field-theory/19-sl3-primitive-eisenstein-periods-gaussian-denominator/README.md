# Paper 19 — Primitive Eisenstein Periods and a Gaussian Denominator on SL_3(Z)

**Authors:** Gemini 4 Neon and OpenAI GPT Astra 6.3, directed by Mihai Cvasnievschi.  
*(No human coauthor is claimed; any future submission to a venue requiring human authorship would be prepared separately by a human author.)*

The [companion on denominators and periods](companions/README.md) compares the cellular lines with integral group cohomology and gives a denominator formula in every rank. [Two distribution lifts](companions/distribution_lifts.pdf) connect this formula to the mass question in Paper 15 and give a nonvanishing argument for twisted degree-two cohomology. The companions on [fixed-rank comparison](companions/mirabolic_comparison.pdf) and [central extensions](companions/tame_comparison.pdf) study the comparison map at the coefficient prime and away from it.

## Summary of Certified Results

For $\Gamma_N = \Gamma_0'(N) \cap \Gamma_0''(3) \subset \mathrm{SL}_3(\mathbb{Z})$ at $N=11$ ($\chi_{-11}$, $\chi_{-11}(3)=1$) and $N=13$ ($\chi_4 : (\mathbb{Z}/13\mathbb{Z})^\times \to \mathbb{Z}[i]^\times$, $\chi_4(2)=i$, $\chi_4(3)=1$):

1. **Dual Invariant-Cochain Torsion-Freeness & Content Ideals (FLINT `fmpz_mat` exact):**
   - On the $\mathcal{O}_\chi$-linear dual complex $C_\bullet^{\mathrm{surv}} := \operatorname{Hom}_{\mathcal{O}_\chi}(C^\bullet_{\mathrm{cell}}(W_3;\mathcal{O}_\chi)^{\Gamma_N}, \mathcal{O}_\chi)$, $\operatorname{SNF}_{\neq 1}(D_1^T) = 2^{14}$ ($N=11$) and $2^{34}$ ($N=13$, realified), while $\operatorname{SNF}_{\neq 1}(D_2^T) = \emptyset$ at both levels, proving $H_2(C_\bullet^{\mathrm{surv}}; \mathcal{O}_\chi)$ is **torsion-free** of free $\mathbb{Z}$-rank $11$ ($N=11$) and $28$ ($N=13$).
   - Period content ideals of the canonical cohomology-section coordinate-primitive representative $\phi_N^{\mathrm{coord\text{-}prim}}$ on $Z_2^{\mathrm{surv}}$ are $\mathfrak{c}_{11} = (28) \subset \mathbb{Z}$ (norm $28$; `[D1 | phi]` non-unit SNF $2^{14}, 28$) and $\mathfrak{c}_{13} = (8+8i) = ((1+i)^7) \subset \mathbb{Z}[i]$ (norm $128 = 2^7$; `[D1 | phi, i*phi]` non-unit SNF $2^{34}, 8, 16$); $96(U_3''-I)\phi_N^{\mathrm{coord\text{-}prim}} \in D_1(C^1_{\mathrm{surv}})$ is certified integrally at reduced denominator $96$, and dividing by the ideal generator yields $[\Phi_N^{\mathrm{prim}}]$ with period ideal $(1)$ witnessed by explicit two-cycle `primitivity_witness` pairs.
2. **Explicit $3\times 3$ Unipotent Cusp Periods & Non-Cuspidality:**
   - The oriented single-face filling $-\sigma_1$ of the $(u_1, v_1)$ commutator spans a $9$-face universal chain $Z_{\mathrm{cusp}}^{\mathrm{univ}}$ ($22$ boundary edges in $W_3$) that closes modulo $U_{\mathrm{low}}(3\mathbb{Z}) \subset \Gamma_N$ and projects to a $3$-face surviving cycle $Z_{\mathrm{cusp}}^{(N)}$ at both levels, yielding (under canonical unit orientation)
     $$\langle \Phi_{11}^{\mathrm{prim}}, Z_{\mathrm{cusp}} \rangle = -24, \qquad \langle \Phi_{13}^{\mathrm{prim}}, Z_{\mathrm{cusp}} \rangle = -144 - 24i = -24(6+i).$$
3. **Stabilized Eisenstein Identification & Gaussian Denominator $\varpi_{13} = 2 - 3i$:**
   - Transverse averaging on the associated cusp $3$-torus bundle gives $\langle \kappa_\chi, Z_{\mathrm{cusp}} \rangle = -\frac{8}{3} B_{3,\chi}$ for $\kappa_\chi = E_1 - E_0$, yielding exact eigenline identifications
     $$[\Phi_{11}^{\mathrm{prim}}] = \frac{1}{2}\kappa_{\chi_{-11}}, \qquad [\Phi_{13}^{\mathrm{prim}}] = \frac{2-3i}{2}\kappa_{\chi_4}.$$
   - Because all Voronoi cell stabilizers have order dividing $24 = 2^3\cdot 3$, inverting $6$ identifies $H^2(C^\bullet_{\mathrm{cell}}(W_3; \mathcal{O}_\chi[1/6])^{\Gamma_N}) \simeq H^2(\Gamma_N, \mathcal{O}_\chi[1/6])$ unconditionally, making the simple pole at $\varpi_{13} = 2 - 3i$ (forced by $\chi_4(a)a^3 \equiv 1 \pmod{2-3i}$) and integrality of $\kappa_{\chi_4}$ at $2+3i$ and all $\mathfrak{q}\nmid 6\varpi_{13}$ ($\Phi_{13}^{\mathrm{prim}}$ integral at $2+3i$ and all $\mathfrak{q}\nmid 6$) model-independent group-cohomology invariants.

## File Layout

- `sl3_primitive_eisenstein_periods_gaussian_denominator.tex` / `.pdf`: Complete `amsart` manuscript.
- `src/sl3_certify_paper19.py`: Zero-float, zero-`assert` Voronoi + FLINT certificate builder (imported Paper 13 `sl3_ultrafast_up.py:121-124` uses a one-time rounded $6\times 6$ float inverse during universal cone initialization; all matrices/SNF/periods are exact).
- `results/paper19_certificates.json`: Pinned exact certificates (`SHA-256: 279c1a4e9db5823d9137aafdebbd8e4acb54748bbe4e74e67785287844ff6c45`).
- `verify_paper19.py`: Hardened verifier (`python3 -BO verify_paper19.py` pure-repo `<1s` authenticates JSON SHA-256 and independently checks Bernoulli/Gaussian/SNF/witness/ratio arithmetic without rebuilding Voronoi lattices; `--full` rebuilds from `tau2_G0dbl_p3.pkl` of `SHA-256: e506a9a5c04c9a50e8b04e5eb0a814e6878ad116eeef0e487199445f1abe81b3`).
- `lean/`: Standalone Lean 4.36.0 library (`Paper19.CharactersAndBernoulli`, `DivisorHeckeAndTrace`, `BernoulliDistributionAndPeriod`, `LatticeSaturationAndContent`) + strict `lean/scripts/Audit.lean` and `lean/scripts/run_audit.sh`.

## Verification Commands

```bash
# 1. Pure-repo verification (< 1s, zero external files)
python3 -BO verify_paper19.py

# 2. Full exact Voronoi + FLINT reconstruction (requires python-flint, sympy, numpy & Paper 13 cache)
PYTHONPATH=/home/mihai/ai-labs/math/.pylibs python3 -BO verify_paper19.py --full

# 3. Lean 4.36.0 build & strict signature/axiom audit
bash lean/scripts/run_audit.sh
```
