/-
ComparatorChallenges/Paper5.lean — Palomar / Comparator TRUSTED Mathlib-Only Challenge Specification (Paper 5).

This module imports ONLY `Mathlib`. Every definition and headline theorem statement below is
expressed purely in standard Mathlib types (`Group`, `MonoidHom`, `ZMod`, `LinearMap`, `Matrix`,
`Submodule.Quotient`, `Field`, `CommRing`). Nothing imports this file.

The companion module `TraceCriterion/Paper5Solution.lean` proves every theorem below end-to-end
with ZERO `sorry`s and ONLY the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), matching every definition and theorem signature character-for-character in the same
namespace `TraceCriterion.Paper5` for direct verification via `ComparatorChallenges/Paper5.json`.

The `sorry`s below are deliberate (this is the trusted challenge specification side).
-/
import Mathlib

namespace TraceCriterion.Paper5

section TrustedDefinitions

/-- A pair of characters `χ₁, χ₂ : G →* Kˣ` into a field `K` of characteristic `q` realizes
a reducible semisimplification matching prescribed trace and determinant functions
`tr det : G → ZMod q` when their sum and product agree with `tr` and `det` at every `g : G`. -/
def HasReducibleSemisimplification {G : Type*} [Group G] {q : ℕ}
    (tr det : G → ZMod q) (K : Type*) [Field K] [CharP K q] : Prop :=
  ∃ χ₁ χ₂ : G →* Kˣ,
    ∀ g : G,
      (χ₁ g : K) + (χ₂ g : K) = ZMod.castHom (dvd_refl q) K (tr g) ∧
      (χ₁ g : K) * (χ₂ g : K) = ZMod.castHom (dvd_refl q) K (det g)

/-- Standard Weierstrass cubic equation `y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆`
over a commutative ring `R`. -/
def OnWeierstrass {R : Type*} [CommRing R] (a₁ a₂ a₃ a₄ a₆ x y : R) : Prop :=
  y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆

/-- Standard Tate discriminant `Δ` of a general Weierstrass model `[a₁, a₂, a₃, a₄, a₆]`. -/
def weierstrassDisc {R : Type*} [CommRing R] (a₁ a₂ a₃ a₄ a₆ : R) : R :=
  let b₂ := a₁ ^ 2 + 4 * a₂;
  let b₄ := 2 * a₄ + a₁ * a₃;
  let b₆ := a₃ ^ 2 + 4 * a₆;
  let b₈ := a₁ ^ 2 * a₆ + 4 * a₂ * a₆ - a₁ * a₃ * a₄ + a₂ * a₃ ^ 2 - a₄ ^ 2;
  -(b₂ ^ 2 * b₈) - 8 * b₄ ^ 3 - 27 * b₆ ^ 2 + 9 * b₂ * b₄ * b₆

/-- Standard Weierstrass chord-and-tangent addition law for two affine points `(x₁, y₁)` and
`(x₂, y₂)` with distinct abscissas (`x₁ ≠ x₂`), outputting `(x₃, y₃)` over a field `K`. -/
def weierstrassAddDistinct {K : Type*} [Field K] (a₁ a₂ a₃ : K)
    (x₁ y₁ x₂ y₂ : K) : K × K :=
  let lam := (y₂ - y₁) / (x₂ - x₁)
  let x₃ := lam ^ 2 + a₁ * lam - a₂ - x₁ - x₂
  let y₃ := -(lam + a₁) * x₃ - (y₁ - lam * x₁) - a₃
  (x₃, y₃)

/-- Standard Weierstrass tangent doubling law for an affine point `(x₁, y₁)` with
`2 y₁ + a₁ x₁ + a₃ ≠ 0`, outputting `(x₃, y₃)` over a field `K`. -/
def weierstrassDouble {K : Type*} [Field K] (a₁ a₂ a₃ a₄ : K)
    (x₁ y₁ : K) : K × K :=
  let lam := (3 * x₁ ^ 2 + 2 * a₂ * x₁ + a₄ - a₁ * y₁) / (2 * y₁ + a₁ * x₁ + a₃)
  let x₃ := lam ^ 2 + a₁ * lam - a₂ - 2 * x₁
  let y₃ := -(lam + a₁) * x₃ - (y₁ - lam * x₁) - a₃
  (x₃, y₃)

end TrustedDefinitions

/-! ## Headline Theorems (Paper 5) -/

/-- **Theorem 1 (No Group Is a Union of Two Proper Subgroups)**:
Elementary group-theoretic pillar underlying the Two-Prime Absolute Irreducibility Criterion. -/
theorem no_group_is_union_of_two_proper_subgroups {G : Type*} [Group G]
    (H₁ H₂ : Subgroup G) (hcov : ∀ g : G, g ∈ H₁ ∨ g ∈ H₂) :
    (∀ g : G, g ∈ H₁) ∨ (∀ g : G, g ∈ H₂) := by
  sorry

/-- **Theorem 2 (Two-Prime Absolute Irreducibility Criterion in Characteristic `q`)**:
Let `G` be a group, `q` a prime, and `K` any field of characteristic `q`. Suppose two characters
`χ₁, χ₂ : G →* Kˣ` have Frobenius-fixed sum and product (`(χ₁ g + χ₂ g)^q = χ₁ g + χ₂ g` and
`(χ₁ g * χ₂ g)^q = χ₁ g * χ₂ g`) for every `g : G`. Then it is impossible for there to exist
`g₁, g₂ : G` such that `χ₁ g₁` does not lie in the prime subfield (`(χ₁ g₁ : K)^q ≠ χ₁ g₁`)
while `χ₁ g₂` lies in the prime subfield and differs from `χ₂ g₂`. -/
theorem two_prime_abs_irreducibility_criterion {G : Type*} [Group G]
    {K : Type*} [Field K] {q : ℕ} [Fact (Nat.Prime q)] [CharP K q]
    (χ₁ χ₂ : G →* Kˣ)
    (hsum : ∀ g : G, ((χ₁ g : K) + (χ₂ g : K)) ^ q = (χ₁ g : K) + (χ₂ g : K))
    (hprod : ∀ g : G, ((χ₁ g : K) * (χ₂ g : K)) ^ q = (χ₁ g : K) * (χ₂ g : K)) :
    ¬ (∃ g₁ g₂ : G,
      (χ₁ g₁ : K) ^ q ≠ (χ₁ g₁ : K) ∧
      (χ₁ g₂ : K) ^ q = (χ₁ g₂ : K) ∧
      χ₁ g₂ ≠ χ₂ g₂) := by
  sorry

/-- **Theorem 3 (Trace–Determinant Discriminant Certificate over `ZMod q`)**:
Let `q` be an odd prime (`q ≠ 2`) and `tr, det : G → ZMod q`. If there exist `g₁, g₂ : G` such that
1. `(tr g₁)^2 - 4 * det g₁` is a non-square in `ZMod q` (irreducible Frobenius quadratic), and
2. `(tr g₂)^2 - 4 * det g₂` is a nonzero square in `ZMod q` (two distinct `𝔽_q`-roots),
then for EVERY field `K` of characteristic `q` (in particular `K = 𝔽̄_q`), there is NO reducible
semisimplification `χ₁ ⊕ χ₂ : G →* Kˣ` realizing `(tr, det)`. -/
theorem abs_irred_from_trace_det_ZMod {G : Type*} [Group G]
    {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    (tr det : G → ZMod q)
    (hg₁ : ∃ g₁ : G, ∀ s : ZMod q, s ^ 2 ≠ (tr g₁) ^ 2 - 4 * det g₁)
    (hg₂ : ∃ g₂ : G, ∃ s : ZMod q, s ≠ 0 ∧ s ^ 2 = (tr g₂) ^ 2 - 4 * det g₂)
    (K : Type*) [Field K] [CharP K q] :
    ¬ HasReducibleSemisimplification tr det K := by
  sorry

/-- **Corollary 3A (Absolute Irreducibility of Acuspidal `ℤ[i]` Level `5 + 2i` Pure 3-Torsion)**:
For any group `G` and trace/determinant data `tr, det : G → ZMod 3` attaining `(tr, det) = (1, 2)`
at `g₁` (representing `Frob_{-1-2i}`, norm `5 ≡ 2 mod 3`) and `(0, 2)` at `g₂` (representing
`Frob_{-1+2i}`, norm `5 ≡ 2 mod 3`), no reducible semisimplification exists over any field `K`
of characteristic `3`. -/
theorem scholze_5plus2i_mod3_abs_irreducible {G : Type*} [Group G]
    (tr det : G → ZMod 3)
    (hg₁ : ∃ g₁ : G, tr g₁ = 1 ∧ det g₁ = 2)
    (hg₂ : ∃ g₂ : G, tr g₂ = 0 ∧ det g₂ = 2)
    (K : Type*) [Field K] [CharP K 3] :
    ¬ HasReducibleSemisimplification tr det K := by
  sorry

/-- **Corollary 3B (Absolute Irreducibility of Acuspidal `ℤ[i]` Level `6 + i` Pure 5-Torsion)**:
For any group `G` and trace/determinant data `tr, det : G → ZMod 5` attaining `(tr, det) = (3, 3)`
at `g₁` (representing `Frob_{3+2i}`, norm `13 ≡ 3 mod 5`, `disc = 2` non-square) and `(4, 3)`
at `g₂` (representing `Frob_{3-2i}`, norm `13 ≡ 3 mod 5`, `disc = 4 = 2²` nonzero square),
no reducible semisimplification exists over any field `K` of characteristic `5`.
Here `N(6+i) = 37` is acuspidal (`b₁^{cusp} = 0`) and `5 ∤ (37 - 1)(37 + 1)`. -/
theorem scholze_6plusi_mod5_abs_irreducible {G : Type*} [Group G]
    (tr det : G → ZMod 5)
    (hg₁ : ∃ g₁ : G, tr g₁ = 3 ∧ det g₁ = 3)
    (hg₂ : ∃ g₂ : G, tr g₂ = 4 ∧ det g₂ = 3)
    (K : Type*) [Field K] [CharP K 5] :
    ¬ HasReducibleSemisimplification tr det K := by
  sorry

/-- **Theorem 4 (Universal Multiplicity-Free Orthogonal Root-Number Vanishing, `Hom_G(⋀² V, 1) = 0`)**:
Let `K` be a field with `char(K) ≠ 2`, `G` a group acting linearly on a `K`-module `V` via `ρ`,
decomposed by `G`-equivariant projections `π : ι → (V →ₗ[K] V)` (`∑ i, π i = id`, `π i ∘ π j = 0`
for `i ≠ j`, `π i ∘ π i = π i`) that are mutually orthogonal for a `G`-invariant symmetric bilinear
form `S : V →ₗ[K] V →ₗ[K] K`. Suppose `S` satisfies Riesz representation for `G`-invariant bilinear
forms (`∀ B, G-inv → ∃ f, G-equiv ∧ ∀ u v, B u v = S (f u) v`) and the decomposition is
multiplicity-free Schur (`∀ f, G-equiv → (∀ i ≠ j, π i ∘ f ∘ π j = 0) ∧ (∀ i, ∃ c, π i ∘ f ∘ π i = c • π i)`).
Then EVERY `G`-invariant alternating bilinear form `B` on `V` vanishes identically (`B = 0`). -/
theorem orthogonal_mult_free_wedge_invariant_vanishes
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : G →* (V →ₗ[K] V))
    (π : ι → (V →ₗ[K] V))
    (hsum : ∑ i : ι, π i = LinearMap.id)
    (hidem : ∀ i : ι, (π i).comp (π i) = π i)
    (hdisj : ∀ i j : ι, i ≠ j → (π i).comp (π j) = 0)
    (S : V →ₗ[K] V →ₗ[K] K)
    (hS_sym : ∀ u v : V, S u v = S v u)
    (hS_orth : ∀ i j : ι, i ≠ j → ∀ u v : V, S (π i u) (π j v) = 0)
    (B : V →ₗ[K] V →ₗ[K] K)
    (hB_alt : ∀ v : V, B v v = 0)
    (hB_inv : ∀ g : G, ∀ u v : V, B (ρ g u) (ρ g v) = B u v)
    (hRiesz : ∃ f : V →ₗ[K] V,
      (∀ g : G, f.comp (ρ g) = (ρ g).comp f) ∧
      (∀ u v : V, B u v = S (f u) v))
    (hSchur : ∀ f : V →ₗ[K] V, (∀ g : G, f.comp (ρ g) = (ρ g).comp f) →
      (∀ i j : ι, i ≠ j → (π i).comp (f.comp (π j)) = 0) ∧
      (∀ i : ι, ∃ c : K, (π i).comp (f.comp (π i)) = c • π i)) :
    ∀ u v : V, B u v = 0 := by
  sorry

/-- **Theorem 5 (Universal Cross-Term Atkin–Lehner Parity Splitting)**:
Over any commutative ring `R`, for the antisymmetrized Alexander–Whitney cup pairing
`ω(a, b) = a₁ b₂ - a₂ b₁`, swapping base and Atkin–Lehner classes `(u, v) ↔ (v, u)` sends
`Sym(u, v) = ω(u, v') + ω(v, u')` to `-Sym(u, v)` (`W = -1`, symmetric square `Sym² V₀`)
and sends `Alt(u, v) = ω(u, v') - ω(v, u')` to `+Alt(u, v)` (`W = +1`, exterior square `⋀² V₀`). -/
theorem cross_term_atkin_lehner_parity_splitting {R : Type*} [CommRing R]
    (u₁ u₂ v₁ v₂ u₁' u₂' v₁' v₂' : R) :
    let ω : R → R → R → R → R := fun a₁ a₂ b₁ b₂ => a₁ * b₂ - a₂ * b₁
    let sym := ω u₁ u₂ v₁' v₂' + ω v₁ v₂ u₁' u₂'
    let alt := ω u₁ u₂ v₁' v₂' - ω v₁ v₂ u₁' u₂'
    let sym_swap := ω u₁' u₂' v₁ v₂ + ω v₁' v₂' u₁ u₂
    let alt_swap := ω u₁' u₂' v₁ v₂ - ω v₁' v₂' u₁ u₂
    sym_swap = -sym ∧ alt_swap = alt := by
  sorry

/-- **Theorem 6 (Exact Character Table Multiplicities for `Sym²` and `⋀²` Across All Three Rings)**:
Certifies the exact character inner products of `V₀ = H¹(Γ(2), ℚ)` in all three Euclidean CM rings:
1. `ℤ[ω]` (`G₂ = A₅`, `V₅ = χ₅`): `⟨χ₅, χ₅⟩ = 1`, `mult(1, ⋀² V₅) = 0`, `mult(V₅, ⋀² V₅) = 0`;
2. `ℤ[i]` (`G₂/⟨L⟩ = S₄`, `V₆ = V₃ ⊕ V₃ε`): `mult(1, ⋀² V₆) = 0`, `mult(V₃ε, Sym² V₆) = 1`, `mult(V₃ε, ⋀² V₆) = 3`;
3. `𝒪_{-7}` (`G₂ = S₃ × S₃`, `V₉ = (1 ⊕ std) ⊗ (1 ⊕ std)`): `mult(1⊗1, ⋀² V₉) = 0`,
   `mult(sgn⊗sgn, ⋀² V₉) = 0`, `mult(sgn⊗sgn, Sym² V₉) = 1`. -/
theorem three_rings_character_sym2_wedge2_tables :
    -- A_5 on V_5 = (5, 1, -1, 0, 0) with class sizes (1, 15, 20, 12, 12)
    (1 * (5 * 5) + 15 * (1 * 1) + 20 * ((-1) * (-1)) + 12 * 0 + 12 * 0 : ℤ) = 60 ∧
    (1 * ((25 - 5) / 2) + 15 * ((1 - 5) / 2) + 20 * ((1 - (-1)) / 2) : ℤ) = 0 ∧
    (1 * ((25 - 5) / 2) * 5 + 15 * ((1 - 5) / 2) * 1 + 20 * ((1 - (-1)) / 2) * (-1) : ℤ) = 0 ∧
    -- S_4 on V_6 = V_3 + V_3*sgn = (6, 0, -2, 0, 0) with class sizes (1, 6, 3, 8, 6)
    (1 * ((36 - 6) / 2) + 6 * ((0 - 6) / 2) + 3 * ((4 - 6) / 2) + 8 * ((0 - 0) / 2) + 6 * ((0 - (-2)) / 2) : ℤ) = 0 ∧
    (1 * ((36 + 6) / 2) * 3 + 6 * ((0 + 6) / 2) * (-1) + 3 * ((4 + 6) / 2) * (-1) + 8 * 0 + 6 * ((0 + (-2)) / 2) * 1 : ℤ) = 24 ∧
    (1 * ((36 - 6) / 2) * 3 + 6 * ((0 - 6) / 2) * (-1) + 3 * ((4 - 6) / 2) * (-1) + 8 * 0 + 6 * ((0 - (-2)) / 2) * 1 : ℤ) = 72 ∧
    -- S_3 x S_3 on V_9 = (1+std) x (1+std)
    (1 * ((81 - 9) / 2) + 6 * ((9 - 9) / 2) + 9 * ((1 - 9) / 2) : ℤ) = 0 ∧
    (1 * ((81 - 9) / 2) * 1 + 6 * ((9 - 9) / 2) * (-1) + 9 * ((1 - 9) / 2) * 1 : ℤ) = 0 ∧
    (1 * ((81 + 9) / 2) * 1 + 6 * ((9 + 9) / 2) * (-1) + 9 * ((1 + 9) / 2) * 1 : ℤ) = 36 := by
  sorry

/-- **Theorem 7 (Universal-Coefficients Integer Cokernel `q`-Torsion Certificate)**:
For any integer matrix `D : Matrix (Fin m) (Fin n) ℤ`, any integer `q : ℤ`, and vectors
`v : Fin n → ℤ`, `w : Fin m → ℤ` satisfying `D *ᵥ v = q • w` with `w ∉ range(D)`
(`∀ u, D *ᵥ u ≠ w`), the quotient class `[w]` in the cokernel `(Fin m → ℤ) ⧸ range(D)`
(modeling `H₁(Γ, ℤ)`) is a NONZERO `q`-torsion element: `q • [w] = 0 ∧ [w] ≠ 0`. -/
theorem universal_coefficients_mod_q_torsion_criterion {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℤ) (q : ℤ) (v : Fin n → ℤ) (w : Fin m → ℤ)
    (hdiv : D.mulVec v = q • w)
    (hnot : ∀ u : Fin n → ℤ, D.mulVec u ≠ w) :
    let Q := (Fin m → ℤ) ⧸ LinearMap.range (Matrix.mulVecLin D)
    let cls : Q := Submodule.Quotient.mk w
    q • cls = 0 ∧ cls ≠ 0 := by
  sorry

/-- **Theorem 8 (Exact Mordell–Weil Point Multiples, Odd-Prime Lutz Certificates, and 9-Torsion)**:
Over any field `K` of characteristic `0` containing `i` with `i² = -1` (modeling `ℚ(i)`):
1. `E_{5+4i}^{MISSED}: y² + (1+i)xy = x³ + (-3-2i)x² + (2+4i)x - 2i` has `Δ = 32 i (5 + 4i)`,
   contains `Q = (1, 0)`, and satisfies `x(3Q) = (333 + 12i)/169` (unramified denominator `13²`);
2. `E_{7+2i}^{MISSED}: y² + (1+i)xy + (1+i)y = x³ + 2i x² - x` has `Δ = -160 - 288i = -32 i (1 - i)(7 + 2i)`,
   contains `P = (0, 0)`, and satisfies `x(3P) = (-188 - 980i)/841` (unramified denominator `29²`);
3. `56b1: y² = x³ - x² - 4` has `Δ = -7168 = -2¹⁰ · 7`, contains `P = (0, 2i)`, and satisfies
   `x(5P) = 528/289` (unramified denominator `17²`);
4. `E_{7+2i}^{HIT}: y² + xy + y = x³ + (-1+2i)x² + (-2-i)x - i` has `Δ = 16(1 - i)(7 + 2i)`,
   contains `T = (-i, 0)`, and satisfies exact order `9` (`3T = (-1, 1+i)`, `8T = (-i, -1+i) = -T`). -/
theorem mordell_weil_lutz_certificates_and_nine_torsion
    {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1) :
    -- 1. E_{5+4i}^{MISSED}
    (weierstrassDisc (1 + i) (-3 - 2 * i) 0 (2 + 4 * i) (-2 * i) = 32 * i * (5 + 4 * i) ∧
     OnWeierstrass (1 + i) (-3 - 2 * i) 0 (2 + 4 * i) (-2 * i) 1 0 ∧
     let p2 := weierstrassDouble (1 + i) (-3 - 2 * i) 0 (2 + 4 * i) 1 0
     let p3 := weierstrassAddDistinct (1 + i) (-3 - 2 * i) 0 p2.1 p2.2 1 0
     p2 = (3 / 2 * i, 7 / 4 - 1 / 4 * i) ∧
     p3.1 = (333 + 12 * i) / 169) ∧
    -- 2. E_{7+2i}^{MISSED}
    (weierstrassDisc (1 + i) (2 * i) (1 + i) (-1) 0 = -32 * i * (1 - i) * (7 + 2 * i) ∧
     OnWeierstrass (1 + i) (2 * i) (1 + i) (-1) 0 0 0 ∧
     let q2 := weierstrassDouble (1 + i) (2 * i) (1 + i) (-1) 0 0
     let q3 := weierstrassAddDistinct (1 + i) (2 * i) (1 + i) q2.1 q2.2 0 0
     q2 = (-1 - 5 / 2 * i, -17 / 4 + 7 / 4 * i) ∧
     q3.1 = (-188 - 980 * i) / 841) ∧
    -- 3. 56b1 on Z[i] level 7
    (weierstrassDisc (0 : K) (-1) 0 0 (-4) = -7168 ∧
     OnWeierstrass (0 : K) (-1) 0 0 (-4) 0 (2 * i) ∧
     let r2 := weierstrassDouble (0 : K) (-1) 0 0 0 (2 * i)
     let r3 := weierstrassAddDistinct (0 : K) (-1) 0 r2.1 r2.2 0 (2 * i)
     let r4 := weierstrassDouble (0 : K) (-1) 0 0 r2.1 r2.2
     let r5 := weierstrassAddDistinct (0 : K) (-1) 0 r4.1 r4.2 0 (2 * i)
     r2 = (1, -2 * i) ∧ r3 = (-16, -66 * i) ∧ r4 = (-17 / 16, 161 / 64 * i) ∧
     r5.1 = 528 / 289) ∧
    -- 4. E_{7+2i}^{HIT} exact 9-torsion point T = (-i, 0)
    (weierstrassDisc (1 : K) (-1 + 2 * i) 1 (-2 - i) (-i) = 16 * (1 - i) * (7 + 2 * i) ∧
     OnWeierstrass (1 : K) (-1 + 2 * i) 1 (-2 - i) (-i) (-i) 0 ∧
     let t2 := weierstrassDouble (1 : K) (-1 + 2 * i) 1 (-2 - i) (-i) 0
     let t3 := weierstrassAddDistinct (1 : K) (-1 + 2 * i) 1 t2.1 t2.2 (-i) 0
     let t4 := weierstrassDouble (1 : K) (-1 + 2 * i) 1 (-2 - i) t2.1 t2.2
     let t8 := weierstrassDouble (1 : K) (-1 + 2 * i) 1 (-2 - i) t4.1 t4.2
     t2 = (1, -1 + i) ∧ t3 = (-1, 1 + i) ∧ t4 = (1 - 2 * i, -1 + 3 * i) ∧
     t8 = (-i, -1 + i) ∧ t8.1 = -i ∧ t8.2 + 0 + 1 * (-i) + 1 = 0) := by
  sorry

end TraceCriterion.Paper5
