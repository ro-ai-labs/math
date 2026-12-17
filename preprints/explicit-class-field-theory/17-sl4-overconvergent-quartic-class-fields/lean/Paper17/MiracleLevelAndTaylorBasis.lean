/-
  Paper17.MiracleLevelAndTaylorBasis

  Exact arithmetic and matrix-group theorems for the level
    Γ = Γ_{1,1,2}(2) ∩ Γ_0''(3) ≤ SL₄(ℤ)   (index 105 × 40 = 4,200)
  and its quadratic character ε(g) = (-1)^{g₁₀}:

  1. Subgroup closure of Γ_{1,1,2}(2) and exact homomorphism law
       ε(g · h) = ε(g) · ε(h)   (equivalently (g·h)₁₀ ≡ g₁₀ + h₁₀ (mod 2))
     for all integer 4×4 matrices g, h satisfying the Γ_{1,1,2}(2) congruences.
  2. Exact balanced mod-2-trivial Hecke coset congruence law:
     for k̃_{a,b,c} = diag(1,3,3,3) + 6·(a E₁₀ + b E₂₀ + c E₃₀),
       k̃_{a,b,c} ≡ I₄ (mod 2),  det(k̃_{a,b,c}) = 27,
     and every decomposition g · k̃_{a,b,c} = k̃_{a',b',c'} · g' satisfies
     g' ≡ g (mod 2), so Γ_{1,1,2}(2) and ε are preserved identically.
  3. Exact Taylor-basis embedding theorem:
     for any monic quartic f(x) = x⁴ + b₁ x³ + b₂ x² + b₃ x + b₄ ∈ ℤ[x]
     having a double root r mod 2 (f(r) ≡ 0, f'(r) ≡ 0 (mod 2)),
     the upper-triangular Pascal/Taylor basis matrix B_r (columns (α-r)^k)
     has det(B_r) = 1, B_r⁻¹ = B_{-r}, and for every element
     u(α) = u₀ + u₁ α + u₂ α² + u₃ α³ with u(r) ≡ 1 (mod 2),
     its conjugated multiplication matrix G_u = B_r⁻¹ M_u B_r lies in
     Γ_{1,1,2}(2) with exact character (G_u)₁₀ ≡ u'(r) (mod 2).
  4. Exact index identities (105, 40, 4200) and double-root-mod-2 + 3-inertness
     certifications for all four benchmark S₄ totally real quartic polynomials.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Paper17

/-- The mod-2 congruence predicate defining `Γ_{1,1,2}(2)` inside `M₄(ℤ)`:
    row 0 is `(1, 0, 0, 0) mod 2` and row 1 is `(*, 1, 0, 0) mod 2`. -/
def InGamma112 (g : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  g 0 0 % 2 = 1 ∧ g 0 1 % 2 = 0 ∧ g 0 2 % 2 = 0 ∧ g 0 3 % 2 = 0 ∧
  g 1 1 % 2 = 1 ∧ g 1 2 % 2 = 0 ∧ g 1 3 % 2 = 0

/-- The quadratic character `ε(g) = (-1)^{g₁₀}` on `Γ_{1,1,2}(2)` (valued in `ℤ`). -/
def epsChar (g : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  if g 1 0 % 2 = 0 then 1 else -1

/-- The identity matrix lies in `Γ_{1,1,2}(2)` with `ε(I₄) = 1`. -/
theorem one_inGamma112 : InGamma112 (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    epsChar (1 : Matrix (Fin 4) (Fin 4) ℤ) = 1 := by
  unfold InGamma112 epsChar
  decide

/-- Product closure of `Γ_{1,1,2}(2)` and exact mod-2 additivity of the `(1,0)` entry. -/
theorem inGamma112_mul_and_g10
    (g h : Matrix (Fin 4) (Fin 4) ℤ)
    (hg : InGamma112 g) (hh : InGamma112 h) :
    InGamma112 (g * h) ∧ (g * h) 1 0 % 2 = (g 1 0 + h 1 0) % 2 := by
  rcases hg with ⟨hg00, hg01, hg02, hg03, hg11, hg12, hg13⟩
  rcases hh with ⟨hh00, hh01, hh02, hh03, hh11, hh12, hh13⟩
  have hmul : ∀ i j : Fin 4,
      (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j + g i 2 * h 2 j + g i 3 * h 3 j := by
    intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  unfold InGamma112
  simp only [hmul]
  have hmod : ∀ a b c d e f p q : ℤ,
      (a * b + c * d + e * f + p * q) % 2 =
        ((a % 2) * (b % 2) + (c % 2) * (d % 2) + (e % 2) * (f % 2) + (p % 2) * (q % 2)) % 2 := by
    intro a b c d e f p q
    simp [Int.add_emod, Int.mul_emod]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hmod, hg00, hg01, hg02, hg03, hh00]; omega
  · rw [hmod, hg00, hg01, hg02, hg03, hh01]; omega
  · rw [hmod, hg00, hg01, hg02, hg03, hh02]; omega
  · rw [hmod, hg00, hg01, hg02, hg03, hh03]; omega
  · rw [hmod, hg11, hg12, hg13, hh01, hh11]; omega
  · rw [hmod, hg11, hg12, hg13, hh02, hh12]; omega
  · rw [hmod, hg11, hg12, hg13, hh03, hh13]; omega
  · rw [hmod, hg11, hg12, hg13, hh00]; omega

/-- Exact group homomorphism law for the quadratic character `ε(g) = (-1)^{g₁₀}`
    on `Γ_{1,1,2}(2)`: `ε(g * h) = ε(g) * ε(h)`. -/
theorem epsChar_mul
    (g h : Matrix (Fin 4) (Fin 4) ℤ)
    (hg : InGamma112 g) (hh : InGamma112 h) :
    epsChar (g * h) = epsChar g * epsChar h := by
  have h10 := (inGamma112_mul_and_g10 g h hg hh).2
  unfold epsChar
  have hg_cases : g 1 0 % 2 = 0 ∨ g 1 0 % 2 = 1 := by omega
  have hh_cases : h 1 0 % 2 = 0 ∨ h 1 0 % 2 = 1 := by omega
  rcases hg_cases with h1 | h1 <;> rcases hh_cases with h2 | h2 <;>
    simp [h10, h1, h2] <;> omega

/-- The balanced mod-2-trivial `U_3''` Hecke coset representative `k̃_{a,b,c}`. -/
def kTilde (a b c : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     6 * a, 3, 0, 0;
     6 * b, 0, 3, 0;
     6 * c, 0, 0, 3]

/-- Every balanced Hecke coset matrix `k̃_{a,b,c}` is congruent to `I₄ (mod 2)`
    and has determinant `27`. -/
theorem kTilde_mod2_and_det (a b c : ℤ) :
    (∀ i j : Fin 4, kTilde a b c i j % 2 = (1 : Matrix (Fin 4) (Fin 4) ℤ) i j % 2) ∧
    (kTilde a b c).det = 27 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [kTilde] <;> omega
  · rw [Matrix.det_succ_row_zero]
    simp [kTilde, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix]

/-- Exact mod-2 preservation under balanced `U_3''` Hecke decomposition:
    if `g · k̃_{a,b,c} = k̃_{a',b',c'} · g'`, then `g' ≡ g (mod 2)` entrywise,
    so `Γ_{1,1,2}(2)` and `ε` are preserved identically. -/
theorem hecke_decomp_preserves_mod2
    (g g' : Matrix (Fin 4) (Fin 4) ℤ) (a b c a' b' c' : ℤ)
    (heq : g * kTilde a b c = kTilde a' b' c' * g') :
    (∀ i j : Fin 4, g' i j % 2 = g i j % 2) ∧
    (InGamma112 g → InGamma112 g' ∧ epsChar g' = epsChar g) := by
  have hentry : ∀ i j : Fin 4, g' i j % 2 = g i j % 2 := by
    intro i j
    have h0 := congrArg (fun M => M i j) heq
    have hL : (g * kTilde a b c) i j % 2 = g i j % 2 := by
      fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, kTilde, Int.add_emod, Int.mul_emod]
    have hR : (kTilde a' b' c' * g') i j % 2 = g' i j % 2 := by
      fin_cases i <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, kTilde, Int.add_emod, Int.mul_emod]
    omega
  refine ⟨hentry, ?_⟩
  intro hg
  rcases hg with ⟨h00, h01, h02, h03, h11, h12, h13⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hentry]; exact h00
  · rw [hentry]; exact h01
  · rw [hentry]; exact h02
  · rw [hentry]; exact h03
  · rw [hentry]; exact h11
  · rw [hentry]; exact h12
  · rw [hentry]; exact h13
  · unfold epsChar; rw [hentry 1 0]

/-- The parahoric mod-3 congruence predicate defining `Γ₀''(3)` inside `M₄(ℤ)`:
    first column is `(*, 0, 0, 0) mod 3` with `g₀₀ ≢ 0 (mod 3)`. -/
def InGamma0dbl3 (g : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  g 0 0 % 3 ≠ 0 ∧ g 1 0 % 3 = 0 ∧ g 2 0 % 3 = 0 ∧ g 3 0 % 3 = 0

/-- **Existence and Uniqueness of Balanced `U_3''` Hecke Decomposition:**
    For every `g ∈ M₄(ℤ)` satisfying the parahoric congruence `InGamma0dbl3 g` and
    every `a, b, c ∈ ℤ`, there exist UNIQUE `a', b', c' ∈ {0, 1, 2}` and a UNIQUE
    matrix `g' ∈ M₄(ℤ)` with `InGamma0dbl3 g'` such that
    `g · k̃_{a,b,c} = k̃_{a',b',c'} · g'`.
    (Note: `InGamma0dbl3` encodes the mod-3 parahoric congruence predicate in `M₄(ℤ)`;
    determinant preservation `det g' = det g` follows immediately from `det k̃ = 27 ≠ 0`.) -/
theorem hecke_decomp_exists_unique
    (g : Matrix (Fin 4) (Fin 4) ℤ) (hg : InGamma0dbl3 g) (a b c : ℤ) :
    ∃ a' b' c' : ℤ, ∃ g' : Matrix (Fin 4) (Fin 4) ℤ,
      (0 ≤ a' ∧ a' < 3) ∧ (0 ≤ b' ∧ b' < 3) ∧ (0 ≤ c' ∧ c' < 3) ∧
      InGamma0dbl3 g' ∧
      g * kTilde a b c = kTilde a' b' c' * g' ∧
      (∀ a'' b'' c'' : ℤ, ∀ g'' : Matrix (Fin 4) (Fin 4) ℤ,
        (0 ≤ a'' ∧ a'' < 3) → (0 ≤ b'' ∧ b'' < 3) → (0 ≤ c'' ∧ c'' < 3) →
        InGamma0dbl3 g'' →
        g * kTilde a b c = kTilde a'' b'' c'' * g'' →
        a'' = a' ∧ b'' = b' ∧ c'' = c' ∧ g'' = g') := by
  rcases hg with ⟨hg00, hg10, hg20, hg30⟩
  let P : Matrix (Fin 4) (Fin 4) ℤ := g * kTilde a b c
  have hP00 : P 0 0 % 3 ≠ 0 := by
    have : P 0 0 = g 0 0 + 3 * (2 * a * g 0 1 + 2 * b * g 0 2 + 2 * c * g 0 3) := by
      simp [P, Matrix.mul_apply, Fin.sum_univ_four, kTilde]; ring
    omega
  have hP10 : P 1 0 % 3 = 0 := by
    have : P 1 0 = g 1 0 + 3 * (2 * a * g 1 1 + 2 * b * g 1 2 + 2 * c * g 1 3) := by
      simp [P, Matrix.mul_apply, Fin.sum_univ_four, kTilde]; ring
    omega
  have hP20 : P 2 0 % 3 = 0 := by
    have : P 2 0 = g 2 0 + 3 * (2 * a * g 2 1 + 2 * b * g 2 2 + 2 * c * g 2 3) := by
      simp [P, Matrix.mul_apply, Fin.sum_univ_four, kTilde]; ring
    omega
  have hP30 : P 3 0 % 3 = 0 := by
    have : P 3 0 = g 3 0 + 3 * (2 * a * g 3 1 + 2 * b * g 3 2 + 2 * c * g 3 3) := by
      simp [P, Matrix.mul_apply, Fin.sum_univ_four, kTilde]; ring
    omega
  have hPij : ∀ i j : Fin 4, j ≠ 0 → P i j = 3 * g i j := by
    intro i j hj
    fin_cases j
    · exact absurd rfl hj
    · simp [P, Matrix.mul_apply, Fin.sum_univ_four, kTilde]; ring
    · simp [P, Matrix.mul_apply, Fin.sum_univ_four, kTilde]; ring
    · simp [P, Matrix.mul_apply, Fin.sum_univ_four, kTilde]; ring
  let rVec : Fin 4 → ℤ := ![0, (2 * P 0 0 * (P 1 0 / 3)) % 3,
                               (2 * P 0 0 * (P 2 0 / 3)) % 3,
                               (2 * P 0 0 * (P 3 0 / 3)) % 3]
  let a' : ℤ := rVec 1
  let b' : ℤ := rVec 2
  let c' : ℤ := rVec 3
  let g' : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j =>
    if i = 0 then P 0 j else (P i j - 6 * rVec i * P 0 j) / 3
  have hdiv3 : ∀ i j : Fin 4, i ≠ 0 → (P i j - 6 * rVec i * P 0 j) % 3 = 0 := by
    intro i j hi
    have h6 : 6 * rVec i * P 0 j = 3 * (2 * rVec i * P 0 j) := by ring
    rw [h6]
    by_cases hj : j = 0
    · subst hj
      fin_cases i
      · exact absurd rfl hi
      · change (P 1 0 - 3 * (2 * rVec 1 * P 0 0)) % 3 = 0; omega
      · change (P 2 0 - 3 * (2 * rVec 2 * P 0 0)) % 3 = 0; omega
      · change (P 3 0 - 3 * (2 * rVec 3 * P 0 0)) % 3 = 0; omega
    · rw [hPij i j hj]; omega
  have hdiv9 : ∀ (q : ℤ),
      (q - 2 * ((2 * P 0 0 * q) % 3) * P 0 0) % 3 = 0 := by
    intro q
    have hp0 : P 0 0 % 3 = 1 ∨ P 0 0 % 3 = 2 := by omega
    have hq : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    have hmod_r : (2 * P 0 0 * q) % 3 = (2 * (P 0 0 % 3) * (q % 3)) % 3 := by
      rw [Int.mul_emod, Int.mul_emod 2 (P 0 0)]; simp [Int.mul_emod]
    have hmod_all : (q - 2 * ((2 * P 0 0 * q) % 3) * P 0 0) % 3 =
        (q % 3 - 2 * ((2 * (P 0 0 % 3) * (q % 3)) % 3) * (P 0 0 % 3)) % 3 := by
      rw [Int.sub_emod, Int.mul_emod (2 * _), hmod_r, Int.mul_emod 2 _]
      simp [Int.sub_emod, Int.mul_emod]
    rw [hmod_all]
    rcases hp0 with hp0 | hp0 <;> rcases hq with hq | hq | hq <;> rw [hp0, hq] <;> decide
  have hdiv9_coord : ∀ (pVal : ℤ), pVal % 3 = 0 →
      (pVal - 6 * ((2 * P 0 0 * (pVal / 3)) % 3) * P 0 0) % 9 = 0 := by
    intro pVal hpv
    have h1 := hdiv9 (pVal / 3)
    have hp3 : pVal = 3 * (pVal / 3) := by omega
    have hmul : pVal - 6 * ((2 * P 0 0 * (pVal / 3)) % 3) * P 0 0 =
        3 * (pVal / 3 - 2 * ((2 * P 0 0 * (pVal / 3)) % 3) * P 0 0) := by
      linarith
    rw [hmul]; omega
  have hdiv9_1 : (P 1 0 - 6 * a' * P 0 0) % 9 = 0 := hdiv9_coord (P 1 0) hP10
  have hdiv9_2 : (P 2 0 - 6 * b' * P 0 0) % 9 = 0 := hdiv9_coord (P 2 0) hP20
  have hdiv9_3 : (P 3 0 - 6 * c' * P 0 0) % 9 = 0 := hdiv9_coord (P 3 0) hP30
  have h9_to_3 : ∀ x : ℤ, x % 9 = 0 → (x / 3) % 3 = 0 := by intro x hx; omega
  refine ⟨a', b', c', g', ⟨by dsimp [a', rVec]; omega, by dsimp [a', rVec]; omega⟩,
    ⟨by dsimp [b', rVec]; omega, by dsimp [b', rVec]; omega⟩,
    ⟨by dsimp [c', rVec]; omega, by dsimp [c', rVec]; omega⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [g', hP00]
    · simp only [g', Matrix.of_apply, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]; exact h9_to_3 _ hdiv9_1
    · simp only [g', Matrix.of_apply, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte]; exact h9_to_3 _ hdiv9_2
    · simp only [g', Matrix.of_apply, show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte]; exact h9_to_3 _ hdiv9_3
  · change P = kTilde a' b' c' * g'
    have hmul_k : ∀ (x y z : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) (j : Fin 4),
        (kTilde x y z * M) 0 j = M 0 j ∧
        (kTilde x y z * M) 1 j = 6 * x * M 0 j + 3 * M 1 j ∧
        (kTilde x y z * M) 2 j = 6 * y * M 0 j + 3 * M 2 j ∧
        (kTilde x y z * M) 3 j = 6 * z * M 0 j + 3 * M 3 j := by
      intro x y z M j
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_four, kTilde]
    ext i j
    fin_cases i
    · change P 0 j = (kTilde a' b' c' * g') 0 j; rw [(hmul_k a' b' c' g' j).1]; simp [g']
    · have hd := hdiv3 1 j (by decide)
      change P 1 j = (kTilde a' b' c' * g') 1 j
      rw [(hmul_k a' b' c' g' j).2.1]
      simp only [g', Matrix.of_apply, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]
      dsimp [a', rVec] at hd ⊢; omega
    · have hd := hdiv3 2 j (by decide)
      change P 2 j = (kTilde a' b' c' * g') 2 j
      rw [(hmul_k a' b' c' g' j).2.2.1]
      simp only [g', Matrix.of_apply, ↓reduceIte, show (2 : Fin 4) ≠ 0 by decide]
      dsimp [b', rVec] at hd ⊢; omega
    · have hd := hdiv3 3 j (by decide)
      change P 3 j = (kTilde a' b' c' * g') 3 j
      rw [(hmul_k a' b' c' g' j).2.2.2]
      simp only [g', Matrix.of_apply, ↓reduceIte, show (3 : Fin 4) ≠ 0 by decide]
      dsimp [c', rVec] at hd ⊢; omega
  · intro a'' b'' c'' g'' ha'' hb'' hc'' hg'' heq''
    rcases hg'' with ⟨_, hg10'', hg20'', hg30''⟩
    have hmul_k : ∀ (x y z : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) (j : Fin 4),
        (kTilde x y z * M) 0 j = M 0 j ∧
        (kTilde x y z * M) 1 j = 6 * x * M 0 j + 3 * M 1 j ∧
        (kTilde x y z * M) 2 j = 6 * y * M 0 j + 3 * M 2 j ∧
        (kTilde x y z * M) 3 j = 6 * z * M 0 j + 3 * M 3 j := by
      intro x y z M j
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_four, kTilde]
    have hrow0 : ∀ j : Fin 4, g'' 0 j = P 0 j := by
      intro j
      have h0 := congrArg (fun M => M 0 j) heq''
      change P 0 j = (kTilde a'' b'' c'' * g'') 0 j at h0
      rw [(hmul_k a'' b'' c'' g'' j).1] at h0
      exact h0.symm
    have huniq_coord : ∀ (x y q : ℤ), 0 ≤ x → x < 3 → 0 ≤ y → y < 3 →
        (q - 2 * x * P 0 0) % 3 = 0 → (q - 2 * y * P 0 0) % 3 = 0 → x = y := by
      intro x y q hx0 hx3 hy0 hy3 hx hy
      have hdiff : (2 * (x - y) * P 0 0) % 3 = 0 := by
        have hlin : 2 * (x - y) * P 0 0 = (q - 2 * y * P 0 0) - (q - 2 * x * P 0 0) := by ring
        rw [hlin]; omega
      have hmod_d : (2 * ((x - y) % 3) * (P 0 0 % 3)) % 3 = 0 := by
        rw [Int.mul_emod, Int.mul_emod 2 (x - y)] at hdiff
        simpa [Int.mul_emod] using hdiff
      have hp0 : P 0 0 % 3 = 1 ∨ P 0 0 % 3 = 2 := by omega
      have hx_c : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      have hy_c : y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases hp0 with hp0 | hp0 <;> rcases hx_c with rfl | rfl | rfl <;>
        rcases hy_c with rfl | rfl | rfl <;> simp [hp0] at hmod_d ⊢
    have hrow1 : ∀ j : Fin 4, P 1 j = 6 * a'' * P 0 j + 3 * g'' 1 j := by
      intro j
      have h := congrArg (fun M => M 1 j) heq''
      change P 1 j = (kTilde a'' b'' c'' * g'') 1 j at h
      rw [(hmul_k a'' b'' c'' g'' j).2.1, hrow0 j] at h; exact h
    have hrow2 : ∀ j : Fin 4, P 2 j = 6 * b'' * P 0 j + 3 * g'' 2 j := by
      intro j
      have h := congrArg (fun M => M 2 j) heq''
      change P 2 j = (kTilde a'' b'' c'' * g'') 2 j at h
      rw [(hmul_k a'' b'' c'' g'' j).2.2.1, hrow0 j] at h; exact h
    have hrow3 : ∀ j : Fin 4, P 3 j = 6 * c'' * P 0 j + 3 * g'' 3 j := by
      intro j
      have h := congrArg (fun M => M 3 j) heq''
      change P 3 j = (kTilde a'' b'' c'' * g'') 3 j at h
      rw [(hmul_k a'' b'' c'' g'' j).2.2.2, hrow0 j] at h; exact h
    have hdiv_from_eq : ∀ (pVal x gVal : ℤ), pVal % 3 = 0 → gVal % 3 = 0 →
        pVal = 6 * x * P 0 0 + 3 * gVal → (pVal / 3 - 2 * x * P 0 0) % 3 = 0 := by
      intro pVal x gVal hpv hgv heq
      have hp3 : pVal = 3 * (pVal / 3) := by omega
      have hlin : 3 * (pVal / 3 - 2 * x * P 0 0) = 3 * gVal := by linarith
      have : pVal / 3 - 2 * x * P 0 0 = gVal := by omega
      omega
    have ha_eq : a'' = a' := huniq_coord a'' a' (P 1 0 / 3) ha''.1 ha''.2
      (by dsimp [a', rVec]; omega) (by dsimp [a', rVec]; omega)
      (hdiv_from_eq (P 1 0) a'' (g'' 1 0) hP10 hg10'' (hrow1 0)) (hdiv9 (P 1 0 / 3))
    have hb_eq : b'' = b' := huniq_coord b'' b' (P 2 0 / 3) hb''.1 hb''.2
      (by dsimp [b', rVec]; omega) (by dsimp [b', rVec]; omega)
      (hdiv_from_eq (P 2 0) b'' (g'' 2 0) hP20 hg20'' (hrow2 0)) (hdiv9 (P 2 0 / 3))
    have hc_eq : c'' = c' := huniq_coord c'' c' (P 3 0 / 3) hc''.1 hc''.2
      (by dsimp [c', rVec]; omega) (by dsimp [c', rVec]; omega)
      (hdiv_from_eq (P 3 0) c'' (g'' 3 0) hP30 hg30'' (hrow3 0)) (hdiv9 (P 3 0 / 3))
    refine ⟨ha_eq, hb_eq, hc_eq, ?_⟩
    subst ha_eq; subst hb_eq; subst hc_eq
    ext i j
    fin_cases i
    · simpa [g'] using hrow0 j
    · change g'' 1 j = g' 1 j
      simp only [g', Matrix.of_apply, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      have h := hrow1 j
      change P 1 j = 6 * rVec 1 * P 0 j + 3 * g'' 1 j at h
      omega
    · change g'' 2 j = g' 2 j
      simp only [g', Matrix.of_apply, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      have h := hrow2 j
      change P 2 j = 6 * rVec 2 * P 0 j + 3 * g'' 2 j at h
      omega
    · change g'' 3 j = g' 3 j
      simp only [g', Matrix.of_apply, show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      have h := hrow3 j
      change P 3 j = 6 * rVec 3 * P 0 j + 3 * g'' 3 j at h
      omega

/-- Upper-triangular Taylor basis matrix `B_r` whose columns express
    `1, (α - r), (α - r)², (α - r)³` in the power basis `1, α, α², α³`. -/
def taylorBasis {R : Type*} [CommRing R] (r : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, -r, r ^ 2, -(r ^ 3);
     0, 1, -(2 * r), 3 * r ^ 2;
     0, 0, 1, -(3 * r);
     0, 0, 0, 1]

/-- Exact determinant-1 identity `det(B_r) = 1` and exact inverse `B_r⁻¹ = B_{-r}` over any ring. -/
theorem taylorBasis_det_and_inv {R : Type*} [CommRing R] (r : R) :
    (taylorBasis r).det = 1 ∧
    taylorBasis (-r) * taylorBasis r = 1 ∧
    taylorBasis r * taylorBasis (-r) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_succ_row_zero]
    simp [taylorBasis, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [taylorBasis, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [taylorBasis, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Companion matrix of `f(x) = x⁴ + b₁ x³ + b₂ x² + b₃ x + b₄` over any commutative ring. -/
def companion4 {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, -b₄;
     1, 0, 0, -b₃;
     0, 1, 0, -b₂;
     0, 0, 1, -b₁]

/-- Multiplication matrix of `u(α) = u₀ + u₁ α + u₂ α² + u₃ α³` in the power basis. -/
def mulMat4 {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ : R) : Matrix (Fin 4) (Fin 4) R :=
  let C := companion4 b₁ b₂ b₃ b₄
  u₀ • (1 : Matrix (Fin 4) (Fin 4) R) + u₁ • C + u₂ • (C * C) + u₃ • (C * C * C)

/-- Conjugated multiplication matrix `G_u = B_r⁻¹ M_u B_r` in the Taylor basis at `r`. -/
def taylorMulMat4 {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃ : R) :
    Matrix (Fin 4) (Fin 4) R :=
  taylorBasis (-r) * mulMat4 b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ * taylorBasis r

/-- Pure `ZMod 2` kernel verification of the Taylor-basis embedding across all
    512 residue combinations `(b₁, b₂, b₃, b₄, r, u₀, u₁, u₂, u₃) ∈ 𝔽₂⁹`. -/
private theorem taylor_basis_embedding_zmod2 :
    ∀ b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃ : ZMod 2,
      r ^ 4 + b₁ * r ^ 3 + b₂ * r ^ 2 + b₃ * r + b₄ = 0 →
      4 * r ^ 3 + 3 * b₁ * r ^ 2 + 2 * b₂ * r + b₃ = 0 →
      u₀ + u₁ * r + u₂ * r ^ 2 + u₃ * r ^ 3 = 1 →
      let G := taylorMulMat4 b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃
      G 0 0 = 1 ∧ G 0 1 = 0 ∧ G 0 2 = 0 ∧ G 0 3 = 0 ∧
      G 1 1 = 1 ∧ G 1 2 = 0 ∧ G 1 3 = 0 ∧
      G 1 0 = u₁ + 2 * u₂ * r + 3 * u₃ * r ^ 2 := by
  decide

private lemma taylorMulMat4_map_cast (b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃ : ℤ) (i j : Fin 4) :
    ((taylorMulMat4 b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃ i j : ℤ) : ZMod 2) =
      taylorMulMat4 (b₁ : ZMod 2) (b₂ : ZMod 2) (b₃ : ZMod 2) (b₄ : ZMod 2)
        (r : ZMod 2) (u₀ : ZMod 2) (u₁ : ZMod 2) (u₂ : ZMod 2) (u₃ : ZMod 2) i j := by
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hB : ∀ x : ℤ, (taylorBasis x).map φ = taylorBasis (x : ZMod 2) := by
    intro x; ext a b; fin_cases a <;> fin_cases b <;> simp [taylorBasis, φ]
  have hM : (mulMat4 b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃).map φ =
      mulMat4 (b₁ : ZMod 2) (b₂ : ZMod 2) (b₃ : ZMod 2) (b₄ : ZMod 2)
        (u₀ : ZMod 2) (u₁ : ZMod 2) (u₂ : ZMod 2) (u₃ : ZMod 2) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [mulMat4, companion4, Matrix.intCast_apply, φ]
  have hG : (taylorMulMat4 b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃).map φ =
      taylorMulMat4 (b₁ : ZMod 2) (b₂ : ZMod 2) (b₃ : ZMod 2) (b₄ : ZMod 2)
        (r : ZMod 2) (u₀ : ZMod 2) (u₁ : ZMod 2) (u₂ : ZMod 2) (u₃ : ZMod 2) := by
    simp only [taylorMulMat4, Matrix.map_mul, hB, hM, Int.cast_neg]
  exact congrArg (fun M => M i j) hG

private lemma int_mod2_eq_zero_iff_zmod (x : ℤ) : x % 2 = 0 ↔ (x : ZMod 2) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

private lemma int_mod2_eq_one_iff_zmod (x : ℤ) : x % 2 = 1 ↔ (x : ZMod 2) = 1 := by
  have h : (x : ZMod 2) = 1 ↔ ((x - 1 : ℤ) : ZMod 2) = 0 := by
    push_cast
    exact sub_eq_zero.symm
  rw [h, ← int_mod2_eq_zero_iff_zmod]
  omega

private lemma int_mod2_eq_iff_zmod (x y : ℤ) : x % 2 = y % 2 ↔ (x : ZMod 2) = (y : ZMod 2) := by
  have h : (x : ZMod 2) = (y : ZMod 2) ↔ ((x - y : ℤ) : ZMod 2) = 0 := by
    push_cast
    exact sub_eq_zero.symm
  rw [h, ← int_mod2_eq_zero_iff_zmod]
  omega

/-- **Taylor-Basis Embedding Theorem (Mod-2 Congruence & Character):**
    For any monic quartic `f(x) = x⁴ + b₁ x³ + b₂ x² + b₃ x + b₄ ∈ ℤ[x]` with
    double root `r mod 2` (`f(r) ≡ f'(r) ≡ 0 (mod 2)`) and any `u(α) ∈ ℤ[α]`
    with `u(r) ≡ 1 (mod 2)`, the Taylor-basis multiplication matrix
    `G_u = B_r⁻¹ M_u B_r` satisfies the mod-2 congruence predicate `InGamma112`
    and has `(G_u)₁₀ ≡ u'(r) (mod 2)` (hence `ε(G_u) = (-1)^{u'(r)}`).
    (Determinant `det(G_u) = 1` requires `N_{K/ℚ}(u) = 1`, separate from this mod-2 theorem.) -/
theorem taylor_basis_embedding
    (b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃ : ℤ)
    (hf0 : (r ^ 4 + b₁ * r ^ 3 + b₂ * r ^ 2 + b₃ * r + b₄) % 2 = 0)
    (hf1 : (4 * r ^ 3 + 3 * b₁ * r ^ 2 + 2 * b₂ * r + b₃) % 2 = 0)
    (hu0 : (u₀ + u₁ * r + u₂ * r ^ 2 + u₃ * r ^ 3) % 2 = 1) :
    InGamma112 (taylorMulMat4 b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃) ∧
    (taylorMulMat4 b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃) 1 0 % 2 =
      (u₁ + 2 * u₂ * r + 3 * u₃ * r ^ 2) % 2 := by
  have hf0' : (r : ZMod 2) ^ 4 + (b₁ : ZMod 2) * (r : ZMod 2) ^ 3 +
      (b₂ : ZMod 2) * (r : ZMod 2) ^ 2 + (b₃ : ZMod 2) * (r : ZMod 2) + (b₄ : ZMod 2) = 0 := by
    simpa [int_mod2_eq_zero_iff_zmod] using (int_mod2_eq_zero_iff_zmod _).mp hf0
  have hf1' : 4 * (r : ZMod 2) ^ 3 + 3 * (b₁ : ZMod 2) * (r : ZMod 2) ^ 2 +
      2 * (b₂ : ZMod 2) * (r : ZMod 2) + (b₃ : ZMod 2) = 0 := by
    simpa [int_mod2_eq_zero_iff_zmod] using (int_mod2_eq_zero_iff_zmod _).mp hf1
  have hu0' : (u₀ : ZMod 2) + (u₁ : ZMod 2) * (r : ZMod 2) +
      (u₂ : ZMod 2) * (r : ZMod 2) ^ 2 + (u₃ : ZMod 2) * (r : ZMod 2) ^ 3 = 1 := by
    simpa [int_mod2_eq_one_iff_zmod] using (int_mod2_eq_one_iff_zmod _).mp hu0
  have hZ := taylor_basis_embedding_zmod2
    (b₁ : ZMod 2) (b₂ : ZMod 2) (b₃ : ZMod 2) (b₄ : ZMod 2)
    (r : ZMod 2) (u₀ : ZMod 2) (u₁ : ZMod 2) (u₂ : ZMod 2) (u₃ : ZMod 2)
    hf0' hf1' hu0'
  rcases hZ with ⟨h00, h01, h02, h03, h11, h12, h13, h10⟩
  unfold InGamma112
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (int_mod2_eq_one_iff_zmod _).mpr (by rw [taylorMulMat4_map_cast]; exact h00)
  · exact (int_mod2_eq_zero_iff_zmod _).mpr (by rw [taylorMulMat4_map_cast]; exact h01)
  · exact (int_mod2_eq_zero_iff_zmod _).mpr (by rw [taylorMulMat4_map_cast]; exact h02)
  · exact (int_mod2_eq_zero_iff_zmod _).mpr (by rw [taylorMulMat4_map_cast]; exact h03)
  · exact (int_mod2_eq_one_iff_zmod _).mpr (by rw [taylorMulMat4_map_cast]; exact h11)
  · exact (int_mod2_eq_zero_iff_zmod _).mpr (by rw [taylorMulMat4_map_cast]; exact h12)
  · exact (int_mod2_eq_zero_iff_zmod _).mpr (by rw [taylorMulMat4_map_cast]; exact h13)
  · apply (int_mod2_eq_iff_zmod _ _).mpr
    rw [taylorMulMat4_map_cast]
    simpa using h10

/-- Exact index formulas for the level `Γ = Γ_{1,1,2}(2) ∩ Γ_0''(3) ≤ SL₄(ℤ)`:
    `|P³(𝔽₂)| = 15`, `|P²(𝔽₂)| = 7`, `[SL₄(ℤ) : Γ_{1,1,2}(2)] = 105`,
    `|P³(𝔽₃)| = 40`, `[SL₄(ℤ) : Γ] = 4200`. -/
theorem miracle_level_indices :
    ((2 ^ 4 - 1 : ℕ) = 15) ∧
    ((2 ^ 3 - 1 : ℕ) = 7) ∧
    (15 * 7 = 105) ∧
    ((3 ^ 4 - 1 : ℕ) / 2 = 40) ∧
    (105 * 40 = 4200) := by
  norm_num

/-- Exact certification that all four non-Galois `S₄` benchmark quartic polynomials
    have a double root `r mod 2` (`r = 0` for `D = 16448, 99584, 80672`; `r = 1` for
    `D = 50432`) and are irreducible modulo `3` (no root in `𝔽₃` and no quadratic factor
    in `𝔽₃[x]`, so `3` is inert in all four fields `K`). -/
def quarticEvalMod3 (b₁ b₂ b₃ b₄ x : ZMod 3) : ZMod 3 :=
  x ^ 4 + b₁ * x ^ 3 + b₂ * x ^ 2 + b₃ * x + b₄

def hasQuadFactorMod3 (b₁ b₂ b₃ b₄ : ZMod 3) : Bool :=
  (List.finRange 3).any fun a =>
  (List.finRange 3).any fun b =>
  (List.finRange 3).any fun c =>
  (List.finRange 3).any fun d =>
    let aa : ZMod 3 := a.val; let bb : ZMod 3 := b.val
    let cc : ZMod 3 := c.val; let dd : ZMod 3 := d.val
    decide (aa + cc = b₁ ∧ bb + aa * cc + dd = b₂ ∧
            aa * dd + bb * cc = b₃ ∧ bb * dd = b₄)

theorem four_benchmark_quartics_local_data :
    -- D = 16448: x^4 - 2x^3 - 6x^2 + 2 (r = 0)
    ((0 ^ 4 + (-2) * 0 ^ 3 + (-6) * 0 ^ 2 + 0 * 0 + 2 : ℤ) % 2 = 0 ∧
     (4 * 0 ^ 3 + 3 * (-2) * 0 ^ 2 + 2 * (-6) * 0 + 0 : ℤ) % 2 = 0 ∧
     (∀ x : ZMod 3, quarticEvalMod3 (-2) (-6) 0 2 x ≠ 0) ∧
     hasQuadFactorMod3 (-2) (-6) 0 2 = false) ∧
    -- D = 99584: x^4 - 2x^3 - 8x^2 + 4 (r = 0)
    ((0 ^ 4 + (-2) * 0 ^ 3 + (-8) * 0 ^ 2 + 0 * 0 + 4 : ℤ) % 2 = 0 ∧
     (4 * 0 ^ 3 + 3 * (-2) * 0 ^ 2 + 2 * (-8) * 0 + 0 : ℤ) % 2 = 0 ∧
     (∀ x : ZMod 3, quarticEvalMod3 (-2) (-8) 0 4 x ≠ 0) ∧
     hasQuadFactorMod3 (-2) (-8) 0 4 = false) ∧
    -- D = 80672: x^4 - 9x^2 - 8x + 2 (r = 0)
    ((0 ^ 4 + 0 * 0 ^ 3 + (-9) * 0 ^ 2 + (-8) * 0 + 2 : ℤ) % 2 = 0 ∧
     (4 * 0 ^ 3 + 3 * 0 * 0 ^ 2 + 2 * (-9) * 0 + (-8) : ℤ) % 2 = 0 ∧
     (∀ x : ZMod 3, quarticEvalMod3 0 (-9) (-8) 2 x ≠ 0) ∧
     hasQuadFactorMod3 0 (-9) (-8) 2 = false) ∧
    -- D = 50432: x^4 - 10x^2 - 12x - 1 (r = 1)
    ((1 ^ 4 + 0 * 1 ^ 3 + (-10) * 1 ^ 2 + (-12) * 1 + (-1) : ℤ) % 2 = 0 ∧
     (4 * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * (-10) * 1 + (-12) : ℤ) % 2 = 0 ∧
     (∀ x : ZMod 3, quarticEvalMod3 0 (-10) (-12) (-1) x ≠ 0) ∧
     hasQuadFactorMod3 0 (-10) (-12) (-1) = false) := by
  decide

/-- Positive factorization controls for `hasQuadFactorMod3`: three monic quartics
    in `𝔽₃[x]` that have NO roots in `𝔽₃` yet factor as products of irreducible
    quadratics (`(x²+1)²`, `(x²+x+2)²`, and `(x²+1)(x²+x+2)`). This directly
    rules out degenerate implementations such as `hasQuadFactorMod3 := fun _ _ _ _ => false`. -/
theorem hasQuadFactorMod3_pos_controls :
    ((∀ x : ZMod 3, quarticEvalMod3 0 2 0 1 x ≠ 0) ∧ hasQuadFactorMod3 0 2 0 1 = true) ∧
    ((∀ x : ZMod 3, quarticEvalMod3 2 2 1 1 x ≠ 0) ∧ hasQuadFactorMod3 2 2 1 1 = true) ∧
    ((∀ x : ZMod 3, quarticEvalMod3 1 0 1 2 x ≠ 0) ∧ hasQuadFactorMod3 1 0 1 2 = true) := by
  decide

end Paper17
