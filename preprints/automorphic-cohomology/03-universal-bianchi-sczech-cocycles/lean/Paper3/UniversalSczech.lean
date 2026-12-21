import Paper2.HolomorphicReciprocity

/-!
# Paper 03 — Linking Numbers from Holonomy and Integral Sczech Characters

The matrix proofs reuse `m2mul`, `m2inv` and `m2comm` from Paper 02.
-/

namespace Paper3.UniversalSczech

open Paper2.HolomorphicReciprocity

/-!
The results below cover polar and weight cancellation, algebraic torsion data,
peripheral matrix identities, Gaussian and discriminant −7 shears, and the bound
4/7 on the squared covering radius. The final section proves character extension
by transfer and identification by generator powers (Lemma 4.1).

Paper3.Shifted proves the analytic cocycle identity. The topology and lower
bounds on the number of conjugates are in the paper. Python checks the Schreier generators, peripheral
tables, Smith forms and quotient transitions.
-/

section UniversalSczechAndTwoBridge

/-- **Exact `SL₂` Origin Polar Telescoping Identity (alternative calculation for Theorem 2.1, row `(O, O)`)**:
Over any field `K`, for `M = [[a_M, b_M], [c_M, d_M]]` with `a_M d_M - b_M c_M = 1`,
`N = [[a_N, b_N], [c_N, d_N]]`, `(H₁, H₂) = (h₁, h₂) M`, `K₁ = a_N H₁ + c_N H₂`, and
`c_{MN} = c_M a_N + d_M c_N`, assuming `h₁, H₁, K₁ ≠ 0`:
`c_M / (h₁ H₁) + c_N / (H₁ K₁) = c_{MN} / (h₁ K₁)`.
This cancels the `O(t⁻²)` polar divergence of the shifted cocycle defect at the origin `(O, O)`. -/
theorem sl2_origin_polar_telescoping_identity {K : Type*} [Field K]
    {aM bM cM dM aN cN h1 h2 : K}
    (hdet : aM * dM - bM * cM = 1)
    (hh1 : h1 ≠ 0)
    (hH1 : aM * h1 + cM * h2 ≠ 0)
    (hK1 : aN * (aM * h1 + cM * h2) + cN * (bM * h1 + dM * h2) ≠ 0) :
    let H1 := aM * h1 + cM * h2
    let H2 := bM * h1 + dM * h2
    let K1 := aN * H1 + cN * H2
    let cMN := cM * aN + dM * cN
    cM / (h1 * H1) + cN / (H1 * K1) = cMN / (h1 * K1) := by
  intro H1 H2 K1 cMN
  have hH1' : H1 ≠ 0 := hH1
  have hK1' : K1 ≠ 0 := hK1
  field_simp [hh1, hH1', hK1']
  dsimp only [H1, H2, K1, cMN]
  linear_combination -cN * h1 * hdet

/-- **Universal `G₂*`-Boundary Terminal Cancellation (Paper 3 Corollary 2.2)**:
In any commutative ring `R`, whenever the `2`-torsion residues satisfy `r₀ + r₁ + r₂ = 0`,
the `j`-independent terminal `G₂*`-correction `(d/c - conj(d/c)) * G₂*` cancels identically
across the three `2`-torsion terms of `W_Scz^{E, U}` on every complex elliptic curve `E`. -/
theorem universal_g2_star_terminal_cancellation {R : Type*} [CommRing R]
    {r0 r1 r2 dc dcb G2s : R} (hr : r0 + r1 + r2 = 0) :
    r0 * ((dc - dcb) * G2s) + r1 * ((dc - dcb) * G2s) + r2 * ((dc - dcb) * G2s) = 0 := by
  linear_combination (dc - dcb) * G2s * hr

/-- **Exact `E_{-7}: y² = x³ - 35 x + 98` Two-Torsion Factorization & `G₂* = +1` (Paper 3 Section 3)**:
Over any field `K` (`char(K) ≠ 2, 7`) with `τ² = τ - 2`, setting `s₇ = 2 τ - 1` (`s₇² = -7`),
`e₀ = -7`, `e₁ = 3 + τ`, `e₂ = 4 - τ`:
1. `s₇² = -7` and `e₀ + e₁ + e₂ = 0`;
2. `(x - e₀)(x - e₁)(x - e₂) = x³ - 35 x + 98`;
3. `e₂ = -s₇ * τ`, and hence `-e₂ / (τ * s₇) = 1` (exact algebraic value `G₂*(Λ_alg) = +1`). -/
theorem e7_disc_neg7_two_torsion_and_g2_star {K : Type*} [Field K]
    {τ x : K} (h2 : (2 : K) ≠ 0) (h7 : (7 : K) ≠ 0) (hτ : τ ^ 2 = τ - 2) :
    let s7 : K := 2 * τ - 1
    let e0 : K := -7
    let e1 : K := 3 + τ
    let e2 : K := 4 - τ
    s7 ^ 2 = -7 ∧
      e0 + e1 + e2 = 0 ∧
      (x - e0) * (x - e1) * (x - e2) = x ^ 3 - 35 * x + 98 ∧
      e2 = -s7 * τ ∧
      -e2 / (τ * s7) = 1 := by
  intro s7 e0 e1 e2
  have hs72 : s7 ^ 2 = -7 := by dsimp only [s7]; linear_combination 4 * hτ
  have hτ_ne : τ ≠ 0 := by
    intro h0; rw [h0] at hτ; exact h2 (by linear_combination hτ)
  have hs7_ne : s7 ≠ 0 := by
    intro h0; rw [h0] at hs72; exact h7 (by linear_combination hs72)
  have he2 : e2 = -s7 * τ := by dsimp only [e2, s7]; linear_combination 2 * hτ
  refine ⟨hs72, by dsimp only [e0, e1, e2]; ring, ?_, he2, ?_⟩
  · dsimp only [e0, e1, e2]; linear_combination -(x + 7) * hτ
  · rw [he2]
    field_simp [hτ_ne, hs7_ne]

/-- **Exact `E_{-7}[2 τ₇]` Duplication Formulas for `Z²(U)`, `Z²(U + T₀)`, `Z(U) Z(U + T₀)`, and `F₂`**:
Over any field `K` (`char(K) ≠ 2, 7`) with `τ² = τ - 2`, `s₇ = 2 τ - 1`, `x_U = s₇`,
`x_{UT} = 7 - 2 s₇`, and `e₀ = -7` on `y² = x³ - 35 x + 98` (`wp'' = 6 x² - 70`):
1. `Z²(U) = (6 x_U² - 70)² / (64 (x_U³ - 35 x_U + 98)) = (4 + 6 τ) / 8`;
2. `Z²(U + T₀) = (6 x_{UT}² - 70)² / (64 (x_{UT}³ - 35 x_{UT} + 98)) = (44 - 18 τ) / 8`;
3. `Z(U) Z(U + T₀) = Z²(U) - (6 x_U² - 70) / (8 (x_U - e₀)) = (20 + 2 τ) / 8`,
   satisfying `(Z(U) Z(U + T₀))² = Z²(U) * Z²(U + T₀)`;
4. `F₂(U) = (Z²(U) - x_U) / 2 = (12 - 10 τ) / 16` and
   `F₂(U + T₀) = (Z²(U + T₀) - x_{UT}) / 2 = (-28 + 14 τ) / 16`. -/
theorem e7_disc_neg7_duplication_u_and_ut0 {K : Type*} [Field K]
    {τ : K} (h2 : (2 : K) ≠ 0) (h7 : (7 : K) ≠ 0) (hτ : τ ^ 2 = τ - 2) :
    let s7 : K := 2 * τ - 1
    let xU : K := s7
    let xUT : K := 7 - 2 * s7
    let e0 : K := -7
    let y2U : K := xU ^ 3 - 35 * xU + 98
    let y2UT : K := xUT ^ 3 - 35 * xUT + 98
    let wppU : K := 6 * xU ^ 2 - 70
    let wppUT : K := 6 * xUT ^ 2 - 70
    let z2U : K := (4 + 6 * τ) / 8
    let z2UT : K := (44 - 18 * τ) / 8
    let zUUT : K := (20 + 2 * τ) / 8
    wppU ^ 2 / (64 * y2U) = z2U ∧
      wppUT ^ 2 / (64 * y2UT) = z2UT ∧
      z2U - wppU / (8 * (xU - e0)) = zUUT ∧
      zUUT ^ 2 = z2U * z2UT ∧
      (z2U - xU) / 2 = (12 - 10 * τ) / 16 ∧
      (z2UT - xUT) / 2 = (-28 + 14 * τ) / 16 := by
  intro s7 xU xUT e0 y2U y2UT wppU wppUT z2U z2UT zUUT
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h2
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have h64 : (64 : K) ≠ 0 := by
    have : (64 : K) = 2 ^ 6 := by norm_num
    rw [this]; exact pow_ne_zero 6 h2
  have hs72 : s7 ^ 2 = -7 := by dsimp only [s7]; linear_combination 4 * hτ
  have hy2U : y2U = 14 * (7 - 3 * s7) := by
    dsimp only [y2U, xU]; linear_combination (s7 - 42) * hs72 + 42 * hs72
  have hy2U_ne : y2U ≠ 0 := by
    intro h0
    have hnorm : (7 - 3 * s7) * (7 + 3 * s7) = 112 := by linear_combination -9 * hs72
    have h14 : (14 : K) ≠ 0 := by
      have : (14 : K) = 2 * 7 := by norm_num
      rw [this]; exact mul_ne_zero h2 h7
    have hfac : 7 - 3 * s7 = 0 := (mul_eq_zero.mp (hy2U ▸ h0)).resolve_left h14
    rw [hfac, zero_mul] at hnorm
    have h112 : (112 : K) = 2 ^ 4 * 7 := by norm_num
    exact mul_ne_zero (pow_ne_zero 4 h2) h7 (h112 ▸ hnorm.symm)
  have hy2UT : y2UT = -56 * (7 + 3 * s7) := by
    dsimp only [y2UT, xUT]; linear_combination (-8 * s7 + 84) * hs72
  have hy2UT_ne : y2UT ≠ 0 := by
    intro h0
    have h56 : (-56 : K) ≠ 0 := by
      have : (-56 : K) = -(2 ^ 3 * 7) := by norm_num
      rw [this]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 h2) h7)
    have hfac : 7 + 3 * s7 = 0 := (mul_eq_zero.mp (hy2UT ▸ h0)).resolve_left h56
    have hnorm2 : (7 - 3 * s7) * (7 + 3 * s7) = 112 := by linear_combination -9 * hs72
    rw [hfac, mul_zero] at hnorm2
    have h112 : (112 : K) = 2 ^ 4 * 7 := by norm_num
    exact mul_ne_zero (pow_ne_zero 4 h2) h7 (h112 ▸ hnorm2.symm)
  have hxe0_ne : xU - e0 ≠ 0 := by
    intro h0
    have hnorm : (7 + s7) * (7 - s7) = 56 := by linear_combination -hs72
    have hfac : 7 + s7 = 0 := by dsimp only [xU, e0] at h0; linear_combination h0
    rw [hfac, zero_mul] at hnorm
    have h56 : (56 : K) = 2 ^ 3 * 7 := by norm_num
    exact mul_ne_zero (pow_ne_zero 3 h2) h7 (h56 ▸ hnorm.symm)
  have hτ3 : τ ^ 3 = -τ - 2 := by linear_combination (τ + 1) * hτ
  have hτ4 : τ ^ 4 = -3 * τ + 2 := by linear_combination (τ ^ 2 + τ - 1) * hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [z2U]
    field_simp [h8, h64, hy2U_ne]
    dsimp only [wppU, y2U, xU, s7]
    ring_nf; simp only [hτ4, hτ3, hτ]; ring
  · dsimp only [z2UT]
    field_simp [h8, h64, hy2UT_ne]
    dsimp only [wppUT, y2UT, xUT, s7]
    ring_nf; simp only [hτ4, hτ3, hτ]; ring
  · dsimp only [z2U, zUUT]
    field_simp [h8, hxe0_ne]
    dsimp only [wppU, xU, e0, s7]
    ring_nf; simp only [hτ]; ring
  · dsimp only [zUUT, z2U, z2UT]
    field_simp [h8]
    ring_nf; simp only [hτ]; ring
  · dsimp only [z2U, xU, s7]
    field_simp [h2, h8, h16]; ring
  · dsimp only [z2UT, xUT, s7]
    field_simp [h2, h8, h16]; ring

/-- **Exact `2`-Torsion Residue Zero-Sum on `E_{-7}: y² = x³ - 35 x + 98`**:
Over any field `K` (`char(K) ≠ 2, 7`) with `τ² = τ - 2`, `s₇ = 2 τ - 1`, `e₀ = -7`,
`e₁ = 3 + τ`, `e₂ = 4 - τ`, `x_U = s₇`, the residues `r_j = (e_j - x_U) / ∏_{k ≠ j} (e_j - e_k)`
of `1 / f_U` at the three `2`-torsion points satisfy
`56 r₀ = -3 - τ`, `56 r₁ = -1 - 5 τ`, `56 r₂ = 4 + 6 τ`, and `r₀ + r₁ + r₂ = 0`. -/
theorem e7_disc_neg7_residue_zero_sum {K : Type*} [Field K]
    {τ : K} (h2 : (2 : K) ≠ 0) (h7 : (7 : K) ≠ 0) (hτ : τ ^ 2 = τ - 2) :
    let s7 : K := 2 * τ - 1
    let e0 : K := -7
    let e1 : K := 3 + τ
    let e2 : K := 4 - τ
    let r0 : K := (e0 - s7) / ((e0 - e1) * (e0 - e2))
    let r1 : K := (e1 - s7) / ((e1 - e0) * (e1 - e2))
    let r2 : K := (e2 - s7) / ((e2 - e0) * (e2 - e1))
    r0 = (-3 - τ) / 56 ∧
      r1 = (-1 - 5 * τ) / 56 ∧
      r2 = (4 + 6 * τ) / 56 ∧
      r0 + r1 + r2 = 0 := by
  intro s7 e0 e1 e2 r0 r1 r2
  have h56 : (56 : K) ≠ 0 := by
    have : (56 : K) = 2 ^ 3 * 7 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 3 h2) h7
  have hs72 : s7 ^ 2 = -7 := by dsimp only [s7]; linear_combination 4 * hτ
  have hd01 : e0 - e1 ≠ 0 := by
    intro h0
    have hnorm : (e0 - e1) * (e0 - e2) = 112 := by dsimp only [e0, e1, e2]; linear_combination -hτ
    rw [h0, zero_mul] at hnorm
    have h112 : (112 : K) = 2 ^ 4 * 7 := by norm_num
    exact mul_ne_zero (pow_ne_zero 4 h2) h7 (h112 ▸ hnorm.symm)
  have hd02 : e0 - e2 ≠ 0 := by
    intro h0
    have hnorm : (e0 - e1) * (e0 - e2) = 112 := by dsimp only [e0, e1, e2]; linear_combination -hτ
    rw [h0, mul_zero] at hnorm
    have h112 : (112 : K) = 2 ^ 4 * 7 := by norm_num
    exact mul_ne_zero (pow_ne_zero 4 h2) h7 (h112 ▸ hnorm.symm)
  have hd12 : e1 - e2 ≠ 0 := by
    intro h0
    have hfac : e1 - e2 = s7 := by dsimp only [e1, e2, s7]; ring
    rw [hfac] at h0
    rw [h0] at hs72
    exact h7 (by linear_combination hs72)
  have hd10 : e1 - e0 ≠ 0 := by intro h; exact hd01 (by linear_combination -h)
  have hd20 : e2 - e0 ≠ 0 := by intro h; exact hd02 (by linear_combination -h)
  have hd21 : e2 - e1 ≠ 0 := by intro h; exact hd12 (by linear_combination -h)
  have hτ3 : τ ^ 3 = -τ - 2 := by linear_combination (τ + 1) * hτ
  have hr0 : r0 = (-3 - τ) / 56 := by
    dsimp only [r0]; field_simp [h56, hd01, hd02]
    dsimp only [e0, e1, e2, s7]; ring_nf; simp only [hτ3, hτ]; ring
  have hr1 : r1 = (-1 - 5 * τ) / 56 := by
    dsimp only [r1]; field_simp [h56, hd10, hd12]
    dsimp only [e0, e1, e2, s7]; ring_nf; simp only [hτ3, hτ]; ring
  have hr2 : r2 = (4 + 6 * τ) / 56 := by
    dsimp only [r2]; field_simp [h56, hd20, hd21]
    dsimp only [e0, e1, e2, s7]; ring_nf; simp only [hτ3, hτ]; ring
  refine ⟨hr0, hr1, hr2, ?_⟩
  rw [hr0, hr1, hr2]; ring

/-- **Arithmetic Two-Bridge Link `6_2^2 = S(10, 3)` Longitudes & `J_θ`-Involution in `SL₂(ℤ[ω])`**:
In any commutative ring `R` with `ω² + ω + 1 = 0`, `θ = 1 - ω`, for the canonical holonomy
generators `X = [[1, 1], [0, 1]]`, `Y = [[1, 0], [-θ, 1]]`, involution `J_θ = [[0, 1], [θ, 0]]`,
and the Schubert `S(10, 3)` zero-framed peripheral longitude words
`L_X = Y X Y X⁻¹ Y⁻¹ X⁻¹ Y X Y` (`exp_X = 0`, `exp_Y = 3`) and
`L_Y = X⁻¹ Y⁻¹ X⁻¹ Y X Y X⁻¹ Y⁻¹ X⁻¹`:
1. `L_X = [[1, -1 - 2 ω], [0, 1]]` and `L_Y = [[1, 0], [-3 - 3 ω, 1]]`;
2. Exact peripheral commutators `[X, L_X] = I` and `[Y, L_Y] = I`;
3. Exact involution relations `J_θ X = Y⁻¹ J_θ`, `J_θ Y = X⁻¹ J_θ`, and `J_θ L_X = L_Y J_θ`. -/
theorem link_6_2_2_longitude_and_involution {R : Type*} [CommRing R]
    {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    let θ : R := 1 - ω
    let X : R × R × R × R := (1, 1, 0, 1)
    let Y : R × R × R × R := (1, 0, -θ, 1)
    let Xi := m2inv X
    let Yi := m2inv Y
    let Jθ : R × R × R × R := (0, 1, θ, 0)
    let I : R × R × R × R := (1, 0, 0, 1)
    let LX := m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul Y X) Y) Xi) Yi) Xi) Y) X) Y
    let LY := m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul Xi Yi) Xi) Y) X) Y) Xi) Yi) Xi
    LX = (1, -1 - 2 * ω, 0, 1) ∧
      LY = (1, 0, -3 - 3 * ω, 1) ∧
      m2comm X LX = I ∧
      m2comm Y LY = I ∧
      m2mul Jθ X = m2mul Yi Jθ ∧
      m2mul Jθ Y = m2mul Xi Jθ ∧
      m2mul Jθ LX = m2mul LY Jθ := by
  intro θ X Y Xi Yi Jθ I LX LY
  have hω2 : ω ^ 2 = -1 - ω := by linear_combination hω
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω4 : ω ^ 4 = ω := by linear_combination (ω ^ 2 - ω) * hω
  have hω5 : ω ^ 5 = -1 - ω := by linear_combination (ω ^ 3 - ω ^ 2 + 1) * hω
  have hLX : LX = (1, -1 - 2 * ω, 0, 1) := by
    dsimp only [LX, X, Y, Xi, Yi, θ, m2mul, m2inv]
    ext <;> (dsimp only; ring_nf; simp only [hω5, hω4, hω3, hω2]; ring)
  have hLY : LY = (1, 0, -3 - 3 * ω, 1) := by
    dsimp only [LY, X, Y, Xi, Yi, θ, m2mul, m2inv]
    ext <;> (dsimp only; ring_nf; simp only [hω4, hω3, hω2]; ring)
  refine ⟨hLX, hLY, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLX]; dsimp only [X, I, m2comm, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · rw [hLY]; dsimp only [Y, I, m2comm, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · dsimp only [Jθ, X, Yi, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · dsimp only [Jθ, Y, Xi, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · rw [hLX, hLY]; dsimp only [Jθ, θ, m2mul]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by linear_combination 2 * hω)))

/-- **Arithmetic Two-Bridge Link `6_3^2 = S(12, 5)` Longitudes & `J_{τ₇}`-Involution in `SL₂(𝒪_{-7})`**:
In any commutative ring `R` with `τ² = τ - 2`, for the canonical holonomy generators
`X = [[1, 1], [0, 1]]`, `Y = [[1, 0], [-τ, 1]]`, involution `J_τ = [[0, 1], [τ, 0]]`, and the
Schubert `S(12, 5)` peripheral longitude words
`L_X = Y X Y⁻¹ X⁻¹ Y X Y X⁻¹ Y⁻¹ X Y` (`exp_X = 1`, `exp_Y = 2`), zero-framed `L_X⁰ = X⁻¹ L_X`,
and `L_Y = X⁻¹ Y⁻¹ X Y X⁻¹ Y⁻¹ X⁻¹ Y X Y⁻¹ X⁻¹`:
1. `L_X = [[-1, 1 - 2 τ], [0, -1]]`, `L_X⁰ = [[-1, 2 - 2 τ], [0, -1]]`, and `L_Y = [[-1, 0], [4 - τ, -1]]`;
2. Exact peripheral commutators `[X, L_X] = I` and `[Y, L_Y] = I`;
3. Exact involution relations `J_τ X = Y⁻¹ J_τ`, `J_τ Y = X⁻¹ J_τ`, and `J_τ L_X = L_Y J_τ`. -/
theorem link_6_3_2_longitude_and_involution {R : Type*} [CommRing R]
    {τ : R} (hτ : τ ^ 2 = τ - 2) :
    let X : R × R × R × R := (1, 1, 0, 1)
    let Y : R × R × R × R := (1, 0, -τ, 1)
    let Xi := m2inv X
    let Yi := m2inv Y
    let Jτ : R × R × R × R := (0, 1, τ, 0)
    let I : R × R × R × R := (1, 0, 0, 1)
    let LX := m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul Y X) Yi) Xi) Y) X) Y) Xi) Yi) X) Y
    let LX0 := m2mul Xi LX
    let LY := m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul (m2mul Xi Yi) X) Y) Xi) Yi) Xi) Y) X) Yi) Xi
    LX = (-1, 1 - 2 * τ, 0, -1) ∧
      LX0 = (-1, 2 - 2 * τ, 0, -1) ∧
      LY = (-1, 0, 4 - τ, -1) ∧
      m2comm X LX = I ∧
      m2comm Y LY = I ∧
      m2mul Jτ X = m2mul Yi Jτ ∧
      m2mul Jτ Y = m2mul Xi Jτ ∧
      m2mul Jτ LX = m2mul LY Jτ := by
  intro X Y Xi Yi Jτ I LX LX0 LY
  have hτ3 : τ ^ 3 = -τ - 2 := by linear_combination (τ + 1) * hτ
  have hτ4 : τ ^ 4 = -3 * τ + 2 := by linear_combination (τ ^ 2 + τ - 1) * hτ
  have hτ5 : τ ^ 5 = -τ + 6 := by linear_combination (τ ^ 3 + τ ^ 2 - τ - 3) * hτ
  have hτ6 : τ ^ 6 = 5 * τ + 2 := by linear_combination (τ ^ 4 + τ ^ 3 - τ ^ 2 - 3 * τ - 1) * hτ
  have hLX : LX = (-1, 1 - 2 * τ, 0, -1) := by
    dsimp only [LX, X, Y, Xi, Yi, m2mul, m2inv]
    ext <;> (dsimp only; ring_nf; simp only [hτ6, hτ5, hτ4, hτ3, hτ]; ring)
  have hLX0 : LX0 = (-1, 2 - 2 * τ, 0, -1) := by
    dsimp only [LX0]; rw [hLX]; dsimp only [Xi, X, m2mul, m2inv]; ext <;> dsimp only <;> ring
  have hLY : LY = (-1, 0, 4 - τ, -1) := by
    dsimp only [LY, X, Y, Xi, Yi, m2mul, m2inv]
    ext <;> (dsimp only; ring_nf; simp only [hτ5, hτ4, hτ3, hτ]; ring)
  refine ⟨hLX, hLX0, hLY, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLX]; dsimp only [X, I, m2comm, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · rw [hLY]; dsimp only [Y, I, m2comm, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · dsimp only [Jτ, X, Yi, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · dsimp only [Jτ, Y, Xi, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · rw [hLX, hLY]; dsimp only [Jτ, m2mul]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by linear_combination -2 * hτ)))

/-- **Universal Gaussian Unipotent Shift Matrix `N_{r, q} ∈ Γ(2(1+i))` Identities (Paper 3 Theorem 5.1)**:
In any commutative ring `R`, setting `t = 2(1 + i) q` and
`N(r, q) = [[1 + t(1 - r), -t(1 - r)²], [t, 1 - t(1 - r)]]`:
1. `det N(r, q) = 1`;
2. Group homomorphism law `N(r, q₁) * N(r, q₂) = N(r, q₁ + q₂)`;
3. Exact column-shift action `N(r, q) (r + (1 - r) c, c)^T = (r + (1 - r)(c + t r), c + t r)^T`. -/
theorem gaussian_unipotent_shift_matrix_identities {R : Type*} [CommRing R]
    (i r q1 q2 c : R) :
    let N : R → R × R × R × R := fun q =>
      let t := 2 * (1 + i) * q
      (1 + t * (1 - r), -(t * (1 - r) ^ 2), t, 1 - t * (1 - r))
    let t1 := 2 * (1 + i) * q1
    let a := r + (1 - r) * c
    let c' := c + t1 * r
    let a' := r + (1 - r) * c'
    (N q1).1 * (N q1).2.2.2 - (N q1).2.1 * (N q1).2.2.1 = 1 ∧
      m2mul (N q1) (N q2) = N (q1 + q2) ∧
      (N q1).1 * a + (N q1).2.1 * c = a' ∧
      (N q1).2.2.1 * a + (N q1).2.2.2 * c = c' := by
  intro N t1 a c' a'
  refine ⟨by dsimp only [N]; ring, ?_, ?_, ?_⟩
  · dsimp only [N, m2mul]; ext <;> dsimp only <;> ring
  · dsimp only [N, t1, a, c', a']; ring
  · dsimp only [N, t1, a, c']; ring

/-- **`𝒪_{-7} = ℤ[τ₇]` Norm Multiplicativity & Exact `4/7` Voronoi Covering-Radius Bound**:
1. For all `a, b, c, d : ℤ`, `N_7(a + b τ₇) * N_7(c + d τ₇) = N_7((ac - 2bd) + (ad + bc + bd) τ₇)`
   where `N_7(x, y) = x² + x y + 2 y²`;
2. Over `ℝ`, `x² + x y + 2 y² = (x + y/2)² + (7/4) y²`;
3. On the exact Voronoi Dirichlet hexagon `|u| ≤ 1/2` and `2|u| + 7|v| ≤ 4` (`u = x + y/2`, `v = y`),
   every nearest remainder obeys `u² + (7/4) v² ≤ 4/7`, certifying the `⌊log_{7/4} N(c)⌋ + 1`
   Euclidean division bound in `𝒪_{-7}`. -/
theorem o7_norm_multiplicativity_and_voronoi_bound (a b c d : ℤ) (x y u v : ℝ)
    (hu : |u| ≤ 1 / 2) (hhex : 2 * |u| + 7 * |v| ≤ 4) :
    (a ^ 2 + a * b + 2 * b ^ 2) * (c ^ 2 + c * d + 2 * d ^ 2) =
      (a * c - 2 * b * d) ^ 2 + (a * c - 2 * b * d) * (a * d + b * c + b * d) +
        2 * (a * d + b * c + b * d) ^ 2 ∧
      x ^ 2 + x * y + 2 * y ^ 2 = (x + y / 2) ^ 2 + (7 / 4 : ℝ) * y ^ 2 ∧
      u ^ 2 + (7 / 4 : ℝ) * v ^ 2 ≤ 4 / 7 := by
  refine ⟨by ring, by ring, ?_⟩
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hv0 : 0 ≤ |v| := abs_nonneg v
  have hv_sq : 49 * v ^ 2 ≤ (4 - 2 * |u|) ^ 2 := by
    have h1 : 7 * |v| ≤ 4 - 2 * |u| := by linarith
    have h2 : 0 ≤ 4 - 2 * |u| := by linarith
    have h3 : (7 * |v|) ^ 2 ≤ (4 - 2 * |u|) ^ 2 := by nlinarith
    have h4 : (7 * |v|) ^ 2 = 49 * v ^ 2 := by rw [mul_pow, sq_abs]; ring
    linarith
  have hu_sq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have hquad : 0 ≤ |u| * (1 - 2 * |u|) := mul_nonneg hu0 (by linarith)
  nlinarith

/-- **Exact Conjugated-Shear Factorizations for Primary `𝒦_{-7,+}(-1, c)` and `𝒦_{-7,+}(2, c)`**:
In any commutative ring `R`, for `H = [[1, -2], [1, -1]]`, `L_z = [[1, 0], [1 - c, 1]]`,
`M_{-1}(c) = [[2c - 1, -2], [c, -1]]`, `H₁ = [[-1, -1], [1, 0]]` (`T_{-1} S`),
`T_{-q'} = [[1, -q'], [0, 1]]`, and `M_2(1 + 2q) = [[1 - 2q, q - 1], [1 + 2q, -q]]`:
1. `det H = 1`, `det M_{-1}(c) = 1`, and `(H L_{1 - c} H⁻¹) * H = M_{-1}(c)`;
2. `det H₁ = 1`, `det M_2(1 + 2q) = 1`, and
   `(H₁ T_{-q'} H₁⁻¹) * M_2(1 + 2r) = M_2(1 + 2(q' + r))`. -/
theorem k_neg7_primary_conjugated_shear_identities {R : Type*} [CommRing R]
    (c q q' r : R) :
    let H : R × R × R × R := (1, -2, 1, -1)
    let L1mc : R × R × R × R := (1, 0, 1 - c, 1)
    let Mm1 : R × R × R × R := (2 * c - 1, -2, c, -1)
    let H1 : R × R × R × R := (-1, -1, 1, 0)
    let Tmq' : R × R × R × R := (1, -q', 0, 1)
    let M2 : R → R × R × R × R := fun w => (1 - 2 * w, w - 1, 1 + 2 * w, -w)
    H.1 * H.2.2.2 - H.2.1 * H.2.2.1 = 1 ∧
      Mm1.1 * Mm1.2.2.2 - Mm1.2.1 * Mm1.2.2.1 = 1 ∧
      m2mul (m2mul (m2mul H L1mc) (m2inv H)) H = Mm1 ∧
      H1.1 * H1.2.2.2 - H1.2.1 * H1.2.2.1 = 1 ∧
      (M2 q).1 * (M2 q).2.2.2 - (M2 q).2.1 * (M2 q).2.2.1 = 1 ∧
      m2mul (m2mul (m2mul H1 Tmq') (m2inv H1)) (M2 r) = M2 (q' + r) := by
  intro H L1mc Mm1 H1 Tmq' M2
  refine ⟨by dsimp only [H]; ring, by dsimp only [Mm1]; ring, ?_, by dsimp only [H1]; ring,
    by dsimp only [M2]; ring, ?_⟩
  · dsimp only [H, L1mc, Mm1, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · dsimp only [H1, Tmq', M2, m2mul, m2inv]; ext <;> dsimp only <;> ring

end UniversalSczechAndTwoBridge

/-! ## Extending an invariant integral character from a normal subgroup -/

section InvariantCharacter

variable {G : Type*} [Group G] {H : Subgroup G}

/-- Any rational extension is determined at `g` by any positive power belonging to `H`. -/
theorem character_power_formula (f : H → ℤ) (F : G → ℚ)
    (hadd : ∀ a b, F (a * b) = F a + F b) (hres : ∀ h : H, F h = f h)
    (g : G) {m : ℕ} (hm : 0 < m) (hg : g ^ m ∈ H) :
    F g = (f ⟨g ^ m, hg⟩ : ℚ) / m := by
  have hp (n : ℕ) : F (g ^ n) = n * F g := by
    induction n with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      exact add_eq_left.mp (by simpa only [one_mul] using (hadd 1 1).symm)
    | succ n ih =>
      rw [pow_succ, hadd, ih, Nat.cast_succ, add_mul, one_mul]
  rw [eq_div_iff (by exact_mod_cast hm.ne' : (m : ℚ) ≠ 0), mul_comm, ← hp]
  exact hres ⟨g ^ m, hg⟩

/-- To identify the extension with an integral character, it suffices to
check one positive power in the subgroup for each generator. -/
theorem character_eq_of_generator_powers (f : H → ℤ) (F : G → ℚ) (L : G → ℤ)
    (hadd : ∀ a b, F (a * b) = F a + F b) (hres : ∀ h : H, F h = f h)
    (hL : ∀ a b, L (a * b) = L a + L b)
    {S : Set G} (hgen : Subgroup.closure S = ⊤)
    (htest : ∀ x ∈ S, ∃ m : ℕ, 0 < m ∧ ∃ hx : x ^ m ∈ H, f ⟨x ^ m, hx⟩ = m * L x)
    (g : G) : F g = L g := by
  have hF1 : F 1 = 0 := add_eq_left.mp (by simpa only [one_mul] using (hadd 1 1).symm)
  have hL1 : L 1 = 0 := add_eq_left.mp (by simpa only [one_mul] using (hL 1 1).symm)
  have hg : g ∈ Subgroup.closure S := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, hm, hx', heq⟩ := htest x hx
    rw [character_power_formula f F hadd hres x hm hx', heq, Int.cast_mul, Int.cast_natCast]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne')
  | one => rw [hF1, hL1, Int.cast_zero]
  | mul x y _ _ hx hy => rw [hadd, hL, Int.cast_add, hx, hy]
  | inv x _ hx =>
    have e₁ := hadd x x⁻¹
    have e₂ := congrArg (Int.cast : ℤ → ℚ) (hL x x⁻¹)
    rw [mul_inv_cancel, hF1, hx] at e₁
    rw [mul_inv_cancel, hL1, Int.cast_zero, Int.cast_add] at e₂
    exact add_left_cancel (e₁.symm.trans e₂)

variable [hN : H.Normal] [H.FiniteIndex]

/-- The factor left over after expressing `g * q.out` in the chosen transversal. -/
noncomputable def schreierStep (H : Subgroup G) [H.Normal] (g : G) (q : G ⧸ H) : H :=
  ⟨(QuotientGroup.mk' H g * q).out⁻¹ * (g * q.out), by
    have sec (x : G ⧸ H) : QuotientGroup.mk' H x.out = x := Quotient.out_eq x
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H _ = 1
    rw [map_mul, map_inv, sec, map_mul, sec, inv_mul_cancel]⟩

/-- Average the character on the Schreier factors over the finite quotient. -/
noncomputable def transferAverage (f : H → ℤ) (g : G) : ℚ :=
  let _ := H.fintypeQuotientOfFiniteIndex
  (∑ q : G ⧸ H, (f (schreierStep H g q) : ℚ)) / H.index

/-- Averaging is additive since left multiplication permutes the cosets. -/
theorem transfer_average_add (f : H → ℤ) (hf : ∀ a b, f (a * b) = f a + f b) (a b : G) :
    transferAverage f (a * b) = transferAverage f a + transferAverage f b := by
  let _ := H.fintypeQuotientOfFiniteIndex
  have step (q : G ⧸ H) :
      schreierStep H (a * b) q =
        schreierStep H a (QuotientGroup.mk' H b * q) * schreierStep H b q := by
    apply Subtype.ext
    simp only [schreierStep, Subgroup.coe_mul, map_mul, mul_assoc, mul_inv_cancel_left]
  have perm := Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk' H b))
    (fun q => (f (schreierStep H a q) : ℚ))
  simp only [Equiv.coe_mulLeft] at perm
  simp only [transferAverage, step, hf, Int.cast_add, Finset.sum_add_distrib, perm, add_div]

/-- Conjugation invariance makes every summand at `h ∈ H` equal to `f h`. -/
theorem transfer_average_restrict (f : H → ℤ)
    (hinv : ∀ (h : H) (g : G), f ⟨g⁻¹ * h * g, hN.conj_mem' h h.property g⟩ = f h) (h : H) :
    transferAverage f h = f h := by
  let _ := H.fintypeQuotientOfFiniteIndex
  have fac (q : G ⧸ H) : f (schreierStep H h q) = f h := by
    have hk : QuotientGroup.mk' H h = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
    refine Eq.trans (congrArg f ?_) (hinv h q.out)
    apply Subtype.ext
    simp only [schreierStep, hk, one_mul, mul_assoc]
  have hn : (H.index : ℚ) ≠ 0 := by exact_mod_cast (Subgroup.index_pos (H := H)).ne'
  simp only [transferAverage, fac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  exact mul_div_cancel_left₀ _ hn

/-- A conjugation-invariant integral character of a finite-index normal subgroup
extends uniquely to a rational character of the ambient group. -/
theorem invariant_character_extension (f : H → ℤ) (hf : ∀ a b, f (a * b) = f a + f b)
    (hinv : ∀ (h : H) (g : G), f ⟨g⁻¹ * h * g, hN.conj_mem' h h.property g⟩ = f h) :
    ∃! F : G → ℚ, (∀ a b, F (a * b) = F a + F b) ∧ (∀ h : H, F h = f h) := by
  have ha := transfer_average_add f hf
  have hr := transfer_average_restrict f hinv
  refine ⟨transferAverage f, ⟨ha, hr⟩, ?_⟩
  rintro F ⟨hadd, hres⟩
  funext g
  have hpos : 0 < H.index := Subgroup.index_pos
  exact (character_power_formula f F hadd hres g hpos (H.pow_index_mem g)).trans
    (character_power_formula f (transferAverage f) ha hr g hpos (H.pow_index_mem g)).symm

end InvariantCharacter

end Paper3.UniversalSczech
