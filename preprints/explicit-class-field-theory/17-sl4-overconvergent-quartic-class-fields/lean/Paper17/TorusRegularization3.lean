/-
  Paper17.TorusRegularization3

  Rank-4 regularized 3-torus pairing over an arbitrary commutative ring R and
  additive abelian group G (modeling the rank-3 totally positive unit torus
  O_{K,+}^x of a totally real quartic field K):
      I_reg(u₁, u₂, u₃) = A(u₁, u₂, u₃)
                          - L(u₁) * w(u₂, u₃)
                          + L(u₂) * w(u₁, u₃)
                          - L(u₃) * w(u₁, u₂).

  Proves:
  1. Exact alternation and full S₃ skew-symmetry under transpositions.
  2. Exact shift / coboundary invariance (adding c * alt(L ⊗ h) to A is
     canceled identically by shifting w to w + c * h).
  3. Exact tri-additivity, negation, zero, natural-number and integer scaling
     in all three slots, including the exact homology doubling identity
     I_reg(2 • u₁, u₂, u₃) = 2 * I_reg(u₁, u₂, u₃).
  4. Full 3×3 integer matrix basis-change determinant law:
       I_reg(M · u₁, M · u₂, M · u₃) = det(M) * I_reg(u₁, u₂, u₃)
     for every M ∈ M₃(ℤ) (hence ±1 orientation invariance under GL₃(ℤ) and
     exact invariance under SL₃(ℤ)).
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace Paper17

section Torus3

variable {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]

/-- The regularized 3-torus pairing on a rank-3 unit torus `G`:
    `A` is the raw alternating 3-cocycle pairing, `w` is the alternating
    regularizing 2-cochain pairing on the three 2-torus faces, and `L` is the
    additive `p`-adic logarithm homomorphism `(1 - σ) log_p`. -/
def regTorus3 (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (u₁ u₂ u₃ : G) : R :=
  A u₁ u₂ u₃ - L u₁ * w u₂ u₃ + L u₂ * w u₁ u₃ - L u₃ * w u₁ u₂

/-- Exact coboundary / shift cancellation: shifting the raw 3-torus pairing `A`
    by `c` times the alternating cup-product `L ∧ h` is canceled identically by
    shifting the regularizing 2-cochain `w` to `w + c · h`. -/
theorem regTorus3_coboundary_invariance
    (A : G → G → G → R) (w h : G → G → R) (L : G →+ R) (c : R)
    (u₁ u₂ u₃ : G) :
    regTorus3
      (fun x y z => A x y z + c * (L x * h y z - L y * h x z + L z * h x y))
      (fun x y => w x y + c * h x y)
      L u₁ u₂ u₃
    = regTorus3 A w L u₁ u₂ u₃ := by
  unfold regTorus3
  ring

/-- Genuine regularizer coboundary-shift invariance (with `A` held fixed):
    replacing the regularizing 2-cochain `w` by `w + δh` where `δh` vanishes on
    every closed 2-torus face leaves `regTorus3 A w L` identically unchanged. -/
theorem regTorus3_w_coboundary_shift
    (A : G → G → G → R) (w dh : G → G → R) (L : G →+ R)
    (hdh : ∀ x y : G, dh x y = 0) (u₁ u₂ u₃ : G) :
    regTorus3 A (fun x y => w x y + dh x y) L u₁ u₂ u₃ =
      regTorus3 A w L u₁ u₂ u₃ := by
  unfold regTorus3
  dsimp only
  rw [hdh u₂ u₃, hdh u₁ u₃, hdh u₁ u₂]
  ring

/-- **Cellular Regularizer Coboundary-Shift Invariance:**
    In an `E`-equivariant cellular complex `∂₂ : C₂ →+ C₁`, if `h : C₁ →+ R` is
    strictly `E`-invariant (`h(g • p) = h(p)`), then its coboundary `(δh)(F) := h(∂₂ F)`
    vanishes identically on every 2-torus face satisfying the cubical boundary relation
    `∂₂ F_{ij} = (g_i • P_j - P_j) - (g_j • P_i - P_i)`. Consequently, shifting
    `w ↦ w + δh` leaves the regularized 3-torus pairing identically unchanged. -/
theorem cellular_w_coboundary_shift
    {E C₃ C₂ C₁ : Type*} [AddCommGroup E] [AddCommGroup C₃]
    [AddCommGroup C₂] [AddCommGroup C₁]
    (act1 : E → C₁ → C₁)
    (bdy2 : C₂ →+ C₁)
    (A : C₃ →+ R) (w : C₂ →+ R) (h : C₁ →+ R) (L : E →+ R)
    (hh_inv : ∀ (g : E) (p : C₁), h (act1 g p) = h p)
    (T : C₃) (g₁ g₂ g₃ : E)
    (F₂₃ F₁₃ F₁₂ : C₂) (P₁ P₂ P₃ : C₁)
    (hF₂₃ : bdy2 F₂₃ = (act1 g₂ P₃ - P₃) - (act1 g₃ P₂ - P₂))
    (hF₁₃ : bdy2 F₁₃ = (act1 g₁ P₃ - P₃) - (act1 g₃ P₁ - P₁))
    (hF₁₂ : bdy2 F₁₂ = (act1 g₁ P₂ - P₂) - (act1 g₂ P₁ - P₁)) :
    h (bdy2 F₂₃) = 0 ∧ h (bdy2 F₁₃) = 0 ∧ h (bdy2 F₁₂) = 0 ∧
    A T - L g₁ * (w F₂₃ + h (bdy2 F₂₃))
        + L g₂ * (w F₁₃ + h (bdy2 F₁₃))
        - L g₃ * (w F₁₂ + h (bdy2 F₁₂)) =
    A T - L g₁ * w F₂₃ + L g₂ * w F₁₃ - L g₃ * w F₁₂ := by
  have h23 : h (bdy2 F₂₃) = 0 := by
    rw [hF₂₃, map_sub, map_sub, map_sub, hh_inv, hh_inv]
    ring
  have h13 : h (bdy2 F₁₃) = 0 := by
    rw [hF₁₃, map_sub, map_sub, map_sub, hh_inv, hh_inv]
    ring
  have h12 : h (bdy2 F₁₂) = 0 := by
    rw [hF₁₂, map_sub, map_sub, map_sub, hh_inv, hh_inv]
    ring
  refine ⟨h23, h13, h12, ?_⟩
  rw [h23, h13, h12]
  ring

/-- **Cohomological Regularization (`A - δB`) Theorem (Invariance, Closedness, and Evaluation):**
    Let an abelian group `E` act linearly on a cellular chain complex
    `C₄ —∂₄→ C₃ —∂₃→ C₂` with `∂₃ ∘ ∂₄ = 0` and `E`-equivariant `∂₃`.
    Suppose `A : C₃ →+ R` is closed (`A ∘ ∂₄ = 0`) and `A`, `B : C₂ →+ R` satisfy
    the cocycle-logarithm shift laws
      `A(g • c) - A(c) = L(g) * w(∂₃ c)`   and   `B(g • f) - B(f) = L(g) * w(f)`
    for an additive homomorphism `L : E →+ R` and `w : C₂ →+ R`.
    Then the regularized 3-cochain `Ã(c) := A(c) - B(∂₃ c)` is:
    1. strictly `E`-invariant,
    2. closed (`Ã(∂₄ d) = 0` for all `d ∈ C₄`, since `δ(A - δB) = δA = 0`), and
    3. evaluates on any 3-torus fundamental chain `T ∈ C₃` with cubical boundary
       `∂₃ T = (g₁ • F₂₃ - F₂₃) - (g₂ • F₁₃ - F₁₃) + (g₃ • F₁₂ - F₁₂)`
       identically to `Ã(T) = A(T) - L(g₁) w(F₂₃) + L(g₂) w(F₁₃) - L(g₃) w(F₁₂)`. -/
theorem equivariant_cocycle_regularization
    {E C₄ C₃ C₂ : Type*} [AddCommGroup E] [AddCommGroup C₄] [AddCommGroup C₃] [AddCommGroup C₂]
    (act3 : E → C₃ → C₃) (act2 : E → C₂ → C₂)
    (bdy4 : C₄ →+ C₃) (bdy : C₃ →+ C₂)
    (hbdy34 : ∀ d : C₄, bdy (bdy4 d) = 0)
    (hbdy_eq : ∀ (g : E) (c : C₃), bdy (act3 g c) = act2 g (bdy c))
    (A : C₃ →+ R) (B w : C₂ →+ R) (L : E →+ R)
    (hA_closed : ∀ d : C₄, A (bdy4 d) = 0)
    (hA : ∀ (g : E) (c : C₃), A (act3 g c) - A c = L g * w (bdy c))
    (hB : ∀ (g : E) (f : C₂), B (act2 g f) - B f = L g * w f) :
    (∀ (g : E) (c : C₃), (A (act3 g c) - B (bdy (act3 g c))) = (A c - B (bdy c))) ∧
    (∀ d : C₄, A (bdy4 d) - B (bdy (bdy4 d)) = 0) ∧
    (∀ (T : C₃) (g₁ g₂ g₃ : E) (F₂₃ F₁₃ F₁₂ : C₂),
      bdy T = (act2 g₁ F₂₃ - F₂₃) - (act2 g₂ F₁₃ - F₁₃) + (act2 g₃ F₁₂ - F₁₂) →
      A T - B (bdy T) = A T - L g₁ * w F₂₃ + L g₂ * w F₁₃ - L g₃ * w F₁₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g c
    have h1 := hA g c
    have h2 := hB g (bdy c)
    rw [hbdy_eq g c]
    linear_combination h1 - h2
  · intro d
    rw [hA_closed d, hbdy34 d, map_zero, sub_self]
  · intro T g₁ g₂ g₃ F₂₃ F₁₃ F₁₂ hT
    rw [hT, map_add, map_sub, map_sub, map_sub, map_sub, hB g₁ F₂₃, hB g₂ F₁₃, hB g₃ F₁₂]
    ring

/-- Alternation in slots (1, 2): `I_reg(u, u, v) = 0`. -/
theorem regTorus3_self12 (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ u v, A u u v = 0) (hw : ∀ u, w u u = 0) (u v : G) :
    regTorus3 A w L u u v = 0 := by
  unfold regTorus3
  rw [hA u v, hw u]
  ring

/-- Alternation in slots (2, 3): `I_reg(u, v, v) = 0`. -/
theorem regTorus3_self23 (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ u v, A u v v = 0) (hw : ∀ v, w v v = 0) (u v : G) :
    regTorus3 A w L u v v = 0 := by
  unfold regTorus3
  rw [hA u v, hw v]
  ring

/-- Alternation in slots (1, 3): `I_reg(u, v, u) = 0`. -/
theorem regTorus3_self13 (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ u v, A u v u = 0) (hw_self : ∀ u, w u u = 0)
    (hw_skew : ∀ x y, w y x = -w x y) (u v : G) :
    regTorus3 A w L u v u = 0 := by
  unfold regTorus3
  rw [hA u v, hw_self u, hw_skew u v]
  ring

/-- Transposition skew-symmetry in slots (1, 2). -/
theorem regTorus3_swap12 (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ x y z, A y x z = -A x y z) (hw : ∀ x y, w y x = -w x y)
    (u₁ u₂ u₃ : G) :
    regTorus3 A w L u₂ u₁ u₃ = -regTorus3 A w L u₁ u₂ u₃ := by
  unfold regTorus3
  rw [hA u₁ u₂ u₃, hw u₁ u₂]
  ring

/-- Transposition skew-symmetry in slots (2, 3). -/
theorem regTorus3_swap23 (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ x y z, A x z y = -A x y z) (hw : ∀ x y, w y x = -w x y)
    (u₁ u₂ u₃ : G) :
    regTorus3 A w L u₁ u₃ u₂ = -regTorus3 A w L u₁ u₂ u₃ := by
  unfold regTorus3
  rw [hA u₁ u₂ u₃, hw u₂ u₃]
  ring

/-- Transposition skew-symmetry in slots (1, 3). -/
theorem regTorus3_swap13 (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ x y z, A z y x = -A x y z) (hw : ∀ x y, w y x = -w x y)
    (u₁ u₂ u₃ : G) :
    regTorus3 A w L u₃ u₂ u₁ = -regTorus3 A w L u₁ u₂ u₃ := by
  unfold regTorus3
  rw [hA u₁ u₂ u₃, hw u₁ u₂, hw u₁ u₃, hw u₂ u₃]
  ring

/-- Cyclic 3-cycle invariance: `I_reg(u₂, u₃, u₁) = I_reg(u₁, u₂, u₃)`. -/
theorem regTorus3_cycle (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA12 : ∀ x y z, A y x z = -A x y z)
    (hA23 : ∀ x y z, A x z y = -A x y z)
    (hw : ∀ x y, w y x = -w x y)
    (u₁ u₂ u₃ : G) :
    regTorus3 A w L u₂ u₃ u₁ = regTorus3 A w L u₁ u₂ u₃ := by
  rw [regTorus3_swap23 A w L hA23 hw, regTorus3_swap12 A w L hA12 hw]
  ring

/-- Bundled algebraic hypotheses for an alternating tri-additive 3-torus pairing
    and alternating bi-additive 2-face pairing. -/
structure Torus3Data (G : Type*) [AddCommGroup G] (R : Type*) [CommRing R] where
  A : G → G → G → R
  w : G → G → R
  L : G →+ R
  A_add1 : ∀ x y u₂ u₃, A (x + y) u₂ u₃ = A x u₂ u₃ + A y u₂ u₃
  A_add2 : ∀ u₁ x y u₃, A u₁ (x + y) u₃ = A u₁ x u₃ + A u₁ y u₃
  A_add3 : ∀ u₁ u₂ x y, A u₁ u₂ (x + y) = A u₁ u₂ x + A u₁ u₂ y
  A_self12 : ∀ u v, A u u v = 0
  A_self23 : ∀ u v, A u v v = 0
  A_swap12 : ∀ x y z, A y x z = -A x y z
  A_swap23 : ∀ x y z, A x z y = -A x y z
  w_add1 : ∀ x y z, w (x + y) z = w x z + w y z
  w_add2 : ∀ x y z, w x (y + z) = w x y + w x z
  w_self : ∀ u, w u u = 0
  w_skew : ∀ x y, w y x = -w x y

namespace Torus3Data

variable (D : Torus3Data G R)

def I (u₁ u₂ u₃ : G) : R := regTorus3 D.A D.w D.L u₁ u₂ u₃

theorem I_add1 (x y u₂ u₃ : G) :
    D.I (x + y) u₂ u₃ = D.I x u₂ u₃ + D.I y u₂ u₃ := by
  unfold I regTorus3
  rw [D.A_add1, D.w_add1, D.w_add1, map_add]
  ring

theorem I_add2 (u₁ x y u₃ : G) :
    D.I u₁ (x + y) u₃ = D.I u₁ x u₃ + D.I u₁ y u₃ := by
  unfold I regTorus3
  rw [D.A_add2, D.w_add1, D.w_add2, map_add]
  ring

theorem I_add3 (u₁ u₂ x y : G) :
    D.I u₁ u₂ (x + y) = D.I u₁ u₂ x + D.I u₁ u₂ y := by
  unfold I regTorus3
  rw [D.A_add3, D.w_add2, D.w_add2, map_add]
  ring

theorem I_zero1 (u₂ u₃ : G) : D.I 0 u₂ u₃ = 0 := by
  have h := D.I_add1 0 0 u₂ u₃
  simp only [zero_add] at h
  have h2 : D.I 0 u₂ u₃ - D.I 0 u₂ u₃ = D.I 0 u₂ u₃ + D.I 0 u₂ u₃ - D.I 0 u₂ u₃ :=
    congrArg (· - D.I 0 u₂ u₃) h
  simpa using h2.symm

theorem I_zero2 (u₁ u₃ : G) : D.I u₁ 0 u₃ = 0 := by
  have h := D.I_add2 u₁ 0 0 u₃
  simp only [zero_add] at h
  have h2 : D.I u₁ 0 u₃ - D.I u₁ 0 u₃ = D.I u₁ 0 u₃ + D.I u₁ 0 u₃ - D.I u₁ 0 u₃ :=
    congrArg (· - D.I u₁ 0 u₃) h
  simpa using h2.symm

theorem I_zero3 (u₁ u₂ : G) : D.I u₁ u₂ 0 = 0 := by
  have h := D.I_add3 u₁ u₂ 0 0
  simp only [zero_add] at h
  have h2 : D.I u₁ u₂ 0 - D.I u₁ u₂ 0 = D.I u₁ u₂ 0 + D.I u₁ u₂ 0 - D.I u₁ u₂ 0 :=
    congrArg (· - D.I u₁ u₂ 0) h
  simpa using h2.symm

theorem I_neg1 (u₁ u₂ u₃ : G) : D.I (-u₁) u₂ u₃ = -D.I u₁ u₂ u₃ := by
  have h := D.I_add1 (-u₁) u₁ u₂ u₃
  rw [neg_add_cancel, D.I_zero1] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem I_neg2 (u₁ u₂ u₃ : G) : D.I u₁ (-u₂) u₃ = -D.I u₁ u₂ u₃ := by
  have h := D.I_add2 u₁ (-u₂) u₂ u₃
  rw [neg_add_cancel, D.I_zero2] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem I_neg3 (u₁ u₂ u₃ : G) : D.I u₁ u₂ (-u₃) = -D.I u₁ u₂ u₃ := by
  have h := D.I_add3 u₁ u₂ (-u₃) u₃
  rw [neg_add_cancel, D.I_zero3] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem I_nsmul1 (n : ℕ) (u₁ u₂ u₃ : G) :
    D.I (n • u₁) u₂ u₃ = (n : R) * D.I u₁ u₂ u₃ := by
  induction n with
  | zero => simp [D.I_zero1]
  | succ k ih =>
    rw [succ_nsmul, D.I_add1, ih]
    push_cast
    ring

theorem I_nsmul2 (n : ℕ) (u₁ u₂ u₃ : G) :
    D.I u₁ (n • u₂) u₃ = (n : R) * D.I u₁ u₂ u₃ := by
  induction n with
  | zero => simp [D.I_zero2]
  | succ k ih =>
    rw [succ_nsmul, D.I_add2, ih]
    push_cast
    ring

theorem I_nsmul3 (n : ℕ) (u₁ u₂ u₃ : G) :
    D.I u₁ u₂ (n • u₃) = (n : R) * D.I u₁ u₂ u₃ := by
  induction n with
  | zero => simp [D.I_zero3]
  | succ k ih =>
    rw [succ_nsmul, D.I_add3, ih]
    push_cast
    ring

theorem I_zsmul1 (k : ℤ) (u₁ u₂ u₃ : G) :
    D.I (k • u₁) u₂ u₃ = (k : R) * D.I u₁ u₂ u₃ := by
  cases k with
  | ofNat n => simpa using D.I_nsmul1 n u₁ u₂ u₃
  | negSucc n =>
    rw [negSucc_zsmul, D.I_neg1, D.I_nsmul1]
    push_cast
    ring

theorem I_zsmul2 (k : ℤ) (u₁ u₂ u₃ : G) :
    D.I u₁ (k • u₂) u₃ = (k : R) * D.I u₁ u₂ u₃ := by
  cases k with
  | ofNat n => simpa using D.I_nsmul2 n u₁ u₂ u₃
  | negSucc n =>
    rw [negSucc_zsmul, D.I_neg2, D.I_nsmul2]
    push_cast
    ring

theorem I_zsmul3 (k : ℤ) (u₁ u₂ u₃ : G) :
    D.I u₁ u₂ (k • u₃) = (k : R) * D.I u₁ u₂ u₃ := by
  cases k with
  | ofNat n => simpa using D.I_nsmul3 n u₁ u₂ u₃
  | negSucc n =>
    rw [negSucc_zsmul, D.I_neg3, D.I_nsmul3]
    push_cast
    ring

/-- Exact homology doubling diagnostic used on the D = 16448 3-torus:
    `I_reg(2 • u₁, u₂, u₃) - 2 * I_reg(u₁, u₂, u₃) = 0`. -/
theorem I_doubling_diagnostic (u₁ u₂ u₃ : G) :
    D.I ((2 : ℤ) • u₁) u₂ u₃ - 2 * D.I u₁ u₂ u₃ = 0 := by
  rw [D.I_zsmul1]
  push_cast
  ring

theorem I_self12 (u v : G) : D.I u u v = 0 :=
  regTorus3_self12 D.A D.w D.L D.A_self12 D.w_self u v

theorem I_self23 (u v : G) : D.I u v v = 0 :=
  regTorus3_self23 D.A D.w D.L D.A_self23 D.w_self u v

theorem I_swap12 (u₁ u₂ u₃ : G) : D.I u₂ u₁ u₃ = -D.I u₁ u₂ u₃ :=
  regTorus3_swap12 D.A D.w D.L D.A_swap12 D.w_skew u₁ u₂ u₃

theorem I_swap23 (u₁ u₂ u₃ : G) : D.I u₁ u₃ u₂ = -D.I u₁ u₂ u₃ :=
  regTorus3_swap23 D.A D.w D.L D.A_swap23 D.w_skew u₁ u₂ u₃

theorem I_self13 (u v : G) : D.I u v u = 0 := by
  rw [D.I_swap23 u u v, D.I_self12 u v]
  ring

/-- Full 3×3 integer matrix basis-change determinant law for the rank-4
    regularized 3-torus pairing:
      `I(a₁u₁+a₂u₂+a₃u₃, b₁u₁+b₂u₂+b₃u₃, c₁u₁+c₂u₂+c₃u₃) = det(M) * I(u₁, u₂, u₃)`.
    In particular, replacing `(u₁, u₂, u₃)` by any GL₃(ℤ)-equivalent basis of
    the rank-3 unit torus preserves `I_reg` up to the exact orientation sign
    `det(M) ∈ {+1, -1}`. -/
theorem I_basis_change_det
    (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℤ) (u₁ u₂ u₃ : G) :
    D.I (a₁ • u₁ + a₂ • u₂ + a₃ • u₃)
        (b₁ • u₁ + b₂ • u₂ + b₃ • u₃)
        (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) =
      ((a₁ * (b₂ * c₃ - b₃ * c₂)
        - a₂ * (b₁ * c₃ - b₃ * c₁)
        + a₃ * (b₁ * c₂ - b₂ * c₁) : ℤ) : R) * D.I u₁ u₂ u₃ := by
  have h132 : D.I u₁ u₃ u₂ = -D.I u₁ u₂ u₃ := D.I_swap23 u₁ u₂ u₃
  have h213 : D.I u₂ u₁ u₃ = -D.I u₁ u₂ u₃ := D.I_swap12 u₁ u₂ u₃
  have h231 : D.I u₂ u₃ u₁ = D.I u₁ u₂ u₃ := by
    rw [D.I_swap23 u₂ u₁ u₃, D.I_swap12 u₁ u₂ u₃]; ring
  have h312 : D.I u₃ u₁ u₂ = D.I u₁ u₂ u₃ := by
    rw [D.I_swap12 u₁ u₃ u₂, D.I_swap23 u₁ u₂ u₃]; ring
  have h321 : D.I u₃ u₂ u₁ = -D.I u₁ u₂ u₃ := by
    rw [D.I_swap12 u₂ u₃ u₁, h231]
  simp only [D.I_add1, D.I_add2, D.I_add3, D.I_zsmul1, D.I_zsmul2, D.I_zsmul3,
    D.I_self12, D.I_self23, D.I_self13, h132, h213, h231, h312, h321]
  push_cast
  ring

/-- Matrix-packaged corollary: for any `M : Matrix (Fin 3) (Fin 3) ℤ`,
    changing the 3-torus basis by `M` scales `I_reg` by `M.det`. -/
theorem I_matrix_det (M : Matrix (Fin 3) (Fin 3) ℤ) (u₁ u₂ u₃ : G) :
    D.I (M 0 0 • u₁ + M 0 1 • u₂ + M 0 2 • u₃)
        (M 1 0 • u₁ + M 1 1 • u₂ + M 1 2 • u₃)
        (M 2 0 • u₁ + M 2 1 • u₂ + M 2 2 • u₃) =
      (M.det : R) * D.I u₁ u₂ u₃ := by
  rw [D.I_basis_change_det, Matrix.det_fin_three]
  push_cast
  ring

end Torus3Data

end Torus3

end Paper17
