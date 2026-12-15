/-
  Paper13.TraceRegularization

  Abstract ring- and additive-group-level algebraic identities underlying the
  regularized pairing
      I(u₁, u₂) = Φ(u₁, u₂) + w(u₁) * L(u₂) - w(u₂) * L(u₁)
  over an arbitrary commutative ring R. Formalizes alternation, pointwise shift
  cancellation, bilinearity under additive hypotheses on Φ, w, L, integer scaling,
  and the 2x2 basis-change determinant law. Does NOT formalize cellular chains,
  transfer maps, differentials, or arithmetic suborder indices.
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

namespace Paper13

section GeneralRing

variable {R : Type*} [CommRing R]

/-- A regularized bilinear torus pairing combining a raw alternating 2-cocycle
    pairing `Φ`, a trace-coboundary 1-cochain `w`, and a p-adic logarithm `L`. -/
def regularizedIntegral (Φ : R → R → R) (w L : R → R) (u₁ u₂ : R) : R :=
  Φ u₁ u₂ + w u₁ * L u₂ - w u₂ * L u₁

/-- The determinant-2 correction term `w(u₁) * L(u₂) - w(u₂) * L(u₁)` is alternating. -/
theorem traceCorrection_self (w L : R → R) (u : R) :
    w u * L u - w u * L u = 0 := by
  ring

theorem traceCorrection_skew (w L : R → R) (u₁ u₂ : R) :
    w u₂ * L u₁ - w u₁ * L u₂ = -(w u₁ * L u₂ - w u₂ * L u₁) := by
  ring

/-- If the raw pairing `Φ` is alternating, then `regularizedIntegral` is alternating. -/
theorem regularizedIntegral_self (Φ : R → R → R) (w L : R → R)
    (hΦ : ∀ u, Φ u u = 0) (u : R) :
    regularizedIntegral Φ w L u u = 0 := by
  unfold regularizedIntegral
  rw [hΦ u]
  ring

theorem regularizedIntegral_skew (Φ : R → R → R) (w L : R → R)
    (hΦ : ∀ u₁ u₂, Φ u₂ u₁ = -Φ u₁ u₂) (u₁ u₂ : R) :
    regularizedIntegral Φ w L u₂ u₁ = -regularizedIntegral Φ w L u₁ u₂ := by
  unfold regularizedIntegral
  rw [hΦ u₁ u₂]
  ring

/-- Pointwise shift cancellation: adding `c · (h(x) L(y) - h(y) L(x))` to `Φ`
    is canceled identically by shifting `w` to `w - c · h`. -/
theorem regularizedIntegral_coboundary_invariance
    (Φ : R → R → R) (w h L : R → R) (c u₁ u₂ : R) :
    regularizedIntegral
      (fun x y => Φ x y + c * (h x * L y - h y * L x))
      (fun x => w x - c * h x)
      L u₁ u₂
    = regularizedIntegral Φ w L u₁ u₂ := by
  unfold regularizedIntegral
  ring

/- General abstract group version: on a rank-2 abelian unit torus `G` (written additively),
   any alternating bi-additive pairing `Φ` and group homomorphisms `w, L : G →+ R`
   yield an alternating bi-additive regularized integral `I_noncyc`. -/
section GroupTorus

variable {G : Type*} [AddCommGroup G]

def torusRegularized (Φ : G → G → R) (w L : G →+ R) (u₁ u₂ : G) : R :=
  Φ u₁ u₂ + w u₁ * L u₂ - w u₂ * L u₁

theorem torusRegularized_add_left
    (Φ : G → G → R) (w L : G →+ R)
    (h_addL : ∀ x y z, Φ (x + y) z = Φ x z + Φ y z)
    (x y z : G) :
    torusRegularized Φ w L (x + y) z =
      torusRegularized Φ w L x z + torusRegularized Φ w L y z := by
  unfold torusRegularized
  rw [h_addL, map_add, map_add]
  ring

theorem torusRegularized_add_right
    (Φ : G → G → R) (w L : G →+ R)
    (h_addR : ∀ x y z, Φ x (y + z) = Φ x y + Φ x z)
    (x y z : G) :
    torusRegularized Φ w L x (y + z) =
      torusRegularized Φ w L x y + torusRegularized Φ w L x z := by
  unfold torusRegularized
  rw [h_addR, map_add, map_add]
  ring

theorem torusRegularized_neg_left
    (Φ : G → G → R) (w L : G →+ R)
    (h_negL : ∀ x y, Φ (-x) y = -Φ x y) (x y : G) :
    torusRegularized Φ w L (-x) y = -torusRegularized Φ w L x y := by
  unfold torusRegularized
  rw [h_negL, map_neg, map_neg]
  ring

theorem torusRegularized_neg_right
    (Φ : G → G → R) (w L : G →+ R)
    (h_negR : ∀ x y, Φ x (-y) = -Φ x y) (x y : G) :
    torusRegularized Φ w L x (-y) = -torusRegularized Φ w L x y := by
  unfold torusRegularized
  rw [h_negR, map_neg, map_neg]
  ring

theorem torusRegularized_zero_left
    (Φ : G → G → R) (w L : G →+ R)
    (h_zeroL : ∀ y, Φ 0 y = 0) (y : G) :
    torusRegularized Φ w L 0 y = 0 := by
  unfold torusRegularized
  rw [h_zeroL, map_zero, map_zero]
  ring

theorem torusRegularized_zero_right
    (Φ : G → G → R) (w L : G →+ R)
    (h_zeroR : ∀ x, Φ x 0 = 0) (x : G) :
    torusRegularized Φ w L x 0 = 0 := by
  unfold torusRegularized
  rw [h_zeroR, map_zero, map_zero]
  ring

/-- Natural-number homology scaling in the first argument: `I(k·u₁, u₂) = k·I(u₁, u₂)`. -/
theorem torusRegularized_nsmul_left
    (Φ : G → G → R) (w L : G →+ R)
    (h_zeroL : ∀ y, Φ 0 y = 0)
    (h_addL : ∀ x y z, Φ (x + y) z = Φ x z + Φ y z)
    (k : ℕ) (u₁ u₂ : G) :
    torusRegularized Φ w L (k • u₁) u₂ = (k : R) * torusRegularized Φ w L u₁ u₂ := by
  induction k with
  | zero =>
    simp [torusRegularized_zero_left Φ w L h_zeroL]
  | succ n ih =>
    rw [succ_nsmul, torusRegularized_add_left Φ w L h_addL, ih]
    push_cast
    ring

/-- Integer homology scaling in the first argument: `I(k·u₁, u₂) = k·I(u₁, u₂)`. -/
theorem torusRegularized_zsmul_left
    (Φ : G → G → R) (w L : G →+ R)
    (h_zeroL : ∀ y, Φ 0 y = 0)
    (h_addL : ∀ x y z, Φ (x + y) z = Φ x z + Φ y z)
    (h_negL : ∀ x y, Φ (-x) y = -Φ x y)
    (k : ℤ) (u₁ u₂ : G) :
    torusRegularized Φ w L (k • u₁) u₂ = (k : R) * torusRegularized Φ w L u₁ u₂ := by
  cases k with
  | ofNat n =>
    simpa using torusRegularized_nsmul_left Φ w L h_zeroL h_addL n u₁ u₂
  | negSucc n =>
    rw [negSucc_zsmul, torusRegularized_neg_left Φ w L h_negL,
        torusRegularized_nsmul_left Φ w L h_zeroL h_addL (n + 1)]
    push_cast
    ring

/-- Natural-number homology scaling in the second argument: `I(u₁, m·u₂) = m·I(u₁, u₂)`. -/
theorem torusRegularized_nsmul_right
    (Φ : G → G → R) (w L : G →+ R)
    (h_zeroR : ∀ x, Φ x 0 = 0)
    (h_addR : ∀ x y z, Φ x (y + z) = Φ x y + Φ x z)
    (m : ℕ) (u₁ u₂ : G) :
    torusRegularized Φ w L u₁ (m • u₂) = (m : R) * torusRegularized Φ w L u₁ u₂ := by
  induction m with
  | zero =>
    simp [torusRegularized_zero_right Φ w L h_zeroR]
  | succ n ih =>
    rw [succ_nsmul, torusRegularized_add_right Φ w L h_addR, ih]
    push_cast
    ring

/-- Integer homology scaling in the second argument: `I(u₁, m·u₂) = m·I(u₁, u₂)`. -/
theorem torusRegularized_zsmul_right
    (Φ : G → G → R) (w L : G →+ R)
    (h_zeroR : ∀ x, Φ x 0 = 0)
    (h_addR : ∀ x y z, Φ x (y + z) = Φ x y + Φ x z)
    (h_negR : ∀ x y, Φ x (-y) = -Φ x y)
    (m : ℤ) (u₁ u₂ : G) :
    torusRegularized Φ w L u₁ (m • u₂) = (m : R) * torusRegularized Φ w L u₁ u₂ := by
  cases m with
  | ofNat n =>
    simpa using torusRegularized_nsmul_right Φ w L h_zeroR h_addR n u₁ u₂
  | negSucc n =>
    rw [negSucc_zsmul, torusRegularized_neg_right Φ w L h_negR,
        torusRegularized_nsmul_right Φ w L h_zeroR h_addR (n + 1)]
    push_cast
    ring

/-- **Basis-Change and Suborder Index Scaling Theorem**:
    Replacing the torus generators `(u₁, u₂)` by `(a·u₁ + b·u₂, c·u₁ + d·u₂)`
    (e.g., passing to a finite-index unit subgroup `O_+^× ⊂ O_{K,+}^×` of index
    `m = |ad - bc|`, or changing basis in `GL₂(ℤ)`) multiplies the regularized
    integral by the exact determinant `ad - bc`. -/
theorem torusRegularized_matrix_change
    (Φ : G → G → R) (w L : G →+ R)
    (h_self : ∀ x, Φ x x = 0)
    (h_skew : ∀ x y, Φ y x = -Φ x y)
    (h_zeroL : ∀ y, Φ 0 y = 0)
    (h_zeroR : ∀ x, Φ x 0 = 0)
    (h_addL : ∀ x y z, Φ (x + y) z = Φ x z + Φ y z)
    (h_addR : ∀ x y z, Φ x (y + z) = Φ x y + Φ x z)
    (h_negL : ∀ x y, Φ (-x) y = -Φ x y)
    (h_negR : ∀ x y, Φ x (-y) = -Φ x y)
    (a b c d : ℤ) (u₁ u₂ : G) :
    torusRegularized Φ w L (a • u₁ + b • u₂) (c • u₁ + d • u₂) =
      ((a * d - b * c : ℤ) : R) * torusRegularized Φ w L u₁ u₂ := by
  rw [torusRegularized_add_left Φ w L h_addL,
      torusRegularized_add_right Φ w L h_addR,
      torusRegularized_add_right Φ w L h_addR,
      torusRegularized_zsmul_left Φ w L h_zeroL h_addL h_negL a,
      torusRegularized_zsmul_left Φ w L h_zeroL h_addL h_negL a,
      torusRegularized_zsmul_left Φ w L h_zeroL h_addL h_negL b,
      torusRegularized_zsmul_left Φ w L h_zeroL h_addL h_negL b,
      torusRegularized_zsmul_right Φ w L h_zeroR h_addR h_negR c,
      torusRegularized_zsmul_right Φ w L h_zeroR h_addR h_negR d,
      torusRegularized_zsmul_right Φ w L h_zeroR h_addR h_negR c,
      torusRegularized_zsmul_right Φ w L h_zeroR h_addR h_negR d]
  have h11 : torusRegularized Φ w L u₁ u₁ = 0 := by
    unfold torusRegularized; rw [h_self]; ring
  have h22 : torusRegularized Φ w L u₂ u₂ = 0 := by
    unfold torusRegularized; rw [h_self]; ring
  have h21 : torusRegularized Φ w L u₂ u₁ = -torusRegularized Φ w L u₁ u₂ := by
    unfold torusRegularized; rw [h_skew]; ring
  rw [h11, h22, h21]
  push_cast
  ring

end GroupTorus

end GeneralRing

end Paper13
