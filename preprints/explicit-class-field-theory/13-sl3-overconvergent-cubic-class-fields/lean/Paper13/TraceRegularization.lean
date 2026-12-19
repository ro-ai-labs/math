/-
  Paper13.TraceRegularization

  1. Abstract ring- and additive-group-level algebraic identities underlying the
     regularized pairing
         I(u₁, u₂) = Φ(u₁, u₂) + w(u₁) * L(u₂) - w(u₂) * L(u₁)
     over an arbitrary commutative ring R (alternation, pointwise shift
     cancellation, bilinearity, integer scaling, and the GL₂(ℤ) determinant law).
  2. Universal cellular-cohomological rigidity of the regularized torus pairing
     on an abstract commuting-torus chain complex (`CellularTorusData`):
     filling independence, path independence (both arguments), basepoint
     independence, exact closed-1-cochain (coboundary shift `w ↦ w + δ⁰ c`)
     invariance on `ker χ`, logarithmic gauge (`A ↦ A + δ¹ B`) invariance,
     mass vanishing on torus fillings (`M(F) = 0`), alternation, skew-symmetry,
     and derived bi-additivity directly from the cellular cocycle axioms.
  (The group-theoretic vanishing `H¹(Γ₀'(N), E(χ)) = 0` via Kazhdan / Bass-Milnor-Serre
   and contractibility of Ash's retract are proved in the manuscript text.)
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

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

section CellularTorusPairing

/-- Abstract cellular chain complex with a commuting torus action `T` (modeling
    `⟨G₁, G₂⟩ ≤ ker(χ) ≤ Γ₀'(N)` acting on Ash's contractible retract `W`),
    a closed `L`-twisted `2`-cochain `A`, its mass `2`-cocycle `M = δ¹ w`, and
    a `T`-invariant primitive `1`-cochain `w` (`χ|_{T} = 1`). -/
structure CellularTorusData (R T C0 C1 C2 C3 : Type*)
    [CommRing R] [CommGroup T]
    [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3] where
  d1 : C1 →+ C0
  d2 : C2 →+ C1
  d3 : C3 →+ C2
  d1_d2 : ∀ F : C2, d1 (d2 F) = 0
  d2_d3 : ∀ B : C3, d2 (d3 B) = 0
  act0 : T → (C0 →+ C0)
  act1 : T → (C1 →+ C1)
  act2 : T → (C2 →+ C2)
  act0_mul : ∀ g h x, act0 (g * h) x = act0 g (act0 h x)
  act1_mul : ∀ g h x, act1 (g * h) x = act1 g (act1 h x)
  act2_mul : ∀ g h x, act2 (g * h) x = act2 g (act2 h x)
  d1_act : ∀ g p, d1 (act1 g p) = act0 g (d1 p)
  d2_act : ∀ g F, d2 (act2 g F) = act1 g (d2 F)
  A : C2 →+ R
  M : C2 →+ R
  w : C1 →+ R
  L : T → R
  L_mul : ∀ g h, L (g * h) = L g + L h
  A_closed : ∀ B : C3, A (d3 B) = 0
  A_log_equiv : ∀ g F, A (act2 g F) = A F + L g * M F
  w_primitive : ∀ F : C2, w (d2 F) = M F
  w_ker_equiv : ∀ g p, w (act1 g p) = w p

variable {T C0 C1 C2 C3 : Type*} [CommGroup T]
variable [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3]

/-- The regularized cellular torus pairing `I_{A,w}(g₁, g₂; P₁, P₂, F)`. -/
def cellularPairing (D : CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F : C2) : R :=
  D.A F + D.w P₁ * D.L g₂ - D.w P₂ * D.L g₁

/-- **Filling independence**: changing `F` by any `3`-boundary `∂₃ B₃` leaves
    the regularized cellular pairing identically unchanged. -/
theorem cellularPairing_filling_invariant
    (D : CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F F' : C2) (B₃ : C3)
    (hF : F' = F + D.d3 B₃) :
    cellularPairing D g₁ g₂ P₁ P₂ F' = cellularPairing D g₁ g₂ P₁ P₂ F := by
  unfold cellularPairing
  rw [hF, map_add, D.A_closed B₃]
  ring

/-- **Path-1 independence**: replacing `P₁` by `P₁ + ∂₂ B₁` and adjusting the
    filling by `(1 - g₂)·B₁` preserves the torus boundary and leaves `I_{A,w}` invariant. -/
theorem cellularPairing_path1_invariant
    (D : CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F B₁ : C2)
    (hbdry : D.d2 F = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂)) :
    let P₁' := P₁ + D.d2 B₁
    let F' := F + B₁ - D.act2 g₂ B₁
    D.d2 F' = (P₁' - D.act1 g₂ P₁') + (D.act1 g₁ P₂ - P₂) ∧
    cellularPairing D g₁ g₂ P₁' P₂ F' = cellularPairing D g₁ g₂ P₁ P₂ F := by
  intro P₁' F'
  constructor
  · dsimp only [P₁', F']
    rw [map_sub, map_add, hbdry, D.d2_act, map_add]
    abel
  · unfold cellularPairing
    dsimp only [P₁', F']
    rw [map_sub, map_add, D.A_log_equiv, map_add, D.w_primitive]
    ring

/-- **Path-2 independence**: replacing `P₂` by `P₂ + ∂₂ B₂` and adjusting the
    filling by `(g₁ - 1)·B₂` preserves the torus boundary and leaves `I_{A,w}` invariant. -/
theorem cellularPairing_path2_invariant
    (D : CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F B₂ : C2)
    (hbdry : D.d2 F = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂)) :
    let P₂' := P₂ + D.d2 B₂
    let F' := F + D.act2 g₁ B₂ - B₂
    D.d2 F' = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂' - P₂') ∧
    cellularPairing D g₁ g₂ P₁ P₂' F' = cellularPairing D g₁ g₂ P₁ P₂ F := by
  intro P₂' F'
  constructor
  · dsimp only [P₂', F']
    rw [map_sub, map_add, hbdry, D.d2_act, map_add]
    abel
  · unfold cellularPairing
    dsimp only [P₂', F']
    rw [map_sub, map_add, D.A_log_equiv, map_add, D.w_primitive]
    ring

/-- **Basepoint independence**: shifting `x₀ ↦ x₀' = x₀ + ∂₁ Q` via
    `Pⱼ' = Pⱼ + (gⱼ - 1)·Q` preserves the torus boundary identically (using
    `g₁ g₂ = g₂ g₁`) and leaves both `w(Pⱼ)` and `I_{A,w}` invariant. -/
theorem cellularPairing_basepoint_invariant
    (D : CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ Q : C1) (F : C2) :
    let P₁' := P₁ + (D.act1 g₁ Q - Q)
    let P₂' := P₂ + (D.act1 g₂ Q - Q)
    (P₁' - D.act1 g₂ P₁') + (D.act1 g₁ P₂' - P₂') =
      (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂) ∧
    cellularPairing D g₁ g₂ P₁' P₂' F = cellularPairing D g₁ g₂ P₁ P₂ F := by
  intro P₁' P₂'
  have hcomm : D.act1 g₂ (D.act1 g₁ Q) = D.act1 g₁ (D.act1 g₂ Q) := by
    rw [← D.act1_mul, mul_comm g₂ g₁, D.act1_mul]
  constructor
  · dsimp only [P₁', P₂']
    rw [map_add, map_sub, map_add, map_sub, hcomm]
    abel
  · unfold cellularPairing
    dsimp only [P₁', P₂']
    rw [map_add, map_sub, D.w_ker_equiv, map_add, map_sub, D.w_ker_equiv]
    ring

/-- **Closed 1-cochain (coboundary shift) invariance**: whenever `H¹ = 0` expresses
    a closed `1`-cochain `z` as `z = δ⁰ c = c ∘ ∂₁` for a `T`-invariant `0`-cochain `c`
    (`χ|_T = 1`), shifting `w ↦ w + z` evaluates `z(Pⱼ) = c((gⱼ - 1)·x₀) = 0` identically
    and leaves the regularized pairing completely unchanged. -/
theorem cellularPairing_cocycle_shift_invariant
    (D : CellularTorusData R T C0 C1 C2 C3)
    (c : C0 →+ R) (hc : ∀ g x, c (D.act0 g x) = c x)
    (g₁ g₂ : T) (x₀ : C0) (P₁ P₂ : C1) (F : C2)
    (hP₁ : D.d1 P₁ = D.act0 g₁ x₀ - x₀)
    (hP₂ : D.d1 P₂ = D.act0 g₂ x₀ - x₀) :
    c (D.d1 P₁) = 0 ∧
    c (D.d1 P₂) = 0 ∧
    D.A F + (D.w P₁ + c (D.d1 P₁)) * D.L g₂ - (D.w P₂ + c (D.d1 P₂)) * D.L g₁ =
      cellularPairing D g₁ g₂ P₁ P₂ F := by
  have hz1 : c (D.d1 P₁) = 0 := by
    rw [hP₁, map_sub, hc, sub_self]
  have hz2 : c (D.d1 P₂) = 0 := by
    rw [hP₂, map_sub, hc, sub_self]
  refine ⟨hz1, hz2, ?_⟩
  unfold cellularPairing
  rw [hz1, hz2]
  ring

/-- **Logarithmic gauge / coboundary invariance**: shifting `(A, M, w)` by
    `(δ¹ B, δ¹ b, b)` where `B(g·P) = B(P) + L(g) b(P)` leaves the pairing invariant. -/
theorem cellularPairing_gauge_invariant
    (D : CellularTorusData R T C0 C1 C2 C3)
    (B b : C1 →+ R)
    (hB : ∀ g p, B (D.act1 g p) = B p + D.L g * b p)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F : C2)
    (hbdry : D.d2 F = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂)) :
    (D.A F + B (D.d2 F)) + (D.w P₁ + b P₁) * D.L g₂ - (D.w P₂ + b P₂) * D.L g₁ =
      cellularPairing D g₁ g₂ P₁ P₂ F := by
  unfold cellularPairing
  rw [hbdry, map_add, map_sub, map_sub, hB, hB]
  ring

/-- **Mass vanishing on torus fillings**: because `M = δ¹ w` and `w` is `T`-invariant,
    the total mass `M(F)` vanishes identically on every torus filling `F`. -/
theorem cellularPairing_torus_mass_zero
    (D : CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F : C2)
    (hbdry : D.d2 F = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂)) :
    D.M F = 0 := by
  rw [← D.w_primitive, hbdry, map_add, map_sub, map_sub, D.w_ker_equiv, D.w_ker_equiv]
  ring

/-- **Derived alternation**: `I_{A,w}(g, g) = 0` (taking `P₁ = P₂ = P` and `F = 0`). -/
theorem cellularPairing_self
    (D : CellularTorusData R T C0 C1 C2 C3) (g : T) (P : C1) :
    cellularPairing D g g P P 0 = 0 := by
  unfold cellularPairing
  rw [map_zero]
  ring

/-- **Derived skew-symmetry**: swapping `(g₁, g₂)` negates the torus boundary and
    negates the regularized pairing (`F ↦ -F`). -/
theorem cellularPairing_skew
    (D : CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ : T) (P₁ P₂ : C1) (F : C2)
    (hbdry : D.d2 F = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂)) :
    D.d2 (-F) = (P₂ - D.act1 g₁ P₂) + (D.act1 g₂ P₁ - P₁) ∧
    cellularPairing D g₂ g₁ P₂ P₁ (-F) = -cellularPairing D g₁ g₂ P₁ P₂ F := by
  constructor
  · rw [map_neg, hbdry]
    abel
  · unfold cellularPairing
    rw [map_neg]
    ring

/-- **Derived right-argument additivity**: for commuting `g₁, g₂, g₃ ∈ T`,
    putting `P₂₃ = P₂ + g₂·P₃` and `F₁₂₃ = F₁₂ + g₂·F₁₃` yields a valid torus
    filling for `(g₁, g₂ g₃)` and exact additivity
    `I_{A,w}(g₁, g₂ g₃) = I_{A,w}(g₁, g₂) + I_{A,w}(g₁, g₃)`
    (using `M(F₁₃) = 0` from `cellularPairing_torus_mass_zero`). -/
theorem cellularPairing_add_right
    (D : CellularTorusData R T C0 C1 C2 C3)
    (g₁ g₂ g₃ : T) (P₁ P₂ P₃ : C1) (F₁₂ F₁₃ : C2)
    (hbdry12 : D.d2 F₁₂ = (P₁ - D.act1 g₂ P₁) + (D.act1 g₁ P₂ - P₂))
    (hbdry13 : D.d2 F₁₃ = (P₁ - D.act1 g₃ P₁) + (D.act1 g₁ P₃ - P₃)) :
    let P₂₃ := P₂ + D.act1 g₂ P₃
    let F₁₂₃ := F₁₂ + D.act2 g₂ F₁₃
    D.d2 F₁₂₃ = (P₁ - D.act1 (g₂ * g₃) P₁) + (D.act1 g₁ P₂₃ - P₂₃) ∧
    cellularPairing D g₁ (g₂ * g₃) P₁ P₂₃ F₁₂₃ =
      cellularPairing D g₁ g₂ P₁ P₂ F₁₂ + cellularPairing D g₁ g₃ P₁ P₃ F₁₃ := by
  intro P₂₃ F₁₂₃
  have hcomm : D.act1 g₂ (D.act1 g₁ P₃) = D.act1 g₁ (D.act1 g₂ P₃) := by
    rw [← D.act1_mul, mul_comm g₂ g₁, D.act1_mul]
  constructor
  · dsimp only [P₂₃, F₁₂₃]
    rw [map_add, D.d2_act, hbdry12, hbdry13, map_add, map_sub, map_sub,
        ← D.act1_mul, hcomm, map_add]
    abel
  · have hM13 : D.M F₁₃ = 0 := cellularPairing_torus_mass_zero D g₁ g₃ P₁ P₃ F₁₃ hbdry13
    unfold cellularPairing
    dsimp only [P₂₃, F₁₂₃]
    rw [map_add, D.A_log_equiv, hM13, map_add, D.w_ker_equiv, D.L_mul]
    ring

end CellularTorusPairing

end GeneralRing

end Paper13
