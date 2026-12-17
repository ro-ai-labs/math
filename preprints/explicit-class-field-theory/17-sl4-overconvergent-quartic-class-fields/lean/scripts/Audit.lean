import Lean
import Paper17

open Lean

/-- Strict axiom, inventory, 100% public-definition pinning, and 100% typed signature-stability
    audit across all declarations in `Paper17`.
    Run via `scripts/run_audit.sh` (which executes both `lake build` and
    `lake env lean scripts/Audit.lean` under `set -euo pipefail`, and prints the definitive
    `AUDIT PASS` banner ONLY after both Lean processes exit with status 0).
    Fails elaboration with a nonzero exit code if:
    - any signature-stability or public-definition pinning `example` fails,
    - any expected theorem is missing or is not a theorem,
    - any public helper definition in `Paper17` drifts from its pinned body or lies outside
      the exact 29 pinned definitions plus the exact 7-entry compiler-auxiliary allowlist, or
    - any declaration in the imported `Paper17` modules introduces a local axiom or depends on
      `sorryAx`, `Lean.ofReduceBool`, or any axiom outside `{propext, Classical.choice, Quot.sound}`. -/
def expectedTheorems : List Name := [
  -- TorusRegularization3 (34)
  `Paper17.regTorus3_coboundary_invariance,
  `Paper17.regTorus3_w_coboundary_shift,
  `Paper17.cellular_w_coboundary_shift,
  `Paper17.equivariant_cocycle_regularization,
  `Paper17.regTorus3_self12,
  `Paper17.regTorus3_self23,
  `Paper17.regTorus3_self13,
  `Paper17.regTorus3_swap12,
  `Paper17.regTorus3_swap23,
  `Paper17.regTorus3_swap13,
  `Paper17.regTorus3_cycle,
  `Paper17.Torus3Data.I_add1,
  `Paper17.Torus3Data.I_add2,
  `Paper17.Torus3Data.I_add3,
  `Paper17.Torus3Data.I_zero1,
  `Paper17.Torus3Data.I_zero2,
  `Paper17.Torus3Data.I_zero3,
  `Paper17.Torus3Data.I_neg1,
  `Paper17.Torus3Data.I_neg2,
  `Paper17.Torus3Data.I_neg3,
  `Paper17.Torus3Data.I_nsmul1,
  `Paper17.Torus3Data.I_nsmul2,
  `Paper17.Torus3Data.I_nsmul3,
  `Paper17.Torus3Data.I_zsmul1,
  `Paper17.Torus3Data.I_zsmul2,
  `Paper17.Torus3Data.I_zsmul3,
  `Paper17.Torus3Data.I_doubling_diagnostic,
  `Paper17.Torus3Data.I_self12,
  `Paper17.Torus3Data.I_self23,
  `Paper17.Torus3Data.I_self13,
  `Paper17.Torus3Data.I_swap12,
  `Paper17.Torus3Data.I_swap23,
  `Paper17.Torus3Data.I_basis_change_det,
  `Paper17.Torus3Data.I_matrix_det,
  -- QuarticFrobeniusAndSynthesis (15)
  `Paper17.frob4_inversion_identity,
  `Paper17.frob4_inv_right_on_ker_trace,
  `Paper17.frob4_one_sub_ker,
  `Paper17.frob4_trace_one_sub_zero,
  `Paper17.trace_free_quadratic_cert,
  `Paper17.palin8_expansion_identity,
  `Paper17.palin8_root_of_quartic,
  `Paper17.cert_D16448_unit_and_poly,
  `Paper17.cert_D99584_unit_and_poly,
  `Paper17.cert_D80672_unit_and_poly,
  `Paper17.cert_D50432_unit_and_poly,
  `Paper17.cert_D16448_iu_and_poly,
  `Paper17.cert_D99584_iu_and_poly,
  `Paper17.cert_D80672_iu_and_poly,
  `Paper17.cert_D50432_iu_and_poly,
  -- MiracleLevelAndTaylorBasis (11)
  `Paper17.one_inGamma112,
  `Paper17.inGamma112_mul_and_g10,
  `Paper17.epsChar_mul,
  `Paper17.kTilde_mod2_and_det,
  `Paper17.hecke_decomp_preserves_mod2,
  `Paper17.hecke_decomp_exists_unique,
  `Paper17.taylorBasis_det_and_inv,
  `Paper17.taylor_basis_embedding,
  `Paper17.miracle_level_indices,
  `Paper17.four_benchmark_quartics_local_data,
  `Paper17.hasQuadFactorMod3_pos_controls,
  -- EquivariantDenominatorReduction (9)
  `Paper17.left_coset_norm_sum,
  `Paper17.left_coset_term_expand,
  `Paper17.left_coset_bijection_sum,
  `Paper17.group_average_equivariant,
  `Paper17.boundary_correction_preserves_bdy_and_equiv,
  `Paper17.denom_reduction_nine_to_three,
  `Paper17.moment_contraction_threshold,
  `Paper17.signed_orientation_norm_boundary_reduction,
  `Paper17.kTilde_mul_gamma_D3_conj_cols_div3,
  -- QuarticSignatureObstruction (7)
  `Paper17.quartic_signature_dichotomy,
  `Paper17.s4_artin_decomposition,
  `Paper17.voronoi_A4_D4_gram_invariants,
  `Paper17.voronoi_minimal_vectors_norm_two,
  `Paper17.voronoi_A4_D4_sum_of_squares,
  `Paper17.voronoi_A4_complete_minimal,
  `Paper17.voronoi_D4_complete_minimal
]

def expectedPublicDefs : List Name := [
  `Paper17.regTorus3,
  `Paper17.Torus3Data.I,
  `Paper17.frob4Trace,
  `Paper17.frob4InvNum,
  `Paper17.palin8Eval,
  `Paper17.InGamma112,
  `Paper17.epsChar,
  `Paper17.kTilde,
  `Paper17.InGamma0dbl3,
  `Paper17.taylorBasis,
  `Paper17.companion4,
  `Paper17.mulMat4,
  `Paper17.taylorMulMat4,
  `Paper17.quarticEvalMod3,
  `Paper17.hasQuadFactorMod3,
  `Paper17.diagD3,
  `Paper17.conjD3KTildeMul,
  `Paper17.quarticVanishingOrder,
  `Paper17.dirichletUnitRank,
  `Paper17.s4ClassSizes,
  `Paper17.s4CharTriv,
  `Paper17.s4CharPerm4,
  `Paper17.s4CharStd3,
  `Paper17.s4Inner24,
  `Paper17.Q_A4,
  `Paper17.Q_D4,
  `Paper17.quadForm4,
  `Paper17.a4MinVecs,
  `Paper17.d4MinVecs
]

def allowedAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

/-! 100% Public-definition pinning (29/29 public definitions + `Torus3Data` structure fields)
    and 100% typed statement-stability guards covering ALL 76 advertised Paper 17 theorems. -/
section SignatureStability

-- === 100% Public Mathematical Definition Pinning (29/29 + Torus3Data) ===
example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w : G → G → R) (L : G →+ R) (u₁ u₂ u₃ : G) :
    Paper17.regTorus3 A w L u₁ u₂ u₃ =
      A u₁ u₂ u₃ - L u₁ * w u₂ u₃ + L u₂ * w u₁ u₃ - L u₃ * w u₁ u₂ := rfl

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ u₂ u₃ : G) :
    D.I u₁ u₂ u₃ = Paper17.regTorus3 D.A D.w D.L u₁ u₂ u₃ := rfl

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (A_add1 : ∀ x y u₂ u₃, A (x + y) u₂ u₃ = A x u₂ u₃ + A y u₂ u₃)
    (A_add2 : ∀ u₁ x y u₃, A u₁ (x + y) u₃ = A u₁ x u₃ + A u₁ y u₃)
    (A_add3 : ∀ u₁ u₂ x y, A u₁ u₂ (x + y) = A u₁ u₂ x + A u₁ u₂ y)
    (A_self12 : ∀ u v, A u u v = 0)
    (A_self23 : ∀ u v, A u v v = 0)
    (A_swap12 : ∀ x y z, A y x z = -A x y z)
    (A_swap23 : ∀ x y z, A x z y = -A x y z)
    (w_add1 : ∀ x y z, w (x + y) z = w x z + w y z)
    (w_add2 : ∀ x y z, w x (y + z) = w x y + w x z)
    (w_self : ∀ u, w u u = 0)
    (w_skew : ∀ x y, w y x = -w x y) : Paper17.Torus3Data G R :=
  { A, w, L, A_add1, A_add2, A_add3, A_self12, A_self23, A_swap12, A_swap23,
    w_add1, w_add2, w_self, w_skew }

example {R : Type*} [CommRing R] (σ : R →+ R) (w : R) :
    Paper17.frob4Trace σ w = w + σ w + σ (σ w) + σ (σ (σ w)) := rfl

example {R : Type*} [CommRing R] (σ : R →+ R) (w : R) :
    Paper17.frob4InvNum σ w = 3 * w + 2 * σ w + σ (σ w) := rfl

example {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ s Y : R) :
    Paper17.palin8Eval c₀ c₁ c₂ c₃ s Y =
      let a₀ := s ^ 4
      let a₁ := c₃ * s ^ 3
      let a₂ := 4 * s ^ 4 + c₂ * s ^ 2
      let a₃ := 3 * c₃ * s ^ 3 + c₁ * s
      let a₄ := 6 * s ^ 4 + 2 * c₂ * s ^ 2 + c₀
      a₀ * Y ^ 8 + a₁ * Y ^ 7 + a₂ * Y ^ 6 + a₃ * Y ^ 5 + a₄ * Y ^ 4 +
      a₃ * Y ^ 3 + a₂ * Y ^ 2 + a₁ * Y + a₀ := rfl

example (g : Matrix (Fin 4) (Fin 4) ℤ) :
    Paper17.InGamma112 g =
      (g 0 0 % 2 = 1 ∧ g 0 1 % 2 = 0 ∧ g 0 2 % 2 = 0 ∧ g 0 3 % 2 = 0 ∧
       g 1 1 % 2 = 1 ∧ g 1 2 % 2 = 0 ∧ g 1 3 % 2 = 0) := rfl

example (g : Matrix (Fin 4) (Fin 4) ℤ) :
    Paper17.epsChar g = (if g 1 0 % 2 = 0 then 1 else -1) := rfl

example (a b c : ℤ) :
    Paper17.kTilde a b c = !![1, 0, 0, 0; 6 * a, 3, 0, 0; 6 * b, 0, 3, 0; 6 * c, 0, 0, 3] := rfl

example (g : Matrix (Fin 4) (Fin 4) ℤ) :
    Paper17.InGamma0dbl3 g =
      (g 0 0 % 3 ≠ 0 ∧ g 1 0 % 3 = 0 ∧ g 2 0 % 3 = 0 ∧ g 3 0 % 3 = 0) := rfl

example {R : Type*} [CommRing R] (r : R) :
    Paper17.taylorBasis r =
      !![1, -r, r ^ 2, -(r ^ 3);
         0, 1, -(2 * r), 3 * r ^ 2;
         0, 0, 1, -(3 * r);
         0, 0, 0, 1] := rfl

example {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ : R) :
    Paper17.companion4 b₁ b₂ b₃ b₄ =
      !![0, 0, 0, -b₄;
         1, 0, 0, -b₃;
         0, 1, 0, -b₂;
         0, 0, 1, -b₁] := rfl

example {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ : R) :
    Paper17.mulMat4 b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ =
      let C := Paper17.companion4 b₁ b₂ b₃ b₄
      u₀ • (1 : Matrix (Fin 4) (Fin 4) R) + u₁ • C + u₂ • (C * C) + u₃ • (C * C * C) := rfl

example {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃ : R) :
    Paper17.taylorMulMat4 b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃ =
      Paper17.taylorBasis (-r) * Paper17.mulMat4 b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ *
        Paper17.taylorBasis r := rfl

example (b₁ b₂ b₃ b₄ x : ZMod 3) :
    Paper17.quarticEvalMod3 b₁ b₂ b₃ b₄ x =
      x ^ 4 + b₁ * x ^ 3 + b₂ * x ^ 2 + b₃ * x + b₄ := rfl

example (b₁ b₂ b₃ b₄ : ZMod 3) :
    Paper17.hasQuadFactorMod3 b₁ b₂ b₃ b₄ =
      ((List.finRange 3).any fun a =>
       (List.finRange 3).any fun b =>
       (List.finRange 3).any fun c =>
       (List.finRange 3).any fun d =>
         let aa : ZMod 3 := a.val; let bb : ZMod 3 := b.val
         let cc : ZMod 3 := c.val; let dd : ZMod 3 := d.val
         decide (aa + cc = b₁ ∧ bb + aa * cc + dd = b₂ ∧
                 aa * dd + bb * cc = b₃ ∧ bb * dd = b₄)) := rfl

example : Paper17.diagD3 = !![1, 0, 0, 0; 0, 3, 0, 0; 0, 0, 3, 0; 0, 0, 0, 3] := rfl

example (a b c : ℤ) (g : Matrix (Fin 4) (Fin 4) ℤ) :
    Paper17.conjD3KTildeMul a b c g =
      !![g 0 0, 3 * g 0 1, 3 * g 0 2, 3 * g 0 3;
         2 * a * g 0 0 + g 1 0, 6 * a * g 0 1 + 3 * g 1 1, 6 * a * g 0 2 + 3 * g 1 2, 6 * a * g 0 3 + 3 * g 1 3;
         2 * b * g 0 0 + g 2 0, 6 * b * g 0 1 + 3 * g 2 1, 6 * b * g 0 2 + 3 * g 2 2, 6 * b * g 0 3 + 3 * g 2 3;
         2 * c * g 0 0 + g 3 0, 6 * c * g 0 1 + 3 * g 3 1, 6 * c * g 0 2 + 3 * g 3 2, 6 * c * g 0 3 + 3 * g 3 3] := rfl

example (r₂ : ℕ) : Paper17.quarticVanishingOrder r₂ = r₂ + 1 := rfl
example (r₁ r₂ : ℕ) : Paper17.dirichletUnitRank r₁ r₂ = r₁ + r₂ - 1 := rfl

example : Paper17.s4ClassSizes 0 = 1 ∧ Paper17.s4ClassSizes 1 = 6 ∧
    Paper17.s4ClassSizes 2 = 3 ∧ Paper17.s4ClassSizes 3 = 8 ∧
    Paper17.s4ClassSizes 4 = 6 := ⟨rfl, rfl, rfl, rfl, rfl⟩

example (c : Fin 5) : Paper17.s4CharTriv c = 1 := rfl

example : Paper17.s4CharPerm4 0 = 4 ∧ Paper17.s4CharPerm4 1 = 2 ∧
    Paper17.s4CharPerm4 2 = 0 ∧ Paper17.s4CharPerm4 3 = 1 ∧
    Paper17.s4CharPerm4 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

example (c : Fin 5) : Paper17.s4CharStd3 c = Paper17.s4CharPerm4 c - Paper17.s4CharTriv c := rfl

example (χ₁ χ₂ : Fin 5 → ℤ) :
    Paper17.s4Inner24 χ₁ χ₂ = ∑ c : Fin 5, Paper17.s4ClassSizes c * χ₁ c * χ₂ c := rfl

example : Paper17.Q_A4 = !![2, 1, 1, 1; 1, 2, 1, 1; 1, 1, 2, 1; 1, 1, 1, 2] := rfl
example : Paper17.Q_D4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := rfl

example (Q : Matrix (Fin 4) (Fin 4) ℤ) (v : Fin 4 → ℤ) :
    Paper17.quadForm4 Q v = ∑ i : Fin 4, ∑ j : Fin 4, v i * Q i j * v j := rfl

example : Paper17.a4MinVecs =
    [ ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
      ![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 0, -1],
      ![0, 1, -1, 0], ![0, 1, 0, -1], ![0, 0, 1, -1] ] := rfl

example : Paper17.d4MinVecs =
    [ ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
      ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1],
      ![1, 1, 1, 0], ![1, 1, 0, 1], ![0, 1, 1, 1],
      ![1, 1, 1, 1], ![1, 2, 1, 1] ] := rfl

-- === TorusRegularization3 (34/34) ===
example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w h : G → G → R) (L : G →+ R) (c : R) (u₁ u₂ u₃ : G) :
    Paper17.regTorus3
      (fun x y z => A x y z + c * (L x * h y z - L y * h x z + L z * h x y))
      (fun x y => w x y + c * h x y) L u₁ u₂ u₃ = Paper17.regTorus3 A w L u₁ u₂ u₃ :=
  Paper17.regTorus3_coboundary_invariance A w h L c u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w dh : G → G → R) (L : G →+ R)
    (hdh : ∀ x y : G, dh x y = 0) (u₁ u₂ u₃ : G) :
    Paper17.regTorus3 A (fun x y => w x y + dh x y) L u₁ u₂ u₃ =
      Paper17.regTorus3 A w L u₁ u₂ u₃ :=
  Paper17.regTorus3_w_coboundary_shift A w dh L hdh u₁ u₂ u₃

example {R : Type*} [CommRing R]
    {E C₃ C₂ C₁ : Type*} [AddCommGroup E] [AddCommGroup C₃]
    [AddCommGroup C₂] [AddCommGroup C₁]
    (act1 : E → C₁ → C₁) (bdy2 : C₂ →+ C₁)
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
    A T - L g₁ * w F₂₃ + L g₂ * w F₁₃ - L g₃ * w F₁₂ :=
  Paper17.cellular_w_coboundary_shift act1 bdy2 A w h L hh_inv T g₁ g₂ g₃ F₂₃ F₁₃ F₁₂ P₁ P₂ P₃ hF₂₃ hF₁₃ hF₁₂

example {R : Type*} [CommRing R]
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
      A T - B (bdy T) = A T - L g₁ * w F₂₃ + L g₂ * w F₁₃ - L g₃ * w F₁₂) :=
  Paper17.equivariant_cocycle_regularization act3 act2 bdy4 bdy hbdy34 hbdy_eq A B w L hA_closed hA hB

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ u v, A u u v = 0) (hw : ∀ u, w u u = 0) (u v : G) :
    Paper17.regTorus3 A w L u u v = 0 := Paper17.regTorus3_self12 A w L hA hw u v

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ u v, A u v v = 0) (hw : ∀ v, w v v = 0) (u v : G) :
    Paper17.regTorus3 A w L u v v = 0 := Paper17.regTorus3_self23 A w L hA hw u v

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ u v, A u v u = 0) (hw_self : ∀ u, w u u = 0)
    (hw_skew : ∀ x y, w y x = -w x y) (u v : G) :
    Paper17.regTorus3 A w L u v u = 0 := Paper17.regTorus3_self13 A w L hA hw_self hw_skew u v

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ x y z, A y x z = -A x y z) (hw : ∀ x y, w y x = -w x y) (u₁ u₂ u₃ : G) :
    Paper17.regTorus3 A w L u₂ u₁ u₃ = -Paper17.regTorus3 A w L u₁ u₂ u₃ :=
  Paper17.regTorus3_swap12 A w L hA hw u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ x y z, A x z y = -A x y z) (hw : ∀ x y, w y x = -w x y) (u₁ u₂ u₃ : G) :
    Paper17.regTorus3 A w L u₁ u₃ u₂ = -Paper17.regTorus3 A w L u₁ u₂ u₃ :=
  Paper17.regTorus3_swap23 A w L hA hw u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA : ∀ x y z, A z y x = -A x y z) (hw : ∀ x y, w y x = -w x y) (u₁ u₂ u₃ : G) :
    Paper17.regTorus3 A w L u₃ u₂ u₁ = -Paper17.regTorus3 A w L u₁ u₂ u₃ :=
  Paper17.regTorus3_swap13 A w L hA hw u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (A : G → G → G → R) (w : G → G → R) (L : G →+ R)
    (hA12 : ∀ x y z, A y x z = -A x y z) (hA23 : ∀ x y z, A x z y = -A x y z)
    (hw : ∀ x y, w y x = -w x y) (u₁ u₂ u₃ : G) :
    Paper17.regTorus3 A w L u₂ u₃ u₁ = Paper17.regTorus3 A w L u₁ u₂ u₃ :=
  Paper17.regTorus3_cycle A w L hA12 hA23 hw u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (x y u₂ u₃ : G) :
    D.I (x + y) u₂ u₃ = D.I x u₂ u₃ + D.I y u₂ u₃ := D.I_add1 x y u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ x y u₃ : G) :
    D.I u₁ (x + y) u₃ = D.I u₁ x u₃ + D.I u₁ y u₃ := D.I_add2 u₁ x y u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ u₂ x y : G) :
    D.I u₁ u₂ (x + y) = D.I u₁ u₂ x + D.I u₁ u₂ y := D.I_add3 u₁ u₂ x y

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₂ u₃ : G) : D.I 0 u₂ u₃ = 0 := D.I_zero1 u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ u₃ : G) : D.I u₁ 0 u₃ = 0 := D.I_zero2 u₁ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ u₂ : G) : D.I u₁ u₂ 0 = 0 := D.I_zero3 u₁ u₂

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ u₂ u₃ : G) : D.I (-u₁) u₂ u₃ = -D.I u₁ u₂ u₃ := D.I_neg1 u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ u₂ u₃ : G) : D.I u₁ (-u₂) u₃ = -D.I u₁ u₂ u₃ := D.I_neg2 u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ u₂ u₃ : G) : D.I u₁ u₂ (-u₃) = -D.I u₁ u₂ u₃ := D.I_neg3 u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (n : ℕ) (u₁ u₂ u₃ : G) :
    D.I (n • u₁) u₂ u₃ = (n : R) * D.I u₁ u₂ u₃ := D.I_nsmul1 n u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (n : ℕ) (u₁ u₂ u₃ : G) :
    D.I u₁ (n • u₂) u₃ = (n : R) * D.I u₁ u₂ u₃ := D.I_nsmul2 n u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (n : ℕ) (u₁ u₂ u₃ : G) :
    D.I u₁ u₂ (n • u₃) = (n : R) * D.I u₁ u₂ u₃ := D.I_nsmul3 n u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (k : ℤ) (u₁ u₂ u₃ : G) :
    D.I (k • u₁) u₂ u₃ = (k : R) * D.I u₁ u₂ u₃ := D.I_zsmul1 k u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (k : ℤ) (u₁ u₂ u₃ : G) :
    D.I u₁ (k • u₂) u₃ = (k : R) * D.I u₁ u₂ u₃ := D.I_zsmul2 k u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (k : ℤ) (u₁ u₂ u₃ : G) :
    D.I u₁ u₂ (k • u₃) = (k : R) * D.I u₁ u₂ u₃ := D.I_zsmul3 k u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ u₂ u₃ : G) :
    D.I ((2 : ℤ) • u₁) u₂ u₃ - 2 * D.I u₁ u₂ u₃ = 0 := D.I_doubling_diagnostic u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u v : G) : D.I u u v = 0 := D.I_self12 u v

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u v : G) : D.I u v v = 0 := D.I_self23 u v

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u v : G) : D.I u v u = 0 := D.I_self13 u v

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ u₂ u₃ : G) : D.I u₂ u₁ u₃ = -D.I u₁ u₂ u₃ := D.I_swap12 u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (u₁ u₂ u₃ : G) : D.I u₁ u₃ u₂ = -D.I u₁ u₂ u₃ := D.I_swap23 u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℤ) (u₁ u₂ u₃ : G) :
    D.I (a₁ • u₁ + a₂ • u₂ + a₃ • u₃)
        (b₁ • u₁ + b₂ • u₂ + b₃ • u₃)
        (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) =
      ((a₁ * (b₂ * c₃ - b₃ * c₂)
        - a₂ * (b₁ * c₃ - b₃ * c₁)
        + a₃ * (b₁ * c₂ - b₂ * c₁) : ℤ) : R) * D.I u₁ u₂ u₃ :=
  D.I_basis_change_det a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ u₁ u₂ u₃

example {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    (D : Paper17.Torus3Data G R) (M : Matrix (Fin 3) (Fin 3) ℤ) (u₁ u₂ u₃ : G) :
    D.I (M 0 0 • u₁ + M 0 1 • u₂ + M 0 2 • u₃)
        (M 1 0 • u₁ + M 1 1 • u₂ + M 1 2 • u₃)
        (M 2 0 • u₁ + M 2 1 • u₂ + M 2 2 • u₃) =
      (M.det : R) * D.I u₁ u₂ u₃ := D.I_matrix_det M u₁ u₂ u₃

-- === QuarticFrobeniusAndSynthesis (15/15) ===
example {R : Type*} [CommRing R] (σ : R →+ R) (w : R) :
    Paper17.frob4InvNum σ w - σ (Paper17.frob4InvNum σ w) = 4 * w - Paper17.frob4Trace σ w :=
  Paper17.frob4_inversion_identity σ w

example {R : Type*} [CommRing R] (σ : R →+ R)
    (inv4 : R) (h4 : inv4 * 4 = 1) (w : R) (htr : Paper17.frob4Trace σ w = 0)
    (hσ_smul : ∀ x, σ (inv4 * x) = inv4 * σ x) :
    let z := inv4 * Paper17.frob4InvNum σ w
    z - σ z = w := Paper17.frob4_inv_right_on_ker_trace σ inv4 h4 w htr hσ_smul

example {R : Type*} [CommRing R] (σ : R →+ R) (z₁ z₂ : R) :
    z₁ - σ z₁ = z₂ - σ z₂ ↔ σ (z₁ - z₂) = z₁ - z₂ := Paper17.frob4_one_sub_ker σ z₁ z₂

example {R : Type*} [CommRing R] (σ : R →+ R)
    (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) (z : R) :
    Paper17.frob4Trace σ (z - σ z) = 0 := Paper17.frob4_trace_one_sub_zero σ hσ4 z

example {R : Type*} [CommRing R] (a b lam lam_inv s : R)
    (hab : a * b = 1) (hlam : lam * lam_inv = 1) :
    let X := s ^ 2 * lam; let Y := lam_inv
    let t := X * a + Y * b; let u := s * lam * a
    X * Y = s ^ 2 ∧ u * (lam_inv * b) = s ∧ s * u ^ 2 - t * u + s = 0 :=
  Paper17.trace_free_quadratic_cert a b lam lam_inv s hab hlam

example {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ s Y : R) :
    Paper17.palin8Eval c₀ c₁ c₂ c₃ s Y =
      (s * (Y ^ 2 + 1)) ^ 4 + c₃ * Y * (s * (Y ^ 2 + 1)) ^ 3 +
      c₂ * Y ^ 2 * (s * (Y ^ 2 + 1)) ^ 2 + c₁ * Y ^ 3 * (s * (Y ^ 2 + 1)) + c₀ * Y ^ 4 :=
  Paper17.palin8_expansion_identity c₀ c₁ c₂ c₃ s Y

example {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ s t Y : R)
    (hquad : s * (Y ^ 2 + 1) = t * Y)
    (hp4 : t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀ = 0) :
    Paper17.palin8Eval c₀ c₁ c₂ c₃ s Y = 0 :=
  Paper17.palin8_root_of_quartic c₀ c₁ c₂ c₃ s t Y hquad hp4

example (Y : ℤ) :
    let A := Paper17.mulMat4 (-2) (-6) 0 2 1 1 (-1) 0
    let B := Paper17.mulMat4 (-2) (-6) 0 2 1 (-1) 0 0
    let T := Paper17.mulMat4 (-2) (-6) 0 2 (-2) 10 5 (-2)
    ((A * A + B * B) * T = (6 : ℤ) • (A * A - B * B) ∧
     T * T * T * T + (-4 : ℤ) • (T * T * T) + (-32 : ℤ) • (T * T) +
       (144 : ℤ) • T + (-44 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧
    Paper17.palin8Eval (-44) 144 (-32) (-4) 3 Y =
      81 * Y ^ 8 - 108 * Y ^ 7 + 36 * Y ^ 6 + 108 * Y ^ 5 - 134 * Y ^ 4 +
      108 * Y ^ 3 + 36 * Y ^ 2 - 108 * Y + 81 :=
  Paper17.cert_D16448_unit_and_poly Y

example (Y : ℤ) :
    let A := Paper17.mulMat4 (-2) (-8) 0 4 (-6) (-9) (-1) 1
    let B := Paper17.mulMat4 (-2) (-8) 0 4 0 1 0 0
    let T := Paper17.mulMat4 (-2) (-8) 0 4 0 8 2 (-1)
    ((A * A + B * B) * T = (6 : ℤ) • (A * A - B * B) ∧
     T * T * T * T + (0 : ℤ) • (T * T * T) + (-32 : ℤ) • (T * T) +
       (-32 : ℤ) • T + (64 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧
    Paper17.palin8Eval 64 (-32) (-32) 0 3 Y =
      81 * Y ^ 8 + 36 * Y ^ 6 - 96 * Y ^ 5 - 26 * Y ^ 4 -
      96 * Y ^ 3 + 36 * Y ^ 2 + 81 :=
  Paper17.cert_D99584_unit_and_poly Y

example (Y : ℤ) :
    let A := Paper17.mulMat4 0 (-9) (-8) 2 (-6) 7 2 (-1)
    let B := Paper17.mulMat4 0 (-9) (-8) 2 (-4) 0 0 0
    let T := Paper17.mulMat4 0 (-9) (-8) 2 2 (-6) (-2) 1
    ((A * A + B * B) * T = (6 : ℤ) • (A * A - B * B) ∧
     T * T * T * T + (4 : ℤ) • (T * T * T) + (-23 : ℤ) • (T * T) +
       (-60 : ℤ) • T + (52 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧
    Paper17.palin8Eval 52 (-60) (-23) 4 3 Y =
      81 * Y ^ 8 + 108 * Y ^ 7 + 117 * Y ^ 6 + 144 * Y ^ 5 + 124 * Y ^ 4 +
      144 * Y ^ 3 + 117 * Y ^ 2 + 108 * Y + 81 :=
  Paper17.cert_D80672_unit_and_poly Y

example (Y : ℤ) :
    let A := Paper17.mulMat4 0 (-10) (-12) (-1) (-3) (-7) (-2) 1
    let B := Paper17.mulMat4 0 (-10) (-12) (-1) (-8) (-9) (-1) 1
    let T := Paper17.mulMat4 0 (-10) (-12) (-1) (-5) (-2) 1 0
    ((A * A + B * B) * T = (6 : ℤ) • (A * A - B * B) ∧
     T * T * T * T + (0 : ℤ) • (T * T * T) + (-20 : ℤ) • (T * T) +
       (16 : ℤ) • T + (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧
    Paper17.palin8Eval 4 16 (-20) 0 3 Y =
      81 * Y ^ 8 + 144 * Y ^ 6 + 48 * Y ^ 5 + 130 * Y ^ 4 +
      48 * Y ^ 3 + 144 * Y ^ 2 + 81 :=
  Paper17.cert_D50432_unit_and_poly Y

example (Y : ℤ) :
    let A := Paper17.mulMat4 (-2) (-6) 0 2 1 1 (-1) 0
    let B := Paper17.mulMat4 (-2) (-6) 0 2 1 (-1) 0 0
    let T := Paper17.mulMat4 (-2) (-6) 0 2 (-2) (-4) 1 0
    ((A * A + B * B) * T = (-12 : ℤ) • (A * B) ∧
     T * T * T * T + (0 : ℤ) • (T * T * T) + (-32 : ℤ) • (T * T) +
       (-40 : ℤ) • T + (100 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧
    Paper17.palin8Eval 100 (-40) (-32) 0 3 Y =
      81 * Y ^ 8 + 36 * Y ^ 6 - 120 * Y ^ 5 + 10 * Y ^ 4 -
      120 * Y ^ 3 + 36 * Y ^ 2 + 81 :=
  Paper17.cert_D16448_iu_and_poly Y

example (Y : ℤ) :
    let A := Paper17.mulMat4 (-2) (-8) 0 4 (-6) (-9) (-1) 1
    let B := Paper17.mulMat4 (-2) (-8) 0 4 0 1 0 0
    let T := Paper17.mulMat4 (-2) (-8) 0 4 2 (-2) 0 0
    ((A * A + B * B) * T = (-12 : ℤ) • (A * B) ∧
     T * T * T * T + (-4 : ℤ) • (T * T * T) + (-32 : ℤ) • (T * T) +
       (144 : ℤ) • T + (-80 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧
    Paper17.palin8Eval (-80) 144 (-32) (-4) 3 Y =
      81 * Y ^ 8 - 108 * Y ^ 7 + 36 * Y ^ 6 + 108 * Y ^ 5 - 170 * Y ^ 4 +
      108 * Y ^ 3 + 36 * Y ^ 2 - 108 * Y + 81 :=
  Paper17.cert_D99584_iu_and_poly Y

example (Y : ℤ) :
    let A := Paper17.mulMat4 0 (-9) (-8) 2 (-6) 7 2 (-1)
    let B := Paper17.mulMat4 0 (-9) (-8) 2 (-4) 0 0 0
    let T := Paper17.mulMat4 0 (-9) (-8) 2 (-6) 0 1 0
    ((A * A + B * B) * T = (-12 : ℤ) • (A * B) ∧
     T * T * T * T + (6 : ℤ) • (T * T * T) + (-23 : ℤ) • (T * T) +
       (-160 : ℤ) • T + (-128 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧
    Paper17.palin8Eval (-128) (-160) (-23) 6 3 Y =
      81 * Y ^ 8 + 162 * Y ^ 7 + 117 * Y ^ 6 + 6 * Y ^ 5 - 56 * Y ^ 4 +
      6 * Y ^ 3 + 117 * Y ^ 2 + 162 * Y + 81 :=
  Paper17.cert_D80672_iu_and_poly Y

example (Y : ℤ) :
    let A := Paper17.mulMat4 0 (-10) (-12) (-1) (-3) (-7) (-2) 1
    let B := Paper17.mulMat4 0 (-10) (-12) (-1) (-8) (-9) (-1) 1
    let T := Paper17.mulMat4 0 (-10) (-12) (-1) (-5) (-16) (-3) 2
    ((A * A + B * B) * T = (-12 : ℤ) • (A * B) ∧
     T * T * T * T + (8 : ℤ) • (T * T * T) + (-20 : ℤ) • (T * T) +
       (-288 : ℤ) • T + (-572 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧
    Paper17.palin8Eval (-572) (-288) (-20) 8 3 Y =
      81 * Y ^ 8 + 216 * Y ^ 7 + 144 * Y ^ 6 - 216 * Y ^ 5 - 446 * Y ^ 4 -
      216 * Y ^ 3 + 144 * Y ^ 2 + 216 * Y + 81 :=
  Paper17.cert_D50432_iu_and_poly Y

-- === MiracleLevelAndTaylorBasis (11/11) ===
example : Paper17.InGamma112 (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    Paper17.epsChar (1 : Matrix (Fin 4) (Fin 4) ℤ) = 1 :=
  Paper17.one_inGamma112

example (g h : Matrix (Fin 4) (Fin 4) ℤ)
    (hg : Paper17.InGamma112 g) (hh : Paper17.InGamma112 h) :
    Paper17.InGamma112 (g * h) ∧ (g * h) 1 0 % 2 = (g 1 0 + h 1 0) % 2 :=
  Paper17.inGamma112_mul_and_g10 g h hg hh

example (g h : Matrix (Fin 4) (Fin 4) ℤ)
    (hg : Paper17.InGamma112 g) (hh : Paper17.InGamma112 h) :
    Paper17.epsChar (g * h) = Paper17.epsChar g * Paper17.epsChar h :=
  Paper17.epsChar_mul g h hg hh

example (a b c : ℤ) :
    (∀ i j : Fin 4, Paper17.kTilde a b c i j % 2 = (1 : Matrix (Fin 4) (Fin 4) ℤ) i j % 2) ∧
    (Paper17.kTilde a b c).det = 27 :=
  Paper17.kTilde_mod2_and_det a b c

example (g g' : Matrix (Fin 4) (Fin 4) ℤ) (a b c a' b' c' : ℤ)
    (heq : g * Paper17.kTilde a b c = Paper17.kTilde a' b' c' * g') :
    (∀ i j : Fin 4, g' i j % 2 = g i j % 2) ∧
    (Paper17.InGamma112 g → Paper17.InGamma112 g' ∧ Paper17.epsChar g' = Paper17.epsChar g) :=
  Paper17.hecke_decomp_preserves_mod2 g g' a b c a' b' c' heq

example (g : Matrix (Fin 4) (Fin 4) ℤ) (hg : Paper17.InGamma0dbl3 g) (a b c : ℤ) :
    ∃ a' b' c' : ℤ, ∃ g' : Matrix (Fin 4) (Fin 4) ℤ,
      (0 ≤ a' ∧ a' < 3) ∧ (0 ≤ b' ∧ b' < 3) ∧ (0 ≤ c' ∧ c' < 3) ∧
      Paper17.InGamma0dbl3 g' ∧
      g * Paper17.kTilde a b c = Paper17.kTilde a' b' c' * g' ∧
      (∀ a'' b'' c'' : ℤ, ∀ g'' : Matrix (Fin 4) (Fin 4) ℤ,
        (0 ≤ a'' ∧ a'' < 3) → (0 ≤ b'' ∧ b'' < 3) → (0 ≤ c'' ∧ c'' < 3) →
        Paper17.InGamma0dbl3 g'' →
        g * Paper17.kTilde a b c = Paper17.kTilde a'' b'' c'' * g'' →
        a'' = a' ∧ b'' = b' ∧ c'' = c' ∧ g'' = g') :=
  Paper17.hecke_decomp_exists_unique g hg a b c

example {R : Type*} [CommRing R] (r : R) :
    (Paper17.taylorBasis r).det = 1 ∧
    Paper17.taylorBasis (-r) * Paper17.taylorBasis r = 1 ∧
    Paper17.taylorBasis r * Paper17.taylorBasis (-r) = 1 :=
  Paper17.taylorBasis_det_and_inv r

example (b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃ : ℤ)
    (hf0 : (r ^ 4 + b₁ * r ^ 3 + b₂ * r ^ 2 + b₃ * r + b₄) % 2 = 0)
    (hf1 : (4 * r ^ 3 + 3 * b₁ * r ^ 2 + 2 * b₂ * r + b₃) % 2 = 0)
    (hu0 : (u₀ + u₁ * r + u₂ * r ^ 2 + u₃ * r ^ 3) % 2 = 1) :
    Paper17.InGamma112 (Paper17.taylorMulMat4 b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃) ∧
    (Paper17.taylorMulMat4 b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃) 1 0 % 2 =
      (u₁ + 2 * u₂ * r + 3 * u₃ * r ^ 2) % 2 :=
  Paper17.taylor_basis_embedding b₁ b₂ b₃ b₄ r u₀ u₁ u₂ u₃ hf0 hf1 hu0

example :
    ((2 ^ 4 - 1 : ℕ) = 15) ∧ ((2 ^ 3 - 1 : ℕ) = 7) ∧ (15 * 7 = 105) ∧
    ((3 ^ 4 - 1 : ℕ) / 2 = 40) ∧ (105 * 40 = 4200) :=
  Paper17.miracle_level_indices

example :
    ((0 ^ 4 + (-2) * 0 ^ 3 + (-6) * 0 ^ 2 + 0 * 0 + 2 : ℤ) % 2 = 0 ∧
     (4 * 0 ^ 3 + 3 * (-2) * 0 ^ 2 + 2 * (-6) * 0 + 0 : ℤ) % 2 = 0 ∧
     (∀ x : ZMod 3, Paper17.quarticEvalMod3 (-2) (-6) 0 2 x ≠ 0) ∧
     Paper17.hasQuadFactorMod3 (-2) (-6) 0 2 = false) ∧
    ((0 ^ 4 + (-2) * 0 ^ 3 + (-8) * 0 ^ 2 + 0 * 0 + 4 : ℤ) % 2 = 0 ∧
     (4 * 0 ^ 3 + 3 * (-2) * 0 ^ 2 + 2 * (-8) * 0 + 0 : ℤ) % 2 = 0 ∧
     (∀ x : ZMod 3, Paper17.quarticEvalMod3 (-2) (-8) 0 4 x ≠ 0) ∧
     Paper17.hasQuadFactorMod3 (-2) (-8) 0 4 = false) ∧
    ((0 ^ 4 + 0 * 0 ^ 3 + (-9) * 0 ^ 2 + (-8) * 0 + 2 : ℤ) % 2 = 0 ∧
     (4 * 0 ^ 3 + 3 * 0 * 0 ^ 2 + 2 * (-9) * 0 + (-8) : ℤ) % 2 = 0 ∧
     (∀ x : ZMod 3, Paper17.quarticEvalMod3 0 (-9) (-8) 2 x ≠ 0) ∧
     Paper17.hasQuadFactorMod3 0 (-9) (-8) 2 = false) ∧
    ((1 ^ 4 + 0 * 1 ^ 3 + (-10) * 1 ^ 2 + (-12) * 1 + (-1) : ℤ) % 2 = 0 ∧
     (4 * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * (-10) * 1 + (-12) : ℤ) % 2 = 0 ∧
     (∀ x : ZMod 3, Paper17.quarticEvalMod3 0 (-10) (-12) (-1) x ≠ 0) ∧
     Paper17.hasQuadFactorMod3 0 (-10) (-12) (-1) = false) :=
  Paper17.four_benchmark_quartics_local_data

example :
    ((∀ x : ZMod 3, Paper17.quarticEvalMod3 0 2 0 1 x ≠ 0) ∧ Paper17.hasQuadFactorMod3 0 2 0 1 = true) ∧
    ((∀ x : ZMod 3, Paper17.quarticEvalMod3 2 2 1 1 x ≠ 0) ∧ Paper17.hasQuadFactorMod3 2 2 1 1 = true) ∧
    ((∀ x : ZMod 3, Paper17.quarticEvalMod3 1 0 1 2 x ≠ 0) ∧ Paper17.hasQuadFactorMod3 1 0 1 2 = true) :=
  Paper17.hasQuadFactorMod3_pos_controls

-- === EquivariantDenominatorReduction (9/9) ===
example {H : Type*} [Group H] {M : Type*} [AddCommGroup M] [Module (ZMod 3) M]
    (act : H → M →ₗ[ZMod 3] M) (sc : H → ℤ) (hsc_sq : ∀ g, sc g * sc g = 1)
    (σ : H) (T : Finset H) (x C : M)
    (hC_eq : ∀ g : H, act g C = (sc g : ZMod 3) • C)
    (h_norm : act 1 x + act σ x + act (σ * σ) x = C) :
    ∑ g ∈ T, ((sc g : ZMod 3) • act g (act 1 x + act σ x + act (σ * σ) x)) =
      (T.card : ZMod 3) • C :=
  Paper17.left_coset_norm_sum act sc hsc_sq σ T x C hC_eq h_norm

example {H : Type*} [Group H] {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (act : H → M →ₗ[R] M) (hact_one : ∀ m, act 1 m = m)
    (hact_mul : ∀ g h m, act (g * h) m = act g (act h m))
    (sc : H → R) (hsc_mul : ∀ g h, sc (g * h) = sc g * sc h)
    (σ : H) (hsc_sig : sc σ = 1) (g : H) (x : M) :
    sc g • act g (act 1 x + act σ x + act (σ * σ) x) =
      sc g • act g x + sc (g * σ) • act (g * σ) x + sc (g * (σ * σ)) • act (g * (σ * σ)) x :=
  Paper17.left_coset_term_expand act hact_one hact_mul sc hsc_mul σ hsc_sig g x

example {H : Type*} [Group H] [Fintype H]
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (act : H → M →ₗ[R] M) (hact_one : ∀ m, act 1 m = m)
    (hact_mul : ∀ g h m, act (g * h) m = act g (act h m))
    (sc : H → R) (hsc_mul : ∀ g h, sc (g * h) = sc g * sc h)
    (σ : H) (hsc_sig : sc σ = 1)
    (T : Finset H) (e : (T × Fin 3) ≃ H)
    (he : ∀ (t : T) (k : Fin 3), e (t, k) = t.1 * σ ^ (k : ℕ))
    (x : M) :
    ∑ g ∈ T, sc g • act g (act 1 x + act σ x + act (σ * σ) x) =
      ∑ h : H, sc h • act h x :=
  Paper17.left_coset_bijection_sum act hact_one hact_mul sc hsc_mul σ hsc_sig T e he x

example {H : Type*} [Group H] [Fintype H] {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (act : H → M →ₗ[R] M) (hact_mul : ∀ g h m, act (g * h) m = act g (act h m))
    (sc : H → R) (hsc_mul : ∀ g h, sc (g * h) = sc g * sc h) (hsc_sq : ∀ g, sc g * sc g = 1)
    (h₀ : H) (X : M) :
    act h₀ (∑ h : H, sc h • act h X) = sc h₀ • (∑ h : H, sc h • act h X) :=
  Paper17.group_average_equivariant act hact_mul sc hsc_mul hsc_sq h₀ X

example {H : Type*} {R : Type*} [CommRing R]
    {C₄ C₃ C₂ : Type*} [AddCommGroup C₄] [AddCommGroup C₃] [AddCommGroup C₂]
    [Module R C₄] [Module R C₃] [Module R C₂]
    (d4 : C₄ →ₗ[R] C₃) (d3 : C₃ →ₗ[R] C₂) (hd34 : ∀ b : C₄, d3 (d4 b) = 0)
    (act4 : H → C₄ →ₗ[R] C₄) (act3 : H → C₃ →ₗ[R] C₃)
    (hd4_eq : ∀ (h : H) (b : C₄), act3 h (d4 b) = d4 (act4 h b))
    (sc : H → R) (c : R) (F₀ : C₃) (B : C₄)
    (hF₀ : ∀ h : H, act3 h F₀ = sc h • F₀) (hB : ∀ h : H, act4 h B = sc h • B) :
    d3 (F₀ - c • d4 B) = d3 F₀ ∧
    (∀ h : H, act3 h (F₀ - c • d4 B) = sc h • (F₀ - c • d4 B)) :=
  Paper17.boundary_correction_preserves_bdy_and_equiv d4 d3 hd34 act4 act3 hd4_eq sc c F₀ B hF₀ hB

example (u₀ d₀ u₁ d₁ : ℤ)
    (hd₀ : d₀ % 3 ≠ 0) (hd₁ : d₁ % 3 ≠ 0) (hcong : (u₀ * d₁ - u₁ * d₀) % 3 = 0) :
    ∃ w : ℤ, (d₀ * d₁) % 3 ≠ 0 ∧
      ((u₀ : ℚ) / (9 * d₀) - (u₁ : ℚ) / (9 * d₁)) = (w : ℚ) / (3 * (d₀ * d₁)) :=
  Paper17.denom_reduction_nine_to_three u₀ d₀ u₁ d₁ hd₀ hd₁ hcong

example :
    (∀ d : ℕ, 2 ≤ d → 1 ≤ (d : ℤ) - 1) ∧
    ((1 : ℤ) - 2 = -1) ∧ ((2 : ℤ) - 2 = 0) ∧
    (2726 * 3 = 8178) ∧ (2726 * 9 = 24534) :=
  Paper17.moment_contraction_threshold

example {H : Type*} [Group H]
    {C₄ C₃ : Type*} [AddCommGroup C₄] [AddCommGroup C₃]
    [Module (ZMod 3) C₄] [Module (ZMod 3) C₃]
    (d4 : C₄ →ₗ[ZMod 3] C₃)
    (act4 : H → C₄ →ₗ[ZMod 3] C₄) (act3 : H → C₃ →ₗ[ZMod 3] C₃)
    (hd4_eq : ∀ (h : H) (b : C₄), act3 h (d4 b) = d4 (act4 h b))
    (sc : H → ℤ) (hsc_sq : ∀ g, sc g * sc g = 1)
    (σ : H) (T : Finset H) (hT : (T.card : ZMod 3) ≠ 0) (x : C₄) (C : C₃)
    (hC_eq : ∀ g : H, act3 g C = (sc g : ZMod 3) • C)
    (h_norm_bdy : d4 (act4 1 x + act4 σ x + act4 (σ * σ) x) = C) :
    let B := (T.card : ZMod 3)⁻¹ •
      ∑ g ∈ T, ((sc g : ZMod 3) • act4 g (act4 1 x + act4 σ x + act4 (σ * σ) x))
    d4 B = C :=
  Paper17.signed_orientation_norm_boundary_reduction d4 act4 act3 hd4_eq sc hsc_sq σ T hT x C hC_eq h_norm_bdy

example (a b c : ℤ) (g : Matrix (Fin 4) (Fin 4) ℤ) (hg : Paper17.InGamma0dbl3 g) :
    let M := Paper17.conjD3KTildeMul a b c g
    Paper17.diagD3 * M = Paper17.kTilde a b c * g * Paper17.diagD3 ∧
    M 0 0 % 3 ≠ 0 ∧ (∀ i j : Fin 4, j ≠ 0 → M i j % 3 = 0) :=
  Paper17.kTilde_mul_gamma_D3_conj_cols_div3 a b c g hg

-- === QuarticSignatureObstruction (7/7) ===
example (r₁ r₂ : ℕ) (hdeg : r₁ + 2 * r₂ = 4) :
    ((r₁ = 4 ∧ r₂ = 0) ∨ (r₁ = 2 ∧ r₂ = 1) ∨ (r₁ = 0 ∧ r₂ = 2)) ∧
    (Paper17.quarticVanishingOrder r₂ = 1 ↔ (r₁ = 4 ∧ r₂ = 0)) ∧
    (Paper17.dirichletUnitRank r₁ r₂ = 3 ↔ (r₁ = 4 ∧ r₂ = 0)) ∧
    (r₂ ≥ 1 → Paper17.quarticVanishingOrder r₂ ≥ 2 ∧ Paper17.dirichletUnitRank r₁ r₂ ≤ 2) :=
  Paper17.quartic_signature_dichotomy r₁ r₂ hdeg

example :
    (∑ c : Fin 5, Paper17.s4ClassSizes c = 24) ∧
    (∀ c : Fin 5, Paper17.s4CharPerm4 c = Paper17.s4CharTriv c + Paper17.s4CharStd3 c) ∧
    Paper17.s4Inner24 Paper17.s4CharTriv Paper17.s4CharTriv = 24 ∧
    Paper17.s4Inner24 Paper17.s4CharStd3 Paper17.s4CharStd3 = 24 ∧
    Paper17.s4Inner24 Paper17.s4CharTriv Paper17.s4CharStd3 = 0 ∧
    Paper17.s4Inner24 Paper17.s4CharPerm4 Paper17.s4CharPerm4 = 48 :=
  Paper17.s4_artin_decomposition

example :
    Paper17.Q_A4.det = 5 ∧ Paper17.Q_D4.det = 4 ∧
    Paper17.Q_A4.transpose = Paper17.Q_A4 ∧ Paper17.Q_D4.transpose = Paper17.Q_D4 ∧
    (2 : ℤ) > 0 ∧ (2 * 2 - 1 * 1 : ℤ) = 3 ∧
    (2 * (2 * 2 - 1) - 1 * (2 - 1) + 1 * (1 - 2) : ℤ) = 4 ∧
    (2 * 2 - (-1) * (-1) : ℤ) = 3 ∧
    (2 * (2 * 2 - 1) - (-1) * (-2 - 0) : ℤ) = 4 :=
  Paper17.voronoi_A4_D4_gram_invariants

example :
    Paper17.a4MinVecs.length = 10 ∧ Paper17.d4MinVecs.length = 12 ∧
    Paper17.a4MinVecs.all (fun v => decide (Paper17.quadForm4 Paper17.Q_A4 v = 2)) = true ∧
    Paper17.d4MinVecs.all (fun v => decide (Paper17.quadForm4 Paper17.Q_D4 v = 2)) = true :=
  Paper17.voronoi_minimal_vectors_norm_two

example {R : Type*} [CommRing R] (v : Fin 4 → R) :
    (∑ i : Fin 4, ∑ j : Fin 4, v i * (Paper17.Q_A4 i j : R) * v j) =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + (v 0 + v 1 + v 2 + v 3) ^ 2 ∧
    2 * (∑ i : Fin 4, ∑ j : Fin 4, v i * (Paper17.Q_D4 i j : R) * v j) =
      (2 * v 0 - v 1) ^ 2 + (2 * v 2 - v 1) ^ 2 + (2 * v 3 - v 1) ^ 2 + v 1 ^ 2 :=
  Paper17.voronoi_A4_D4_sum_of_squares v

example :
    (∀ v : Fin 4 → ℤ, v ≠ 0 → 2 ≤ Paper17.quadForm4 Paper17.Q_A4 v) ∧
    (∀ v : Fin 4 → ℤ, Paper17.quadForm4 Paper17.Q_A4 v = 2 ↔
      (v ∈ Paper17.a4MinVecs ∨ (-v) ∈ Paper17.a4MinVecs)) ∧
    (Paper17.a4MinVecs ++ Paper17.a4MinVecs.map Neg.neg).Nodup :=
  Paper17.voronoi_A4_complete_minimal

example :
    (∀ v : Fin 4 → ℤ, v ≠ 0 → 2 ≤ Paper17.quadForm4 Paper17.Q_D4 v) ∧
    (∀ v : Fin 4 → ℤ, Paper17.quadForm4 Paper17.Q_D4 v = 2 ↔
      (v ∈ Paper17.d4MinVecs ∨ (-v) ∈ Paper17.d4MinVecs)) ∧
    (Paper17.d4MinVecs ++ Paper17.d4MinVecs.map Neg.neg).Nodup :=
  Paper17.voronoi_D4_complete_minimal

end SignatureStability

def expectedCompilerAuxDefs : List Name := [
  `Paper17.Torus3Data.mk.noConfusion,
  `Paper17.Torus3Data.casesOn,
  `Paper17.Torus3Data.noConfusionType,
  `Paper17.Torus3Data.ctorIdx,
  `Paper17.Torus3Data.recOn,
  `Paper17.Torus3Data.noConfusion,
  `Paper17.s4ClassSizes.match_1
]

#eval show MetaM Unit from do
  let env ← getEnv
  if expectedTheorems.eraseDups.length != expectedTheorems.length then
    throwError "AUDIT FAILURE: duplicate theorem names in expectedTheorems"
  if expectedTheorems.length != 76 then
    throwError "AUDIT FAILURE: expected 76 explicit theorem statements, got {expectedTheorems.length}"
  if expectedPublicDefs.eraseDups.length != expectedPublicDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedPublicDefs"
  if expectedPublicDefs.length != 29 then
    throwError "AUDIT FAILURE: expected 29 public definitions, got {expectedPublicDefs.length}"
  if expectedCompilerAuxDefs.eraseDups.length != expectedCompilerAuxDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedCompilerAuxDefs"
  if expectedCompilerAuxDefs.length != 7 then
    throwError "AUDIT FAILURE: expected 7 compiler auxiliary definitions, got {expectedCompilerAuxDefs.length}"
  let mut checked := 0
  for decl in expectedTheorems do
    unless (env.find? decl).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: declaration {decl} is missing or is not a theorem"
    let axioms ← collectAxioms decl
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError "AUDIT FAILURE: {decl} depends on disallowed axiom {ax}"
    checked := checked + 1
  for dname in expectedPublicDefs do
    unless (env.find? dname).any (fun c => c matches .defnInfo _) do
      throwError "AUDIT FAILURE: public definition {dname} is missing or is not a def"
  for aname in expectedCompilerAuxDefs do
    unless (env.find? aname).any (fun c => c matches .defnInfo _) do
      throwError "AUDIT FAILURE: expected compiler auxiliary {aname} is missing"
  let mut totalThms : Nat := 0
  let mut totalDecls : Nat := 0
  let mut unpinnedDefs : List Name := []
  for (n, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if modName.getRoot == `Paper17 then
      totalDecls := totalDecls + 1
      if let .axiomInfo _ := info then
        throwError "AUDIT FAILURE: unapproved local axiom {n} in {modName}"
      if let .thmInfo _ := info then
        if n.getRoot == `Paper17 then totalThms := totalThms + 1
      if let .defnInfo _ := info then
        if n.getRoot == `Paper17 && !isPrivateName n && !env.isProjectionFn n &&
           !n.isInternal && !expectedPublicDefs.contains n && !expectedCompilerAuxDefs.contains n then
          unpinnedDefs := n :: unpinnedDefs
      let axs ← collectAxioms n
      for ax in axs do
        if !allowedAxioms.contains ax then
          throwError "AUDIT FAILURE: declaration {n} in {modName} uses disallowed axiom {ax}"
  if !unpinnedDefs.isEmpty then
    throwError "AUDIT FAILURE: unpinned public definitions in Paper17: {unpinnedDefs}"
  IO.println s!"AUDIT INVENTORY OK: {checked}/{checked} explicit named theorems, {expectedPublicDefs.length}/{expectedPublicDefs.length} pinned public definitions, {expectedCompilerAuxDefs.length}/{expectedCompilerAuxDefs.length} enumerated compiler auxiliaries ({totalThms} namespace theorems, {totalDecls} imported Paper17 declarations; axioms subset of [propext, Classical.choice, Quot.sound])."
