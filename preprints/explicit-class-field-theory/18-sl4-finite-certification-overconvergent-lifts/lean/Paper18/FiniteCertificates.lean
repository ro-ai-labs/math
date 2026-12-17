/-
  Paper18.FiniteCertificates

  Kernel-checked finite matrix certificates (ZERO `sorry`, ZERO `Lean.ofReduceBool`)
  matching the concrete exported matrices in `results/paper18_certificates.json`:
  1. `M = 5` obstruction pairing certificate `obstructionZsMat = [H(r₁), H(r₂), H(r₃)]`
     (`det ≡ 1 mod 3`), instantiating `Paper18.finite_mod3_lifting_obstruction`.
  2. Three-coordinate degree-1 boundary certificate `J mod 9` (`middleColDiv3Mod3 J` invertible
     mod 3, `det ≡ 2 mod 3`), directly instantiating `Paper18.boundary_improvement_abstract`
     (with `ℤ_[3]`-valued boundary functionals) and deriving the mod-9 span from `obstructionZsMat`.
  3. Archived `10 × 10` Schur-complement SNF certificate mod `729 = 3^6` (`U_tr * S_full * V_tr = D`)
     and `𝔽₃`-invertibility (`U_tr * U_inv ≡ 1`, `V_tr * V_inv ≡ 1 mod 3`), instantiating
     `Paper18.smith_perturbation_stability` conditionally for any external matrix `B ≡ S_full (mod 3^4)`.
  4. Uniform `M = 12` nine-ternary-digit numerical budget minimum in
     `BoundaryImprovementAndTail` (external analytic/regularization bounds supplied in manuscript).
-/
import Mathlib.NumberTheory.Padics.RingHoms
import Paper18.NonArchimedeanSchur
import Paper18.BoundaryImprovementAndTail

namespace Paper18

open Matrix

section Mod3AndBoundaryCertificates

/-- Integer lifting parameter matrix `coords` (`det ≡ 1 mod 3`) including full higher digits `7, 5`. -/
def coordsIntMat : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 7, 7;
     0, 5, 0;
     0, 5, 5]

/-- Mod-3 reduction of `coordsIntMat` for `d=1` kernel vectors at `M = 5`. -/
def coordsMat : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  coordsIntMat.map Int.cast

/-- Verified obstruction pairing matrix `Z_s = [H(r₁), H(r₂), H(r₃)] mod 3` (`i = 1, 2, 3`). -/
def obstructionZsMat : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![0, 0, 2;
     0, 1, 0;
     1, 0, 0]

theorem coordsMat_det_ne_zero : coordsMat.det ≠ 0 := by
  decide

theorem obstructionZsMat_det_eq_one : obstructionZsMat.det = 1 := by
  decide

theorem obstructionZsMat_det_ne_zero : obstructionZsMat.det ≠ 0 := by
  decide

/-- Three-coordinate degree-1 boundary matrix `J = B9[[0, 2, 5]] mod 9` on `(orbit 0 z₃, orbit 0 z₁, orbit 1 z₁)`. -/
def boundaryJMat : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 3, 1;
     0, 3, 1;
     5, 6, 7]

theorem boundaryJMat_middle_col_div3 : ∀ i : Fin 3, (3 : ℤ) ∣ boundaryJMat i 1 := by
  intro i
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

theorem boundaryJMat_reduced_det_eq_two : (middleColDiv3Mod3 boundaryJMat).det = 2 := by
  decide

theorem boundaryJMat_reduced_det_ne_zero : (middleColDiv3Mod3 boundaryJMat).det ≠ 0 := by
  decide

/-- Direct instantiation of `Paper18.boundary_improvement_abstract` on the verified matrix `boundaryJMat`:
    any torsion-free `ℤ`-module `V` satisfying the `9 ∣ A v` spanning hypothesis enjoys
    `3^{k+1} ∣ A v, B v → 3^k ∣ v`, giving `v₃(v) ≥ min (v₃(A v), v₃(B v)) - 1`. -/
theorem boundaryJMat_implies_improvement
    {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (B : V →+ (Fin 3 → ℤ_[3]))
    (x₁ x₂ x₃ : V)
    (hM0 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₁ i - (boundaryJMat i 0 : ℤ_[3])))
    (hM1 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₂ i - (boundaryJMat i 1 : ℤ_[3])))
    (hM2 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₃ i - (boundaryJMat i 2 : ℤ_[3])))
    (hker9 : ∀ v : V, (∃ w : V, A v = (9 : ℤ) • w) →
      ∃ a b c : ℤ, ∃ r : V, v = (3 * a) • x₁ + b • x₂ + c • x₃ + (9 : ℤ) • r) :
    ∀ k : ℕ, ∀ v : V,
      (∃ w : V, A v = ((3 : ℤ) ^ (k + 1)) • w) →
      (∀ i : Fin 3, ((3 : ℤ_[3]) ^ (k + 1)) ∣ B v i) →
      ∃ u : V, v = ((3 : ℤ) ^ k) • u :=
  boundary_improvement_abstract A B x₁ x₂ x₃ boundaryJMat
    hM0 hM1 hM2 boundaryJMat_middle_col_div3 boundaryJMat_reduced_det_ne_zero hker9

/-- **Combined Mod-3 Obstruction + Mod-9 Boundary Improvement Corollary:**
    Automatically derives `hker9` from `obstructionZsMat` via `mod3_obstruction_implies_ker9`
    and applies `boundaryJMat_implies_improvement` with `ℤ_[3]`-valued boundary functional `B`. -/
theorem boundaryJMat_of_obstruction_implies_improvement
    {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (H : V →+ (Fin 3 → ZMod 3)) (B : V →+ (Fin 3 → ℤ_[3]))
    (hHA : ∀ w : V, H (A w) = 0)
    (x₁ x₂ x₃ r₁ r₂ r₃ : V)
    (hx₁ : A x₁ = (3 : ℤ) • r₁)
    (hx₂ : A x₂ = (9 : ℤ) • r₂)
    (hx₃ : A x₃ = (27 : ℤ) • r₃)
    (hO0 : ∀ i : Fin 3, obstructionZsMat i 0 = H r₁ i)
    (hO1 : ∀ i : Fin 3, obstructionZsMat i 1 = H r₂ i)
    (hO2 : ∀ i : Fin 3, obstructionZsMat i 2 = H r₃ i)
    (hker3 : ∀ v : V, (∃ w : V, A v = (3 : ℤ) • w) →
      ∃ a₀ a₁ a₂ : ℤ, ∃ u : V, v = a₀ • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u)
    (hM0 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₁ i - (boundaryJMat i 0 : ℤ_[3])))
    (hM1 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₂ i - (boundaryJMat i 1 : ℤ_[3])))
    (hM2 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₃ i - (boundaryJMat i 2 : ℤ_[3]))) :
    ∀ k : ℕ, ∀ v : V,
      (∃ w : V, A v = ((3 : ℤ) ^ (k + 1)) • w) →
      (∀ i : Fin 3, ((3 : ℤ_[3]) ^ (k + 1)) ∣ B v i) →
      ∃ u : V, v = ((3 : ℤ) ^ k) • u :=
  boundaryJMat_implies_improvement A B x₁ x₂ x₃ hM0 hM1 hM2
    (mod3_obstruction_implies_ker9 A H hHA x₁ x₂ x₃ r₁ r₂ r₃ hx₁ hx₂ hx₃ obstructionZsMat
      hO0 hO1 hO2 obstructionZsMat_det_ne_zero hker3)

/-- Direct instantiation of `Paper18.finite_mod3_lifting_obstruction` on the verified
    `M = 5` obstruction matrix `obstructionZsMat`. -/
theorem obstructionZsMat_implies_lifting_bound
    {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (H : V →+ (Fin 3 → ZMod 3))
    (hHA : ∀ w : V, H (A w) = 0)
    (x₁ x₂ x₃ r₁ r₂ r₃ : V)
    (hx₁ : A x₁ = (3 : ℤ) • r₁)
    (hx₂ : A x₂ = (9 : ℤ) • r₂)
    (hx₃ : A x₃ = (27 : ℤ) • r₃)
    (hM0 : ∀ i : Fin 3, obstructionZsMat i 0 = H r₁ i)
    (hM1 : ∀ i : Fin 3, obstructionZsMat i 1 = H r₂ i)
    (hM2 : ∀ i : Fin 3, obstructionZsMat i 2 = H r₃ i)
    (hker3 : ∀ v : V, (∃ w : V, A v = (3 : ℤ) • w) →
      ∃ a₀ a₁ a₂ : ℤ, ∃ u : V, v = a₀ • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u) :
    ∀ v : V, (∃ w : V, A v = (81 : ℤ) • w) → ∃ v' : V, v = (3 : ℤ) • v' :=
  finite_mod3_lifting_obstruction A H hHA x₁ x₂ x₃ r₁ r₂ r₃ hx₁ hx₂ hx₃ obstructionZsMat
    hM0 hM1 hM2 obstructionZsMat_det_ne_zero hker3

end Mod3AndBoundaryCertificates

section Schur10x10Certificate

/-- Exact `10 × 10` GPU Schur-complement matrix `S_full` reduced modulo `729 = 3^6`. -/
def schurSFullInt : Matrix (Fin 10) (Fin 10) ℤ :=
  !![159, 231, 663, 201, 450, 417, 186, 660, 243,  12;
     423, 136, 508, 524, 159, 696, 609, 612, 234, 108;
     675, 324, 482, 713, 118, 633, 219, 162, 303, 471;
     486,   9, 369, 410, 138,  28, 366, 300, 564,  51;
       0, 306, 702, 180, 176, 115, 502, 276,  63,  96;
     387,  99, 243, 297, 108,  19, 408,  58,  27,  75;
     648, 648, 657,   0, 675, 675, 569, 335, 198, 358;
     603, 531,  36, 162, 162, 594, 513, 425, 508, 720;
     693, 333, 495, 720, 513, 243, 675, 648, 342, 612;
     135, 234, 171, 369, 189,  81,  27, 162, 702, 711]

/-- Exact left unimodular multiplier `U_tr` modulo `729`. -/
def schurUTrInt : Matrix (Fin 10) (Fin 10) ℤ :=
  !![  0,   1,   0,   0,   0,   0,   0,   0,   0,   0;
       0, 405,   1,   0,   0,   0,   0,   0,   0,   0;
       0, 477, 711,   1,   0,   0,   0,   0,   0,   0;
       0,  99, 639,  90,   1,   0,   0,   0,   0,   0;
       0, 225, 549, 198, 387,   1,   0,   0,   0,   0;
       0, 324, 144, 639, 684, 432,   1,   0,   0,   0;
       0, 117, 450, 405, 612, 306, 126,   1,   0,   0;
       1,  12, 414, 189, 531, 312, 150, 138,   0,   0;
     528, 414, 432, 486, 702, 225, 630, 450,   1,   0;
     279, 252, 234, 315, 396, 126, 666, 486, 705,   1]

/-- Exact right unimodular multiplier `V_tr` modulo `729`. -/
def schurVTrInt : Matrix (Fin 10) (Fin 10) ℤ :=
  !![  0,   0,   0,   0,   0,   0,   0, 494,  91, 496;
     595, 640, 307, 565,  88, 547, 294, 540, 648,  98;
       0, 506, 253, 476, 558, 344, 634, 360, 338, 153;
       0,   0, 443, 681, 451,  93,  19, 504, 653, 464;
       0,   0,   0, 254, 517, 446, 143, 459, 523, 416;
       0,   0,   0,   0, 181, 561,   4, 288,  32,  44;
       0,   0,   0,   0,   0, 167, 319, 630,  59, 678;
       0,   0,   0,   0,   0,   0, 329, 666, 139, 598;
       0,   0,   0,   0,   0,   0,   0,   0, 610, 223;
       0,   0,   0,   0,   0,   0,   0,   0,   0, 547]

/-- Explicit `𝔽₃` inverse of `U_tr mod 3`. -/
def schurUTrInvMod3Int : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Explicit `𝔽₃` inverse of `V_tr mod 3`. -/
def schurVTrInvMod3Int : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 1, 1, 2, 0, 0, 0, 0, 0, 0;
     0, 0, 2, 2, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 2, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 2, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 2, 2, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 2, 1, 0;
     2, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 2;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Smith valuation exponents `(0^7, 1, 2, 3)` for the `10 × 10` Schur block. -/
def schurExps : Fin 10 → ℕ
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | _ => 0

lemma schurExps_le_three : ∀ i : Fin 10, schurExps i ≤ 3 := by
  intro i
  fin_cases i <;> simp [schurExps]

/-- Verified `mod 3` left/right invertibility of `U_tr` and `V_tr`. -/
theorem schur_unimodular_mod3 :
    (schurUTrInt.map (Int.cast : ℤ → ZMod 3)) * (schurUTrInvMod3Int.map (Int.cast : ℤ → ZMod 3)) = 1 ∧
    (schurUTrInvMod3Int.map (Int.cast : ℤ → ZMod 3)) * (schurUTrInt.map (Int.cast : ℤ → ZMod 3)) = 1 ∧
    (schurVTrInt.map (Int.cast : ℤ → ZMod 3)) * (schurVTrInvMod3Int.map (Int.cast : ℤ → ZMod 3)) = 1 ∧
    (schurVTrInvMod3Int.map (Int.cast : ℤ → ZMod 3)) * (schurVTrInt.map (Int.cast : ℤ → ZMod 3)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- Verified exact `mod 729 = 3^6` Smith diagonalization `U_tr * S_full * V_tr ≡ diag(1^7, 3, 9, 27)`. -/
theorem schur_smith_eq_mod729 :
    (schurUTrInt.map (Int.cast : ℤ → ZMod 729)) *
      (schurSFullInt.map (Int.cast : ℤ → ZMod 729)) *
      (schurVTrInt.map (Int.cast : ℤ → ZMod 729)) =
    Matrix.diagonal (fun i => ((3 : ℤ) ^ schurExps i : ZMod 729)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma padic_isUnit_of_equiv_one (P : Matrix (Fin 10) (Fin 10) ℤ_[3])
    (hP : P.map (PadicInt.toZModPow 1 (p := 3)) = 1) :
    IsUnit P := by
  have hdiv : ∀ i j : Fin 10, (3 : ℤ_[3]) ∣ (P i j - (if i = j then 1 else 0)) := by
    intro i j
    have hij := congrFun (congrFun hP i) j
    simp only [Matrix.map_apply, Matrix.one_apply] at hij
    have hz : PadicInt.toZModPow 1 (p := 3) (P i j - if i = j then 1 else 0) = 0 := by
      rw [map_sub, hij]
      split_ifs <;> simp
    have hmem : P i j - (if i = j then 1 else 0) ∈ Ideal.span {((3 : ℕ) : ℤ_[3]) ^ 1} := by
      rw [← PadicInt.ker_toZModPow 1, RingHom.mem_ker]
      exact hz
    simpa [pow_one] using Ideal.mem_span_singleton.mp hmem
  exact padicInt_unit_of_equiv_one_mod3 P hdiv

private lemma padic_isUnit_of_zmod3_inv (A B : Matrix (Fin 10) (Fin 10) ℤ)
    (h1 : (A.map (Int.cast : ℤ → ZMod 3)) * (B.map (Int.cast : ℤ → ZMod 3)) = 1)
    (h2 : (B.map (Int.cast : ℤ → ZMod 3)) * (A.map (Int.cast : ℤ → ZMod 3)) = 1) :
    IsUnit (A.map (Int.cast : ℤ → ℤ_[3])) := by
  let Ap : Matrix (Fin 10) (Fin 10) ℤ_[3] := A.map Int.cast
  let Bp : Matrix (Fin 10) (Fin 10) ℤ_[3] := B.map Int.cast
  have hmap_mul : ∀ X Y : Matrix (Fin 10) (Fin 10) ℤ_[3],
      (X * Y).map (PadicInt.toZModPow 1 (p := 3)) =
      X.map (PadicInt.toZModPow 1 (p := 3)) * Y.map (PadicInt.toZModPow 1 (p := 3)) := by
    intro X Y; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hmap_int : ∀ M : Matrix (Fin 10) (Fin 10) ℤ,
      (M.map (Int.cast : ℤ → ℤ_[3])).map (PadicInt.toZModPow 1 (p := 3)) =
      M.map (Int.cast : ℤ → ZMod 3) := by
    intro M; ext i j
    simp only [Matrix.map_apply, map_intCast]
  have hR_unit : IsUnit (Ap * Bp) := by
    apply padic_isUnit_of_equiv_one
    rw [hmap_mul, hmap_int, hmap_int, h1]
  have hL_unit : IsUnit (Bp * Ap) := by
    apply padic_isUnit_of_equiv_one
    rw [hmap_mul, hmap_int, hmap_int, h2]
  rcases hR_unit with ⟨u1, hu1⟩
  rcases hL_unit with ⟨u2, hu2⟩
  let v1 : Matrix (Fin 10) (Fin 10) ℤ_[3] := Bp * (↑u1⁻¹ : Matrix (Fin 10) (Fin 10) ℤ_[3])
  let v2 : Matrix (Fin 10) (Fin 10) ℤ_[3] := (↑u2⁻¹ : Matrix (Fin 10) (Fin 10) ℤ_[3]) * Bp
  have hApv1 : Ap * v1 = 1 := by
    calc
      Ap * v1 = (Ap * Bp) * ↑u1⁻¹ := by simp [v1, Matrix.mul_assoc]
      _ = ↑u1 * ↑u1⁻¹ := by rw [← hu1]
      _ = 1 := Units.mul_inv u1
  have hv2Ap : v2 * Ap = 1 := by
    calc
      v2 * Ap = ↑u2⁻¹ * (Bp * Ap) := by simp [v2, Matrix.mul_assoc]
      _ = ↑u2⁻¹ * ↑u2 := by rw [← hu2]
      _ = 1 := Units.inv_mul u2
  have hv_eq : v2 = v1 := by
    calc
      v2 = v2 * (Ap * v1) := by rw [hApv1, Matrix.mul_one]
      _ = (v2 * Ap) * v1 := (Matrix.mul_assoc v2 Ap v1).symm
      _ = v1 := by rw [hv2Ap, Matrix.one_mul]
  exact ⟨⟨Ap, v1, hApv1, by rw [← hv_eq, hv2Ap]⟩, rfl⟩

theorem schurUTrPadic_isUnit : IsUnit (schurUTrInt.map (Int.cast : ℤ → ℤ_[3])) :=
  padic_isUnit_of_zmod3_inv schurUTrInt schurUTrInvMod3Int
    schur_unimodular_mod3.1 schur_unimodular_mod3.2.1

theorem schurVTrPadic_isUnit : IsUnit (schurVTrInt.map (Int.cast : ℤ → ℤ_[3])) :=
  padic_isUnit_of_zmod3_inv schurVTrInt schurVTrInvMod3Int
    schur_unimodular_mod3.2.2.1 schur_unimodular_mod3.2.2.2

/-- **End-to-End 10×10 Schur Perturbation Stability Certificate:**
    Conditional on `B : Matrix (Fin 10) (Fin 10) ℤ_[3]` satisfying `B ≡ schurSFullInt (mod 3^4 = 81)`
    (which applies to the true infinite-dimensional Schur block `S_∞` conditionally if the archived
    snapshot equals the truncated two-stage Schur reduction of Section 3.1), `B` admits exact unimodular
    Smith equivalence `U' * B * V' = diag(1^7, 3, 9, 27)` over `ℤ_[3]`, giving `v₃(v) ≥ v₃(B v) - 3`. -/
theorem schur_certified_perturbation_stability
    (B : Matrix (Fin 10) (Fin 10) ℤ_[3])
    (hBS : ∀ i j : Fin 10, (3 : ℤ_[3]) ^ (3 + 1) ∣ (B i j - (schurSFullInt i j : ℤ_[3]))) :
    ∃ U' V' : Matrix (Fin 10) (Fin 10) ℤ_[3],
      IsUnit U' ∧ IsUnit V' ∧
      U' * B * V' = Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ schurExps i) := by
  let Up : Matrix (Fin 10) (Fin 10) ℤ_[3] := schurUTrInt.map Int.cast
  let Sp : Matrix (Fin 10) (Fin 10) ℤ_[3] := schurSFullInt.map Int.cast
  let Vp : Matrix (Fin 10) (Fin 10) ℤ_[3] := schurVTrInt.map Int.cast
  let D : Matrix (Fin 10) (Fin 10) ℤ_[3] := Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ schurExps i)
  have hUp : IsUnit Up := schurUTrPadic_isUnit
  have hVp : IsUnit Vp := schurVTrPadic_isUnit
  rcases hUp with ⟨uU, huU⟩
  rcases hVp with ⟨uV, huV⟩
  let Uinv : Matrix (Fin 10) (Fin 10) ℤ_[3] := ↑uU⁻¹
  let Vinv : Matrix (Fin 10) (Fin 10) ℤ_[3] := ↑uV⁻¹
  let S₀ : Matrix (Fin 10) (Fin 10) ℤ_[3] := Uinv * D * Vinv
  have hD₀ : Up * S₀ * Vp = D := by
    calc
      Up * S₀ * Vp = (↑uU * (Uinv * D * Vinv)) * ↑uV := by rw [huU, huV]
      _ = ((↑uU * Uinv) * D) * (Vinv * ↑uV) := by simp only [Matrix.mul_assoc]
      _ = D := by simp [Uinv, Vinv]
  have hUSV_dvd6 : ∀ i j : Fin 10, (3 : ℤ_[3]) ^ 6 ∣ (Up * Sp * Vp - D) i j := by
    have hmap_sub :
        (Up * Sp * Vp - D).map (PadicInt.toZModPow 6 (p := 3)) = 0 := by
      ext i j
      have h729 := congrFun (congrFun schur_smith_eq_mod729 i) j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul,
        Matrix.diagonal_apply, Matrix.zero_apply] at h729 ⊢
      have hcast : ∀ M : Matrix (Fin 10) (Fin 10) ℤ, ∀ r c : Fin 10,
          PadicInt.toZModPow 6 (p := 3) (M r c : ℤ_[3]) = ((M r c : ℤ) : ZMod 729) := by
        intro M r c
        rw [map_intCast]
      have hdiag : PadicInt.toZModPow 6 (p := 3) (D i j) =
          (if i = j then ((3 : ℤ) ^ schurExps i : ZMod 729) else 0) := by
        simp only [D, Matrix.diagonal_apply]
        split_ifs
        · simp [map_pow, map_ofNat]
        · simp
      simp only [Up, Sp, Vp, Matrix.map_apply]
      simp only [hcast]
      rw [hdiag]
      exact sub_eq_zero.mpr h729
    intro i j
    have hij := congrFun (congrFun hmap_sub i) j
    simp only [Matrix.map_apply, Matrix.zero_apply] at hij
    have hmem : (Up * Sp * Vp - D) i j ∈ Ideal.span {((3 : ℕ) : ℤ_[3]) ^ 6} := by
      rw [← PadicInt.ker_toZModPow 6, RingHom.mem_ker]
      exact hij
    simpa using Ideal.mem_span_singleton.mp hmem
  have hUSV_dvd4 : ∀ i j : Fin 10, (3 : ℤ_[3]) ^ 4 ∣ (Up * Sp * Vp - D) i j := fun i j =>
    dvd_trans ⟨(3 : ℤ_[3]) ^ 2, by ring⟩ (hUSV_dvd6 i j)
  have hSpS0_eq : Sp - S₀ = Uinv * (Up * Sp * Vp - D) * Vinv := by
    have h1 : Uinv * (Up * Sp * Vp) * Vinv = Sp := by
      calc
        Uinv * (Up * Sp * Vp) * Vinv
            = Uinv * ((↑uU : Matrix (Fin 10) (Fin 10) ℤ_[3]) * Sp * (↑uV : Matrix (Fin 10) (Fin 10) ℤ_[3])) * Vinv := by
              rw [huU, huV]
        _ = (Uinv * (↑uU : Matrix (Fin 10) (Fin 10) ℤ_[3])) * (Sp * ((↑uV : Matrix (Fin 10) (Fin 10) ℤ_[3]) * Vinv)) := by
              simp only [Matrix.mul_assoc]
        _ = Sp := by simp [Uinv, Vinv]
    refine Eq.symm ?_
    calc
      Uinv * (Up * Sp * Vp - D) * Vinv
          = Uinv * (Up * Sp * Vp) * Vinv - S₀ := by
            simp only [S₀, Matrix.mul_sub, Matrix.sub_mul]
      _ = Sp - S₀ := by rw [h1]
  have hSpS0_dvd4 : ∀ i j : Fin 10, (3 : ℤ_[3]) ^ 4 ∣ (Sp - S₀) i j := by
    intro i j
    rw [hSpS0_eq]
    simp only [Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
    exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hUSV_dvd4 l k) _
  have hBS0 : ∀ i j : Fin 10, (3 : ℤ_[3]) ^ (3 + 1) ∣ (B i j - S₀ i j) := by
    intro i j
    have heq : B i j - S₀ i j = (B i j - Sp i j) + (Sp i j - S₀ i j) := by ring
    rw [heq]
    exact dvd_add (by simpa [Sp] using hBS i j) (hSpS0_dvd4 i j)
  rcases smith_perturbation_stability Up S₀ Vp B schurExps 3 schurExps_le_three
      ⟨uU, huU⟩ ⟨uV, huV⟩ hD₀ hBS0 with ⟨V', hV', hfin⟩
  exact ⟨Up, V', ⟨uU, huU⟩, hV', hfin⟩

/-- **End-to-End Certified Schur Inverse Valuation Bound:**
    For any `10 × 10` matrix `B` over `ℤ_[3]` congruent to `schurSFullInt` modulo `3^4 = 81`,
    solving `B *ᵥ v ≡ 0 (mod 3^(m + 3))` forces `v ≡ 0 (mod 3^m)`. -/
theorem schur_certified_inverse_bound
    (B : Matrix (Fin 10) (Fin 10) ℤ_[3])
    (hBS : ∀ i j : Fin 10, (3 : ℤ_[3]) ^ (3 + 1) ∣ (B i j - (schurSFullInt i j : ℤ_[3])))
    (m : ℕ) (v : Fin 10 → ℤ_[3])
    (hBv : ∀ i : Fin 10, (3 : ℤ_[3]) ^ (m + 3) ∣ (B *ᵥ v) i) :
    ∀ i : Fin 10, (3 : ℤ_[3]) ^ m ∣ v i := by
  rcases schur_certified_perturbation_stability B hBS with ⟨U', V', _, hV', hD⟩
  exact inverse_valuation_of_smith_diag U' B V' schurExps 3 schurExps_le_three hV' hD m v hBv

end Schur10x10Certificate

end Paper18
