/-
  Paper18.FredholmControlAndClosedness

  Self-contained abstract functional-analytic and cohomological backbone of Paper 18:
  1. Elementary finite-rank perturbation Fredholm alternative over any field `K`
     (no Fredholm determinants or non-Archimedean spectral theorem needed).
  2. Invariant closed subspace inheritance (`Z = Z³_stab(W₄, K)` inherits bijectivity
     of `I - U` from ambient injectivity plus a finite-rank perturbation of `U|_Z`).
  3. Exact ordinary-control specialization isomorphism `H^q(D)^{U=1} ≃ H^q(Q)^{U=1}`
     from contractibility of `I - U` on the kernel complex and finite-dimensionality
     of the scalar cohomology groups.
  4. Automatic closedness and stabilizer equivariance of the unique ambient solution `Φ_∞`.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

namespace Paper18

section ElementaryFredholm

/-- **Elementary Finite-Rank Perturbation Fredholm Alternative:**
    Let `T, F : E →ₗ[K] E` over a field `K`. Suppose `F` has finite-dimensional range
    and `S := I - (T - F)` is bijective on `E`. Then `I - T` is surjective whenever
    it is injective (hence bijective). -/
theorem fredholm_finite_rank_perturbation_bijective
    {K : Type*} [Field K]
    {E : Type*} [AddCommGroup E] [Module K E]
    (T F : E →ₗ[K] E)
    (hF : FiniteDimensional K (LinearMap.range F))
    (hS : Function.Bijective ((LinearMap.id : E →ₗ[K] E) - (T - F)))
    (hinj : Function.Injective ((LinearMap.id : E →ₗ[K] E) - T)) :
    Function.Bijective ((LinearMap.id : E →ₗ[K] E) - T) := by
  refine ⟨hinj, ?_⟩
  let S : E →ₗ[K] E := (LinearMap.id : E →ₗ[K] E) - (T - F)
  let SinvEquiv : E ≃ₗ[K] E := LinearEquiv.ofBijective S hS
  let Sinv : E →ₗ[K] E := SinvEquiv.symm.toLinearMap
  let G : E →ₗ[K] E := Sinv ∘ₗ F
  let W : Submodule K E := LinearMap.range G
  have : Module.Finite K (LinearMap.range F) := hF
  have : Module.Finite K (LinearMap.range G) := by
    change Module.Finite K (LinearMap.range (Sinv ∘ₗ F))
    rw [LinearMap.range_comp]
    exact Module.Finite.map (LinearMap.range F) Sinv
  have hW_fin : FiniteDimensional K W := inferInstance
  -- Key factoring identity: I - T = S ∘ (I - G)
  have hfac : ∀ x : E, ((LinearMap.id : E →ₗ[K] E) - T) x =
      S (((LinearMap.id : E →ₗ[K] E) - G) x) := by
    intro x
    have hGx : S (G x) = F x := by
      simp only [G, Sinv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      exact SinvEquiv.apply_symm_apply (F x)
    calc
      ((LinearMap.id : E →ₗ[K] E) - T) x = x - T x := rfl
      _ = (x - (T x - F x)) - F x := by abel
      _ = S x - S (G x) := by rw [hGx]; rfl
      _ = S (x - G x) := by rw [← map_sub]
      _ = S (((LinearMap.id : E →ₗ[K] E) - G) x) := rfl
  -- Restrict (I - G) to an endomorphism L_W of the finite-dimensional space W
  have hW_inv : ∀ w ∈ W, ((LinearMap.id : E →ₗ[K] E) - G) w ∈ W := by
    intro w hw
    show w - G w ∈ W
    exact W.sub_mem hw ⟨w, rfl⟩
  let L_W : W →ₗ[K] W := ((LinearMap.id : E →ₗ[K] E) - G).restrict hW_inv
  have hLW_inj : Function.Injective L_W := by
    intro w₁ w₂ hw
    apply Subtype.ext
    have h1 : ((LinearMap.id : E →ₗ[K] E) - G) w₁.1 =
        ((LinearMap.id : E →ₗ[K] E) - G) w₂.1 := congrArg Subtype.val hw
    have h2 : ((LinearMap.id : E →ₗ[K] E) - T) w₁.1 =
        ((LinearMap.id : E →ₗ[K] E) - T) w₂.1 := by
      rw [hfac w₁.1, hfac w₂.1, h1]
    exact hinj h2
  have hLW_surj : Function.Surjective L_W :=
    LinearMap.injective_iff_surjective.1 hLW_inj
  -- Surjectivity of I - T on all of E
  intro b
  let z : E := Sinv b
  have hGz : G z ∈ W := ⟨z, rfl⟩
  rcases hLW_surj ⟨G z, hGz⟩ with ⟨w, hw⟩
  have hw_eq : ((LinearMap.id : E →ₗ[K] E) - G) w.1 = G z := congrArg Subtype.val hw
  refine ⟨z + w.1, ?_⟩
  rw [hfac (z + w.1), map_add, hw_eq]
  have hzw : ((LinearMap.id : E →ₗ[K] E) - G) z + G z = z := by
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    abel
  rw [hzw]
  exact SinvEquiv.apply_symm_apply b

/-- **Invariant Subspace Inheritance:**
    If `I - U` is injective on `V` and `U` preserves `Z ≤ V`, and `U|_Z` admits a
    finite-rank perturbation `F` with `I - (U|_Z - F)` bijective, then `I - U|_Z` is bijective. -/
theorem invariant_subspace_bijective_of_perturbation
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (U : V →ₗ[K] V) (Z : Submodule K V)
    (hZ : ∀ z ∈ Z, U z ∈ Z)
    (hinj : Function.Injective ((LinearMap.id : V →ₗ[K] V) - U))
    (F : Z →ₗ[K] Z) (hF : FiniteDimensional K (LinearMap.range F))
    (hS : Function.Bijective ((LinearMap.id : Z →ₗ[K] Z) - (U.restrict hZ - F))) :
    Function.Bijective ((LinearMap.id : Z →ₗ[K] Z) - U.restrict hZ) := by
  apply fredholm_finite_rank_perturbation_bijective (U.restrict hZ) F hF hS
  intro z₁ z₂ hz
  apply Subtype.ext
  apply hinj
  have hv := congrArg Subtype.val hz
  simpa only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.restrict_apply,
    Submodule.coe_sub] using hv

end ElementaryFredholm

section OrdinaryControl

/-- **Abstract Ordinary-Control Specialization Isomorphism:**
    Suppose we have a 5-term exact piece of a cohomology long exact sequence
    `Q_prev -- δ₀ --> K_H -- i --> D_H -- sp --> Q_H -- δ₁ --> K_H'`
    equivariant for operators `U_Qp, U_K, U_D, U_Q, U_Kp`. If `Q_prev` and `Q_H` are
    finite-dimensional, `I - U_K` is bijective on `K_H`, and `I - U_Kp` is injective on `K_H'`,
    then `sp` restricts to a bijection `{x : D_H // U_D x = x} ≃ {y : Q_H // U_Q y = y}`. -/
theorem ordinary_control_fixed_isomorphism
    {K : Type*} [Field K]
    {Q_prev K_H D_H Q_H K_Hp : Type*}
    [AddCommGroup Q_prev] [Module K Q_prev] [FiniteDimensional K Q_prev]
    [AddCommGroup K_H] [Module K K_H]
    [AddCommGroup D_H] [Module K D_H]
    [AddCommGroup Q_H] [Module K Q_H] [FiniteDimensional K Q_H]
    [AddCommGroup K_Hp] [Module K K_Hp]
    (δ₀ : Q_prev →ₗ[K] K_H) (i : K_H →ₗ[K] D_H)
    (sp : D_H →ₗ[K] Q_H) (δ₁ : Q_H →ₗ[K] K_Hp)
    (h_exact₁ : LinearMap.ker i = LinearMap.range δ₀)
    (h_exact₂ : LinearMap.ker sp = LinearMap.range i)
    (h_exact₃ : LinearMap.ker δ₁ = LinearMap.range sp)
    (U_Qp : Q_prev →ₗ[K] Q_prev) (U_K : K_H →ₗ[K] K_H)
    (U_D : D_H →ₗ[K] D_H) (U_Q : Q_H →ₗ[K] Q_H) (U_Kp : K_Hp →ₗ[K] K_Hp)
    (h_comm_δ₀ : ∀ q, U_K (δ₀ q) = δ₀ (U_Qp q))
    (h_comm_i : ∀ k, U_D (i k) = i (U_K k))
    (h_comm_sp : ∀ x, U_Q (sp x) = sp (U_D x))
    (h_comm_δ₁ : ∀ y, U_Kp (δ₁ y) = δ₁ (U_Q y))
    (hUK_bij : Function.Bijective ((LinearMap.id : K_H →ₗ[K] K_H) - U_K))
    (hUKp_inj : Function.Injective ((LinearMap.id : K_Hp →ₗ[K] K_Hp) - U_Kp)) :
    (∀ x₁ x₂ : D_H, U_D x₁ = x₁ → U_D x₂ = x₂ → sp x₁ = sp x₂ → x₁ = x₂) ∧
    (∀ y : Q_H, U_Q y = y → ∃ x : D_H, U_D x = x ∧ sp x = y) := by
  -- Finite-dimensional invariant subspace W₀ = ker i = range δ₀ inside K_H
  let W₀ : Submodule K K_H := LinearMap.range δ₀
  have hW₀_fin : FiniteDimensional K W₀ := Module.Finite.range δ₀
  have hW₀_inv : ∀ w ∈ W₀, ((LinearMap.id : K_H →ₗ[K] K_H) - U_K) w ∈ W₀ := by
    rintro w ⟨q, rfl⟩
    refine ⟨q - U_Qp q, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, h_comm_δ₀]
  let L₀ : W₀ →ₗ[K] W₀ := ((LinearMap.id : K_H →ₗ[K] K_H) - U_K).restrict hW₀_inv
  have hL₀_inj : Function.Injective L₀ := by
    intro w₁ w₂ hw
    apply Subtype.ext
    exact hUK_bij.1 (congrArg Subtype.val hw)
  have hL₀_surj : Function.Surjective L₀ :=
    LinearMap.injective_iff_surjective.1 hL₀_inj
  -- Part 1: injectivity of sp on U_D = 1
  have h_inj : ∀ x₁ x₂ : D_H, U_D x₁ = x₁ → U_D x₂ = x₂ → sp x₁ = sp x₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ hsp
    have hdx : ((LinearMap.id : D_H →ₗ[K] D_H) - U_D) (x₁ - x₂) = 0 := by
      simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hx₁, hx₂, sub_self]
    have hker : x₁ - x₂ ∈ LinearMap.ker sp := by
      simp [LinearMap.mem_ker, map_sub, hsp]
    rw [h_exact₂] at hker
    rcases hker with ⟨k, hk⟩
    have hi_zero : i (((LinearMap.id : K_H →ₗ[K] K_H) - U_K) k) = 0 := by
      calc
        i (((LinearMap.id : K_H →ₗ[K] K_H) - U_K) k) = i k - i (U_K k) := by
          simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
        _ = (x₁ - x₂) - U_D (x₁ - x₂) := by rw [← h_comm_i, hk]
        _ = ((LinearMap.id : D_H →ₗ[K] D_H) - U_D) (x₁ - x₂) := rfl
        _ = 0 := hdx
    have hk_in : ((LinearMap.id : K_H →ₗ[K] K_H) - U_K) k ∈ W₀ := by
      have : ((LinearMap.id : K_H →ₗ[K] K_H) - U_K) k ∈ LinearMap.ker i := hi_zero
      rwa [h_exact₁] at this
    rcases hL₀_surj ⟨((LinearMap.id : K_H →ₗ[K] K_H) - U_K) k, hk_in⟩ with ⟨w, hw⟩
    have hw_eq : ((LinearMap.id : K_H →ₗ[K] K_H) - U_K) w.1 =
        ((LinearMap.id : K_H →ₗ[K] K_H) - U_K) k := congrArg Subtype.val hw
    have hk_eq : k = w.1 := (hUK_bij.1 hw_eq).symm
    have hmem_ker : k ∈ LinearMap.ker i := by
      rw [h_exact₁, hk_eq]
      exact w.2
    have hdiff : x₁ - x₂ = 0 := by rw [← hk]; exact hmem_ker
    exact sub_eq_zero.mp hdiff
  -- Part 2: surjectivity of sp onto U_Q = 1
  have h_surj : ∀ y : Q_H, U_Q y = y → ∃ x : D_H, U_D x = x ∧ sp x = y := by
    intro y hy
    have hδy : ((LinearMap.id : K_Hp →ₗ[K] K_Hp) - U_Kp) (δ₁ y) = 0 := by
      simp only [LinearMap.sub_apply, LinearMap.id_apply, h_comm_δ₁, hy, sub_self]
    have hδ_zero : δ₁ y = 0 := by
      apply hUKp_inj
      simpa [map_zero] using hδy
    have hy_in : y ∈ LinearMap.ker δ₁ := hδ_zero
    rw [h_exact₃] at hy_in
    rcases hy_in with ⟨x₀, hx₀⟩
    have hsp_rem : sp (((LinearMap.id : D_H →ₗ[K] D_H) - U_D) x₀) = 0 := by
      calc
        sp (((LinearMap.id : D_H →ₗ[K] D_H) - U_D) x₀) = sp x₀ - sp (U_D x₀) := by
          simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
        _ = y - U_Q y := by rw [← h_comm_sp, hx₀]
        _ = 0 := by rw [hy, sub_self]
    have hrem_in : ((LinearMap.id : D_H →ₗ[K] D_H) - U_D) x₀ ∈ LinearMap.ker sp := hsp_rem
    rw [h_exact₂] at hrem_in
    rcases hrem_in with ⟨k₀, hk₀⟩
    rcases hUK_bij.2 k₀ with ⟨k, hk⟩
    refine ⟨x₀ - i k, ?_, ?_⟩
    · have h1 : ((LinearMap.id : D_H →ₗ[K] D_H) - U_D) (x₀ - i k) = 0 := by
        calc
          ((LinearMap.id : D_H →ₗ[K] D_H) - U_D) (x₀ - i k) =
              ((LinearMap.id : D_H →ₗ[K] D_H) - U_D) x₀ -
              ((LinearMap.id : D_H →ₗ[K] D_H) - U_D) (i k) :=
            map_sub ((LinearMap.id : D_H →ₗ[K] D_H) - U_D) x₀ (i k)
          _ = i k₀ - i (((LinearMap.id : K_H →ₗ[K] K_H) - U_K) k) := by
            rw [← hk₀]
            congr 1
            simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, h_comm_i]
          _ = i k₀ - i k₀ := by rw [hk]
          _ = 0 := sub_self _
      exact sub_eq_zero.mp h1 |>.symm
    · have h_ik_zero : sp (i k) = 0 := by
        have hk_mem : i k ∈ LinearMap.range i := ⟨k, rfl⟩
        rw [← h_exact₂] at hk_mem
        exact hk_mem
      rw [map_sub, hx₀, h_ik_zero, sub_zero]
  exact ⟨h_inj, h_surj⟩

end OrdinaryControl

section AutomaticClosedness

/-- **Automatic Closedness & Stabilizer Equivariance Theorem:**
    Let `U : V →ₗ[K] V` be an operator preserving a closed submodule `Z ≤ V` (representing
    stabilizer-equivariant cocycles) and a kernel submodule `Ker := ker mass` (mass-zero cochains),
    so `U` preserves `Z ⊓ Ker`. Suppose:
    1. `I - U` is injective on `Ker` (the ambient Schur inverse theorem),
    2. `I - U` is surjective on `Z ⊓ Ker` (from the restricted Fredholm theorem),
    3. There exists an equivariant cocycle `Ψ ∈ Z` with `mass Ψ = Φ₀` and `mass (U Ψ) = Φ₀`.
    Then the unique ambient fixed lift `Φ ∈ V` with `mass Φ = Φ₀` and `U Φ = Φ`
    lies inside `Z` (i.e. is automatically closed and stabilizer-equivariant). -/
theorem automatic_closedness_and_equivariance
    {K : Type*} [Field K]
    {V Q : Type*} [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]
    (U : V →ₗ[K] V) (Z : Submodule K V) (mass : V →ₗ[K] Q)
    (hZ_inv : ∀ z ∈ Z, U z ∈ Z)
    (h_inj_K : ∀ w ∈ LinearMap.ker mass, ((LinearMap.id : V →ₗ[K] V) - U) w = 0 → w = 0)
    (h_surj_ZK : ∀ b ∈ Z ⊓ LinearMap.ker mass,
      ∃ z ∈ Z ⊓ LinearMap.ker mass, ((LinearMap.id : V →ₗ[K] V) - U) z = b)
    (Ψ : V) (hΨ_Z : Ψ ∈ Z) (Φ₀ : Q)
    (hmass_Ψ : mass Ψ = Φ₀) (hmass_UΨ : mass (U Ψ) = Φ₀)
    (Φ : V) (hmass_Φ : mass Φ = Φ₀) (hU_Φ : U Φ = Φ) :
    Φ ∈ Z := by
  let b := ((LinearMap.id : V →ₗ[K] V) - U) Ψ
  have hb_Z : b ∈ Z := Z.sub_mem hΨ_Z (hZ_inv Ψ hΨ_Z)
  have hb_K : b ∈ LinearMap.ker mass := by
    simp only [LinearMap.mem_ker, b, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      hmass_Ψ, hmass_UΨ, sub_self]
  rcases h_surj_ZK b ⟨hb_Z, hb_K⟩ with ⟨z, hz_mem, hz_eq⟩
  let Ψ_tilde := Ψ - z
  have hdiff_mem : Ψ_tilde - Φ ∈ LinearMap.ker mass := by
    simp only [LinearMap.mem_ker, Ψ_tilde, map_sub, hmass_Ψ, hmass_Φ]
    have hzK : mass z = 0 := hz_mem.2
    rw [hzK]
    abel
  have hdiff_fixed : ((LinearMap.id : V →ₗ[K] V) - U) (Ψ_tilde - Φ) = 0 := by
    have hΨt : ((LinearMap.id : V →ₗ[K] V) - U) Ψ_tilde = 0 := by
      calc
        ((LinearMap.id : V →ₗ[K] V) - U) (Ψ - z) =
            ((LinearMap.id : V →ₗ[K] V) - U) Ψ - ((LinearMap.id : V →ₗ[K] V) - U) z :=
          map_sub ((LinearMap.id : V →ₗ[K] V) - U) Ψ z
        _ = b - b := by rw [hz_eq]
        _ = 0 := sub_self b
    have hΦ_eq : ((LinearMap.id : V →ₗ[K] V) - U) Φ = 0 := by
      simp only [LinearMap.sub_apply, LinearMap.id_apply, hU_Φ, sub_self]
    rw [map_sub, hΨt, hΦ_eq, sub_zero]
  have h_eq : Ψ_tilde = Φ := sub_eq_zero.mp (h_inj_K (Ψ_tilde - Φ) hdiff_mem hdiff_fixed)
  rw [← h_eq]
  exact Z.sub_mem hΨ_Z hz_mem.1

end AutomaticClosedness

end Paper18
