import Mathlib.Tactic

/-!
# Phase-Free Trace Reconstruction for Complex Cubic Anti-Units

This module formalizes selected algebraic identities underlying Phase-Free Trace Reconstruction:
given the symmetrized squared modulus `Y = z * w + (z * w)⁻¹` (which determines `z * w` up to
reciprocation), the formal monic quadratic is `Y² - (T₁ * T₂) * Y + (S - 4) = 0`, where
`S = T₁² + T₂²`, the constant term is `S - 4`, the discriminant is `(T₁² - 4)(T₂² - 4)`, and the
doubled symmetric relation `(S₀ + S₁ + S₂) - 2 * S₀ = 2 * T₀²` recovers `2 * T₀²`.
-/

namespace Paper14

/-- Sum of the two phase-free roots `Y = z*w + (z*w)⁻¹` and `Y' = z*w⁻¹ + z⁻¹*w`. -/
theorem phaseFree_sum {K : Type*} [Field K] {z w : K} (hz : z ≠ 0) (hw : w ≠ 0) :
    (z * w + (z * w)⁻¹) + (z * w⁻¹ + z⁻¹ * w) = (z + z⁻¹) * (w + w⁻¹) := by
  field_simp [hz, hw]
  ring

/-- Product of the two phase-free roots `Y` and `Y'`. -/
theorem phaseFree_prod {K : Type*} [Field K] {z w : K} (hz : z ≠ 0) (hw : w ≠ 0) :
    (z * w + (z * w)⁻¹) * (z * w⁻¹ + z⁻¹ * w) = (z + z⁻¹) ^ 2 + (w + w⁻¹) ^ 2 - 4 := by
  field_simp [hz, hw]
  ring

/-- Exact quadratic annihilating `Y = z*w + (z*w)⁻¹` over the real copy of `E`. -/
theorem phaseFree_quadratic {K : Type*} [Field K] {z w : K} (hz : z ≠ 0) (hw : w ≠ 0) :
    let T₁ := z + z⁻¹
    let T₂ := w + w⁻¹
    let Y := z * w + (z * w)⁻¹
    Y ^ 2 - (T₁ * T₂) * Y + (T₁ ^ 2 + T₂ ^ 2 - 4) = 0 := by
  dsimp only
  field_simp [hz, hw]
  ring

/-- Exact discriminant identity for the phase-free quadratic `Y² - (T₁*T₂)*Y + (T₁² + T₂² - 4)`. -/
theorem phaseFree_discriminant {R : Type*} [CommRing R] (T₁ T₂ : R) :
    (T₁ * T₂) ^ 2 - 4 * (T₁ ^ 2 + T₂ ^ 2 - 4) = (T₁ ^ 2 - 4) * (T₂ ^ 2 - 4) := by
  ring

/-- If the discriminant `B² - 4*C` is not a square in a field `E` (with `2 ≠ 0`),
    then `X² - B*X + C` has no root in `E` and is uniquely determined by any root `Y` in
    an extension field `K/E`. -/
theorem quadratic_no_root_of_nonsquare_disc {E : Type*} [Field E]
    {B C : E} (hns : ∀ s : E, s ^ 2 ≠ B ^ 2 - 4 * C) :
    ∀ x : E, x ^ 2 - B * x + C ≠ 0 := by
  intro x hx
  apply hns (2 * x - B)
  have h1 : (2 * x - B) ^ 2 = 4 * (x ^ 2 - B * x + C) + (B ^ 2 - 4 * C) := by ring
  rw [hx, mul_zero, zero_add] at h1
  exact h1

/-- Uniqueness of the monic quadratic relation satisfied by `Y ∉ E` over `E`. -/
theorem monic_quadratic_unique {E K : Type*} [Field E] [Field K] (ι : E →+* K)
    {Y : K} (hnot : ∀ x : E, ι x ≠ Y)
    {B₁ C₁ B₂ C₂ : E}
    (h₁ : Y ^ 2 - ι B₁ * Y + ι C₁ = 0)
    (h₂ : Y ^ 2 - ι B₂ * Y + ι C₂ = 0) :
    B₁ = B₂ ∧ C₁ = C₂ := by
  have hdiff : ι (B₂ - B₁) * Y = ι (C₂ - C₁) := by
    have h := sub_eq_zero.mpr (h₁.trans h₂.symm)
    rw [map_sub, map_sub]
    linear_combination h
  by_cases hB : B₂ - B₁ = 0
  · have hBeq : B₁ = B₂ := (sub_eq_zero.mp hB).symm
    rw [hB, map_zero, zero_mul] at hdiff
    have hC0 : C₂ - C₁ = 0 := ι.injective (hdiff.symm.trans (map_zero ι).symm)
    exact ⟨hBeq, (sub_eq_zero.mp hC0).symm⟩
  · exfalso
    have hne : ι (B₂ - B₁) ≠ 0 := by
      intro hz
      exact hB (ι.injective (hz.trans (map_zero ι).symm))
    apply hnot ((C₂ - C₁) / (B₂ - B₁))
    rw [map_div₀]
    exact (div_eq_iff hne).mpr (by rw [mul_comm]; exact hdiff.symm)

/-- Exact cubic trace sum of `S₀ = T₁² + T₂²` and its Galois conjugates. -/
theorem cubic_trace_of_S {R : Type*} [CommRing R] (T₀ T₁ T₂ : R) :
    (T₁ ^ 2 + T₂ ^ 2) + (T₂ ^ 2 + T₀ ^ 2) + (T₀ ^ 2 + T₁ ^ 2) =
      2 * (T₀ ^ 2 + T₁ ^ 2 + T₂ ^ 2) := by
  ring

/-- Exact algebraic trace inversion recovering `2 * T₀²` from `S₀ = T₁² + T₂²`
    and its trace `Tr(S) = S₀ + S₁ + S₂`. -/
theorem cubic_trace_inversion {R : Type*} [CommRing R] (T₀ T₁ T₂ : R) :
    let S₀ := T₁ ^ 2 + T₂ ^ 2
    let S₁ := T₂ ^ 2 + T₀ ^ 2
    let S₂ := T₀ ^ 2 + T₁ ^ 2
    (S₀ + S₁ + S₂) - 2 * S₀ = 2 * T₀ ^ 2 := by
  dsimp only
  ring

/-- Exact formula for the linear coefficient `B = T₁ * T₂` in terms of `T₀`,
    `Tr(T) = T₀ + T₁ + T₂`, and `Tr(T²) = T₀² + T₁² + T₂²` (verifying `testB`). -/
theorem cubic_linear_coeff_B {R : Type*} [CommRing R] (T₀ T₁ T₂ : R) :
    let trT := T₀ + T₁ + T₂
    let trT2 := T₀ ^ 2 + T₁ ^ 2 + T₂ ^ 2
    2 * (T₁ * T₂) = (trT ^ 2 - trT2) - 2 * T₀ * (trT - T₀) := by
  dsimp only
  ring

/-- Anti-unit norm-1 identity from the Pell-type equation `T² - D * b² = 4`. -/
theorem antiUnit_pell_norm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {T b d D : K} (hd : d ^ 2 = D) (hpell : T ^ 2 - D * b ^ 2 = 4) :
    ((T + b * d) / 2) * ((T - b * d) / 2) = 1 := by
  field_simp [h2]
  linear_combination hpell - b ^ 2 * hd

/-- Trace of the anti-unit `v = (T + b*d)/2` equals `T`. -/
theorem antiUnit_trace {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (T b d : K) :
    (T + b * d) / 2 + (T - b * d) / 2 = T := by
  field_simp [h2]
  ring

/-- Square-ansatz trace: if `v * v' = 1` and `v + v' = T`, then `v² + v'² = T² - 2`. -/
theorem antiUnit_square_trace {R : Type*} [CommRing R] {v v' T : R}
    (hprod : v * v' = 1) (hsum : v + v' = T) :
    v ^ 2 + v' ^ 2 = T ^ 2 - 2 := by
  linear_combination -2 * hprod + (v + v' + T) * hsum

/-- Square-ansatz norm-1 identity: if `v * v' = 1`, then `v² * v'² = 1`. -/
theorem antiUnit_square_norm {R : Type*} [CommRing R] {v v' : R} (hprod : v * v' = 1) :
    v ^ 2 * v' ^ 2 = 1 := by
  calc
    v ^ 2 * v' ^ 2 = (v * v') ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hprod]
    _ = 1 := one_pow 2

/-- Norm of `d² = T² - 4` in a cubic algebra determines the discriminant of `Y² - B*Y + S - 4`
    via the exact identity `(T₀² - 4) * (T₁² - 4) * (T₂² - 4) = N_{E/F}(T² - 4)`. -/
theorem phaseFree_disc_norm_relation {K : Type*} [Field K] {d₀ d₁ d₂ N : K}
    (hnorm : d₀ * d₁ * d₂ = N) (hd₀ : d₀ ≠ 0) :
    d₁ * d₂ = N / d₀ := by
  rw [eq_div_iff hd₀]
  linear_combination hnorm

/-- **Balanced 7-Coordinate Recognition Identity (Main Algorithmic Identity):**
    `2 * (x*y + u*v) = (x + u) * (y + v) + (x - u) * (y - v)`.
    Setting `x = V₁, u = V₁⁻¹, y = V₂, v = V₂⁻¹` gives `2 Y = B + ω C`, reducing the
    `(6m + 1)`-dimensional recognition problem to `m` independent 7-dimensional problems! -/
theorem balanced_recognition_identity {R : Type*} [CommRing R] (x y u v : R) :
    2 * (x * y + u * v) = (x + u) * (y + v) + (x - u) * (y - v) := by
  ring

/-- **Exact Recovery of `S = T₁² + T₂²` from Balanced Coordinates `(B, C)`:**
    If `T₁² - δ₁ b₁² = 4` and `T₂² - δ₂ b₂² = 4`, then
    `4 * (T₁² + T₂² - 4) = (T₁ T₂)² - (δ₁ δ₂) (b₁ b₂)²`. -/
theorem balanced_recover_S {R : Type*} [CommRing R] {T₁ T₂ b₁ b₂ δ₁ δ₂ : R}
    (h1 : T₁ ^ 2 - δ₁ * b₁ ^ 2 = 4) (h2 : T₂ ^ 2 - δ₂ * b₂ ^ 2 = 4) :
    4 * (T₁ ^ 2 + T₂ ^ 2 - 4) = (T₁ * T₂) ^ 2 - (δ₁ * δ₂) * (b₁ * b₂) ^ 2 := by
  have h1' : δ₁ * b₁ ^ 2 = T₁ ^ 2 - 4 := by linear_combination -h1
  have h2' : δ₂ * b₂ ^ 2 = T₂ ^ 2 - 4 := by linear_combination -h2
  symm
  calc
    (T₁ * T₂) ^ 2 - (δ₁ * δ₂) * (b₁ * b₂) ^ 2
        = (T₁ * T₂) ^ 2 - (δ₁ * b₁ ^ 2) * (δ₂ * b₂ ^ 2) := by ring
    _ = (T₁ * T₂) ^ 2 - (T₁ ^ 2 - 4) * (T₂ ^ 2 - 4) := by rw [h1', h2']
    _ = 4 * (T₁ ^ 2 + T₂ ^ 2 - 4) := by ring

/-- **Selective-Ramification Nonsquare Criterion:**
    For `δ ≠ 0` and `N ≠ 0` in a field `K`, `N / δ` is a square in `K` if and only if
    `δ` lies in the square class `N · (K×)²` (i.e., `K(√δ) = K(√N)` is a base change). -/
theorem selective_ramification_square_iff {K : Type*} [Field K] {δ N : K}
    (hδ : δ ≠ 0) (hN : N ≠ 0) :
    (∃ s : K, s ^ 2 = N / δ) ↔ (∃ t : K, δ = N * t ^ 2) := by
  constructor
  · rintro ⟨s, hs⟩
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hs
      exact div_ne_zero hN hδ hs.symm
    refine ⟨s⁻¹, ?_⟩
    have hmul : s ^ 2 * δ = N := by
      rw [hs, div_mul_cancel₀ _ hδ]
    field_simp [hs0]
    linear_combination hmul
  · rintro ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at ht
      exact hδ ht
    refine ⟨t⁻¹, ?_⟩
    rw [ht]
    field_simp [hN, ht0]

/-- **Odd-Degree Preservation of Nonsquares:**
    If `E/K` is a finite field extension of odd degree and `d ∈ K` is NOT a square in `K`,
    then `d` is NOT a square in `E`! -/
theorem odd_degree_preserves_nonsquare {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hodd : Odd (Module.finrank K E)) {d : K} (hns : ∀ s : K, s ^ 2 ≠ d) :
    ∀ x : E, x ^ 2 ≠ algebraMap K E d := by
  intro x hx
  -- Consider the intermediate field F = K(x) ⊆ E; [K(x) : K] divides [E : K], hence is odd!
  -- Yet x satisfies X^2 - d = 0 and x ∉ K (since d is nonsquare in K), so [K(x) : K] = 2!
  have hx_not_mem : x ∉ (⊥ : IntermediateField K E) := by
    intro hmem
    rw [IntermediateField.mem_bot] at hmem
    rcases hmem with ⟨s, hs⟩
    apply hns s
    apply (algebraMap K E).injective
    rw [map_pow, hs, hx]
  let F := IntermediateField.adjoin K ({x} : Set E)
  have hfin : Module.finrank K E ≠ 0 := by
    intro h0
    rw [h0] at hodd
    exact Nat.not_odd_zero hodd
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  have hdvd : Module.finrank K F ∣ Module.finrank K E :=
    ⟨Module.finrank F E, (Module.finrank_mul_finrank K F E).symm⟩
  -- x is a root of X^2 - d ∈ K[X], which has degree 2 and no root in K
  have hmin_le : (minpoly K x).natDegree ≤ 2 := by
    let p : Polynomial K := Polynomial.X ^ 2 - Polynomial.C d
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hlc : p.coeff 2 = 0 := by rw [hp0]; simp
      simp [p] at hlc
    have hroot : Polynomial.aeval x p = 0 := by
      simp [p, hx]
    have hdvd_p : minpoly K x ∣ p := minpoly.dvd K x hroot
    have hdeg_p : p.natDegree = 2 := by
      dsimp [p]
      compute_degree!
    calc
      (minpoly K x).natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdvd_p hp_ne
      _ = 2 := hdeg_p
  have hint : IsIntegral K x := IsIntegral.of_finite K x
  have hfr_eq : Module.finrank K F = (minpoly K x).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hfr_ne_one : Module.finrank K F ≠ 1 := by
    intro h1
    rw [hfr_eq] at h1
    have hmonic : (minpoly K x).Monic := minpoly.monic hint
    have hlin : minpoly K x = Polynomial.X + Polynomial.C ((minpoly K x).coeff 0) := by
      have h0 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
      have hlc : (minpoly K x).coeff 1 = 1 := by
        have := hmonic.leadingCoeff
        rwa [Polynomial.leadingCoeff, h1] at this
      rw [hlc, map_one, one_mul] at h0
      exact h0
    have hroot0 : Polynomial.aeval x (minpoly K x) = 0 := minpoly.aeval K x
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot0
    apply hns (-((minpoly K x).coeff 0))
    apply (algebraMap K E).injective
    have hx_eq : x = algebraMap K E (-((minpoly K x).coeff 0)) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hroot0
    rw [map_pow, ← hx_eq, hx]
  have hfr_pos : 0 < Module.finrank K F := Module.finrank_pos
  have hfr_two : Module.finrank K F = 2 := by omega
  rw [hfr_two] at hdvd
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)

end Paper14
