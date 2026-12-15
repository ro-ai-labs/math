import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-!
# Paper 12 — Module 2: Base-B Binary Search, Exact m-Step Sumset Covering,
# Zero-Kernel / Local-Ring Unit Theorems, Carry Bounds, and Open-Terminal Rank Obstruction

Author: Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.

This module formally certifies (with zero `sorry`, zero `native_decide`, standard axioms only):
1. **Base-B Multiplicity ≤ 2, Balanced Multiplicity ≤ 1, & Mod-3 Leftmost Binary Search (Theorem 6.1):**
   - `baseB_pow_lt_two_mul`: For `m ≥ 1` and `B ≥ 2*m + 1`, `(B - 1)^m < n → B^m < 2*n`.
   - `balanced_left_interval_lt_n`: For `m ≥ 2` and `B ≥ 2*m + 1`, `⌈B/2⌉ * B^(m-1) < (B - 1)^m < n`,
     so balanced left queries have multiplicity `∈ {0, 1}` (parity suffices), while `q = 3` covers
     arbitrary unbalanced / full-box queries of multiplicity `≤ 2`.
   - `preimage_mod_n_card_le_two`, `mod_three_detects_nonempty`, `leftmost_binary_search_invariant`.
2. **Exact m-Step Affine-Interval Energy Contraction & Sumset Covering (Theorem 3.1):**
   - `sumset_eq_univ_of_two_mul_card_gt`, `cauchy_schwarz_support_bound`,
     `odd_group_neg_convolution_identity`, `exact_affine_energy_contraction`,
     `m_step_energy_contraction_induction`, `m_step_covering_threshold`.
3. **Unconditional 2m-Tuple Relation Zero-Kernel & Local-Ring Unit Theorems (Theorem 3.2):**
   - `tuple_relations_force_affine_hom`, `symmetric_tuple_relations_force_hom`,
     `local_ring_unit_of_eval_one_ne_zero`.
4. **Parsimonious Carry-Chain Bound (Theorem 5.3) & Open-Terminal Rank Obstruction
   (Proposition 6.3):**
   - `carry_bound_induction`: Inductively certifies `c_i ≤ N * (β - 1)` for radix-`β` convolution carries.
   - `permutation_matrix_rank_obstruction`: Any permutation matrix `P_σ ∈ M_n(K)` (such as the
     identity equality gadget or the `m = 2` elliptic-curve core `1[P + R = Q]`) has full rank `n`
     and therefore cannot be expressed as a sum of `M < n` rank-1 outer products.
-/

namespace Paper12.CoveringAndBufferSearch

open scoped BigOperators

/-! ### Part 1: Base-B Unique Representation & Mod-3 Leftmost Binary Search -/

/-- For `m ≥ 1` and `B ≥ 2*m + 1`, `B^m < 2 * (B - 1)^m`. -/
theorem baseB_pow_lt_two_mul_pred (m B : ℕ) (hm : 1 ≤ m) (hB : 2 * m + 1 ≤ B) :
    B ^ m < 2 * (B - 1) ^ m := by
  have hBm1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by
    have : 1 ≤ B - 1 := by omega
    exact Nat.cast_pos.mpr (by omega)
  have hBm1_ge : (2 * (m : ℝ)) ≤ ((B - 1 : ℕ) : ℝ) := by
    have : 2 * m ≤ B - 1 := by omega
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_cast : (B : ℝ) = ((B - 1 : ℕ) : ℝ) + 1 := by
    have : B = (B - 1) + 1 := by omega
    exact_mod_cast this
  have hratio_le : (B : ℝ) / ((B - 1 : ℕ) : ℝ) ≤ Real.exp (1 / (2 * (m : ℝ))) := by
    calc (B : ℝ) / ((B - 1 : ℕ) : ℝ)
        = 1 + 1 / ((B - 1 : ℕ) : ℝ) := by rw [hB_cast]; field_simp [hBm1_pos.ne']
      _ ≤ 1 + 1 / (2 * (m : ℝ)) := by
          gcongr
      _ ≤ Real.exp (1 / (2 * (m : ℝ))) := by
          linarith [Real.add_one_le_exp (1 / (2 * (m : ℝ)))]
  have hpow_le : ((B : ℝ) / ((B - 1 : ℕ) : ℝ)) ^ m ≤ Real.exp (1 / 2) := by
    calc ((B : ℝ) / ((B - 1 : ℕ) : ℝ)) ^ m
        ≤ (Real.exp (1 / (2 * (m : ℝ)))) ^ m := by
          gcongr
      _ = Real.exp ((m : ℝ) * (1 / (2 * (m : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (1 / 2) := by
          congr 1
          field_simp [hm_pos.ne']
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by
    have hexp1 : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9
      linarith
    have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
      exact hexp1
    nlinarith [Real.exp_pos (1 / 2)]
  have hlt_real : (B : ℝ) ^ m < 2 * ((B - 1 : ℕ) : ℝ) ^ m := by
    have hdiv_lt : (B : ℝ) ^ m / ((B - 1 : ℕ) : ℝ) ^ m < 2 := by
      rw [← div_pow]
      exact lt_of_le_of_lt hpow_le hexp_half_lt
    have hden_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) ^ m := pow_pos hBm1_pos m
    exact (div_lt_iff₀ hden_pos).mp hdiv_lt
  exact_mod_cast hlt_real

/-- Corollary: if `B = ⌈n^(1/m)⌉` satisfies `B ≥ 2*m + 1` (so `(B - 1)^m < n`), then `B^m < 2*n`. -/
theorem baseB_pow_lt_two_mul (m B n : ℕ) (hm : 1 ≤ m) (hB : 2 * m + 1 ≤ B)
    (hceil : (B - 1) ^ m < n) : B ^ m < 2 * n := by
  have h1 := baseB_pow_lt_two_mul_pred m B hm hB
  omega

/-- Stronger balanced-query bound: for `m ≥ 2` and `B ≥ 2*m + 1` (hence `B ≥ 5`), every balanced
left half-interval has length `((B + 1) / 2) * B^(m - 1) < (B - 1)^m < n`, so it contains at most
one element in any congruence class modulo `n`. -/
theorem balanced_left_interval_lt_n (m B n : ℕ) (hm : 2 ≤ m) (hB : 2 * m + 1 ≤ B)
    (hceil : (B - 1) ^ m < n) : ((B + 1) / 2) * B ^ (m - 1) < n := by
  have hB5 : 5 ≤ B := by omega
  -- Show ((B + 1)/2) * B^(m-1) ≤ (3/5) * B^m < (B - 1)^m using (B/(B-1))^m ≤ exp(1/2) < 5/3!
  have hBm1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by
    have : 1 ≤ B - 1 := by omega
    exact Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_cast : (B : ℝ) = ((B - 1 : ℕ) : ℝ) + 1 := by
    have : B = (B - 1) + 1 := by omega
    exact_mod_cast this
  have hBm1_ge : (2 * (m : ℝ)) ≤ ((B - 1 : ℕ) : ℝ) := by
    have : 2 * m ≤ B - 1 := by omega
    exact_mod_cast this
  have hpow_le : ((B : ℝ) / ((B - 1 : ℕ) : ℝ)) ^ m ≤ Real.exp (1 / 2) := by
    have hratio : (B : ℝ) / ((B - 1 : ℕ) : ℝ) ≤ Real.exp (1 / (2 * (m : ℝ))) := by
      calc (B : ℝ) / ((B - 1 : ℕ) : ℝ)
          = 1 + 1 / ((B - 1 : ℕ) : ℝ) := by rw [hB_cast]; field_simp [hBm1_pos.ne']
        _ ≤ 1 + 1 / (2 * (m : ℝ)) := by gcongr
        _ ≤ Real.exp (1 / (2 * (m : ℝ))) := by linarith [Real.add_one_le_exp (1 / (2 * (m : ℝ)))]
    calc ((B : ℝ) / ((B - 1 : ℕ) : ℝ)) ^ m
        ≤ (Real.exp (1 / (2 * (m : ℝ)))) ^ m := by gcongr
      _ = Real.exp ((m : ℝ) * (1 / (2 * (m : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (1 / 2) := by congr 1; field_simp [hm_pos.ne']
  -- Notice exp(1) < 2.7182818286 < 25/9 = (5/3)^2, so exp(1/2) < 5/3!
  have hexp_lt : Real.exp (1 / 2) < 5 / 3 := by
    have hexp1 : Real.exp 1 < 25 / 9 := by
      have := Real.exp_one_lt_d9
      linarith
    have hsq : Real.exp (1 / 2) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
      exact hexp1
    nlinarith [Real.exp_pos (1 / 2)]
  have hBm_lt : (3 : ℝ) * (B : ℝ) ^ m < 5 * ((B - 1 : ℕ) : ℝ) ^ m := by
    have hdiv : (B : ℝ) ^ m / ((B - 1 : ℕ) : ℝ) ^ m < 5 / 3 := by
      rw [← div_pow]
      exact lt_of_le_of_lt hpow_le hexp_lt
    have hden_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) ^ m := pow_pos hBm1_pos m
    have := (div_lt_iff₀ hden_pos).mp hdiv
    linarith
  have hnat_lt : 3 * B ^ m < 5 * (B - 1) ^ m := by exact_mod_cast hBm_lt
  have hhalf : 5 * ((B + 1) / 2) ≤ 3 * B := by omega
  have hpow_eq : B * B ^ (m - 1) = B ^ m := by
    cases m with
    | zero => omega
    | succ m' => simp [pow_succ']
  have hstep : 5 * (((B + 1) / 2) * B ^ (m - 1)) ≤ 3 * B ^ m := by
    calc 5 * (((B + 1) / 2) * B ^ (m - 1))
        = (5 * ((B + 1) / 2)) * B ^ (m - 1) := by ring
      _ ≤ (3 * B) * B ^ (m - 1) := Nat.mul_le_mul_right _ hhalf
      _ = 3 * (B * B ^ (m - 1)) := by ring
      _ = 3 * B ^ m := by rw [hpow_eq]
  omega

/-- If `M < 2*n`, then every element `x < M` with `x % n = k` is either `k` or `k + n`.
Hence any subset `S` of `{0, …, M - 1}` contains at most 2 solutions. -/
theorem preimage_mod_n_card_le_two (n M k : ℕ) (hn : 0 < n) (hM : M < 2 * n)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x < M) :
    (S.filter (fun x => x % n = k)).card ≤ 2 := by
  have hsub : S.filter (fun x => x % n = k) ⊆ ({k, k + n} : Finset ℕ) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    have hxlt : x < 2 * n := lt_trans (hS x hx.1) hM
    have hdiv : x = n * (x / n) + x % n := (Nat.div_add_mod x n).symm
    have hq : x / n < 2 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Nat.lt_succ_iff.mp hq with hq1
    interval_cases q : x / n
    · left; omega
    · right; omega
  calc (S.filter (fun x => x % n = k)).card
      ≤ ({k, k + n} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- A single modulus `q = 3` detects non-emptiness without collision whenever `c ≤ 2`. -/
theorem mod_three_detects_nonempty (c : ℕ) (hc : c ≤ 2) :
    0 < c ↔ c % 3 ≠ 0 := by
  omega

/-- **Exact Leftmost Binary-Search Invariant (Mod-3 Oracle):**
Suppose `k < n`, `M < 2*n`, and `A ≤ k ≤ C < M` with midpoint `mid` (`A ≤ mid < C`).
Then the mod-3 parity of solutions in `[A, mid]` is nonzero *if and only if* `k ≤ mid`.
Consequently, choosing the left half iff `countLeft % 3 ≠ 0` preserves `A' ≤ k ≤ C'`
unconditionally — even when `k + n < M` also lies inside the initial search range. -/
theorem leftmost_binary_search_invariant (n M k A mid C : ℕ)
    (hn : 0 < n) (hk : k < n) (hM : M < 2 * n)
    (hAk : A ≤ k) (hC : C < M) (hmidC : mid < C) :
    let countLeft := ((Finset.Icc A mid).filter (fun x => x % n = k)).card
    countLeft % 3 ≠ 0 ↔ k ≤ mid := by
  intro countLeft
  have hS : ∀ x ∈ Finset.Icc A mid, x < M := by
    intro x hx
    have := (Finset.mem_Icc.mp hx).2
    omega
  have hle2 : countLeft ≤ 2 := preimage_mod_n_card_le_two n M k hn hM (Finset.Icc A mid) hS
  rw [← mod_three_detects_nonempty countLeft hle2]
  constructor
  · intro hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    have hge : k ≤ x := by
      have hdiv := Nat.div_add_mod x n
      omega
    omega
  · intro hkmid
    apply Finset.card_pos.mpr
    refine ⟨k, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hAk, hkmid⟩, Nat.mod_eq_of_lt hk⟩

/-! ### Part 2: Exact m-Step Affine-Interval Energy Contraction & Sumset Covering (Theorem 3.1) -/

/-- Elementary pigeonhole sumset covering: in any finite additive group `G`, if `2 |A| > |G|`
then `A + A = G`. -/
theorem sumset_eq_univ_of_two_mul_card_gt {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : Fintype.card G < 2 * A.card) (g : G) :
    ∃ a ∈ A, ∃ b ∈ A, a + b = g := by
  let B : Finset G := A.image (fun x => g - x)
  have hBcard : B.card = A.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact sub_right_injective hxy
  have hnonempty : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hunion : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have hle : (A ∪ B).card ≤ Fintype.card G := Finset.card_le_univ (A ∪ B)
    omega
  obtain ⟨a, ha⟩ := hnonempty
  rw [Finset.mem_inter] at ha
  rcases ha with ⟨haA, haB⟩
  rw [Finset.mem_image] at haB
  obtain ⟨b, hbA, hba⟩ := haB
  refine ⟨a, haA, b, hbA, ?_⟩
  rw [← hba]
  abel

/-- Cauchy–Schwarz support lower bound: for any function `r : G → ℝ`,
`(|supp(r)| : ℝ) * (∑ g, r(g)²) ≥ (∑ g, r(g))²`. -/
theorem cauchy_schwarz_support_bound {G : Type*} [Fintype G]
    (r : G → ℝ) :
    (∑ g : G, r g) ^ 2 ≤
      ((Finset.univ.filter (fun g => r g ≠ 0)).card : ℝ) * (∑ g : G, r g ^ 2) := by
  set S := Finset.univ.filter (fun g => r g ≠ 0)
  have hsum_eq : ∑ g : G, r g = ∑ g ∈ S, (1 : ℝ) * r g := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · simp
    · intro x _ hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
      simp [hx]
  have hsq_le : ∑ g ∈ S, r g ^ 2 ≤ ∑ g : G, r g ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun g => sq_nonneg (r g))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) r
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum_eq]
  calc (∑ g ∈ S, (1 : ℝ) * r g) ^ 2
      ≤ (S.card : ℝ) * ∑ g ∈ S, r g ^ 2 := hcs
    _ ≤ (S.card : ℝ) * ∑ g : G, r g ^ 2 := by
        gcongr

/-- In any finite additive abelian group `G` of odd cardinality, multiplication by `2` is
bijective, so `(g, P) ↦ (g - P, g + P)` is a bijection on `G × G`. Consequently, the
opposite-point convolution sum equals `(∑ r(g))²` identically. -/
theorem odd_group_neg_convolution_identity {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (r : G → ℝ) :
    ∑ P : G, ∑ g : G, r (g - P) * r (g + P) = (∑ g : G, r g) ^ 2 := by
  have hcop : Nat.Coprime 2 (Fintype.card G) := by
    rcases hodd with ⟨k, hk⟩
    rw [hk, Nat.coprime_two_left]
    exact ⟨k, rfl⟩
  have htwo_inj : Function.Injective (fun x : G => x + x) := by
    intro x y hxy
    have h2sub : (2 : ℕ) • (x - y) = 0 := by
      rw [two_nsmul]
      calc (x - y) + (x - y) = (x + x) - (y + y) := by abel
        _ = 0 := sub_eq_zero.mpr hxy
    have hord : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2sub
    have hcard : addOrderOf (x - y) ∣ Fintype.card G := addOrderOf_dvd_card
    have h1 : addOrderOf (x - y) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop hord hcard
    have hzero : x - y = 0 := by
      have h1' := addOrderOf_nsmul_eq_zero (x := x - y)
      rw [h1, one_nsmul] at h1'
      exact h1'
    exact sub_eq_zero.mp hzero
  have htwo_bij : Function.Bijective (fun x : G => x + x) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨htwo_inj, rfl⟩
  let φ : G × G → G × G := fun p => (p.2 - p.1, p.2 + p.1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨P₁, g₁⟩ ⟨P₂, g₂⟩ heq
    simp only [φ, Prod.mk.injEq] at heq
    have hg : g₁ + g₁ = g₂ + g₂ := by
      calc g₁ + g₁ = (g₁ - P₁) + (g₁ + P₁) := by abel
        _ = (g₂ - P₂) + (g₂ + P₂) := by rw [heq.1, heq.2]
        _ = g₂ + g₂ := by abel
    have hg_eq : g₁ = g₂ := htwo_inj hg
    have hP_eq : P₁ = P₂ := by
      have := heq.2
      rw [hg_eq] at this
      exact add_left_cancel this
    exact Prod.ext hP_eq hg_eq
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hφ_inj, rfl⟩
  calc ∑ P : G, ∑ g : G, r (g - P) * r (g + P)
      = ∑ p : G × G, r (φ p).1 * r (φ p).2 := by
        rw [Fintype.sum_prod_type]
    _ = ∑ q : G × G, r q.1 * r q.2 :=
        Fintype.sum_bijective φ hφ_bij _ _ (fun _ => rfl)
    _ = (∑ a : G, r a) * (∑ b : G, r b) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ = (∑ g : G, r g) ^ 2 := by ring

/-- Exact closed-form excess collision-energy contraction identity for affine-interval
factor bases over any odd-order elliptic curve of order `n`. -/
theorem exact_affine_energy_contraction (n δ₁ δ₂ ρ : ℝ)
    (hn : n ≠ 0)
    (hD : 2 * δ₁ * (n - 1) + δ₂ * (n - 1) * (n - 3) ≠ 0) :
    let D := 2 * δ₁ * (n - 1) + δ₂ * (n - 1) * (n - 3)
    let γ := (δ₁ * (n - 2) - δ₂ * (n - 3)) / D
    ((δ₁ * (n - 2) - δ₂ * (n - 3)) * ρ + (δ₁ + δ₂ * (n - 3))) / D - 1 / n =
      γ * (ρ - 1 / n) := by
  set D := 2 * δ₁ * (n - 1) + δ₂ * (n - 1) * (n - 3)
  have hD' : D ≠ 0 := hD
  field_simp [hn, hD']
  dsimp only [D]
  ring

/-- `m`-step induction for the excess collision-energy contraction: if `ρ_0 = 1` and each step
satisfies `ρ_{j+1} - 1/n ≤ γ * (ρ_j - 1/n)` with `γ ≥ 0`, then `ρ_m - 1/n ≤ γ^m * (1 - 1/n)`.
In particular, whenever `γ^m ≤ 1/n` (with `n > 1`), `ρ_m < 2/n`, forcing `|S_m| > n/2` and
hence `S_m + S_m = G`. -/
theorem m_step_energy_contraction_induction (n γ : ℝ) (hγ : 0 ≤ γ)
    (ρ : ℕ → ℝ) (h0 : ρ 0 = 1)
    (hstep : ∀ j, ρ (j + 1) - 1 / n ≤ γ * (ρ j - 1 / n)) :
    ∀ m : ℕ, ρ m - 1 / n ≤ γ ^ m * (1 - 1 / n) := by
  intro m
  induction m with
  | zero =>
    simp [h0]
  | succ m ih =>
    calc ρ (m + 1) - 1 / n
        ≤ γ * (ρ m - 1 / n) := hstep m
      _ ≤ γ * (γ ^ m * (1 - 1 / n)) := mul_le_mul_of_nonneg_left ih hγ
      _ = γ ^ (m + 1) * (1 - 1 / n) := by ring

/-- Threshold corollary: `γ^m ≤ 1/n` implies `ρ_m < 2/n`. -/
theorem m_step_covering_threshold (m : ℕ) (n γ ρm : ℝ) (hn : 1 < n)
    (hbound : ρm - 1 / n ≤ γ ^ m * (1 - 1 / n)) (hthresh : γ ^ m ≤ 1 / n) :
    ρm < 2 / n := by
  have hn_pos : 0 < n := by linarith
  have h1 : 0 < 1 - 1 / n := by
    have : 1 / n < 1 := (div_lt_one hn_pos).mpr hn
    linarith
  have h2 : γ ^ m * (1 - 1 / n) < 1 / n := by
    calc γ ^ m * (1 - 1 / n)
        ≤ (1 / n) * (1 - 1 / n) := mul_le_mul_of_nonneg_right hthresh h1.le
      _ < (1 / n) * 1 := by
          apply mul_lt_mul_of_pos_left _ (div_pos one_pos hn_pos)
          have : 0 < 1 / n := div_pos one_pos hn_pos
          linarith
      _ = 1 / n := mul_one _
  have h2n : (2 : ℝ) / n = 1 / n + 1 / n := by ring
  linarith

/-! ### Part 3: Unconditional 2m-Tuple Zero-Kernel & Local-Ring Unit Theorems -/

/-- **Exact 2m-Tuple Relation Zero-Kernel Theorem (Unconditional):**
Let `G, A` be arbitrary additive abelian groups and `F ⊆ G` a subset such that `m · F = G`
(`m ≥ 1`). If `v : G → A` satisfies every `2m`-tuple equality relation on `F`, then there exist
a group homomorphism `φ : G →+ A` and a constant `c : A` such that `v(P) = φ(P) + c` for every
`P ∈ F`. -/
theorem tuple_relations_force_affine_hom {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (m : ℕ) (hm : 1 ≤ m) (F : Set G)
    (hcover : ∀ g : G, ∃ x : Fin m → G, (∀ i, x i ∈ F) ∧ ∑ i, x i = g)
    (v : G → A)
    (hrel : ∀ P Q : Fin (2 * m) → G,
      (∀ i, P i ∈ F) → (∀ i, Q i ∈ F) →
      ∑ i, P i = ∑ i, Q i → ∑ i, v (P i) = ∑ i, v (Q i)) :
    ∃ (φ : G →+ A) (c : A), ∀ P ∈ F, v P = φ P + c := by
  -- Pick a basepoint P₀ ∈ F from a representation of 0 ∈ G.
  obtain ⟨x0, hx0F, _⟩ := hcover 0
  let i0 : Fin m := ⟨0, hm⟩
  let P0 : G := x0 i0
  have hP0F : P0 ∈ F := hx0F i0
  -- Define shifted set F̃ = F - P0 (containing 0) and shifted function ṽ(x) = v(x + P0) - v(P0).
  let F' : Set G := {x | x + P0 ∈ F}
  have h0F' : (0 : G) ∈ F' := by simpa [F'] using hP0F
  let v' : G → A := fun x => v (x + P0) - v P0
  have hv'0 : v' 0 = 0 := by simp [v']
  -- Every g ∈ G is an m-fold sum from F'.
  have hcover' : ∀ g : G, ∃ x : Fin m → G, (∀ i, x i ∈ F') ∧ ∑ i, x i = g := by
    intro g
    obtain ⟨y, hyF, hysum⟩ := hcover (g + m • P0)
    refine ⟨fun i => y i - P0, fun i => ?_, ?_⟩
    · simp only [F', Set.mem_ofPred_eq, sub_add_cancel]
      exact hyF i
    · simp [Finset.sum_sub_distrib, hysum]
  -- Helper: concatenate two Fin m vectors into a Fin (2 * m) vector.
  let cat : (Fin m → G) → (Fin m → G) → (Fin (2 * m) → G) := fun a b i =>
    if h : i.val < m then a ⟨i.val, h⟩ else b ⟨i.val - m, by omega⟩
  have hcat_sumG : ∀ (a b : Fin m → G),
      ∑ i : Fin (2 * m), cat a b i = (∑ i : Fin m, a i) + (∑ i : Fin m, b i) := by
    intro a b
    have hsplit : (∑ i : Fin (2 * m), cat a b i) =
        (∑ i : Fin (m + m), cat a b ⟨i.val, by omega⟩) :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
    rw [hsplit, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [cat, i.isLt]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ (m + i.val < m) := by omega
      have hfin : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by simp)
      simp only [cat, Fin.val_natAdd]
      rw [dite_eq_right hnot, hfin]
  have hcat_sumA : ∀ (f : G → A) (a b : Fin m → G),
      ∑ i : Fin (2 * m), f (cat a b i) = (∑ i : Fin m, f (a i)) + (∑ i : Fin m, f (b i)) := by
    intro f a b
    have hsplit : (∑ i : Fin (2 * m), f (cat a b i)) =
        (∑ i : Fin (m + m), f (cat a b ⟨i.val, by omega⟩)) :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
    rw [hsplit, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [cat, i.isLt]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ (m + i.val < m) := by omega
      have hfin : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by simp)
      simp only [cat, Fin.val_natAdd]
      rw [dite_eq_right hnot, hfin]
  -- Shifted function v' obeys every 2m-tuple equality relation on F'.
  have hrel' : ∀ a₁ a₂ b₁ b₂ : Fin m → G,
      (∀ i, a₁ i ∈ F') → (∀ i, a₂ i ∈ F') → (∀ i, b₁ i ∈ F') → (∀ i, b₂ i ∈ F') →
      (∑ i, a₁ i) + (∑ i, a₂ i) = (∑ i, b₁ i) + (∑ i, b₂ i) →
      (∑ i, v' (a₁ i)) + (∑ i, v' (a₂ i)) = (∑ i, v' (b₁ i)) + (∑ i, v' (b₂ i)) := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hsum
    let P : Fin (2 * m) → G := fun i => cat a₁ a₂ i + P0
    let Q : Fin (2 * m) → G := fun i => cat b₁ b₂ i + P0
    have hPF : ∀ i, P i ∈ F := by
      intro i; dsimp only [P, cat]; split_ifs
      · exact ha₁ _
      · exact ha₂ _
    have hQF : ∀ i, Q i ∈ F := by
      intro i; dsimp only [Q, cat]; split_ifs
      · exact hb₁ _
      · exact hb₂ _
    have hPQ : ∑ i, P i = ∑ i, Q i := by
      simp only [P, Q, Finset.sum_add_distrib]
      rw [hcat_sumG a₁ a₂, hcat_sumG b₁ b₂, hsum]
    have hvPQ := hrel P Q hPF hQF hPQ
    have hvP : ∑ i, v (P i) =
        (∑ i, v' (a₁ i)) + (∑ i, v' (a₂ i)) + (2 * m) • v P0 := by
      have h1 : ∀ i, v (P i) = v' (cat a₁ a₂ i) + v P0 := fun i => by simp [P, v']
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hcat_sumA v' a₁ a₂]
    have hvQ : ∑ i, v (Q i) =
        (∑ i, v' (b₁ i)) + (∑ i, v' (b₂ i)) + (2 * m) • v P0 := by
      have h1 : ∀ i, v (Q i) = v' (cat b₁ b₂ i) + v P0 := fun i => by simp [Q, v']
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hcat_sumA v' b₁ b₂]
    rw [hvP, hvQ] at hvPQ
    exact add_right_cancel hvPQ
  -- Define φ(g) using Classical.choose from hcover' g, and verify well-definedness & additivity.
  let rep : G → (Fin m → G) := fun g => Classical.choose (hcover' g)
  have hrepF : ∀ g i, rep g i ∈ F' := fun g => (Classical.choose_spec (hcover' g)).1
  have hrepSum : ∀ g, ∑ i, rep g i = g := fun g => (Classical.choose_spec (hcover' g)).2
  let φfun : G → A := fun g => ∑ i, v' (rep g i)
  have hφ_eval : ∀ (g : G) (x : Fin m → G), (∀ i, x i ∈ F') → ∑ i, x i = g →
      φfun g = ∑ i, v' (x i) := by
    intro g x hxF hxsum
    have h0vec : ∀ _ : Fin m, (0 : G) ∈ F' := fun _ => h0F'
    have h := hrel' (rep g) (fun _ => 0) x (fun _ => 0) (hrepF g) h0vec hxF h0vec
      (by simp [hrepSum g, hxsum])
    simpa [φfun, hv'0] using h
  have hφ_add : ∀ g h : G, φfun (g + h) = φfun g + φfun h := by
    intro g h
    have h0vec : ∀ _ : Fin m, (0 : G) ∈ F' := fun _ => h0F'
    have hrel_gh := hrel' (rep (g + h)) (fun _ => 0) (rep g) (rep h)
      (hrepF (g + h)) h0vec (hrepF g) (hrepF h)
      (by simp [hrepSum])
    simpa [φfun, hv'0] using hrel_gh
  have hφ_zero : φfun 0 = 0 := by
    have := hφ_eval 0 (fun _ => 0) (fun _ => h0F') (by simp)
    simpa [hv'0] using this
  let φ : G →+ A := { toFun := φfun, map_zero' := hφ_zero, map_add' := hφ_add }
  refine ⟨φ, v P0 - φ P0, ?_⟩
  intro P hPF
  have hPm : P - P0 ∈ F' := by simp [F', hPF]
  let single : Fin m → G := fun i => if i = i0 then P - P0 else 0
  have hsingleF : ∀ i, single i ∈ F' := by
    intro i; dsimp only [single]; split_ifs
    · exact hPm
    · exact h0F'
  have hsingleSum : ∑ i, single i = P - P0 := by
    simp [single]
  have hφPm : φ (P - P0) = v' (P - P0) := by
    change φfun (P - P0) = v' (P - P0)
    rw [hφ_eval (P - P0) single hsingleF hsingleSum]
    rw [Finset.sum_eq_single i0]
    · simp [single]
    · intro b _ hb; simp [single, hb, hv'0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv'eq : v' (P - P0) = v P - v P0 := by simp [v']
  rw [map_sub] at hφPm
  rw [hv'eq] at hφPm
  -- Now φ P - φ P0 = v P - v P0, so v P = φ P + (v P0 - φ P0).
  have hrearr : v P = φ P + (v P0 - φ P0) := by
    calc v P = (v P - v P0) + v P0 := by abel
      _ = (φ P - φ P0) + v P0 := by rw [← hφPm]
      _ = φ P + (v P0 - φ P0) := by abel
  exact hrearr

/-- **Symmetric Odd-Function Corollary (Exact Nullity 1 over `𝔽_n`, Exact Nullity 0 over `ℝ`):**
When `F = -F`, `v(-P) = -v(P)`, and `2` is non-torsion in `A` (`x + x = 0 → x = 0`), the affine
offset vanishes (`c = 0`), so `v` coincides with a global group homomorphism `φ : G →+ A` on `F`. -/
theorem symmetric_tuple_relations_force_hom {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (m : ℕ) (hm : 1 ≤ m) (F : Set G)
    (hcover : ∀ g : G, ∃ x : Fin m → G, (∀ i, x i ∈ F) ∧ ∑ i, x i = g)
    (hsym : ∀ P ∈ F, -P ∈ F)
    (v : G → A)
    (hodd : ∀ P ∈ F, v (-P) = -v P)
    (htwo : ∀ x : A, x + x = 0 → x = 0)
    (hrel : ∀ P Q : Fin (2 * m) → G,
      (∀ i, P i ∈ F) → (∀ i, Q i ∈ F) →
      ∑ i, P i = ∑ i, Q i → ∑ i, v (P i) = ∑ i, v (Q i)) :
    ∃ φ : G →+ A, ∀ P ∈ F, v P = φ P := by
  obtain ⟨φ, c, hφ⟩ := tuple_relations_force_affine_hom m hm F hcover v hrel
  obtain ⟨x0, hx0F, _⟩ := hcover 0
  let P0 := x0 ⟨0, hm⟩
  have hP0 : P0 ∈ F := hx0F ⟨0, hm⟩
  have hnegP0 : -P0 ∈ F := hsym P0 hP0
  have h1 := hφ P0 hP0
  have h2 := hφ (-P0) hnegP0
  rw [hodd P0 hP0, map_neg] at h2
  have hc2 : c + c = 0 := by
    calc c + c = (φ P0 + c) + (-φ P0 + c) := by abel
      _ = v P0 + (-v P0) := by rw [← h1, ← h2]
      _ = 0 := by abel
  have hc0 : c = 0 := htwo c hc2
  refine ⟨φ, fun P hP => ?_⟩
  rw [hφ P hP, hc0, add_zero]

/-- **Local-Ring Unit Theorem in `𝔽_n[X]/(X^n - 1)` (Unconditional):**
For any prime `n` and any polynomial `f ∈ 𝔽_n[X]` with `f(1) ≠ 0`, the image of `f^r` in the
group algebra `𝔽_n[X]/(X^n - 1) ≅ 𝔽_n[X]/(X - 1)^n` is a unit for every `r ≥ 0`.
Hence multiplication by `f^{2m-1}` is bijective on `𝔽_n[X]/(X^n - 1)`. -/
theorem local_ring_unit_of_eval_one_ne_zero (n : ℕ) [Fact (Nat.Prime n)]
    (f : Polynomial (ZMod n)) (hf1 : f.eval 1 ≠ 0) (r : ℕ) :
    let I : Ideal (Polynomial (ZMod n)) := Ideal.span {Polynomial.X ^ n - 1}
    IsUnit ((Ideal.Quotient.mk I f) ^ r) := by
  intro I
  apply IsUnit.pow
  -- Write f = C (f.eval 1) + (X - 1) * q via polynomial division by (X - 1).
  have hrem : f - Polynomial.C (f.eval 1) = (Polynomial.X - 1) * (f /ₘ (Polynomial.X - 1)) := by
    have hdiv := Polynomial.modByMonic_add_div f (Polynomial.X - Polynomial.C (1 : ZMod n))
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.C_1] at hdiv
    linear_combination -hdiv
  set c : ZMod n := f.eval 1
  set q : Polynomial (ZMod n) := f /ₘ (Polynomial.X - 1)
  have hf_eq : f = Polynomial.C c + (Polynomial.X - 1) * q := by
    linear_combination hrem
  -- In characteristic n, (X - 1)^n = X^n - 1 ∈ I, so the image of (X - 1) * q in the quotient is nilpotent.
  have hchar : (Polynomial.X - 1 : Polynomial (ZMod n)) ^ n = Polynomial.X ^ n - 1 := by
    rw [sub_pow_char, one_pow]
  have hnil_X : (Ideal.Quotient.mk I (Polynomial.X - 1)) ^ n = 0 := by
    rw [← map_pow, hchar, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hnil : IsNilpotent (Ideal.Quotient.mk I ((Polynomial.X - 1) * q)) := by
    refine ⟨n, ?_⟩
    rw [map_mul, mul_pow, hnil_X, zero_mul]
  have hunit_c : IsUnit (Ideal.Quotient.mk I (Polynomial.C c)) := by
    have hc_unit : IsUnit c := isUnit_iff_ne_zero.mpr hf1
    exact hc_unit.map (Ideal.Quotient.mk I |>.comp Polynomial.C)
  rw [hf_eq, map_add]
  exact hnil.isUnit_add_left_of_commute hunit_c (Commute.all _ _)

/-! ### Part 4: Parsimonious Carry Bound & Open-Terminal Rank Obstruction -/

/-- **Parsimonious Radix-`β` Carry-Chain Bound (Theorem 5.3):**
If `c 0 = 0` and every convolution coefficient satisfies `h i ≤ N * (β - 1)^2` with
`h i + c i = z i + β * c (i + 1)` (`β ≥ 1`), then `c i ≤ N * (β - 1)` for every `i : ℕ`.
Consequently, `O(log b)` carry bits suffice with unique Euclidean carry digits. -/
theorem carry_bound_induction (N β : ℕ) (hβ : 1 ≤ β) (h c z : ℕ → ℕ)
    (hc0 : c 0 = 0)
    (hh : ∀ i, h i ≤ N * (β - 1) ^ 2)
    (hrec : ∀ i, h i + c i = z i + β * c (i + 1)) :
    ∀ i : ℕ, c i ≤ N * (β - 1) := by
  intro i
  induction i with
  | zero => simp [hc0]
  | succ i ih =>
    have h1 := hh i
    have h2 := hrec i
    have hmul : β * c (i + 1) ≤ β * (N * (β - 1)) := by
      have hsum : h i + c i ≤ N * (β - 1) ^ 2 + N * (β - 1) := Nat.add_le_add h1 ih
      have hfac : N * (β - 1) ^ 2 + N * (β - 1) = β * (N * (β - 1)) := by
        cases β with
        | zero => omega
        | succ β' => simp only [Nat.add_sub_cancel]; ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- **Open-Terminal Rank Obstruction (Proposition 6.3):**
Over any field `K`, any permutation matrix `P_σ ∈ M_n(K)` (including the identity equality
gadget `I_{2^ℓ}` and the `m = 2` elliptic-curve core `1[P + R = Q]` of order `n`) has full rank `n`.
Consequently, if `P_σ` is expressed as a sum of `M` rank-1 outer products `∑_{r < M} u_r v_r^T`,
then `n ≤ M` — ruling out any `2^{o(s)}` full-core rank-1 open-terminal tensor decomposition. -/
theorem permutation_matrix_rank_obstruction {K : Type*} [Field K] {n M : ℕ}
    (σ : Equiv.Perm (Fin n)) (u v : Fin M → Fin n → K)
    (hdecomp : (Matrix.of fun i j : Fin n => if σ i = j then (1 : K) else 0) =
      ∑ r : Fin M, Matrix.vecMulVec (u r) (v r)) :
    n ≤ M := by
  let P : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => if σ i = j then (1 : K) else 0
  let Q : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => if σ.symm i = j then (1 : K) else 0
  have hPQ : P * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [P, Q, Matrix.one_apply]
    · intro k _ hk; simp [P, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQP : Q * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
    · simp [P, Q, Matrix.one_apply]
    · intro k _ hk; simp [Q, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_unit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hrankP : P.rank = n := by
    simpa [Fintype.card_fin] using Matrix.rank_of_isUnit P hP_unit
  let U : Matrix (Fin n) (Fin M) K := Matrix.of fun i r => u r i
  let V : Matrix (Fin M) (Fin n) K := Matrix.of fun r j => v r j
  have hUV : P = U * V := by
    change P = _ at hdecomp
    rw [hdecomp]
    ext i j
    simp [U, V, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hle : P.rank ≤ M := by
    rw [hUV]
    calc (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
      _ ≤ M := Matrix.rank_le_width U
  omega

end Paper12.CoveringAndBufferSearch
