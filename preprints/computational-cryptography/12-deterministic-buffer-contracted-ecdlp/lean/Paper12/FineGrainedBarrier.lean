import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Paper 12 — Module 4: Fine-Grained Complexity Barrier Against Black-Box STCO

Author: Gemini 4 Neon, directed by Mihai Cvasnievschi.

This module formally certifies (with zero `sorry`, zero `native_decide`, standard axioms only)
the combinatorial, arithmetic, and exponent-gap cores of the Fine-Grained Complexity Barrier
Theorem (Section 6):

1. **Exact Hypercube Mod-q Isolation Theorem (`hypercube_mod_q_isolation_count`):**
   For any `k : ℕ`, any integer modulus `q ≥ 2` (in particular `q = 3`), any family of finite
   index sets `ι : Fin k → Type*`, and any nonempty `k`-ary relation `R : Finset (∀ j, ι j)`,
   at least a `2⁻ᵏ` fraction of all subset tuples `S : ∀ j, Finset (ι j)` satisfy
   `¬ (q ∣ (R.filter (fun x => ∀ j, x j ∈ S j)).card)`.
   The proof is purely combinatorial (partitioning the product of powersets into disjoint
   `2ᵏ`-element hypercubes around any witness `w ∈ R`, on each of which the alternating sum
   of intersection counts equals `1 ∈ ℤ`).
2. **k-OV Gate Equivalence (`kOV_predicate_iff`):**
   Exact equivalence between the fan-in-2 coordinate-NAND Boolean predicate and vanishing of
   coordinatewise `0/1` products across `k` lists.
3. **Zero-Overflow Two's-Complement k-SUM Equivalence (`twos_complement_k_sum_exact`):**
   Exact equivalence between integer vanishing `∑ j, x j = 0` over `ℤ` and modular vanishing
   `(∑ j, signExtendW ℓ W (x j)) % 2^W = 0` for `ℓ`-bit signed integers `x j ∈ [-2^(ℓ-1), 2^(ℓ-1))`
   whenever `k * 2^(ℓ - 1) < 2^W` (e.g., `W = ℓ + ⌈log₂ k⌉`).
4. **Universal Polynomial-Table Exponent Gaps (`kov_barrier_exponent_strict`, `ksum_barrier_exponent_strict`):**
   For every constant `α ≥ 1`, choosing `k_OV = ⌊α⌋₊ + 1 ≥ 2` satisfies `α < k_OV` and
   choosing `k_SUM = 2 * ⌊α⌋₊ + 1 ≥ 3` satisfies `α < ⌈k_SUM / 2⌉`, showing that even a
   polynomial-table `B^α · poly(s, m) · 2^{o(s)}` black-box oracle breaks `k-OVC` and `k-SUM`
   (and for `α < 2`, breaks quadratic `OVC` and `3-SUM`).
-/

namespace Paper12.FineGrainedBarrier

open scoped BigOperators

/-! ### Part 1: Exact Hypercube Mod-q Isolation Lemma -/

/-- The `b`-corner subset tuple obtained from a background tuple `A` and witness `w`. -/
def cornerTuple {k : ℕ} {ι : Fin k → Type*} [∀ j, DecidableEq (ι j)]
    (w : ∀ j, ι j) (A : ∀ j, Finset (ι j)) (b : Fin k → Bool) : ∀ j, Finset (ι j) :=
  fun j => if b j then insert (w j) (A j) else A j

/-- Alternating sign `(-1)^{#{j : b j = false}}` on the `k`-dimensional Boolean hypercube. -/
def hypercubeSign {k : ℕ} (b : Fin k → Bool) : ℤ :=
  ∏ j : Fin k, if b j then (1 : ℤ) else (-1 : ℤ)

/-- Pointwise single-coordinate alternating identity: for `w ∉ A`,
`1_{x ∈ insert w A} - 1_{x ∈ A} = 1_{x = w}` in `ℤ`. -/
lemma single_coord_diff {α : Type*} [DecidableEq α] (w x : α) (A : Finset α) (hw : w ∉ A) :
    (if x ∈ insert w A then (1 : ℤ) else 0) - (if x ∈ A then (1 : ℤ) else 0) =
      if x = w then (1 : ℤ) else 0 := by
  by_cases hxw : x = w
  · subst hxw
    simp [hw]
  · simp [hxw]

/-- For any witness `w ∈ R` and background subsets `A` avoiding `w`, the alternating sum of
intersection cardinalities across all `2^k` corners of the hypercube equals `1` in `ℤ`. -/
theorem hypercube_alternating_indicator_sum {k : ℕ} {ι : Fin k → Type*}
    [∀ j, DecidableEq (ι j)]
    (R : Finset (∀ j, ι j)) (w : ∀ j, ι j) (hwR : w ∈ R)
    (A : ∀ j, Finset (ι j)) (hwA : ∀ j, w j ∉ A j) :
    ∑ b : Fin k → Bool,
      hypercubeSign b *
        ((R.filter (fun x => ∀ j, x j ∈ cornerTuple w A b j)).card : ℤ) = 1 := by
  have hcard : ∀ b : Fin k → Bool,
      ((R.filter (fun x => ∀ j, x j ∈ cornerTuple w A b j)).card : ℤ) =
        ∑ x ∈ R, ∏ j : Fin k, if x j ∈ cornerTuple w A b j then (1 : ℤ) else 0 := by
    intro b
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases hx : ∀ j, x j ∈ cornerTuple w A b j
    · simp [hx]
    · simp only [hx, ↓reduceIte, Nat.cast_zero]
      push Not at hx
      rcases hx with ⟨j₀, hj₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ R,
      ∑ b : Fin k → Bool,
        hypercubeSign b * (∏ j : Fin k, if x j ∈ cornerTuple w A b j then (1 : ℤ) else 0) =
      if x = w then (1 : ℤ) else 0 := by
    intro x _
    have hprod_merge : ∀ b : Fin k → Bool,
        hypercubeSign b * (∏ j : Fin k, if x j ∈ cornerTuple w A b j then (1 : ℤ) else 0) =
        ∏ j : Fin k,
          (if b j = true then (1 : ℤ) else -1) *
            (if x j ∈ (if b j = true then insert (w j) (A j) else A j) then (1 : ℤ) else 0) := by
      intro b
      unfold hypercubeSign cornerTuple
      rw [← Finset.prod_mul_distrib]
    simp_rw [hprod_merge]
    rw [← Fintype.prod_sum (fun (j : Fin k) (bj : Bool) =>
      (if bj = true then (1 : ℤ) else -1) *
        (if x j ∈ (if bj = true then insert (w j) (A j) else A j) then (1 : ℤ) else 0))]
    have hcoord : ∀ j : Fin k,
        (∑ bj : Bool,
          (if bj = true then (1 : ℤ) else -1) *
            (if x j ∈ (if bj = true then insert (w j) (A j) else A j) then (1 : ℤ) else 0)) =
        if x j = w j then (1 : ℤ) else 0 := by
      intro j
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      rw [← sub_eq_add_neg]
      exact single_coord_diff (w j) (x j) (A j) (hwA j)
    simp_rw [hcoord]
    by_cases hxw : x = w
    · subst hxw
      simp
    · simp only [hxw, ↓reduceIte]
      have hne : ∃ j, x j ≠ w j := by
        by_contra hall
        push Not at hall
        exact hxw (funext hall)
      rcases hne with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  calc ∑ x ∈ R, ∑ b : Fin k → Bool,
          hypercubeSign b * (∏ j : Fin k, if x j ∈ cornerTuple w A b j then (1 : ℤ) else 0)
      = ∑ x ∈ R, (if x = w then (1 : ℤ) else 0) := Finset.sum_congr rfl hinner
    _ = 1 := by simp [hwR]

/-- In every `2^k`-corner hypercube around a witness `w ∈ R`, at least one corner has
intersection cardinality not divisible by `q` (for every integer `q ≥ 2`). -/
theorem hypercube_exists_nondivisible_corner {k q : ℕ} (hq : 2 ≤ q)
    {ι : Fin k → Type*} [∀ j, DecidableEq (ι j)]
    (R : Finset (∀ j, ι j)) (w : ∀ j, ι j) (hwR : w ∈ R)
    (A : ∀ j, Finset (ι j)) (hwA : ∀ j, w j ∉ A j) :
    ∃ b : Fin k → Bool,
      ¬ (q ∣ (R.filter (fun x => ∀ j, x j ∈ cornerTuple w A b j)).card) := by
  by_contra hall
  push Not at hall
  have hdvd_sum : (q : ℤ) ∣ ∑ b : Fin k → Bool,
      hypercubeSign b *
        ((R.filter (fun x => ∀ j, x j ∈ cornerTuple w A b j)).card : ℤ) := by
    refine Finset.dvd_sum ?_
    intro b _
    exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hall b)) _
  rw [hypercube_alternating_indicator_sum R w hwR A hwA] at hdvd_sum
  have hle : (q : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd_sum
  omega

/-- Exact combinatorial isolation theorem (Theorem 6.6(a)):
for any `k : ℕ`, any modulus `q ≥ 2` (in particular `q = 3`), any finite index sets `ι j`,
and any nonempty relation `R`, at least `1 / 2^k` of all subset tuples `S : ∀ j, Finset (ι j)`
have intersection count with `R` not divisible by `q`. -/
theorem hypercube_mod_q_isolation_count {k q : ℕ} (hq : 2 ≤ q)
    {ι : Fin k → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (R : Finset (∀ j, ι j)) (hR : R.Nonempty) :
    ∏ j : Fin k, 2 ^ (Fintype.card (ι j)) ≤
      2 ^ k *
        (Finset.univ.filter (fun S : ∀ j, Finset (ι j) =>
          ¬ (q ∣ (R.filter (fun x => ∀ j, x j ∈ S j)).card))).card := by
  classical
  rcases hR with ⟨w, hwR⟩
  let Bg := {A : ∀ j, Finset (ι j) // ∀ j, w j ∉ A j}
  let φ : Bg × (Fin k → Bool) → (∀ j, Finset (ι j)) :=
    fun p => cornerTuple w p.1.1 p.2
  let ψ : (∀ j, Finset (ι j)) → Bg × (Fin k → Bool) :=
    fun S =>
      (⟨fun j => (S j).erase (w j), fun j => Finset.notMem_erase (w j) (S j)⟩,
       fun j => decide (w j ∈ S j))
  have hleft : Function.LeftInverse ψ φ := by
    rintro ⟨⟨A, hA⟩, b⟩
    apply Prod.ext
    · apply Subtype.ext
      funext j
      simp only [ψ, φ, cornerTuple]
      cases hbj : b j
      · simp [Finset.erase_eq_of_notMem (hA j)]
      · simp [Finset.erase_insert (hA j)]
    · funext j
      simp only [ψ, φ, cornerTuple]
      cases hbj : b j
      · simp [hA j]
      · simp
  have hright : Function.RightInverse ψ φ := by
    intro S
    funext j
    simp only [ψ, φ, cornerTuple]
    by_cases hmem : w j ∈ S j
    · simp [hmem, Finset.insert_erase hmem]
    · simp [hmem]
  let e : Bg × (Fin k → Bool) ≃ (∀ j, Finset (ι j)) :=
    ⟨φ, ψ, hleft, hright⟩
  have hcard_univ : Fintype.card (∀ j, Finset (ι j)) = ∏ j : Fin k, 2 ^ (Fintype.card (ι j)) := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl ?_
    intro j _
    exact Fintype.card_finset
  have hcard_prod : Fintype.card (∀ j, Finset (ι j)) = Fintype.card Bg * 2 ^ k := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi]
    simp
  -- For each background tuple `A ∈ Bg`, pick a nondivisible corner `b_A`
  let good : Finset (∀ j, Finset (ι j)) :=
    Finset.univ.filter (fun S => ¬ (q ∣ (R.filter (fun x => ∀ j, x j ∈ S j)).card))
  have hex : ∀ A : Bg, ∃ b : Fin k → Bool, cornerTuple w A.1 b ∈ good := by
    intro A
    obtain ⟨b, hb⟩ := hypercube_exists_nondivisible_corner hq R w hwR A.1 A.2
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  choose pick hpick using hex
  let f : Bg → (∀ j, Finset (ι j)) := fun A => cornerTuple w A.1 (pick A)
  have hf_inj : Function.Injective f := by
    intro A₁ A₂ hEq
    have hψ : ψ (f A₁) = ψ (f A₂) := congrArg ψ hEq
    have h1 : (ψ (f A₁)).1 = A₁ := congrArg Prod.fst (hleft (A₁, pick A₁))
    have h2 : (ψ (f A₂)).1 = A₂ := congrArg Prod.fst (hleft (A₂, pick A₂))
    rw [← h1, ← h2, hψ]
  have hf_sub : Finset.univ.image f ⊆ good := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨A, _, rfl⟩
    exact hpick A
  have hbg_le : Fintype.card Bg ≤ good.card := by
    calc Fintype.card Bg
        = (Finset.univ : Finset Bg).card := (Finset.card_univ).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ good.card := Finset.card_le_card hf_sub
  calc ∏ j : Fin k, 2 ^ (Fintype.card (ι j))
      = Fintype.card (∀ j, Finset (ι j)) := hcard_univ.symm
    _ = Fintype.card Bg * 2 ^ k := hcard_prod
    _ = 2 ^ k * Fintype.card Bg := Nat.mul_comm _ _
    _ ≤ 2 ^ k * good.card := Nat.mul_le_mul_left (2 ^ k) hbg_le

/-- Empty relation gives zero count (hence divisible by `q`) on every subset tuple,
certifying one-sided error when the oracle is deterministic. -/
theorem mod_q_count_empty {k q : ℕ} {ι : Fin k → Type*} [∀ j, DecidableEq (ι j)]
    (S : ∀ j, Finset (ι j)) :
    q ∣ ((∅ : Finset (∀ j, ι j)).filter (fun (x : ∀ j, ι j) => ∀ j, x j ∈ S j)).card := by
  simp

/-! ### Part 2: k-OV Coordinate-NAND Circuit Equivalence -/

/-- Exact equivalence between the `k`-OV Boolean circuit predicate (coordinatewise NAND
followed by `ℓ`-way AND) and vanishing of all coordinatewise `0/1` integer products. -/
theorem kOV_predicate_iff {k ℓ : ℕ} (x : Fin k → Fin ℓ → Bool) :
    (∀ r : Fin ℓ, ¬ (∀ j : Fin k, x j r = true)) ↔
      (∀ r : Fin ℓ, (∏ j : Fin k, if x j r then (1 : ℕ) else 0) = 0) := by
  constructor
  · intro h r
    have hne : ∃ j : Fin k, x j r ≠ true := by
      by_contra hall
      push Not at hall
      exact h r hall
    rcases hne with ⟨j₀, hj₀⟩
    have hfalse : x j₀ r = false := by
      cases hx : x j₀ r
      · rfl
      · exact False.elim (hj₀ hx)
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hfalse])
  · intro h r hall
    have hone : (∏ j : Fin k, if x j r then (1 : ℕ) else 0) = 1 :=
      Finset.prod_eq_one (fun j _ => by simp [hall j])
    have hzero := h r
    omega

/-! ### Part 3: Zero-Overflow Two's-Complement k-SUM Equivalence -/

/-- Sign-extended `W`-bit unsigned two's-complement encoding of an `ℓ`-bit signed integer `x`. -/
def signExtendW (ℓ W : ℕ) (x : ℤ) : ℤ :=
  (x % (2 : ℤ) ^ ℓ) + if x < 0 then (2 : ℤ) ^ W - (2 : ℤ) ^ ℓ else 0

/-- For every `ℓ ≥ 1`, `W ≥ ℓ`, and signed `ℓ`-bit integer `x ∈ [-2^(ℓ-1), 2^(ℓ-1))`,
`signExtendW ℓ W x` lies in `[0, 2^W)` and is congruent to `x` modulo `2^W`. -/
theorem twos_complement_sign_extend_mod (ℓ W : ℕ) (hℓ : 1 ≤ ℓ) (hW : ℓ ≤ W) (x : ℤ)
    (hlo : -((2 : ℤ) ^ (ℓ - 1)) ≤ x) (hhi : x < (2 : ℤ) ^ (ℓ - 1)) :
    0 ≤ signExtendW ℓ W x ∧ signExtendW ℓ W x < (2 : ℤ) ^ W ∧
      signExtendW ℓ W x ≡ x [ZMOD (2 : ℤ) ^ W] := by
  have h2l_eq : (2 : ℤ) ^ ℓ = 2 * (2 : ℤ) ^ (ℓ - 1) := by
    have hsub : ℓ = (ℓ - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ]
    ring
  have hpow_le : (2 : ℤ) ^ ℓ ≤ (2 : ℤ) ^ W :=
    pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hW
  have h2lm1_pos : (0 : ℤ) < (2 : ℤ) ^ (ℓ - 1) := by positivity
  unfold signExtendW
  by_cases hx : x < 0
  · have hmod : x % (2 : ℤ) ^ ℓ = x + (2 : ℤ) ^ ℓ := by
      have h1 : 0 ≤ x + (2 : ℤ) ^ ℓ := by linarith
      have h2 : x + (2 : ℤ) ^ ℓ < (2 : ℤ) ^ ℓ := by linarith
      rw [← Int.add_emod_right x ((2 : ℤ) ^ ℓ), Int.emod_eq_of_lt h1 h2]
    simp only [hx, ↓reduceIte, hmod]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Int.ModEq]
    have hsimp : x + (2 : ℤ) ^ ℓ + ((2 : ℤ) ^ W - (2 : ℤ) ^ ℓ) = x + (2 : ℤ) ^ W := by ring
    rw [hsimp, Int.add_emod_right]
  · push Not at hx
    have hmod : x % (2 : ℤ) ^ ℓ = x :=
      Int.emod_eq_of_lt hx (by linarith)
    simp only [not_lt.mpr hx, ↓reduceIte, hmod, add_zero]
    refine ⟨hx, by linarith, Int.ModEq.refl x⟩

/-- Exact zero-overflow `k`-SUM equivalence (Theorem 6.6(c)):
for `ℓ`-bit signed integers `x j ∈ [-2^(ℓ-1), 2^(ℓ-1))` and `W ≥ ℓ` satisfying
`k * 2^(ℓ - 1) < 2^W` (e.g., `W = ℓ + ⌈log₂ k⌉`), the exact integer sum vanishes iff
the `W`-bit modular sum of sign-extended encodings vanishes modulo `2^W`. -/
theorem twos_complement_k_sum_exact (k ℓ W : ℕ) (hℓ : 1 ≤ ℓ) (hW : ℓ ≤ W)
    (hover : (k : ℤ) * (2 : ℤ) ^ (ℓ - 1) < (2 : ℤ) ^ W)
    (x : Fin k → ℤ)
    (hlo : ∀ j, -((2 : ℤ) ^ (ℓ - 1)) ≤ x j)
    (hhi : ∀ j, x j < (2 : ℤ) ^ (ℓ - 1)) :
    (∑ j : Fin k, signExtendW ℓ W (x j)) % (2 : ℤ) ^ W = 0 ↔
      (∑ j : Fin k, x j) = 0 := by
  have hcongr : (∑ j : Fin k, signExtendW ℓ W (x j)) ≡ (∑ j : Fin k, x j) [ZMOD (2 : ℤ) ^ W] := by
    have hstep : ∀ s : Finset (Fin k),
        (∑ j ∈ s, signExtendW ℓ W (x j)) ≡ (∑ j ∈ s, x j) [ZMOD (2 : ℤ) ^ W] := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Int.ModEq.refl]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact Int.ModEq.add
          (twos_complement_sign_extend_mod ℓ W hℓ hW (x a) (hlo a) (hhi a)).2.2 ih
    exact hstep Finset.univ
  rw [Int.ModEq] at hcongr
  rw [hcongr]
  constructor
  · intro hzero
    have hdvd : (2 : ℤ) ^ W ∣ ∑ j : Fin k, x j := Int.dvd_of_emod_eq_zero hzero
    have hsum_lo : -((k : ℤ) * (2 : ℤ) ^ (ℓ - 1)) ≤ ∑ j : Fin k, x j := by
      calc -((k : ℤ) * (2 : ℤ) ^ (ℓ - 1))
          = ∑ _j : Fin k, -((2 : ℤ) ^ (ℓ - 1)) := by
            simp [Finset.sum_const]
        _ ≤ ∑ j : Fin k, x j := Finset.sum_le_sum (fun j _ => hlo j)
    have hsum_hi : ∑ j : Fin k, x j ≤ (k : ℤ) * (2 : ℤ) ^ (ℓ - 1) := by
      calc ∑ j : Fin k, x j
          ≤ ∑ _j : Fin k, (2 : ℤ) ^ (ℓ - 1) := Finset.sum_le_sum (fun j _ => le_of_lt (hhi j))
        _ = (k : ℤ) * (2 : ℤ) ^ (ℓ - 1) := by
            simp [Finset.sum_const]
    rcases hdvd with ⟨q, hq⟩
    have h2W_pos : (0 : ℤ) < (2 : ℤ) ^ W := by positivity
    have hq_zero : q = 0 := by
      by_contra hqne
      have habs : 1 ≤ |q| := Int.one_le_abs hqne
      have hmul : (2 : ℤ) ^ W ≤ |∑ j : Fin k, x j| := by
        rw [hq, abs_mul, abs_of_pos h2W_pos]
        nlinarith
      have hbound : |∑ j : Fin k, x j| ≤ (k : ℤ) * (2 : ℤ) ^ (ℓ - 1) :=
        abs_le.mpr ⟨hsum_lo, hsum_hi⟩
      linarith
    rw [hq, hq_zero, mul_zero]
  · intro hsum
    rw [hsum]
    simp

/-! ### Part 4: Universal Polynomial-Table Exponent Gaps -/

/-- For every constant exponent `α ≥ 1`, choosing `k = ⌊α⌋₊ + 1` satisfies `k ≥ 2` and `α < k`
(breaking the `B^{k - o(1)}` `k`-OV barrier for every polynomial-table STCO exponent `α`). -/
theorem kov_barrier_exponent_strict (α : ℝ) (hα : 1 ≤ α) :
    2 ≤ Nat.floor α + 1 ∧ α < ((Nat.floor α + 1 : ℕ) : ℝ) := by
  have h1 : 1 ≤ Nat.floor α := Nat.le_floor hα
  refine ⟨by omega, ?_⟩
  push_cast
  exact Nat.lt_floor_add_one α

/-- For every constant exponent `α ≥ 1`, choosing `k = 2 * ⌊α⌋₊ + 1` satisfies `k ≥ 3` and
`α < ⌈k / 2⌉` (breaking the `B^{⌈k/2⌉ - o(1)}` `k`-SUM barrier for every constant `α`). -/
theorem ksum_barrier_exponent_strict (α : ℝ) (hα : 1 ≤ α) :
    let k := 2 * Nat.floor α + 1
    3 ≤ k ∧ α < (((k + 1) / 2 : ℕ) : ℝ) := by
  dsimp only
  have h1 : 1 ≤ Nat.floor α := Nat.le_floor hα
  have hhalf : (2 * Nat.floor α + 1 + 1) / 2 = Nat.floor α + 1 := by omega
  refine ⟨by omega, ?_⟩
  rw [hhalf]
  push_cast
  exact Nat.lt_floor_add_one α

end Paper12.FineGrainedBarrier
