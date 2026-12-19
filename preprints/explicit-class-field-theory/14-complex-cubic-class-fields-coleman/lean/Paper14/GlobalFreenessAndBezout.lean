import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup

/-!
# Global Minus-Unit Freeness Core and Two-Prime Smoothing Removal Identity

This module formalizes:
1. The exact two-prime group-ring Bézout identity in `ℤ[X] / (X^27 - 1)`:
       `a(X) · (-13 - X) + b(X) · (X^21 - 17) = 2`
   which eliminates both smoothing primes `𝔞₁₃` and `𝔞₁₇` simultaneously with integer
   exponents across all tower levels `m ∣ 27` (`R ∈ {1, 9, 27, 81}`).
2. The exact algebraic Jordan-block freeness criterion underlying Theorem 4
   (`U_n⁻ ≃ ℤ₃[G_n]`): for a finite-dimensional vector space `V` of dimension `m` with a
   nilpotent operator `N` (`N^m = 0`) satisfying `dim(ker N) = 1`, we prove `N^{m-1} ≠ 0`
   and `dim(ker N^k) = k` for all `0 ≤ k ≤ m` — forcing a single Jordan block `k[T]/(T^m)`!
3. The finite `p`-group trivial-fixed-point vanishing criterion (proving `Cl(H_n)[3^∞]⁻ = 0`
   once the ambiguous `3`-class group vanishes).
-/

namespace Paper14

/-! ### Part 1: Exact Two-Prime Group-Ring Bézout Identity mod `(X^27 - 1)` -/

/-- Exact circular convolution in `ℤ[X] / (X^27 - 1)` for lists of length 27. -/
def circMul27 (a b : List ℤ) : List ℤ :=
  (List.range 27).map fun k =>
    (List.range 27).foldl (fun acc i =>
      let j := (k + 27 - i) % 27
      acc + a.getD i 0 * b.getD j 0) 0

def listAdd27 (a b : List ℤ) : List ℤ :=
  (List.range 27).map fun k => a.getD k 0 + b.getD k 0

/-- **Exact Two-Prime Smoothing Removal Identity in `ℤ[X]/(X^27 - 1)`:**
    `a(X) * (-13 - X) + b(X) * (X^21 - 17) ≡ 2 (mod X^27 - 1)`.
    Descends to every quotient `ℤ[X]/(X^m - 1)` with `m ∣ 27` (`m ∈ {1, 3, 9, 27}`). -/
theorem two_prime_bezout_mod27 :
    let a : List ℤ := [
      6, 3, 8, -6, 4, 4, -6, 8, -7,
      3, 6, -7, 8, 5, -3, 3, 5, 0,
      7, -7, 1, -3, 0, -7, -7, -1, -8]
    let b : List ℤ := [
      -4, -3, -6, 4, -3, -3, 4, -6, 5,
      -2, -5, 5, -6, -4, 2, -2, -4, 0,
      -5, 5, 0, 2, 0, 5, 6, 1, 6]
    let D13 : List ℤ := (-13) :: (-1) :: List.replicate 25 0
    let D17 : List ℤ := (-17) :: (List.replicate 20 0 ++ [1] ++ List.replicate 5 0)
    let two : List ℤ := 2 :: List.replicate 26 0
    listAdd27 (circMul27 a D13) (circMul27 b D17) = two := by
  decide

/-! ### Part 1b: Universal All-Layers Odd-`m` Two-Prime Bézout Identity and Coprimality -/

/-- Geometric alternating sum identity in any commutative ring:
    `(p + X) * ∑_{k=0}^{m-1} p^{m-1-k} (-X)^k = p^m - (-X)^m`. -/
private lemma alternating_geom_sum {R : Type*} [CommRing R] (p X : R) (m : ℕ) :
    (p + X) * (∑ k ∈ Finset.range m, p ^ (m - 1 - k) * (-X) ^ k) = p ^ m - (-X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    have hshift :
        ∑ k ∈ Finset.range m, p ^ (m - k) * (-X) ^ k =
          p * ∑ k ∈ Finset.range m, p ^ (m - 1 - k) * (-X) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < m := Finset.mem_range.mp hk
      have he : m - k = (m - 1 - k) + 1 := by omega
      rw [he, pow_succ]
      ring
    have hsplit :
        (p + X) * (∑ k ∈ Finset.range m, p ^ (m - k) * (-X) ^ k + p ^ (m - m) * (-X) ^ m) =
          p * ((p + X) * ∑ k ∈ Finset.range m, p ^ (m - 1 - k) * (-X) ^ k) +
          (p + X) * (-X) ^ m := by
      rw [Nat.sub_self, pow_zero, one_mul, hshift]
      ring
    rw [hsplit, ih, pow_succ, pow_succ]
    ring

/-- **Universal All-Layers Two-Prime Smoothing Removal Identity (Proposition 3.5(a)):**
    In ANY commutative ring `R` with an element `X` satisfying `X ^ m = 1` for odd `m`,
    whenever `u * (p ^ m + 1) + v * (q - 1) = 2`, the explicit closed-form group-ring
    elements `a(X) = -u * ∑_{k=0}^{m-1} p^{m-1-k} (-X)^k` and `b = -v` satisfy
    `a(X) * (-p - X) + b * (1 - q) = 2` identically! -/
theorem all_layers_two_prime_bezout {R : Type*} [CommRing R]
    (p q u v X : R) {m : ℕ} (hm : Odd m) (hXm : X ^ m = 1)
    (hbez : u * (p ^ m + 1) + v * (q - 1) = 2) :
    (-u * ∑ k ∈ Finset.range m, p ^ (m - 1 - k) * (-X) ^ k) * (-p - X) +
      (-v) * (1 - q) = 2 := by
  have hgeom := alternating_geom_sum p X m
  have hneg : (-X) ^ m = -(X ^ m) := hm.neg_pow X
  have hfactor :
      (-u * ∑ k ∈ Finset.range m, p ^ (m - 1 - k) * (-X) ^ k) * (-p - X) =
        u * ((p + X) * ∑ k ∈ Finset.range m, p ^ (m - 1 - k) * (-X) ^ k) := by
    ring
  rw [hfactor, hgeom, hneg, hXm]
  calc
    u * (p ^ m - -1) + (-v) * (1 - q)
        = u * (p ^ m + 1) + v * (q - 1) := by ring
    _ = 2 := hbez

/-- **All-Layers Coprimality of `13^(3^n) + 1` with `d(H̃_n) = {3, 11, 31}` and `v_2 = 1`:**
    For EVERY `n : ℕ`, `13^(3^n) ≡ 1 (mod 4)` (forcing `v_2(13^(3^n) + 1) = 1`),
    `13^(3^n) ≡ 1 (mod 3)`, `13^(3^n) + 1 ≢ 0 (mod 11)`, and `13^(3^n) + 1 ≢ 0 (mod 31)`. -/
theorem thirteen_pow_three_pow_coprime (n : ℕ) :
    (13 : ZMod 4) ^ (3 ^ n) = 1 ∧
    (13 : ZMod 3) ^ (3 ^ n) = 1 ∧
    (13 : ZMod 11) ^ (3 ^ n) + 1 ≠ 0 ∧
    (13 : ZMod 31) ^ (3 ^ n) + 1 ≠ 0 := by
  have h4 : (13 : ZMod 4) ^ (3 ^ n) = 1 := by
    have h1 : (13 : ZMod 4) = 1 := by decide
    rw [h1, one_pow]
  have h3 : (13 : ZMod 3) ^ (3 ^ n) = 1 := by
    have h1 : (13 : ZMod 3) = 1 := by decide
    rw [h1, one_pow]
  have h3_mod30 : ∀ k : ℕ,
      3 ^ k % 30 = 1 ∨ 3 ^ k % 30 = 3 ∨ 3 ^ k % 30 = 9 ∨
      3 ^ k % 30 = 27 ∨ 3 ^ k % 30 = 21 := by
    intro k
    induction k with
    | zero => left; decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h | h | h | h <;> rw [h] <;> decide
  have h3_mod10 : ∀ k : ℕ,
      3 ^ k % 10 = 1 ∨ 3 ^ k % 10 = 3 ∨ 3 ^ k % 10 = 9 ∨ 3 ^ k % 10 = 7 := by
    intro k
    have hm := h3_mod30 k
    have hdiv : 3 ^ k % 10 = (3 ^ k % 30) % 10 := by
      have : 10 ∣ 30 := by decide
      exact (Nat.mod_mod_of_dvd (3 ^ k) this).symm
    rw [hdiv]
    rcases hm with h | h | h | h | h <;> rw [h] <;> decide
  have h11 : (13 : ZMod 11) ^ (3 ^ n) + 1 ≠ 0 := by
    have hord : (13 : ZMod 11) ^ 10 = 1 := by decide
    have hred : (13 : ZMod 11) ^ (3 ^ n) = (13 : ZMod 11) ^ (3 ^ n % 10) := by
      conv_lhs => rw [← Nat.div_add_mod (3 ^ n) 10, pow_add, pow_mul, hord, one_pow, one_mul]
    rw [hred]
    rcases h3_mod10 n with h | h | h | h <;> rw [h] <;> decide
  have h31 : (13 : ZMod 31) ^ (3 ^ n) + 1 ≠ 0 := by
    have hord : (13 : ZMod 31) ^ 30 = 1 := by decide
    have hred : (13 : ZMod 31) ^ (3 ^ n) = (13 : ZMod 31) ^ (3 ^ n % 30) := by
      conv_lhs => rw [← Nat.div_add_mod (3 ^ n) 30, pow_add, pow_mul, hord, one_pow, one_mul]
    rw [hred]
    rcases h3_mod30 n with h | h | h | h | h <;> rw [h] <;> decide
  exact ⟨h4, h3, h11, h31⟩

/-! ### Part 2: Jordan-Block Single-Cycle Freeness Criterion (Theorem 4 Core) -/

/-- For any linear map `N : V →ₗ[k] V` on a finite-dimensional vector space `V`,
    `finrank (ker (N^(j+1))) ≤ finrank (ker (N^j)) + finrank (ker N)`. -/
theorem finrank_ker_pow_succ_le {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (N : V →ₗ[k] V) (j : ℕ) :
    Module.finrank k (LinearMap.ker (N ^ (j + 1))) ≤
      Module.finrank k (LinearMap.ker (N ^ j)) + Module.finrank k (LinearMap.ker N) := by
  -- Restrict N^j to ker (N^(j+1)): its kernel is ker (N^j) ∩ ker (N^(j+1)) = ker (N^j),
  -- and its range lands inside ker N!
  let K1 := LinearMap.ker (N ^ (j + 1))
  let f : K1 →ₗ[k] V := (N ^ j).comp K1.subtype
  have hker_le : LinearMap.ker f ≤ Submodule.comap K1.subtype (LinearMap.ker (N ^ j)) := by
    intro x hx
    exact hx
  have hrange_le : LinearMap.range f ≤ LinearMap.ker N := by
    rintro y ⟨⟨x, hx⟩, rfl⟩
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.coe_subtype] at hx ⊢
    have hpow : N ((N ^ j) x) = (N ^ (j + 1)) x := by
      rw [pow_succ']
      rfl
    rw [hpow]
    exact hx
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  have h1 : Module.finrank k (LinearMap.range f) ≤ Module.finrank k (LinearMap.ker N) :=
    Submodule.finrank_mono hrange_le
  have hker_eq : Module.finrank k (LinearMap.ker f) ≤ Module.finrank k (LinearMap.ker (N ^ j)) := by
    have hinj : Function.Injective (K1.subtype.comp (LinearMap.ker f).subtype) :=
      K1.injective_subtype.comp (LinearMap.ker f).injective_subtype
    have hle : LinearMap.range (K1.subtype.comp (LinearMap.ker f).subtype) ≤ LinearMap.ker (N ^ j) := by
      rintro y ⟨⟨⟨x, _⟩, hx⟩, rfl⟩
      exact hx
    calc
      Module.finrank k (LinearMap.ker f)
          = Module.finrank k (LinearMap.range (K1.subtype.comp (LinearMap.ker f).subtype)) :=
            (LinearEquiv.ofInjective _ hinj).finrank_eq
      _ ≤ Module.finrank k (LinearMap.ker (N ^ j)) := Submodule.finrank_mono hle
  have hK1 : Module.finrank k K1 = Module.finrank k (LinearMap.ker (N ^ (j + 1))) := rfl
  omega

/-- By induction, `finrank (ker (N^j)) ≤ j * finrank (ker N)` for every `j`. -/
theorem finrank_ker_pow_le_mul {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (N : V →ₗ[k] V) (j : ℕ) :
    Module.finrank k (LinearMap.ker (N ^ j)) ≤ j * Module.finrank k (LinearMap.ker N) := by
  induction j with
  | zero =>
    have h0 : LinearMap.ker (N ^ 0) = ⊥ := by
      ext x
      simp [pow_zero]
    rw [h0, finrank_bot, zero_mul]
  | succ j ih =>
    have hstep := finrank_ker_pow_succ_le N j
    calc
      Module.finrank k (LinearMap.ker (N ^ (j + 1)))
          ≤ Module.finrank k (LinearMap.ker (N ^ j)) + Module.finrank k (LinearMap.ker N) := hstep
      _ ≤ j * Module.finrank k (LinearMap.ker N) + Module.finrank k (LinearMap.ker N) := by omega
      _ = (j + 1) * Module.finrank k (LinearMap.ker N) := by ring

/-- **Exact Jordan-Block Kernel Dimensions:**
    If `dim V = m`, `N^m = 0`, and `dim (ker N) = 1`, then `dim (ker (N^j)) = j`
    for every `0 ≤ j ≤ m`. -/
theorem finrank_ker_pow_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (N : V →ₗ[k] V) {m : ℕ}
    (hdim : Module.finrank k V = m)
    (hnil : N ^ m = 0)
    (hker1 : Module.finrank k (LinearMap.ker N) = 1)
    {j : ℕ} (hj : j ≤ m) :
    Module.finrank k (LinearMap.ker (N ^ j)) = j := by
  have hle : Module.finrank k (LinearMap.ker (N ^ j)) ≤ j := by
    have h := finrank_ker_pow_le_mul N j
    rw [hker1, mul_one] at h
    exact h
  have hstep_iter : ∀ t : ℕ,
      Module.finrank k (LinearMap.ker (N ^ (j + t))) ≤
        Module.finrank k (LinearMap.ker (N ^ j)) + t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hsucc := finrank_ker_pow_succ_le N (j + t)
      rw [hker1] at hsucc
      have hrw : j + (t + 1) = (j + t) + 1 := by omega
      rw [hrw]
      omega
  have hm_eq : j + (m - j) = m := Nat.add_sub_of_le hj
  have hge := hstep_iter (m - j)
  rw [hm_eq] at hge
  have htop : LinearMap.ker (N ^ m) = ⊤ := by
    ext x
    simp [hnil]
  rw [htop, finrank_top, hdim] at hge
  omega

/-- **Single Jordan Block Criterion (Exact Algebraic Core of Global Freeness `U_n⁻ ≃ ℤ₃[G_n]`):**
    If `dim V = m` (`m ≥ 1`) and `dim (ker N) = 1`, then `N^(m - 1) ≠ 0`.
    Combined with nilpotence `N^m = 0`, any vector `v ∉ ker (N^(m-1))` gives a basis
    `{v, Nv, ..., N^{m-1}v}`, making `V` a free rank-1 module over `k[T]/(T^m)`. -/
theorem single_jordan_block_nonvanishing {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (N : V →ₗ[k] V) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank k V = m)
    (hker1 : Module.finrank k (LinearMap.ker N) = 1) :
    N ^ (m - 1) ≠ 0 := by
  intro hzero
  have htop : LinearMap.ker (N ^ (m - 1)) = ⊤ := by
    ext x
    simp [hzero]
  have hle := finrank_ker_pow_le_mul N (m - 1)
  rw [htop, finrank_top, hdim, hker1, mul_one] at hle
  omega

/-- **Finite `p`-Group Ambiguous-Class Vanishing Criterion:**
    If a finite `p`-group `G` acts on a finite `p`-group `A` (represented as a finite set with
    cardinality `p^r`) and has exactly one fixed point (the identity `1 ∈ A`), then `|A| = 1`,
    i.e., `A` is trivial (`Cl(H_n)[3^∞]⁻ = 0`)! -/
theorem pgroup_trivial_of_unique_fixed_point {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [MulAction G A] {p : ℕ} [Fact p.Prime] [Fintype (MulAction.fixedPoints G A)]
    (hG : IsPGroup p G)
    (hA_pow : ∃ r : ℕ, Fintype.card A = p ^ r)
    (hfix : Fintype.card (MulAction.fixedPoints G A) = 1) :
    Fintype.card A = 1 := by
  rcases hA_pow with ⟨r, hr⟩
  have hmod := hG.card_modEq_card_fixedPoints A
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hr, hfix] at hmod
  cases r with
  | zero => simpa using hr
  | succ k =>
    exfalso
    have hp : 1 < p := Fact.out (p := p.Prime) |>.one_lt
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    have h0 : p ^ (k + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp
    have heq : p ^ (k + 1) % p = 1 % p := hmod
    rw [h0, h1] at heq
    exact zero_ne_one heq

end Paper14
