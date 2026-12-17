import Mathlib.Tactic

/-!
# Local Anti-Invariant Norm Surjectivity and Coleman Lift Existence

This module formalizes the exact local algebraic theorem guaranteeing that every finite
norm-compatible sequence of anti-invariant principal units in a cyclotomic `ℤ_p`-tower
(`p` odd) extends indefinitely:

1. If `Nm : M' →* M` has cokernel of odd order (e.g., `Gal(L_{n+1}/L_n) ≅ C_p` via local
   class field theory) and an involution `c` acts trivially on `M / im(Nm)`, then every
   anti-invariant element `x ∈ M` (`c x = x⁻¹`) lies in `im(Nm)`.
2. Moreover, if `M'` admits unique square roots commuting with `c` and `Nm` (as holds for
   the principal unit group `U¹(L_{n+1})` at any odd prime `p`), then `x` admits an
   **anti-invariant** norm preimage `z ∈ M'` (`c z = z⁻¹` and `Nm z = x`).
-/

namespace Paper14

/-- If an involution `c` acts trivially on a group `Q` where squaring is injective
    (e.g., any finite group of odd order), then any `q ∈ Q` with `q = q⁻¹` is `1`. -/
theorem eq_one_of_sq_eq_one_of_odd_order {Q : Type*} [Group Q]
    (hodd : ∀ q : Q, q * q = 1 → q = 1) {q : Q} (hinv : q = q⁻¹) : q = 1 := by
  apply hodd q
  calc
    q * q = q * q⁻¹ := by rw [← hinv]
    _ = 1 := mul_inv_cancel q

/-- In a cyclic group of odd order `p` (`p = 2k + 1`), `q^2 = 1 → q = 1`. -/
theorem odd_pow_kills_two_torsion {Q : Type*} [Group Q] {p : ℕ}
    (hp_odd : p % 2 = 1) (hp_exp : ∀ q : Q, q ^ p = 1) :
    ∀ q : Q, q * q = 1 → q = 1 := by
  intro q hq2
  have hsq : q ^ 2 = 1 := by simpa [sq] using hq2
  have hdiv : p = 2 * (p / 2) + 1 := by omega
  have hpow := hp_exp q
  rw [hdiv, pow_succ, pow_mul, hsq, one_pow, one_mul] at hpow
  exact hpow

/-- **Local Anti-Invariant Norm Surjectivity Theorem:**
    Let `Nm : M' →* M` be a group homomorphism with cokernel map `π : M →* Q`
    (`ker π = range Nm`, i.e., `π x = 1 ↔ ∃ y, Nm y = x`).
    Suppose `Q` has odd exponent `p` (`p % 2 = 1`, e.g., `Q ≅ C_3`), and an involution
    `c : M →* M` induces the identity on `Q` (`π (c x) = π x`).
    Then every anti-invariant `x ∈ M` (`c x = x⁻¹`) lies in the image of `Nm`! -/
theorem anti_invariant_mem_norm_image
    {M' M Q : Type*} [CommGroup M'] [CommGroup M] [Group Q]
    (Nm : M' →* M) (π : M →* Q)
    (hker : ∀ x : M, π x = 1 ↔ ∃ y : M', Nm y = x)
    {p : ℕ} (hp_odd : p % 2 = 1) (hp_exp : ∀ q : Q, q ^ p = 1)
    (c : M →* M) (hc_triv : ∀ x : M, π (c x) = π x)
    {x : M} (hanti : c x = x⁻¹) :
    ∃ y : M', Nm y = x := by
  rw [← hker]
  have hinv : π x = (π x)⁻¹ := by
    calc
      π x = π (c x) := (hc_triv x).symm
      _ = π (x⁻¹) := by rw [hanti]
      _ = (π x)⁻¹ := map_inv π x
  exact eq_one_of_sq_eq_one_of_odd_order (odd_pow_kills_two_torsion hp_odd hp_exp) hinv

/-- **Anti-Invariant Preimage Construction (Coleman Lifting Step):**
    Given ANY preimage `y ∈ M'` with `Nm y = x` (where `c x = x⁻¹`), and an involution
    `c' : M' →* M'` lifting `c` (`Nm (c' y) = c (Nm y)`), if `s ∈ M'` is the unique
    square root of `y * (c' y)⁻¹` (so `s^2 = y * (c' y)⁻¹`, as exists uniquely in the
    principal unit group `U¹(L_{n+1})` for any odd prime `p`), then:
    1. `Nm (s^2) = x^2`, so if squaring is injective on `M` (as in `U¹(L_n)` for odd `p`),
       `Nm s = x`!
    2. `c' (s^2) = (s^2)⁻¹`, so if squaring is injective on `M'`, `c' s = s⁻¹`! -/
theorem anti_invariant_coleman_step
    {M' M : Type*} [CommGroup M'] [CommGroup M]
    (Nm : M' →* M) (c' : M' →* M') (c : M →* M)
    (hc'_inv : ∀ z : M', c' (c' z) = z)
    (hcomm : ∀ z : M', Nm (c' z) = c (Nm z))
    (hsq_M : ∀ a b : M, a ^ 2 = b ^ 2 → a = b)
    (hsq_M' : ∀ a b : M', a ^ 2 = b ^ 2 → a = b)
    {x : M} (hanti : c x = x⁻¹)
    {y s : M'} (hy : Nm y = x) (hs : s ^ 2 = y * (c' y)⁻¹) :
    Nm s = x ∧ c' s = s⁻¹ := by
  constructor
  · apply hsq_M
    rw [← map_pow, hs, map_mul, map_inv, hcomm, hy, hanti, inv_inv, sq]
  · apply hsq_M'
    rw [← map_pow, hs, map_mul, map_inv, hc'_inv, inv_pow, hs]
    group

/-- **Infinite Coleman Tower Existence by Recursion:**
    Given a projective system of principal unit groups `U n` (with involutions `c n` and
    norm maps `Nm n : U (n+1) →* U n`) satisfying the local lifting step at every level `n`,
    any anti-invariant base element `x₀ ∈ U 0` extends to an infinite norm-compatible
    anti-invariant sequence `seq : ∀ n, U n`! -/
theorem infinite_anti_invariant_tower
    (U : ℕ → Type*) [∀ n, CommGroup (U n)]
    (Nm : ∀ n, U (n + 1) →* U n)
    (c : ∀ n, U n →* U n)
    (hstep : ∀ n (x : U n), c n x = x⁻¹ → ∃ y : U (n + 1), Nm n y = x ∧ c (n + 1) y = y⁻¹)
    (x₀ : U 0) (hx₀ : c 0 x₀ = x₀⁻¹) :
    ∃ seq : ∀ n, U n, seq 0 = x₀ ∧ ∀ n, Nm n (seq (n + 1)) = seq n ∧ c n (seq n) = (seq n)⁻¹ := by
  let P : ∀ n, { x : U n // c n x = x⁻¹ } :=
    Nat.rec ⟨x₀, hx₀⟩ (fun n prev =>
      let h := hstep n prev.1 prev.2
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
  refine ⟨fun n => (P n).1, rfl, fun n => ?_⟩
  refine ⟨?_, (P n).2⟩
  exact (Classical.choose_spec (hstep n (P n).1 (P n).2)).1

end Paper14
