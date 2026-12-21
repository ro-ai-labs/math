import Mathlib.Tactic
import Paper9.EisensteinSczechDescent

/-!
# Paper 10, Module 1: Coboundary Contraction, Unconditional `U_p`-Fixed Uniqueness,
# First-Order Weight-`(2+ε)` Overconvergent Right Actions, Two-Chart Automorphy Cancellation,
# Teichmüller Central Extension, and Exact `Γ_0(2p)` Spectral Equivalence (`U_p = 1 ↔ W_p = -1`)

Proves inside the pure Lean 4.36.0 kernel (`0` sorry, `0` nonstandard axioms, zero `native_decide`):
1. **Act I — Abstract Coboundary Contraction, `U_p`-Fixed Uniqueness, Modular-Symbol Fixedness & Bruhat–Tits Depth `p^n`:**
   - `right_cocycle_Up_on_coboundary`: `U_p(d ν) = d(∑ b, ν · g_b)` for every right monoid action.
   - `coboundary_zeroth_moment_zero`: every coboundary lies in the kernel of specialization `ρ`.
   - `zero_moment_Up_fil_contraction` and `crit_eigen_Up_fil_contraction`: proves for ALL `p ≥ 2`,
     `k ≥ 1`, `b : ℤ`, that `δ ∈ Fil^k` contracts higher moments `1 ≤ j < k + 1` into `p^(k + 1 - j) ℤ`
     (both for `δ_0 = 0` and for critical-slope `U_p`-eigenvalue `p` where `(U_p δ)_0 ∈ p^(k+1) ℤ`).
   - `Up_fixed_cocycle_unique_mod_Fil`: proves by induction that any two `U_p`-fixed cocycles
     sharing the same specialization agree identically modulo `Fil^M` for every `M : ℕ`.
   - `modular_symbol_basepoint_Up_fixed` and `modular_symbol_Wp_chart_coboundary_and_eps_odd_mass`:
     proves that ANY `Γ̃_0^{(p)}(2)`-equivariant modular symbol yields a literally `U_p`-fixed
     basepoint-`∞` cocycle on `ℤ_p` (from `g_a⁻¹ ∞ = ∞`), differs on `W_p(ℤ_p)` by the explicit
     coboundary `d ν` of `ν = μ{1/2 → ∞}`, and has `ν(ℤ_p) = 0` from `ε`-oddness!
   - `bruhat_tits_intertwining_pow_n`: exact `g_{a,n} * γ = γ_{a,n} * g_{b,n}` intertwining and
     determinant / level preservation for arbitrary Bruhat–Tits depth `q = p^n`.
2. **Act II — First-Order Weight-`(2+ε)` Right Actions & Order-2 Elliptic Lifting:**
   - `deformedRightAddAction`: given a right action `A` and a derivation-twist `T` obeying
     `T(m, g₁ g₂) = A(T(m, g₁), g₂) + T(A(m, g₁), g₂)`, constructs a genuine `Paper9.RightAddAction`
     on `M × M`, immediately inheriting `Paper9.right_cocycle_Up_preserves_cocycle` and
     `Paper9.right_cocycle_Up_preserves_elliptic_order2`.
   - `deformed_elliptic_twist_inv` and `deformed_elliptic_order2_lift`: proves that for any
     involution `E^2 = 1` with `A.act m₀ E = -m₀`, `η := T.twist m₀ E` satisfies `A.act η E = η`
     and `2 • m₁ = -η` yields an exact deformed order-2 relation `(m₀, m₁) + (m₀, m₁) |_{2+ε} E = 0`.
3. **Two-Chart Automorphy Cancellation & Exact Teichmüller Central Extension:**
   - `mobius_j_cocycle_identity`, `mobius_s_composition_identity`, `chart1_section_automorphy`,
     `chart2_section_automorphy`, and `linear_form_automorphy`: universal polynomial/field
     automorphy identities for Chart 1 (`s₁(z) = (-z, 1)`) and Chart 2 (`s₂(z) = -W_p(-z, 1)`).
   - `two_chart_log_automorphy_cancellation`: exact additive cancellation of the `log_p(a + cz)`
     and `log_p(a_W + c_W z)` defects under conjugation by `g ∈ Γ_0(2p)`.
   - `teichmuller_central_ext_conjugation`: proves for the finite-order Teichmüller cochain
     `τ(γ₁ γ₂) = τ(γ₁) τ(γ₂) ω(γ₂)^{2 φ(γ₁)}` that
     `τ(g γ g⁻¹) = τ(γ) · ω(γ)^{2 φ(g)} · ω(g)^{-2 φ(γ)}`.
4. **Canonical Uniqueness via Exact `Γ_0(2p)` Spectral Equivalence (`U_p = 1 ↔ W_p = -1`):**
   - `spectral_equivalence_from_matrix_ids`: for ANY integer matrices `U, W` satisfying
     `(W + I)(U - p I) = 0` and `(U - I)(W - I) = 0`, over EVERY commutative ring `R` where `2`
     and `p - 1` are non-zero-divisors (including `ℚ`, `ℤ_p`, `ℚ_p`), `U v = v ↔ W v = -v`!
   - Exact pure-kernel matrix certificates for `Γ_0(6)` (`p = 3`), `Γ_0(10)` (`p = 5`), and
     `Γ_0(14)` (`p = 7`), proving `(U_p - I)(U_p - p I) = 0`, `W_p^2 = I`,
     `(W_p + I)(U_p - p I) = 0`, `(U_p - I)(W_p - I) = 0`, and therefore canonical lift-independence
     of `μ₁(γ)_0 + μ₁(W_p γ W_p⁻¹)_0` (`canonical_uniqueness_via_Wp_anti_invariance`).
5. **Cusp detection and change of level.**
   - `deformed_Up_defect_mass_zero` derives zero mass from generation by one translation
     and finite-order elements, together with the coset identities at the translation.
   - `degeneracy_Up_commutator`, `degeneracy_neumann_sum` and `degeneracy_Up_fixed`
     identify the commutator and correct it by a coboundary given a convergent series.
   - `degeneracy_chart_transport` and `degeneracy_chart_pairing` track the potentials
     at a fixed point. The next three theorems verify the period arithmetic.
6. **Transfer at tame level two.**
   - `transfer_period_formula` and `transfer_Wp_translation` give the transfer
     formula and the matrix identity for the cusp period.
   - `transfer_spectral_equivalence` and `transfer_defect_saturation` deduce the
     spectral criterion and integrality from the transfer identity.
-/

namespace Paper10

open Paper9

/-! ## 1. Act I: Coboundary Elimination, Filtered Contraction & Bruhat–Tits Depth `p^n` -/

section CoboundaryAndContraction

variable {G M : Type*} [Monoid G] [AddCommGroup M]

/-- Right 1-coboundary `d ν (γ) := ν · ι(γ) - ν`. -/
def rightCoboundary {H : Type*} [Monoid H] (A : RightAddAction G M) (ι : H →* G) (ν : M) : H → M :=
  fun γ => A.act ν (ι γ) - ν

/-- Every right 1-coboundary is a right 1-cocycle. -/
theorem rightCoboundary_isRightCocycle {H : Type*} [Monoid H]
    (A : RightAddAction G M) (ι : H →* G) (ν : M) :
    IsRightCocycle A ι (rightCoboundary A ι ν) := by
  intro γ₁ γ₂
  simp only [rightCoboundary, map_mul, A.act_mul, sub_eq_add_neg, A.act_add, A.act_neg]
  abel

/-- **THEOREM (Exact `U_p` Action on Coboundaries):**
For any right monoid action `A` and double-coset family `g a * ι γ = ι (trans γ a) * g (perm γ a)`,
`U_p(d ν) = d(∑ b : Fin p, ν · g b)` identically. -/
theorem right_cocycle_Up_on_coboundary
    {H : Type*} [Monoid H] {p : ℕ}
    (A : RightAddAction G M) (ι : H →* G)
    (g : Fin p → G)
    (trans : H → Fin p → H)
    (perm : H → Fin p ≃ Fin p)
    (h_intertwine : ∀ γ a, g a * ι γ = ι (trans γ a) * g (perm γ a))
    (ν : M) (γ : H) :
    (∑ a : Fin p, A.act (rightCoboundary A ι ν (trans γ a)) (g (perm γ a))) =
    rightCoboundary A ι (∑ b : Fin p, A.act ν (g b)) γ := by
  have hterm : ∀ a : Fin p,
      A.act (rightCoboundary A ι ν (trans γ a)) (g (perm γ a)) =
      A.act (A.act ν (g a)) (ι γ) - A.act ν (g (perm γ a)) := by
    intro a
    simp only [rightCoboundary, sub_eq_add_neg, A.act_add, A.act_neg, ← A.act_mul,
      ← h_intertwine γ a]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [rightCoboundary, A.act_sum]
  congr 1
  exact Equiv.sum_comp (perm γ) (fun b => A.act ν (g b))

/-- Every right 1-coboundary vanishes under any `ι`-invariant specialization map `ρ : M →+ R`. -/
theorem coboundary_zeroth_moment_zero
    {H R : Type*} [Monoid H] [AddCommGroup R]
    (A : RightAddAction G M) (ι : H →* G)
    (ρ : M →+ R) (hρ : ∀ m γ, ρ (A.act m (ι γ)) = ρ m)
    (ν : M) (γ : H) :
    ρ (rightCoboundary A ι ν γ) = 0 := by
  simp only [rightCoboundary, map_sub, hρ, sub_self]

/-- **THEOREM (Exact Filtered `U_p` Contraction on Zero-Specialization Moments):**
For ANY `p : ℕ` (`p ≥ 2`), any filtration depth `k ≥ 1`, any `b : ℤ`, and any moment sequence
`δ : ℕ → ℤ` with `δ 0 = 0` and `∀ i < k, (p : ℤ)^(k - i) ∣ δ i`, every moment `j < k + 1` of
`(δ | g_b)_j = ∑_{i=0}^j C(j, i) b^(j-i) p^i δ_i` is divisible by `p^(k + 1 - j)`. -/
theorem zero_moment_Up_fil_contraction
    (p k : ℕ) (hk : 1 ≤ k) (b : ℤ) (δ : ℕ → ℤ)
    (hδ0 : δ 0 = 0)
    (hfil : ∀ i : ℕ, i < k → (p : ℤ) ^ (k - i) ∣ δ i) :
    ∀ j : ℕ, j < k + 1 →
      (p : ℤ) ^ (k + 1 - j) ∣
        ∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℤ) * b ^ (j - i) * (p : ℤ) ^ i * δ i := by
  intro j hj
  apply Finset.dvd_sum
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hi0 : i = 0
  · subst hi0
    simp [hδ0]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    by_cases hik : i < k
    · rcases hfil i hik with ⟨q, hq⟩
      have hexp : k + 1 - j ≤ k := by omega
      have hterm :
          (Nat.choose j i : ℤ) * b ^ (j - i) * (p : ℤ) ^ i * δ i =
          (p : ℤ) ^ k * ((Nat.choose j i : ℤ) * b ^ (j - i) * q) := by
        rw [hq]
        have hp_eq : (p : ℤ) ^ i * (p : ℤ) ^ (k - i) = (p : ℤ) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hik)]
        calc
          (Nat.choose j i : ℤ) * b ^ (j - i) * (p : ℤ) ^ i * ((p : ℤ) ^ (k - i) * q)
              = ((p : ℤ) ^ i * (p : ℤ) ^ (k - i)) * ((Nat.choose j i : ℤ) * b ^ (j - i) * q) := by ring
          _ = (p : ℤ) ^ k * ((Nat.choose j i : ℤ) * b ^ (j - i) * q) := by rw [hp_eq]
      rw [hterm]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) _
    · have hik_eq : i = k := by omega
      have hjk_eq : j = k := by omega
      rw [hik_eq, hjk_eq]
      have hexp : k + 1 - k ≤ k := by omega
      have hterm :
          (Nat.choose k k : ℤ) * b ^ (k - k) * (p : ℤ) ^ k * δ k =
          (p : ℤ) ^ k * ((Nat.choose k k : ℤ) * b ^ (k - k) * δ k) := by ring
      rw [hterm]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) _

/-- **THEOREM (Abstract `U_p`-Fixed Uniqueness Modulo `Fil^M`):**
Let `Z` be an additive commutative group with a specialization homomorphism `ρ : Z →+ R`, an
additive Hecke operator `U : Z →+ Z`, and a filtration `Fil : ℕ → AddSubgroup Z` such that
`ker ρ ⊆ Fil 0` and `U` maps `(ker ρ ∩ Fil k)` into `Fil (k + 1)` for every `k : ℕ`.
Then any two `U`-fixed elements `κ₁, κ₂ ∈ Z` with `ρ κ₁ = ρ κ₂` satisfy `κ₁ - κ₂ ∈ Fil M`
for EVERY `M : ℕ` (and in particular are equal in the `Fil`-separated completion). -/
theorem Up_fixed_cocycle_unique_mod_Fil
    {Z R : Type*} [AddCommGroup Z] [AddCommGroup R]
    (ρ : Z →+ R) (U : Z →+ Z) (Fil : ℕ → AddSubgroup Z)
    (h0 : ∀ δ : Z, ρ δ = 0 → δ ∈ Fil 0)
    (hstep : ∀ k : ℕ, ∀ δ : Z, ρ δ = 0 → δ ∈ Fil k → U δ ∈ Fil (k + 1))
    (κ₁ κ₂ : Z) (hfix1 : U κ₁ = κ₁) (hfix2 : U κ₂ = κ₂) (hspec : ρ κ₁ = ρ κ₂) :
    ∀ M : ℕ, κ₁ - κ₂ ∈ Fil M := by
  have hρ : ρ (κ₁ - κ₂) = 0 := by rw [map_sub, hspec, sub_self]
  have hU : U (κ₁ - κ₂) = κ₁ - κ₂ := by rw [map_sub, hfix1, hfix2]
  intro M
  induction M with
  | zero => exact h0 (κ₁ - κ₂) hρ
  | succ k ih =>
    rw [← hU]
    exact hstep k (κ₁ - κ₂) hρ ih

/-- **THEOREM (Arbitrary-Depth `q = p^n` Bruhat–Tits Matrix Intertwining):**
For any integers `q, a, b, r` and `γ = [[A, B], [C, D]]` satisfying `B + a*D - b*(A + a*C) = q * r`,
the Bruhat–Tits ball matrices `g_{a,q} = [[1, a], [0, q]]` and `g_{b,q} = [[1, b], [0, q]]` satisfy
exact intertwining `g_{a,q} * γ = γ_a * g_{b,q}` with `det(γ_a) = det(γ)` and `q * C` lower-left entry. -/
theorem bruhat_tits_intertwining_pow_n
    (q a b r A B C D : ℤ)
    (hdiv : B + a * D - b * (A + a * C) = q * r) :
    let g_a : Matrix (Fin 2) (Fin 2) ℤ := !![1, a; 0, q]
    let g_b : Matrix (Fin 2) (Fin 2) ℤ := !![1, b; 0, q]
    let γ : Matrix (Fin 2) (Fin 2) ℤ := !![A, B; C, D]
    let γ_a : Matrix (Fin 2) (Fin 2) ℤ := !![A + a * C, r; q * C, D - b * C]
    g_a * γ = γ_a * g_b ∧ γ_a.det = γ.det := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · simp [Matrix.det_fin_two]
    have h1 : r * (q * C) = (B + a * D - b * (A + a * C)) * C := by
      calc r * (q * C) = (q * r) * C := by ring
        _ = (B + a * D - b * (A + a * C)) * C := by rw [← hdiv]
    linarith [h1]

/-- **THEOREM (Filtered `U_p` Contraction on Critical-Slope (`U_p = p`) Defects):**
Generalizes `zero_moment_Up_fil_contraction` to nonzero zeroth moments `δ 0 ∈ p^k ℤ` (as arise
when lifting a weight-`(2+ε)` seed whose obstruction `e₁ ρ(b) = 0`, so `U_p^k ρ(b) = p^k ρ(b)`):
for every `j` with `1 ≤ j < k + 1`, EVERY term `0 ≤ i ≤ j` of `(δ | g_b)_j` (including `i = 0`!)
is divisible by `p^(k + 1 - j)`. Combined with `(U_p δ)_0 ∈ p^(k + 1) ℤ`, this yields
`U_p δ ∈ Fil^(k + 1)` inductively. -/
theorem crit_eigen_Up_fil_contraction
    (p k : ℕ) (hk : 1 ≤ k) (b : ℤ) (δ : ℕ → ℤ)
    (hfil : ∀ i : ℕ, i < k → (p : ℤ) ^ (k - i) ∣ δ i) :
    ∀ j : ℕ, 1 ≤ j → j < k + 1 →
      (p : ℤ) ^ (k + 1 - j) ∣
        ∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℤ) * b ^ (j - i) * (p : ℤ) ^ i * δ i := by
  intro j hj1 hjk
  apply Finset.dvd_sum
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hik : i < k
  · rcases hfil i hik with ⟨q, hq⟩
    have hexp : k + 1 - j ≤ k := by omega
    have hterm :
        (Nat.choose j i : ℤ) * b ^ (j - i) * (p : ℤ) ^ i * δ i =
        (p : ℤ) ^ k * ((Nat.choose j i : ℤ) * b ^ (j - i) * q) := by
      rw [hq]
      have hp_eq : (p : ℤ) ^ i * (p : ℤ) ^ (k - i) = (p : ℤ) ^ k := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hik)]
      calc
        (Nat.choose j i : ℤ) * b ^ (j - i) * (p : ℤ) ^ i * ((p : ℤ) ^ (k - i) * q)
            = ((p : ℤ) ^ i * (p : ℤ) ^ (k - i)) * ((Nat.choose j i : ℤ) * b ^ (j - i) * q) := by ring
        _ = (p : ℤ) ^ k * ((Nat.choose j i : ℤ) * b ^ (j - i) * q) := by rw [hp_eq]
    rw [hterm]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) _
  · have hik_eq : i = k := by omega
    have hjk_eq : j = k := by omega
    rw [hik_eq, hjk_eq]
    have hexp : k + 1 - k ≤ k := by omega
    have hterm :
        (Nat.choose k k : ℤ) * b ^ (k - k) * (p : ℤ) ^ k * δ k =
        (p : ℤ) ^ k * ((Nat.choose k k : ℤ) * b ^ (k - k) * δ k) := by ring
    rw [hterm]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) _

/-- **THEOREM (Literal `U_p`-Fixedness of the Basepoint-`∞` Cocycle from Modular-Symbol Equivariance):**
Let `μ : Cusp → Cusp → Open → A` be a `G`-equivariant measure-valued modular symbol (where `G` acts
on cusps and open sets by `h · r`, `h · U` with `μ (h · r) (h · s) (h · U) = μ r s U`).
If `g_a⁻¹` fixes `∞` for every `a : Fin p`, `g_a * γ = γ_a * g_{π(a)}`, and the balls `U_b` partition
`U` so that `μ r s U = ∑ b, μ r s (U_b)` and `g_b · (U_b) = V_b`, then the basepoint-`∞` right
1-cocycle `c_∞(γ)(U) := μ (γ⁻¹ · ∞) ∞ U` is LITERALLY `U_p`-FIXED:
`∑ a, c_∞(γ_a)(g_{π(a)} · U_{π(a)}) = c_∞(γ)(U)`. -/
theorem modular_symbol_basepoint_Up_fixed
    {G Cusp Open A : Type*} [Group G] [AddCommMonoid A] {p : ℕ}
    (actC : G → Cusp → Cusp)
    (actO : G → Open → Open)
    (hactC_one : ∀ r, actC 1 r = r)
    (hactC_mul : ∀ g₁ g₂ r, actC (g₁ * g₂) r = actC g₁ (actC g₂ r))
    (μ : Cusp → Cusp → Open → A)
    (h_equiv : ∀ (h : G) (r s : Cusp) (U : Open), μ (actC h r) (actC h s) (actO h U) = μ r s U)
    (infC : Cusp) (g : Fin p → G) (h_fix_inf : ∀ a : Fin p, actC (g a)⁻¹ infC = infC)
    (γ : G) (γ_a : Fin p → G) (π : Fin p ≃ Fin p)
    (h_inter : ∀ a : Fin p, g a * γ = γ_a a * g (π a))
    (U : Open) (U_b : Fin p → Open)
    (h_part : μ (actC γ⁻¹ infC) infC U = ∑ b : Fin p, μ (actC γ⁻¹ infC) infC (U_b b)) :
    (∑ a : Fin p, μ (actC (γ_a a)⁻¹ infC) infC (actO (g (π a)) (U_b (π a)))) =
      μ (actC γ⁻¹ infC) infC U := by
  have hterm : ∀ a : Fin p,
      μ (actC (γ_a a)⁻¹ infC) infC (actO (g (π a)) (U_b (π a))) =
      μ (actC γ⁻¹ infC) infC (U_b (π a)) := by
    intro a
    have hinv : (g (π a))⁻¹ * (γ_a a)⁻¹ = γ⁻¹ * (g a)⁻¹ := by
      have h := congrArg Inv.inv (h_inter a)
      simpa [mul_inv_rev] using h.symm
    have h1 := h_equiv (g (π a)) (actC ((g (π a))⁻¹ * (γ_a a)⁻¹) infC) (actC (g (π a))⁻¹ infC) (U_b (π a))
    have hlhs1 : actC (g (π a)) (actC ((g (π a))⁻¹ * (γ_a a)⁻¹) infC) = actC (γ_a a)⁻¹ infC := by
      rw [← hactC_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    have hlhs2 : actC (g (π a)) (actC (g (π a))⁻¹ infC) = infC := by
      rw [← hactC_mul, mul_inv_cancel, hactC_one]
    have hrhs1 : actC ((g (π a))⁻¹ * (γ_a a)⁻¹) infC = actC γ⁻¹ infC := by
      rw [hinv, hactC_mul, h_fix_inf a]
    rw [hlhs1, hlhs2, hrhs1, h_fix_inf (π a)] at h1
    exact h1
  simp_rw [hterm]
  rw [Equiv.sum_comp π (fun b => μ (actC γ⁻¹ infC) infC (U_b b)), ← h_part]

/-- **THEOREM (Complementary-Chart Coboundary Shift & `ε`-Oddness Total-Mass-Zero Vanishing):**
For a `G`-equivariant additive modular symbol `μ` (`μ r t U = μ r s U + μ s t U`):
1. Under `W_p` sending `W_p⁻¹ · ∞ = cusp_half`, the complementary-chart measure
   `c_∞(γ)(W_p · U) = μ (γ⁻¹ · ∞) ∞ (W_p · U)` equals `c_∞(γ^W)(U) + (ν(γ^W · U) - ν(U))`,
   where `ν(U) := μ cusp_half ∞ U` (`γ^W = W_p * γ * W_p⁻¹`).
2. If `ε` is odd on `μ` (`μ (ε · r) (ε · s) (ε · U) = -μ r s U`), fixes `∞` and `Z_p`, and
   `T ∈ G` fixes `∞` and `Z_p` with `ε · cusp_half = T⁻¹ · cusp_half`, then `2 • ν(Z_p) = 0`
   (hence `ν(Z_p) = 0` in any 2-torsion-free group such as `ℤ` or `ℤ_p`). -/
theorem modular_symbol_Wp_chart_coboundary_and_eps_odd_mass
    {G Cusp Open A : Type*} [Group G] [AddCommGroup A]
    (actC : G → Cusp → Cusp) (actO : G → Open → Open)
    (hactC_one : ∀ r, actC 1 r = r)
    (hactC_mul : ∀ g₁ g₂ r, actC (g₁ * g₂) r = actC g₁ (actC g₂ r))
    (μ : Cusp → Cusp → Open → A)
    (h_add : ∀ r s t U, μ r t U = μ r s U + μ s t U)
    (h_equiv : ∀ (h : G) (r s : Cusp) (U : Open), μ (actC h r) (actC h s) (actO h U) = μ r s U)
    (infC halfC : Cusp) (W γ : G) (hW_inf : actC W⁻¹ infC = halfC)
    (U : Open) :
    let γW := W⁻¹ * γ * W
    let ν : Open → A := fun V => μ halfC infC V
    μ (actC γ⁻¹ infC) infC (actO W U) =
      μ (actC γW⁻¹ infC) infC U + (ν (actO γW U) - ν U) := by
  intro γW ν
  have h1 : μ (actC γ⁻¹ infC) infC (actO W U) =
      μ (actC γW⁻¹ halfC) halfC U := by
    have he := h_equiv W (actC γW⁻¹ halfC) halfC U
    have hγW_inv : W * γW⁻¹ * W⁻¹ = γ⁻¹ := by
      dsimp only [γW]; group
    have hl1 : actC W (actC γW⁻¹ halfC) = actC γ⁻¹ infC := by
      rw [← hW_inf, ← hactC_mul, ← hactC_mul, hγW_inv]
    have hl2 : actC W halfC = infC := by
      rw [← hW_inf, ← hactC_mul, mul_inv_cancel, hactC_one]
    rw [hl1, hl2] at he
    exact he
  have h2 : μ (actC γW⁻¹ halfC) halfC U =
      μ (actC γW⁻¹ halfC) (actC γW⁻¹ infC) U + μ (actC γW⁻¹ infC) halfC U :=
    h_add _ _ _ _
  have h3 : μ (actC γW⁻¹ infC) halfC U =
      μ (actC γW⁻¹ infC) infC U + μ infC halfC U :=
    h_add _ _ _ _
  have h_antisym : μ infC halfC U = -ν U := by
    have ha := h_add halfC infC halfC U
    have h0 : μ halfC halfC U = 0 := by
      have hz := h_add halfC halfC halfC U
      exact add_left_cancel (by simpa using hz.symm : μ halfC halfC U + μ halfC halfC U = μ halfC halfC U + 0)
    rw [h0] at ha
    exact eq_neg_of_add_eq_zero_right ha.symm
  have h_push : μ (actC γW⁻¹ halfC) (actC γW⁻¹ infC) U = ν (actO γW U) := by
    have he := h_equiv γW (actC γW⁻¹ halfC) (actC γW⁻¹ infC) U
    rw [← hactC_mul, ← hactC_mul, mul_inv_cancel, hactC_one, hactC_one] at he
    exact he.symm
  rw [h1, h2, h3, h_push, h_antisym]
  abel

/-- Companion `ε`-oddness vanishing: `2 • ν(Z_p) = 0`, so `ν(Z_p) = 0` in any 2-torsion-free group. -/
theorem modular_symbol_eps_odd_half_mass_zero
    {G Cusp Open A : Type*} [Group G] [AddCommGroup A]
    (actC : G → Cusp → Cusp) (actO : G → Open → Open)
    (μ : Cusp → Cusp → Open → A)
    (h_equiv : ∀ (h : G) (r s : Cusp) (U : Open), μ (actC h r) (actC h s) (actO h U) = μ r s U)
    (epsC : Cusp → Cusp) (epsO : Open → Open)
    (h_odd : ∀ r s U, μ (epsC r) (epsC s) (epsO U) = -μ r s U)
    (infC halfC : Cusp) (Zp : Open) (T : G)
    (h_eps_inf : epsC infC = infC) (h_eps_Zp : epsO Zp = Zp)
    (h_T_inf : actC T⁻¹ infC = infC) (h_T_Zp : actO T⁻¹ Zp = Zp)
    (h_eps_half : epsC halfC = actC T⁻¹ halfC)
    (h_no2 : ∀ x : A, x + x = 0 → x = 0) :
    μ halfC infC Zp = 0 := by
  apply h_no2
  have h1 : μ halfC infC Zp = -μ halfC infC Zp := by
    calc
      μ halfC infC Zp
          = μ (actC T⁻¹ halfC) (actC T⁻¹ infC) (actO T⁻¹ Zp) := (h_equiv T⁻¹ halfC infC Zp).symm
      _ = μ (epsC halfC) (epsC infC) (epsO Zp) := by rw [h_eps_half, h_T_inf, h_eps_inf, h_T_Zp, h_eps_Zp]
      _ = -μ halfC infC Zp := h_odd halfC infC Zp
  calc
    μ halfC infC Zp + μ halfC infC Zp = μ halfC infC Zp + (-μ halfC infC Zp) := by conv_rhs => rw [← h1]
    _ = 0 := add_neg_cancel _

end CoboundaryAndContraction

/-! ## 2. Act II: Universal First-Order Weight-`(2+ε)` Right Actions & Elliptic Lifting -/

section WeightDeformation

variable {G M : Type*} [Monoid G] [AddCommGroup M]

/-- A first-order monoid-cocycle twist `τ : M → G → M` attached to a right action `A`
(abstracting `(μ |_ε γ)(f) = μ(log_p(a + cz) · (f ∘ s_γ))`, which satisfies the derivation law
from `log_p j(γ₁ γ₂, z) = log_p j(γ₁, z) + log_p j(γ₂, s_{γ₁}(z))`). -/
structure WeightDeformationTwist (A : RightAddAction G M) where
  twist : M → G → M
  twist_one : ∀ m, twist m 1 = 0
  twist_mul : ∀ m g₁ g₂, twist m (g₁ * g₂) = A.act (twist m g₁) g₂ + twist (A.act m g₁) g₂
  twist_add : ∀ m₁ m₂ g, twist (m₁ + m₂) g = twist m₁ g + twist m₂ g
  twist_zero : ∀ g, twist 0 g = 0

lemma WeightDeformationTwist.twist_neg {A : RightAddAction G M}
    (T : WeightDeformationTwist A) (m : M) (g : G) :
    T.twist (-m) g = -(T.twist m g) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← T.twist_add, neg_add_cancel, T.twist_zero]

/-- **THEOREM (Universal First-Order Weight-`(2+ε)` Right Monoid Action):**
Given any right action `A` on `M` and any derivation-twist `T`, the first-order deformed module
`M × M` (`μ₀ + ε μ₁ mod ε²`) with action `(μ₀, μ₁) |_{2+ε} g := (μ₀ | g, μ₁ | g + T(μ₀, g))`
is an exact `Paper9.RightAddAction G (M × M)`. -/
def deformedRightAddAction (A : RightAddAction G M) (T : WeightDeformationTwist A) :
    RightAddAction G (M × M) where
  act p g := (A.act p.1 g, A.act p.2 g + T.twist p.1 g)
  act_one p := by
    ext <;> simp [A.act_one, T.twist_one]
  act_mul p g₁ g₂ := by
    ext
    · exact A.act_mul p.1 g₁ g₂
    · simp only [A.act_mul, T.twist_mul, A.act_add]
      abel
  act_add p₁ p₂ g := by
    ext
    · exact A.act_add p₁.1 p₂.1 g
    · simp only [Prod.fst_add, Prod.snd_add, A.act_add, T.twist_add]
      abel
  act_zero g := by
    ext
    · exact A.act_zero g
    · simp [A.act_zero, T.twist_zero]

/-- Componentwise characterization of a first-order weight-`(2+ε)` right 1-cocycle. -/
theorem deformed_cocycle_components
    {H : Type*} [Monoid H]
    (A : RightAddAction G M) (T : WeightDeformationTwist A) (ι : H →* G)
    (κ₀ κ₁ : H → M) :
    IsRightCocycle (deformedRightAddAction A T) ι (fun γ => (κ₀ γ, κ₁ γ)) ↔
      (IsRightCocycle A ι κ₀ ∧
       ∀ γ₁ γ₂ : H, κ₁ (γ₁ * γ₂) = A.act (κ₁ γ₁) (ι γ₂) + T.twist (κ₀ γ₁) (ι γ₂) + κ₁ γ₂) := by
  constructor
  · intro h
    refine ⟨fun γ₁ γ₂ => congrArg Prod.fst (h γ₁ γ₂), fun γ₁ γ₂ => ?_⟩
    exact congrArg Prod.snd (h γ₁ γ₂)
  · rintro ⟨h0, h1⟩ γ₁ γ₂
    ext
    · exact h0 γ₁ γ₂
    · exact h1 γ₁ γ₂

/-- **THEOREM (Exact Componentwise `U_p` Preservation in Weight `2 + ε`):**
Because `g_b = [[1, b], [0, p]]` satisfies `log_p(1 + 0·z) = 0`, any coset family with
`T.twist m (g b) = 0` yields a componentwise Hecke operator `U_p` that preserves the full
weight-`(2+ε)` right 1-cocycle law identically. -/
theorem deformed_Up_preserves_cocycle
    {H : Type*} [Monoid H] {p : ℕ}
    (A : RightAddAction G M) (T : WeightDeformationTwist A) (ι : H →* G)
    (g : Fin p → G)
    (h_twist_g : ∀ m b, T.twist m (g b) = 0)
    (trans : H → Fin p → H)
    (perm : H → Fin p ≃ Fin p)
    (h_intertwine : ∀ γ a, g a * ι γ = ι (trans γ a) * g (perm γ a))
    (h_perm_mul : ∀ γ₁ γ₂ a, perm (γ₁ * γ₂) a = perm γ₂ (perm γ₁ a))
    (h_trans_mul : ∀ γ₁ γ₂ a, trans (γ₁ * γ₂) a = trans γ₁ a * trans γ₂ (perm γ₁ a))
    (κ₀ κ₁ : H → M)
    (hκ : IsRightCocycle (deformedRightAddAction A T) ι (fun γ => (κ₀ γ, κ₁ γ))) :
    IsRightCocycle (deformedRightAddAction A T) ι
      (fun γ => (∑ a : Fin p, A.act (κ₀ (trans γ a)) (g (perm γ a)),
                 ∑ a : Fin p, A.act (κ₁ (trans γ a)) (g (perm γ a)))) := by
  have hraw := right_cocycle_Up_preserves_cocycle
    (deformedRightAddAction A T) ι g trans perm h_intertwine h_perm_mul h_trans_mul
    (fun γ => (κ₀ γ, κ₁ γ)) hκ
  have heq :
      (fun γ => ∑ a : Fin p, (deformedRightAddAction A T).act (κ₀ (trans γ a), κ₁ (trans γ a)) (g (perm γ a))) =
      (fun γ => (∑ a : Fin p, A.act (κ₀ (trans γ a)) (g (perm γ a)),
                 ∑ a : Fin p, A.act (κ₁ (trans γ a)) (g (perm γ a)))) := by
    funext γ
    ext
    · simp only [Prod.fst_sum, deformedRightAddAction]
    · simp only [Prod.snd_sum, deformedRightAddAction, h_twist_g, add_zero]
  rwa [heq] at hraw

/-- **THEOREM (Automatic Preservation of Weight-`(2+ε)` Order-2 Elliptic Relations under `U_p`):**
Direct specialization of `Paper9.right_cocycle_Up_preserves_elliptic_order2` to `deformedRightAddAction`. -/
theorem deformed_Up_preserves_elliptic_order2
    {H : Type*} [Monoid H] {p : ℕ}
    (A : RightAddAction G M) (T : WeightDeformationTwist A) (ι : H →* G)
    (g : Fin p → G)
    (trans : H → Fin p → H)
    (perm : H → Fin p ≃ Fin p)
    (h_intertwine : ∀ γ a, g a * ι γ = ι (trans γ a) * g (perm γ a))
    (h_perm_mul : ∀ γ₁ γ₂ a, perm (γ₁ * γ₂) a = perm γ₂ (perm γ₁ a))
    (h_trans_mul : ∀ γ₁ γ₂ a, trans (γ₁ * γ₂) a = trans γ₁ a * trans γ₂ (perm γ₁ a))
    (κ : H → M × M) (hκ : IsRightCocycle (deformedRightAddAction A T) ι κ)
    (E : H) (hE2 : E * E = 1) :
    let Upκ : H → M × M := fun γ => ∑ a : Fin p, (deformedRightAddAction A T).act (κ (trans γ a)) (g (perm γ a))
    (deformedRightAddAction A T).act (Upκ E) (ι E) + Upκ E = 0 :=
  right_cocycle_Up_preserves_elliptic_order2
    (deformedRightAddAction A T) ι g trans perm h_intertwine h_perm_mul h_trans_mul κ hκ E hE2

/-- **LEMMA (Automatic `+1`-Eigenvector Property of the Elliptic Twist `η := T(m₀, E)`):**
If `E^2 = 1` in `G` and `m₀ | E = -m₀`, then `η := T(m₀, E)` automatically satisfies `η | E = +η`. -/
theorem deformed_elliptic_twist_inv
    (A : RightAddAction G M) (T : WeightDeformationTwist A)
    (E : G) (hE2 : E * E = 1) (m₀ : M) (hm₀ : A.act m₀ E = -m₀) :
    A.act (T.twist m₀ E) E = T.twist m₀ E := by
  have h := T.twist_mul m₀ E E
  rw [hE2, T.twist_one, hm₀, T.twist_neg] at h
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h.symm)

/-- **THEOREM (Exact Weight-`(2+ε)` Order-2 Elliptic Seed Lift):**
For any involution `E^2 = 1` with `m₀ | E = -m₀` (such as `E_0, E_5 ∈ Γ_0(10)/{±I}`), if `M` has
no 2-torsion (`∀ x, x + x = 0 → x = 0`, which holds in `ℤ_p` and `ℤ/p^M ℤ` for all odd primes `p`)
and `m₁ + m₁ = -T(m₀, E)`, then `(m₀, m₁)` satisfies the exact deformed order-2 relation
`(m₀, m₁) |_{2+ε} E + (m₀, m₁) = 0`. -/
theorem deformed_elliptic_order2_lift
    (A : RightAddAction G M) (T : WeightDeformationTwist A)
    (h2free : ∀ x : M, x + x = 0 → x = 0)
    (E : G) (hE2 : E * E = 1) (m₀ m₁ : M)
    (hm₀ : A.act m₀ E = -m₀)
    (hm₁ : m₁ + m₁ = -(T.twist m₀ E)) :
    (deformedRightAddAction A T).act (m₀, m₁) E + (m₀, m₁) = 0 := by
  have hη := deformed_elliptic_twist_inv A T E hE2 m₀ hm₀
  have h2m1E : A.act m₁ E + A.act m₁ E = -(T.twist m₀ E) := by
    rw [← A.act_add, hm₁, A.act_neg, hη]
  have hm1_eq : A.act m₁ E = m₁ := by
    apply eq_of_sub_eq_zero
    apply h2free (A.act m₁ E - m₁)
    have : (A.act m₁ E - m₁) + (A.act m₁ E - m₁) =
        (A.act m₁ E + A.act m₁ E) - (m₁ + m₁) := by abel
    rw [this, h2m1E, hm₁, sub_self]
  ext
  · simp [deformedRightAddAction, hm₀]
  · simp only [deformedRightAddAction, Prod.snd_add, Prod.snd_zero, hm1_eq]
    have : m₁ + T.twist m₀ E + m₁ = (m₁ + m₁) + T.twist m₀ E := by abel
    rw [this, hm₁, neg_add_cancel]

end WeightDeformation

/-! ## Cusp detection and change of level

At level `p` the hypothesis on the generators comes from the genus-zero,
two-cusp presentation. The algebra below applies to any group with this
presentation property. We use unique divisibility for the rational lift. -/

section CuspDetection

variable {H G M R : Type*} [Group H] [Monoid G] [AddCommGroup M]
  [AddCommGroup R]

/-- A period in characteristic zero is determined by the translation if
the remaining generators have finite order. -/
theorem cusp_period_detects_hom [HasUniqueDiv R] (T : H)
    (hgen : Subgroup.closure {x : H | x = T ∨ IsOfFinOrder x} = ⊤)
    (f : H → R) (hadd : ∀ x y, f (x * y) = f x + f y) (hT : f T = 0) :
    ∀ x, f x = 0 := by
  have hone : f 1 = 0 := by simpa using (hadd 1 1).symm
  have hpow (x : H) (n : ℕ) : f (x ^ n) = n • f x := by
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hadd, ih, succ_nsmul]
  intro x
  have hx : x ∈ Subgroup.closure {y : H | y = T ∨ IsOfFinOrder y} := by
    rw [hgen]; exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact hT
    obtain ⟨n, hn, he⟩ := hy.exists_pow_eq_one
    apply nsmul_right_injective hn.ne'
    change n • f y = n • (0 : R)
    rw [← hpow, he, hone, smul_zero]
  | one => exact hone
  | mul y z _ _ hy hz => rw [hadd, hy, hz, add_zero]
  | inv y _ hy =>
    have h := hadd y y⁻¹
    rwa [mul_inv_cancel, hone, hy, zero_add, eq_comm] at h

/-- Two deformed cocycles above a common base differ by an ordinary
cocycle. Its mass is a homomorphism. -/
theorem deformed_difference_mass_additive
    (A : RightAddAction G M) (D : WeightDeformationTwist A) (ι : H →* G)
    (ρ : M →+ R) (hρ : ∀ m x, ρ (A.act m (ι x)) = ρ m)
    (κ u v : H → M)
    (hu : IsRightCocycle (deformedRightAddAction A D) ι (fun x => (κ x, u x)))
    (hv : IsRightCocycle (deformedRightAddAction A D) ι (fun x => (κ x, v x))) :
    ∀ x y, ρ (u (x * y) - v (x * y)) = ρ (u x - v x) + ρ (u y - v y) := by
  intro x y
  rw [((deformed_cocycle_components A D ι κ u).mp hu).2,
      ((deformed_cocycle_components A D ι κ v).mp hv).2]
  simp only [map_sub, map_add, hρ]
  abel

/-- The translation has exactly one nonidentity transition in the Hecke
sum. Therefore the weight derivative of a seed and that of its Hecke
image have identical mass, provided the base is fixed. -/
theorem deformed_Up_defect_mass_zero [HasUniqueDiv R] {p : ℕ}
    (A : RightAddAction G M) (D : WeightDeformationTwist A) (ι : H →* G)
    (ρ : M →+ R) (hρ : ∀ m x, ρ (A.act m (ι x)) = ρ m)
    (T : H) (hgen : Subgroup.closure {x : H | x = T ∨ IsOfFinOrder x} = ⊤)
    (g : Fin p → G) (hg : ∀ m b, ρ (A.act m (g b)) = ρ m)
    (htwist : ∀ m b, D.twist m (g b) = 0)
    (trans : H → Fin p → H) (perm : H → Fin p ≃ Fin p)
    (hint : ∀ x a, g a * ι x = ι (trans x a) * g (perm x a))
    (hperm : ∀ x y a, perm (x * y) a = perm y (perm x a))
    (htrans : ∀ x y a, trans (x * y) a = trans x a * trans y (perm x a))
    (last : Fin p) (hT : ∀ a, trans T a = if a = last then T else 1)
    (κ u : H → M)
    (hκ : IsRightCocycle (deformedRightAddAction A D) ι (fun x => (κ x, u x)))
    (hfix : ∀ x, (∑ a, A.act (κ (trans x a)) (g (perm x a))) = κ x) :
    ∀ x, ρ ((∑ a, A.act (u (trans x a)) (g (perm x a))) - u x) = 0 := by
  have hU := deformed_Up_preserves_cocycle A D ι g htwist trans perm
    hint hperm htrans κ u hκ
  simp only [hfix] at hU
  refine cusp_period_detects_hom T hgen _
    (deformed_difference_mass_additive A D ι ρ hρ κ _ u hU hκ) ?_
  have h1 : u 1 = 0 := congrArg Prod.snd
    (right_cocycle_one (deformedRightAddAction A D) ι _ hκ)
  have he (a : Fin p) : ρ (u (trans T a)) = if a = last then ρ (u T) else 0 := by
    rw [hT]; split <;> simp [h1]
  simp [map_sum, hg, he]

end CuspDetection

section Degeneracy

variable {H K G M : Type*} [Monoid H] [Monoid K] [Monoid G] [AddCommGroup M]

/-- At one coset the failure of commutation is a difference of two
potentials. In the application `D` is conjugation by `δ` and `t` denotes
the translation needed to reduce a coset representative. -/
theorem degeneracy_Up_term
    (A : RightAddAction G M) (ι : H →* G)
    (κ : H → M) (hκ : IsRightCocycle A ι κ)
    (y z t u : H) (r s w x : G)
    (hprod : y * u = t * z)
    (hred : r = ι u * s) (hcoset : ι z * s = w * x) :
    A.act (κ y) r =
      A.act (κ z) s + (A.act (A.act (κ t) w) x - A.act (κ u) s) := by
  have he := congrArg (fun h => A.act (κ h) s) hprod
  change A.act (κ (y * u)) s = A.act (κ (t * z)) s at he
  rw [hκ, hκ, A.act_add, A.act_add, ← A.act_mul, ← A.act_mul, hcoset, ← hred] at he
  rw [← A.act_mul]
  exact (eq_sub_of_add_eq he).trans (by abel)

/-- Hecke commutation up to an explicit coboundary. Here `y` is the
transition list at the source, `z` the target list in permuted order. -/
theorem degeneracy_Up_commutator {p : ℕ}
    (A : RightAddAction G M) (ι : H →* G) (ν : K →* G) (D : K →* H)
    (κ : H → M) (hκ : IsRightCocycle A ι κ)
    (δ : G) (g : Fin p → G) (α : Fin p ≃ Fin p) (t : Fin p → H)
    (x : K) (y : Fin p → K) (z : Fin p → H) (π : Fin p ≃ Fin p)
    (hconj : ι (D x) * δ = δ * ν x)
    (hred : ∀ a, δ * g a = ι (t a) * (g (α a) * δ))
    (hprod : ∀ a, D (y a) * t (π a) = t a * z a)
    (hcoset : ∀ a, g (α a) * ι (D x) = ι (z a) * g (α (π a))) :
    (∑ a, A.act (A.act (κ (D (y a))) δ) (g (π a))) =
      A.act (∑ a, A.act (κ (z a)) (g (α (π a)))) δ +
        rightCoboundary A ν (∑ a, A.act (κ (t a)) (g (α a) * δ)) x := by
  have hterm (a : Fin p) :
      A.act (A.act (κ (D (y a))) δ) (g (π a)) =
        A.act (A.act (κ (z a)) (g (α (π a)))) δ +
          (A.act (A.act (κ (t a)) (g (α a) * δ)) (ν x) -
            A.act (κ (t (π a))) (g (α (π a)) * δ)) := by
    rw [← A.act_mul, ← A.act_mul]
    refine degeneracy_Up_term A ι κ hκ _ _ _ _ _ _ _ _ (hprod a) (hred (π a)) ?_
    rw [← mul_assoc, ← hcoset, mul_assoc, hconj, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, rightCoboundary,
      A.act_sum, A.act_sum]
  exact congrArg (fun m => _ + (_ - m))
    (Equiv.sum_comp π (fun a => A.act (κ (t a)) (g (α a) * δ)))

/-- If the potential solves `N = μ + 𝒰 N`, adding its coboundary
removes the entire defect. The conclusion holds on cocycles themselves. -/
theorem degeneracy_Up_fixed {p : ℕ}
    (A : RightAddAction G M) (ν : K →* G)
    (g : Fin p → G) (trans : K → Fin p → K) (perm : K → Fin p ≃ Fin p)
    (hint : ∀ x a, g a * ν x = ν (trans x a) * g (perm x a))
    (V : K → M) (μ N : M)
    (hdefect : ∀ x, (∑ a, A.act (V (trans x a)) (g (perm x a))) =
      V x + rightCoboundary A ν μ x)
    (hN : N = μ + ∑ b, A.act N (g b)) :
    ∀ x, (∑ a, A.act ((V + rightCoboundary A ν N) (trans x a)) (g (perm x a))) =
      (V + rightCoboundary A ν N) x := by
  intro x
  simp only [Pi.add_apply, A.act_add, Finset.sum_add_distrib, hdefect]
  rw [right_cocycle_Up_on_coboundary A ν g trans perm hint]
  conv_rhs => rw [hN]
  simp only [rightCoboundary, A.act_add]
  abel

/-- The sum of the iterates of a continuous additive map solves the
potential equation whenever the series converges. -/
theorem degeneracy_neumann_sum [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
    (U : M →+ M) (hc : Continuous U) (μ N : M)
    (hs : HasSum (fun n : ℕ => U^[n] μ) N) : N = μ + U N := by
  have ht : HasSum (fun n : ℕ => U^[n + 1] μ) (U N) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using hs.map U hc
  have hu := hs.unique ht.sum_range_add
  simpa using hu

end Degeneracy

section DegeneracyPairing

variable {H G M : Type*} [Group H] [Monoid G] [AddCommGroup M]

/-- At the level of primitive sections the transition at the target is
twisted by `u⁻¹ δ`. The two potential terms include the common correction
`N` used for the Hecke fixed point. -/
theorem degeneracy_chart_transport
    (A : RightAddAction G M) (ι : H →* G)
    (κ : H → M) (hκ : IsRightCocycle A ι κ)
    (y z t u : H) (δ x : G) (N : M)
    (hprod : y * u = t * z) (hconj : ι y * δ = δ * x) :
    A.act (κ y) δ + (A.act N x - N) =
      A.act (κ z) (ι u⁻¹ * δ) +
        (A.act (A.act (κ t) (ι t⁻¹ * δ) + N) x - (A.act (κ u) (ι u⁻¹ * δ) + N)) := by
  have hred : δ = ι u * (ι u⁻¹ * δ) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hcoset : ι z * (ι u⁻¹ * δ) = ι t⁻¹ * δ * x := by
    have hu : z * u⁻¹ = t⁻¹ * y := by
      rw [← inv_mul_eq_iff_eq_mul, inv_inv, ← mul_assoc, ← hprod]
      simp
    rw [← mul_assoc, ← map_mul, hu, map_mul, mul_assoc, hconj, mul_assoc]
  rw [degeneracy_Up_term A ι κ hκ y z t u δ _ _ x hprod hred hcoset, A.act_add]
  abel

/-- At a stabilizer a chart potential contributes only the logarithm of
the common eigenvalue times its total mass. -/
theorem degeneracy_chart_pairing {I R : Type*} [Fintype I] [CommRing R]
    (A : RightAddAction G M) (π : I ≃ I) (d : I → G)
    (F : I → M →+ R) (ρ : M →+ R) (L : R)
    (hF : ∀ i m, F (π i) (A.act m (d i)) = F i m + L * ρ m)
    (v η : I → M) :
    (∑ i, F (π i) (v i + (A.act (η i) (d i) - η (π i)))) =
      (∑ i, F (π i) (v i)) + L * ∑ i, ρ (η i) := by
  have hp := Equiv.sum_comp π (fun i => F i (η i))
  simp only [map_add, map_sub, hF, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hp]
  abel

/-- The translating powers in `δg_a = T^(k a) g_(α a)δ` sum to
`(q-1)(p-1)/2`. Each translation has period `p-1`. -/
theorem degeneracy_translation_periods {p : ℕ} (hp : 0 < p) (q : ℤ)
    (α : Fin p ≃ Fin p) (k : Fin p → ℤ)
    (h : ∀ i, q * (i.val : ℤ) = ((α i).val : ℤ) + (p : ℤ) * k i) :
    2 * (∑ i, k i * ((p : ℤ) - 1)) = (q - 1) * ((p : ℤ) - 1)^2 := by
  let a (i : Fin p) : ℤ := i.val
  have ha : 2 * (∑ i, a i) = (p : ℤ) * (p - 1 : ℤ) := by
    have hr : ∀ i, a i + a (Fin.revPerm i) = p - 1 := by
      intro i
      simp only [a, Fin.revPerm_apply, Fin.val_rev]
      omega
    calc
      _ = ∑ i, (a i + a (Fin.revPerm i)) := by
        rw [Finset.sum_add_distrib, Equiv.sum_comp Fin.revPerm a, two_mul]
      _ = _ := by simp_rw [hr]; simp [mul_sub]
  have hs : q * (∑ i, a i) = (∑ i, a i) + (p : ℤ) * ∑ i, k i := by
    rw [Finset.mul_sum]
    change (∑ i : Fin p, q * (i.val : ℤ)) = _
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp α a]
  rw [← Finset.sum_mul]
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega)
  linear_combination (q-1)*(p-1)*ha - 2*(p-1)*hs

/-- The nonzero mass of the Hecke correction cancels the sum over all
`p+1` primitive charts. The input `q` is the diagonal scale, either
`2` for smoothing or `-1` for reflection. -/
theorem degeneracy_chart_mass_zero {R : Type*} [Field R] (p q f e n : R)
    (hp : p ≠ 1) (h2 : (2 : R) ≠ 0)
    (hfinite : 2 * f = (q - 1) * (p - 1)^2) (hinfty : e = (q - 1) * (p - 1))
    (hN : n = f + p * n) :
    f + e + (p + 1) * n = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero h2 (sub_ne_zero.mpr hp))
  linear_combination (p-1)*2*hinfty - 2*hfinite - 2*(p+1)*hN

/-- The two matrices at infinity have the required periods at each of
the three primes, computed with the integral Dedekind sums of Paper 09. -/
theorem degeneracy_infinity_periods :
    drHom 3 ⟨5, -2, 3, -1, by decide⟩ = some 2 ∧
    drHom 5 ⟨7, -3, 5, -2, by decide⟩ = some 4 ∧
    drHom 7 ⟨9, -4, 7, -3, by decide⟩ = some 6 ∧
    drHom 3 ⟨-7, 4, 12, -7, by decide⟩ = some (-4) ∧
    drHom 5 ⟨-11, 6, 20, -11, by decide⟩ = some (-8) ∧
    drHom 7 ⟨-15, 8, 28, -15, by decide⟩ = some (-12) := by
  decide

end DegeneracyPairing

/-! ## Transfer at tame level two

The label `none` denotes the complementary chart. Restricting the
transfer to the subgroup gives the sum of the Atkin--Lehner and Hecke
operators. Its value at the translation determines the whole period. -/

section Transfer

/-- Coset transfer with a single translation and order-two generators
at the lower level. This argument also works in odd residue characteristic. -/
theorem transfer_period_formula {G H R : Type*} [Group G] [Group H] [CommRing R]
    {p : ℕ} (T : H) (ι : H →* G)
    (hgen : Subgroup.closure {x : G | x = ι T ∨ x * x = 1} = ⊤)
    (h2 : ∀ r : R, r + r = 0 → r = 0)
    (φ : G → R) (hφ : ∀ x y, φ (x * y) = φ x + φ y) (hnorm : φ (ι T) = 1)
    (d : G → Option (Fin p) → H)
    (π : G → Option (Fin p) ≃ Option (Fin p))
    (hd : ∀ x y i, d (x * y) i = d x i * d y (π x i))
    (last : Fin p) (hT : ∀ i, d (ι T) (some i) = if i = last then T else 1)
    (ξ : H → R) (hξ : ∀ x y, ξ (x * y) = ξ x + ξ y) (x : G) :
    ξ (d x none) + (∑ i, ξ (d x (some i))) = (ξ (d (ι T) none) + ξ T) * φ x := by
  let F (z : G) := ∑ i, ξ (d z i)
  have hadd (y z : G) : F (y * z) = F y + F z := by
    simp only [F, hd, hξ, Finset.sum_add_distrib]
    exact congrArg (fun r => _ + r) (Equiv.sum_comp (π y) (fun i => ξ (d z i)))
  have hone : ξ 1 = 0 := by simpa using (hξ 1 1).symm
  have he (i : Fin p) : ξ (d (ι T) (some i)) = if i = last then ξ T else 0 := by
    rw [hT]; split <;> simp [hone]
  have hFT : F (ι T) = ξ (d (ι T) none) + ξ T := by
    unfold F
    rw [Fintype.sum_option]
    simp [he]
  let f (z : G) := F z - F (ι T) * φ z
  have hmul (y z : G) : f (y * z) = f y + f z := by
    simp only [f, hadd, hφ, mul_add]
    abel
  have hf1 : f 1 = 0 := by simpa using (hmul 1 1).symm
  have hx : x ∈ Subgroup.closure {y : G | y = ι T ∨ y * y = 1} := by
    rw [hgen]; exact Subgroup.mem_top x
  have hh : f x = 0 := by
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      · simp [f, hnorm]
      · apply h2
        rw [← hmul, hy, hf1]
    | one => exact hf1
    | mul y z _ _ hy hz => rw [hmul, hy, hz, add_zero]
    | inv y _ hy =>
      have h := hmul y y⁻¹
      rwa [mul_inv_cancel, hf1, hy, zero_add, eq_comm] at h
  change F x - F (ι T) * φ x = 0 at hh
  rw [hFT] at hh
  simpa only [F, Fintype.sum_option] using (sub_eq_zero.mp hh)

/-- The traceless matrix sends the translation to the conjugate of
its `p`-th power by the lower unipotent at tame level two. -/
theorem transfer_Wp_translation (s : ℤ) :
    let p := 2 * s - 1
    let W : Matrix (Fin 2) (Fin 2) ℤ := !![p, -s; 2*p, -p]
    W * !![1, 1; 0, 1] = !![1, 0; 2, 1] * !![1, p; 0, 1] * !![1, 0; -2, 1] * W := by
  intro p W
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W, p, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The transfer identity implies `U v = v ↔ W v = -v` as soon as
`p-1` is regular. Here `f` is evaluation at the translation. -/
theorem transfer_spectral_equivalence
    {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (p : R) (hp : ∀ t : R, (p - 1) * t = 0 → t = 0)
    (U W : X →ₗ[R] X) (f : X →ₗ[R] R) (φ : X)
    (hW : ∀ x, W (W x) = x) (hφ : f φ = 1) (hWp : f (W φ) = p)
    (htr : ∀ x, W x + U x = f (W x + x) • φ) (v : X) :
    U v = v ↔ W v = -v := by
  constructor
  · intro hu
    have he := htr v
    rw [hu] at he
    have hs : W (W v + v) = W v + v := by rw [map_add, hW, add_comm]
    have ht : f (W v + v) = 0 := by
      apply hp
      rw [he, map_smul, hφ, smul_eq_mul, mul_one]
      have h := congrArg f hs
      rw [he, map_smul, map_smul, map_smul, hWp, hφ, smul_eq_mul, smul_eq_mul, mul_one] at h
      rw [sub_mul, one_mul, mul_comm, h, sub_self]
    rw [ht, zero_smul] at he
    exact eq_neg_of_add_eq_zero_left he
  · intro hw
    have he := htr v
    rw [hw, neg_add_cancel, map_zero, zero_smul] at he
    exact neg_add_eq_zero.mp he |>.symm

/-- If a defect in the lattice `L` is in the image of `1-U` over the
field, the explicit preimage `(W v + v)/2` belongs to `L`. This uses
only the integrality of `1/2` and `1/(1-p)` in the subring `O`. -/
theorem transfer_defect_saturation
    {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (O : Subring K) (L : Submodule O X) (p : K)
    (hp : p ≠ 1) (h2 : (2 : K) ≠ 0)
    (hpinv : (1 - p)⁻¹ ∈ O) (hhalf : (2 : K)⁻¹ ∈ O)
    (U W : X →ₗ[K] X) (f : X →ₗ[K] K) (φ : X)
    (hW : ∀ x, W (W x) = x) (hWp : f (W φ) = p)
    (htr : ∀ x, W x + U x = f (W x + x) • φ)
    (hWL : ∀ x ∈ L, W x ∈ L) (hfL : ∀ x ∈ L, f x ∈ O) (hφL : φ ∈ L)
    (b v : X) (hb : b ∈ L) (hv : b = v - U v) :
    let w := (2 : K)⁻¹ • (W v + v)
    w ∈ L ∧ b = w - U w := by
  intro w
  let t := f (W v + v)
  have hb' : b = (W v + v) - t • φ := by
    unfold t
    rw [hv, ← htr]
    abel
  have ht : f (W b) = (1 - p) * t := by
    rw [hb', map_sub, map_smul, map_add, hW, add_comm v, map_sub, map_smul,
      hWp, smul_eq_mul]
    change t - t * p = _
    ring
  have hto : t ∈ O := by
    have h := O.mul_mem hpinv (hfL _ (hWL b hb))
    rwa [ht, inv_mul_cancel_left₀ (sub_ne_zero.mpr hp.symm)] at h
  have hsum : W v + v ∈ L := by
    rw [← sub_add_cancel (W v + v) (t • φ), ← hb']
    exact L.add_mem hb (L.smul_mem (⟨t, hto⟩ : O) hφL)
  refine ⟨L.smul_mem (⟨(2 : K)⁻¹, hhalf⟩ : O) hsum, ?_⟩
  have hw : W w + w = W v + v := by
    unfold w
    rw [map_smul, map_add, hW, add_comm v, ← two_smul K,
      smul_smul, mul_inv_cancel₀ h2, one_smul]
  rw [hb', ← hw]
  change W w + w - f (W v + v) • φ = _
  rw [← hw, ← htr]
  abel

end Transfer

/-! ## 3. Universal Two-Chart Automorphy Cancellation & Teichmüller Central Extension -/

section TwoChartAutomorphy

/-- **THEOREM (Exact Möbius Automorphy Cocycle Law `j(γ₁ γ₂, z) = j(γ₁, z) · j(γ₂, s_{γ₁}(z))`):**
Universal rational-function identity over any field `K` powering `log_p j(γ₁ γ₂, z)`. -/
theorem mobius_j_cocycle_identity {K : Type*} [Field K]
    (a₁ b₁ c₁ d₁ a₂ c₂ z : K) (h₁ : a₁ + c₁ * z ≠ 0) :
    (a₁ + c₁ * z) * (a₂ + c₂ * ((b₁ + d₁ * z) / (a₁ + c₁ * z))) =
      (a₁ * a₂ + b₁ * c₂) + (c₁ * a₂ + d₁ * c₂) * z := by
  field_simp [h₁]
  ring

/-- **THEOREM (Exact Right Action Composition Law `s_{γ₂}(s_{γ₁}(z)) = s_{γ₁ γ₂}(z)`):** -/
theorem mobius_s_composition_identity {K : Type*} [Field K]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ z : K)
    (h₁ : a₁ + c₁ * z ≠ 0)
    (h₁₂ : (a₁ * a₂ + b₁ * c₂) + (c₁ * a₂ + d₁ * c₂) * z ≠ 0) :
    (b₂ + d₂ * ((b₁ + d₁ * z) / (a₁ + c₁ * z))) /
      (a₂ + c₂ * ((b₁ + d₁ * z) / (a₁ + c₁ * z))) =
    ((a₁ * b₂ + b₁ * d₂) + (c₁ * b₂ + d₁ * d₂) * z) /
      ((a₁ * a₂ + b₁ * c₂) + (c₁ * a₂ + d₁ * c₂) * z) := by
  have hden : a₂ + c₂ * ((b₁ + d₁ * z) / (a₁ + c₁ * z)) ≠ 0 := by
    intro h0
    have hmul := mobius_j_cocycle_identity a₁ b₁ c₁ d₁ a₂ c₂ z h₁
    rw [h0, mul_zero] at hmul
    exact h₁₂ hmul.symm
  rw [div_eq_div_iff hden h₁₂]
  have hmul_num : (a₁ + c₁ * z) * (b₂ + d₂ * ((b₁ + d₁ * z) / (a₁ + c₁ * z))) =
      (a₁ * b₂ + b₁ * d₂) + (c₁ * b₂ + d₁ * d₂) * z := by
    field_simp [h₁]; ring
  have hmul_den := mobius_j_cocycle_identity a₁ b₁ c₁ d₁ a₂ c₂ z h₁
  apply mul_left_cancel₀ h₁
  calc
    (a₁ + c₁ * z) * ((b₂ + d₂ * ((b₁ + d₁ * z) / (a₁ + c₁ * z))) *
      (a₁ * a₂ + b₁ * c₂ + (c₁ * a₂ + d₁ * c₂) * z))
        = ((a₁ + c₁ * z) * (b₂ + d₂ * ((b₁ + d₁ * z) / (a₁ + c₁ * z)))) *
          (a₁ * a₂ + b₁ * c₂ + (c₁ * a₂ + d₁ * c₂) * z) := by ring
    _ = ((a₁ * b₂ + b₁ * d₂) + (c₁ * b₂ + d₁ * d₂) * z) *
        ((a₁ + c₁ * z) * (a₂ + c₂ * ((b₁ + d₁ * z) / (a₁ + c₁ * z)))) := by
          rw [hmul_num, ← hmul_den]
    _ = (a₁ + c₁ * z) * (((a₁ * b₂ + b₁ * d₂) + (c₁ * b₂ + d₁ * d₂) * z) *
          (a₂ + c₂ * ((b₁ + d₁ * z) / (a₁ + c₁ * z)))) := by ring

/-- **THEOREM (Universal Chart 1 Section Automorphy Identity):**
For EVERY `η = [[a, b], [c, d]]` with `η⁻¹ = [[d, -b], [-c, a]]` and `s₁(z) = (-z, 1)`,
`η⁻¹ · s₁(z) = (a + c z) · s₁((b + d z)/(a + c z))` over any field `K`. -/
theorem chart1_section_automorphy {K : Type*} [Field K]
    (a b c d z : K) (hz : a + c * z ≠ 0) :
    (d * (-z) + (-b) * 1 = (a + c * z) * (-((b + d * z) / (a + c * z)))) ∧
    ((-c) * (-z) + a * 1 = (a + c * z) * 1) := by
  constructor
  · have h1 : (a + c * z) * (-((b + d * z) / (a + c * z))) = -((a + c * z) * ((b + d * z) / (a + c * z))) := by ring
    rw [h1, mul_div_cancel₀ _ hz]; ring
  · ring

/-- **THEOREM (Universal Homogeneous Linear Form Transformation `ℓ_τ(η⁻¹ v) = (c τ + d) ℓ_{η τ}(v)`):** -/
theorem linear_form_automorphy {K : Type*} [Field K]
    (a b c d X Y τ : K) (hτ : c * τ + d ≠ 0) :
    (d * X - b * Y) - τ * (-c * X + a * Y) =
      (c * τ + d) * (X - ((a * τ + b) / (c * τ + d)) * Y) := by
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hτ]
  ring

/-- **THEOREM (Exact Integer Chart 2 `W_p`-Section Automorphy Identity for ALL `η ∈ Γ_0(2p)`):**
Writing `p = 2h - 1` and `c = 2 p c₁` (`2p ∣ c`), the exact conjugate `η^W = W_p η W_p⁻¹` has
integer entries `(a_W, b_W, c_W, d_W)`, and the Chart 2 section `s₂(z) = -W_p · (-z, 1) = (h + p z, p(1 + 2 z))`
satisfies `η⁻¹ · s₂(z) = (a_W + c_W z) · s₂((b_W + d_W z)/(a_W + c_W z))` IDENTICALLY over ANY field `K`! -/
theorem chart2_section_automorphy_exact {K : Type*} [Field K]
    (h a b c₁ d z : K)
    (hden :
      ((-((2 * h - 1) * a) - 2 * (2 * h - 1) * b + 2 * h * (2 * h - 1) * c₁ + 2 * h * d) +
       (-2 * (2 * h - 1) * a - 4 * (2 * h - 1) * b + 2 * (2 * h - 1) ^ 2 * c₁ + 2 * (2 * h - 1) * d) * z) ≠ 0) :
    let p := 2 * h - 1
    let c := 2 * p * c₁
    let aW := -p * a - 2 * p * b + 2 * h * p * c₁ + 2 * h * d
    let bW := h * a + p * b - 2 * h ^ 2 * c₁ - h * d
    let cW := -2 * p * a - 4 * p * b + 2 * p ^ 2 * c₁ + 2 * p * d
    let dW := 2 * h * a + 2 * p * b - 2 * h * p * c₁ - p * d
    let sW := (bW + dW * z) / (aW + cW * z)
    (d * (h + p * z) + (-b) * (p * (1 + 2 * z)) = (aW + cW * z) * (h + p * sW)) ∧
    ((-c) * (h + p * z) + a * (p * (1 + 2 * z)) = (aW + cW * z) * (p * (1 + 2 * sW))) := by
  intro p c aW bW cW dW sW
  have hden' : aW + cW * z ≠ 0 := by
    convert hden using 1
    dsimp only [aW, cW, p]
    ring
  constructor
  · have h1 : (aW + cW * z) * (h + p * sW) = (aW + cW * z) * h + p * ((aW + cW * z) * sW) := by ring
    rw [h1, show (aW + cW * z) * sW = bW + dW * z from mul_div_cancel₀ _ hden']
    dsimp only [aW, bW, cW, dW, p]; ring
  · have h2 : (aW + cW * z) * (p * (1 + 2 * sW)) = (aW + cW * z) * p + 2 * p * ((aW + cW * z) * sW) := by ring
    rw [h2, show (aW + cW * z) * sW = bW + dW * z from mul_div_cancel₀ _ hden']
    dsimp only [aW, bW, cW, dW, c, p]; ring

/-- **THEOREM (Exact Additive Two-Chart Automorphy Cancellation under Conjugation):**
Abstracts the exact conjugation-invariance cancellation of `u_inv(γ, τ) = u_unp(γ, τ) · exp_p(m₁(γ) + m₁(γ^W))`:
given additive cocycle defect terms `Δ₁, Δ₂` on Charts 1 and 2 and total zeroth moments `m₁(γ) + m₁(γ^W)`
obeying `m₁(γ₁ γ₂) = m₁(γ₁) + Δ₁(γ₁, γ₂) + m₁(γ₂)` and `m₁(γ₁^W γ₂^W) = m₁(γ₁^W) + Δ₂(γ₁, γ₂) + m₁(γ₂^W)`,
if the raw unprojected log integral transforms by
`L_raw(g γ g⁻¹, g τ) = L_raw(γ, τ) - (Δ₁(g, γ) + Δ₂(g, γ)) - (Δ₁(g γ, g⁻¹) + Δ₂(g γ, g⁻¹)) + (Δ₁(g, g⁻¹) + Δ₂(g, g⁻¹))`,
then `L_inv(γ, τ) := L_raw(γ, τ) + m₁(γ) + m₁(γ^W)` is **EXACTLY CONJUGATION-INVARIANT**:
`L_inv(g γ g⁻¹, g τ) = L_inv(γ, τ)`! -/
theorem two_chart_log_automorphy_cancellation
    {H A : Type*} [Group H] [AddCommGroup A]
    (W : H →* H)
    (Δ₁ Δ₂ : H → H → A)
    (m₁ : H → A)
    (hm₁ : ∀ γ₁ γ₂, m₁ (γ₁ * γ₂) = m₁ γ₁ + Δ₁ γ₁ γ₂ + m₁ γ₂)
    (hm₁W : ∀ γ₁ γ₂, m₁ (W (γ₁ * γ₂)) = m₁ (W γ₁) + Δ₂ γ₁ γ₂ + m₁ (W γ₂))
    (hm1_one : m₁ 1 = 0)
    (g γ : H) (L_raw L_raw_conj : A)
    (hraw : L_raw_conj = L_raw
      - (Δ₁ g γ + Δ₂ g γ)
      - (Δ₁ (g * γ) g⁻¹ + Δ₂ (g * γ) g⁻¹)
      + (Δ₁ g g⁻¹ + Δ₂ g g⁻¹)) :
    L_raw_conj + m₁ (g * γ * g⁻¹) + m₁ (W (g * γ * g⁻¹)) =
      L_raw + m₁ γ + m₁ (W γ) := by
  have hinv1 : m₁ g + m₁ g⁻¹ = -(Δ₁ g g⁻¹) := by
    have h := hm₁ g g⁻¹
    rw [mul_inv_cancel, hm1_one] at h
    apply eq_neg_of_add_eq_zero_left
    have hr : m₁ g + m₁ g⁻¹ + Δ₁ g g⁻¹ = m₁ g + Δ₁ g g⁻¹ + m₁ g⁻¹ := by abel
    rw [hr, ← h]
  have hinv2 : m₁ (W g) + m₁ (W g⁻¹) = -(Δ₂ g g⁻¹) := by
    have h := hm₁W g g⁻¹
    rw [mul_inv_cancel, map_one, hm1_one] at h
    apply eq_neg_of_add_eq_zero_left
    have hr : m₁ (W g) + m₁ (W g⁻¹) + Δ₂ g g⁻¹ = m₁ (W g) + Δ₂ g g⁻¹ + m₁ (W g⁻¹) := by abel
    rw [hr, ← h]
  have h1 : m₁ (g * γ * g⁻¹) = m₁ g + Δ₁ g γ + m₁ γ + Δ₁ (g * γ) g⁻¹ + m₁ g⁻¹ := by
    rw [hm₁ (g * γ) g⁻¹, hm₁ g γ]
  have h2 : m₁ (W (g * γ * g⁻¹)) = m₁ (W g) + Δ₂ g γ + m₁ (W γ) + Δ₂ (g * γ) g⁻¹ + m₁ (W g⁻¹) := by
    rw [hm₁W (g * γ) g⁻¹, hm₁W g γ]
  rw [hraw, h1, h2]
  have hcollect :
      L_raw - (Δ₁ g γ + Δ₂ g γ) - (Δ₁ (g * γ) g⁻¹ + Δ₂ (g * γ) g⁻¹) + (Δ₁ g g⁻¹ + Δ₂ g g⁻¹)
        + (m₁ g + Δ₁ g γ + m₁ γ + Δ₁ (g * γ) g⁻¹ + m₁ g⁻¹)
        + (m₁ (W g) + Δ₂ g γ + m₁ (W γ) + Δ₂ (g * γ) g⁻¹ + m₁ (W g⁻¹))
      = L_raw + m₁ γ + m₁ (W γ) + (m₁ g + m₁ g⁻¹ + Δ₁ g g⁻¹) + (m₁ (W g) + m₁ (W g⁻¹) + Δ₂ g g⁻¹) := by
    abel
  rw [hcollect, hinv1, hinv2]
  abel

/-- **THEOREM (Exact Teichmüller Central-Extension Conjugation Law):**
Let `H` be a group, `A` a commutative group (e.g. `μ_{(p-1)/2}(ℤ_p)`), `ω : H →* A` a character
(e.g. `γ ↦ ω_p(a(γ))^2`), and `φ : H →+ ℤ` a homomorphism (e.g. `φ_{p,[2]}^{DD}`).
If `τ : H → A` satisfies the central-extension 1-cochain law
`τ(γ₁ γ₂) = τ(γ₁) · τ(γ₂) · ω(γ₂)^{φ(γ₁)}`, then for EVERY `g, γ ∈ H`:
`τ(g γ g⁻¹) = τ(γ) · ω(γ)^{φ(g)} · (ω(g)^{φ(γ)})⁻¹`,
cancelling the exact Teichmüller `(p - 1)`-th root of unity shift on the nose! -/
theorem teichmuller_central_ext_conjugation
    {H A : Type*} [Group H] [CommGroup A]
    (ω : H →* A) (φ : H →* Multiplicative ℤ)
    (τ : H → A)
    (hτ : ∀ γ₁ γ₂, τ (γ₁ * γ₂) = τ γ₁ * τ γ₂ * (ω γ₂) ^ (Multiplicative.toAdd (φ γ₁)))
    (g γ : H) :
    τ (g * γ * g⁻¹) =
      τ γ * (ω γ) ^ (Multiplicative.toAdd (φ g)) * ((ω g) ^ (Multiplicative.toAdd (φ γ)))⁻¹ := by
  have h1 : τ 1 = 1 := by
    have h := hτ 1 1
    simp only [mul_one, map_one, toAdd_one, zpow_zero] at h
    exact (mul_left_cancel (a := τ 1) (by simpa [mul_one] using h.symm))
  have hinv : τ g * τ g⁻¹ = ((ω g⁻¹) ^ (Multiplicative.toAdd (φ g)))⁻¹ := by
    have h := hτ g g⁻¹
    rw [mul_inv_cancel, h1] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have hφ_mul : Multiplicative.toAdd (φ (g * γ)) =
      Multiplicative.toAdd (φ g) + Multiplicative.toAdd (φ γ) := by
    rw [map_mul, toAdd_mul]
  rw [hτ (g * γ) g⁻¹, hτ g γ, hφ_mul, zpow_add]
  calc
    τ g * τ γ * ω γ ^ Multiplicative.toAdd (φ g) * τ g⁻¹ *
        (ω g⁻¹ ^ Multiplicative.toAdd (φ g) * ω g⁻¹ ^ Multiplicative.toAdd (φ γ))
      = τ γ * ω γ ^ Multiplicative.toAdd (φ g) *
        ((τ g * τ g⁻¹) * ω g⁻¹ ^ Multiplicative.toAdd (φ g)) *
        ω g⁻¹ ^ Multiplicative.toAdd (φ γ) := by ac_rfl
    _ = τ γ * ω γ ^ Multiplicative.toAdd (φ g) * 1 *
        ω g⁻¹ ^ Multiplicative.toAdd (φ γ) := by rw [hinv, inv_mul_cancel]
    _ = τ γ * ω γ ^ Multiplicative.toAdd (φ g) * ((ω g) ^ (Multiplicative.toAdd (φ γ)))⁻¹ := by
        rw [mul_one, map_inv, inv_zpow]

end TwoChartAutomorphy

/-! ## 4. Canonical Uniqueness & Exact `Γ_0(2p)` Spectral Equivalence (`U_p = 1 ↔ W_p = -1`) -/

section SpectralUniqueness

/-- **THEOREM (Canonical Lift-Independence of `μ₁(γ)_0 + μ₁(W_p γ W_p⁻¹)_0`):**
If every `U_p`-invariant homomorphism `ψ : H → A` is `W_p`-anti-invariant (`ψ(W_p γ) = -ψ(γ)`),
then for ANY two `U_p`-fixed lifts `m₁, m₁'` whose difference `m₁ - m₁'` is a `U_p`-invariant
homomorphism, `m₁(γ) + m₁(W_p γ) = m₁'(γ) + m₁'(W_p γ)` holds IDENTICALLY! -/
theorem canonical_uniqueness_via_Wp_anti_invariance
    {H A : Type*} [AddCommGroup A]
    (W : H → H)
    (IsUpFixedHom : (H → A) → Prop)
    (h_spectral : ∀ ψ : H → A, IsUpFixedHom ψ → ∀ γ, ψ (W γ) = -ψ γ)
    (m₁ m₁' : H → A)
    (hdiff : IsUpFixedHom (fun γ => m₁ γ - m₁' γ))
    (γ : H) :
    m₁ γ + m₁ (W γ) = m₁' γ + m₁' (W γ) := by
  have h := h_spectral (fun x => m₁ x - m₁' x) hdiff γ
  have hsub : (m₁ γ + m₁ (W γ)) - (m₁' γ + m₁' (W γ)) = (m₁ γ - m₁' γ) + (m₁ (W γ) - m₁' (W γ)) := by abel
  apply eq_of_sub_eq_zero
  rw [hsub, h, add_neg_cancel]

/-- **THEOREM (Universal Spectral Equivalence `U v = v ↔ W v = -v` from Integer Matrix Identities):**
Let `U, W ∈ M_d(ℤ)` satisfy `(W + I)(U - p I) = 0` and `(U - I)(W - I) = 0`.
Then over ANY commutative ring `R` in which `(1 - p : R)` and `(2 : R)` are non-zero-divisors
(for instance `ℚ`, `ℤ`, `ℤ_p`, `ℚ_p`, or `ℤ/p^M ℤ` for every odd prime `p`),
for EVERY vector `v : Fin d → R`, `U_R *ᵥ v = v ↔ W_R *ᵥ v = -v`! -/
theorem spectral_equivalence_from_matrix_ids
    {d : ℕ} {R : Type*} [CommRing R] (p : ℤ)
    (U W : Matrix (Fin d) (Fin d) ℤ)
    (hWU : (W + 1) * (U - p • (1 : Matrix (Fin d) (Fin d) ℤ)) = 0)
    (hUW : (U - 1) * (W - 1) = 0)
    (h1mp : ∀ x : R, ((1 - p : ℤ) : R) * x = 0 → x = 0)
    (h2 : ∀ x : R, ((2 : ℤ) : R) * x = 0 → x = 0)
    (v : Fin d → R) :
    let UR := U.map (Int.castRingHom R)
    let WR := W.map (Int.castRingHom R)
    UR.mulVec v = v ↔ WR.mulVec v = -v := by
  intro UR WR
  let f := RingHom.mapMatrix (m := Fin d) (Int.castRingHom R)
  have hWU_R : (WR + 1) * (UR - (p : R) • (1 : Matrix (Fin d) (Fin d) R)) = 0 := by
    have hmap := congrArg f hWU
    have hsm : f (p • (1 : Matrix (Fin d) (Fin d) ℤ)) = (p : R) • (1 : Matrix (Fin d) (Fin d) R) := by
      ext i j
      simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij]
    simp only [map_mul, map_add, map_sub, map_one, map_zero, hsm] at hmap
    exact hmap
  have hUW_R : (UR - 1) * (WR - 1) = 0 := by
    have hmap := congrArg f hUW
    simp only [map_mul, map_sub, map_one, map_zero] at hmap
    exact hmap
  constructor
  · intro hU
    have h0 : ((WR + 1) * (UR - (p : R) • (1 : Matrix (Fin d) (Fin d) R))).mulVec v = 0 := by
      rw [hWU_R, Matrix.zero_mulVec]
    rw [← Matrix.mulVec_mulVec] at h0
    have h1 : (UR - (p : R) • (1 : Matrix (Fin d) (Fin d) R)).mulVec v = ((1 - p : ℤ) : R) • v := by
      rw [Matrix.sub_mulVec, hU, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i; simp; ring
    rw [h1, Matrix.mulVec_smul] at h0
    have h2' : (WR + 1).mulVec v = 0 := by
      ext i
      apply h1mp (((WR + 1).mulVec v) i)
      have hi := congrFun h0 i
      simpa [Pi.smul_apply, smul_eq_mul] using hi
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at h2'
    exact eq_neg_of_add_eq_zero_left h2'
  · intro hW
    have h0 : ((UR - 1) * (WR - 1)).mulVec v = 0 := by
      rw [hUW_R, Matrix.zero_mulVec]
    rw [← Matrix.mulVec_mulVec] at h0
    have h1 : (WR - 1).mulVec v = -(((2 : ℤ) : R) • v) := by
      rw [Matrix.sub_mulVec, hW, Matrix.one_mulVec]
      ext i; simp; ring
    rw [h1, Matrix.mulVec_neg, Matrix.mulVec_smul, neg_eq_zero] at h0
    have h2' : (UR - 1).mulVec v = 0 := by
      ext i
      apply h2 (((UR - 1).mulVec v) i)
      have hi := congrFun h0 i
      simpa [Pi.smul_apply, smul_eq_mul] using hi
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h2'
    exact sub_eq_zero.mp h2'

/-- Exact integer `U_3` matrix on `Hom(Γ̄_0(6), ℤ)` in the Kulkarni basis `(T, G1, G2)`. -/
def U3_mat : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; -2, 1, 2; -2, 0, 3]

/-- Exact integer `W_3` matrix on `Hom(Γ̄_0(6), ℤ)` in the Kulkarni basis `(T, G1, G2)`. -/
def W3_mat : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, -1; 0, -1, 0; -1, 0, 0]

/-- Exact integer `U_5` matrix on `Hom(Γ̄_0(10), ℤ)` in the infinite-order Kulkarni basis `(T, G1, G2)`. -/
def U5_mat : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; -4, 1, 4; -4, 0, 5]

/-- Exact integer `W_5` matrix on `Hom(Γ̄_0(10), ℤ)` in the infinite-order Kulkarni basis `(T, G1, G2)`. -/
def W5_mat : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, -1; 0, -1, 0; -1, 0, 0]

/-- Exact integer `U_7` matrix on `Hom(Γ̄_0(14), ℤ)` in the Kulkarni basis `(T, G1, G2, G3, G4)`. -/
def U7_mat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; -3, 4, -3, 0, 3; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; -3, 3, -3, 0, 4]

/-- Exact integer `W_7` matrix on `Hom(Γ̄_0(14), ℤ)` in the Kulkarni basis `(T, G1, G2, G3, G4)`. -/
def W7_mat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, -1, 1, 0, -1; 0, -1, 0, 0, 0; 1, -1, 0, 0, -1; 0, 0, 0, -1, 0; 0, 0, 0, 0, -1]

theorem gamma0_6_spectral_identities :
    (U3_mat - 1) * (U3_mat - (3 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) = 0 ∧
    W3_mat * W3_mat = 1 ∧
    (W3_mat + 1) * (U3_mat - (3 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) = 0 ∧
    (U3_mat - 1) * (W3_mat - 1) = 0 := by
  decide

theorem gamma0_10_spectral_identities :
    (U5_mat - 1) * (U5_mat - (5 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) = 0 ∧
    W5_mat * W5_mat = 1 ∧
    (W5_mat + 1) * (U5_mat - (5 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) = 0 ∧
    (U5_mat - 1) * (W5_mat - 1) = 0 := by
  decide

theorem gamma0_14_spectral_identities :
    (U7_mat - 1) * (U7_mat - (7 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ)) = 0 ∧
    W7_mat * W7_mat = 1 ∧
    (W7_mat + 1) * (U7_mat - (7 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ)) = 0 ∧
    (U7_mat - 1) * (W7_mat - 1) = 0 := by
  decide

/-- **COROLLARY (`Γ_0(6)` Exact Spectral Equivalence `U_3 v = v ↔ W_3 v = -v`):** -/
theorem gamma0_6_Up1_iff_Wp_neg1 {R : Type*} [CommRing R]
    (h2 : ∀ x : R, ((2 : ℤ) : R) * x = 0 → x = 0) (v : Fin 3 → R) :
    (U3_mat.map (Int.castRingHom R)).mulVec v = v ↔
      (W3_mat.map (Int.castRingHom R)).mulVec v = -v := by
  have h1m3 : ∀ x : R, ((1 - 3 : ℤ) : R) * x = 0 → x = 0 := by
    intro x hx
    apply h2 x
    have : ((2 : ℤ) : R) * x = -(((1 - 3 : ℤ) : R) * x) := by push_cast; ring
    rw [this, hx, neg_zero]
  exact spectral_equivalence_from_matrix_ids 3 U3_mat W3_mat
    gamma0_6_spectral_identities.2.2.1 gamma0_6_spectral_identities.2.2.2 h1m3 h2 v

/-- **COROLLARY (`Γ_0(10)` Exact Spectral Equivalence `U_5 v = v ↔ W_5 v = -v`):** -/
theorem gamma0_10_Up1_iff_Wp_neg1 {R : Type*} [CommRing R]
    (h2 : ∀ x : R, ((2 : ℤ) : R) * x = 0 → x = 0) (v : Fin 3 → R) :
    (U5_mat.map (Int.castRingHom R)).mulVec v = v ↔
      (W5_mat.map (Int.castRingHom R)).mulVec v = -v := by
  have h1m5 : ∀ x : R, ((1 - 5 : ℤ) : R) * x = 0 → x = 0 := by
    intro x hx
    apply h2 x
    apply h2 (((2 : ℤ) : R) * x)
    have : ((2 : ℤ) : R) * (((2 : ℤ) : R) * x) = -(((1 - 5 : ℤ) : R) * x) := by push_cast; ring
    rw [this, hx, neg_zero]
  exact spectral_equivalence_from_matrix_ids 5 U5_mat W5_mat
    gamma0_10_spectral_identities.2.2.1 gamma0_10_spectral_identities.2.2.2 h1m5 h2 v

/-- **COROLLARY (`Γ_0(14)` Exact Spectral Equivalence `U_7 v = v ↔ W_7 v = -v`):** -/
theorem gamma0_14_Up1_iff_Wp_neg1 {R : Type*} [CommRing R]
    (h2 : ∀ x : R, ((2 : ℤ) : R) * x = 0 → x = 0)
    (h3 : ∀ x : R, ((3 : ℤ) : R) * x = 0 → x = 0) (v : Fin 5 → R) :
    (U7_mat.map (Int.castRingHom R)).mulVec v = v ↔
      (W7_mat.map (Int.castRingHom R)).mulVec v = -v := by
  have h1m7 : ∀ x : R, ((1 - 7 : ℤ) : R) * x = 0 → x = 0 := by
    intro x hx
    apply h2 x
    apply h3 (((2 : ℤ) : R) * x)
    have : ((3 : ℤ) : R) * (((2 : ℤ) : R) * x) = -(((1 - 7 : ℤ) : R) * x) := by push_cast; ring
    rw [this, hx, neg_zero]
  exact spectral_equivalence_from_matrix_ids 7 U7_mat W7_mat
    gamma0_14_spectral_identities.2.2.1 gamma0_14_spectral_identities.2.2.2 h1m7 h2 v

/-! ### Literal `SL_2(ℤ)` Kulkarni Word Derivation of `U3_mat, W3_mat, U5_mat, W5_mat, U7_mat, W7_mat` -/

/-- Exact `2 × 2` integer matrix arithmetic for pure-kernel verification of double-coset
intertwining `g_a * G = ± evalWord(w) * g_b` and `W_p * G * (-W_p) = ± p * evalWord(wW)`. -/
private abbrev M2Z := ℤ × ℤ × ℤ × ℤ

private def m2Mul (X Y : M2Z) : M2Z :=
  (X.1 * Y.1 + X.2.1 * Y.2.2.1, X.1 * Y.2.1 + X.2.1 * Y.2.2.2,
   X.2.2.1 * Y.1 + X.2.2.2 * Y.2.2.1, X.2.2.1 * Y.2.1 + X.2.2.2 * Y.2.2.2)

private def m2Scale (s : ℤ) (X : M2Z) : M2Z :=
  (s * X.1, s * X.2.1, s * X.2.2.1, s * X.2.2.2)

private def m2EqPM (X Y : M2Z) : Bool :=
  (X == Y) || (X == m2Scale (-1) Y)

private def evalWordM2Z (lookup : Nat → M2Z) : List Int → M2Z
  | [] => (1, 0, 0, 1)
  | tok :: rest =>
    let mat :=
      if tok > 0 then lookup tok.toNat
      else
        let M := lookup (-tok).toNat
        (M.2.2.2, -M.2.1, -M.2.2.1, M.1)
    m2Mul mat (evalWordM2Z lookup rest)

private def abelCount (idx : Int) (w : List Int) : ℤ :=
  w.foldl (fun acc tok => if tok == idx then acc + 1 else if tok == -idx then acc - 1 else acc) 0

private def checkUpRow (p : ℤ) (lookup : Nat → M2Z) (infIdxs : List Int)
    (G : M2Z) (cosets : List (ℤ × ℤ × List Int)) (expectedRow : List ℤ) : Bool :=
  let rng := (List.range p.toNat).map (fun k => (k : ℤ))
  let okDomain := (cosets.map (fun t => t.1) == rng) && (rng.all fun k => (cosets.map (fun t => t.2.1)).contains k)
  let okMats := cosets.all fun (a, b, w) =>
    let ga : M2Z := (1, a, 0, p)
    let gb : M2Z := (1, b, 0, p)
    m2EqPM (m2Mul ga G) (m2Mul (evalWordM2Z lookup w) gb)
  let row := infIdxs.map fun j =>
    cosets.foldl (fun acc (_, _, w) => acc + abelCount j w) 0
  okDomain && okMats && (row == expectedRow)

private def checkWpRow (p h : ℤ) (lookup : Nat → M2Z) (infIdxs : List Int)
    (G : M2Z) (wW : List Int) (expectedRow : List ℤ) : Bool :=
  let Wp : M2Z := (p, -h, 2 * p, -p)
  let WpNeg : M2Z := (-p, h, -2 * p, p)
  let okMat := m2EqPM (m2Mul Wp (m2Mul G WpNeg)) (m2Scale p (evalWordM2Z lookup wW))
  let row := infIdxs.map fun j => abelCount j wW
  okMat && (row == expectedRow)

/-- **THEOREM (End-to-End `SL_2(ℤ)` Derivation of `U3_mat` and `W3_mat` on `Γ_0(6)`):**
Verifies EVERY double-coset intertwining `g_a * G = ± evalWord(w) * g_b` (`3 × 3 = 9` equations)
and `W_3 * G * (-W_3) = ± 3 * evalWord(wW)` (`3` equations) directly in `M_2(ℤ)` on the literal
Kulkarni generators `T = [[1,1],[0,1]]`, `G1 = [[5,-1],[6,-1]]`, `G2 = [[7,-3],[12,-5]]`,
deriving every entry of `U3_mat` and `W3_mat` inside the Lean 4 kernel. -/
theorem gamma0_6_Up_Wp_derived_from_SL2Z :
    let lookup : Nat → M2Z
      | 1 => (1, 1, 0, 1)
      | 2 => (5, -1, 6, -1)
      | 3 => (7, -3, 12, -5)
      | _ => (1, 0, 0, 1)
    let idxs : List Int := [1, 2, 3]
    checkUpRow 3 lookup idxs (lookup 1) [(0, 1, []), (1, 2, []), (2, 0, [1])] [1, 0, 0] = true ∧
    checkUpRow 3 lookup idxs (lookup 2) [(0, 1, [-2, 3]), (1, 2, [3, -2]), (2, 0, [2, -1, 2, -1, 2])] [-2, 1, 2] = true ∧
    checkUpRow 3 lookup idxs (lookup 3) [(0, 0, [-2, -1, 2]), (1, 1, [3, 3, 3]), (2, 2, [2, -1, -2])] [-2, 0, 3] = true ∧
    checkWpRow 3 2 lookup idxs (lookup 1) [-3] [0, 0, -1] = true ∧
    checkWpRow 3 2 lookup idxs (lookup 2) [-2] [0, -1, 0] = true ∧
    checkWpRow 3 2 lookup idxs (lookup 3) [-1] [-1, 0, 0] = true := by
  decide

/-- **THEOREM (End-to-End `SL_2(ℤ)` Derivation of `U5_mat` and `W5_mat` on `Γ_0(10)`):**
Verifies EVERY double-coset intertwining (`3 × 5 = 15` equations) and `W_5` conjugation (`3` equations)
on the literal Kulkarni generators `T, G1, G2, E0, E5` of `Γ_0(10)/{±I}` (with `E0^2 = E5^2 = -I`),
deriving every entry of `U5_mat` and `W5_mat` inside the Lean 4 kernel. -/
theorem gamma0_10_Up_Wp_derived_from_SL2Z :
    let lookup : Nat → M2Z
      | 1 => (1, 1, 0, 1)
      | 2 => (19, -7, 30, -11)
      | 3 => (11, -5, 20, -9)
      | 4 => (3, -1, 10, -3)
      | 5 => (7, -5, 10, -7)
      | _ => (1, 0, 0, 1)
    let idxs : List Int := [1, 2, 3]
    checkUpRow 5 lookup idxs (lookup 1)
      [(0, 1, []), (1, 2, []), (2, 3, []), (3, 4, []), (4, 0, [1])] [1, 0, 0] = true ∧
    checkUpRow 5 lookup idxs (lookup 2)
      [(0, 2, [4, -2, 5, 3, 3]), (1, 3, [4, -1, 5, 2, 4, -1, 5]), (2, 4, [3, 3, 4, -2, 5]),
       (3, 0, [5, 4, -1, 5, 2, 4]), (4, 1, [5, 2, 4, -1, 5, 4])] [-4, 1, 4] = true ∧
    checkUpRow 5 lookup idxs (lookup 3)
      [(0, 0, [4, -2, 5, -1, 5, 2, 4]), (1, 1, [4, -1, 4]), (2, 2, [3, 3, 3, 3, 3]),
       (3, 3, [5, -1, 5]), (4, 4, [5, 2, 4, -1, 4, -2, 5])] [-4, 0, 5] = true ∧
    checkWpRow 5 3 lookup idxs (lookup 1) [-3] [0, 0, -1] = true ∧
    checkWpRow 5 3 lookup idxs (lookup 2) [4, -2, 5] [0, -1, 0] = true ∧
    checkWpRow 5 3 lookup idxs (lookup 3) [-1] [-1, 0, 0] = true := by
  decide

/-- **THEOREM (End-to-End `SL_2(ℤ)` Derivation of `U7_mat` and `W7_mat` on `Γ_0(14)`):**
Verifies EVERY double-coset intertwining (`5 × 7 = 35` equations) and `W_7` conjugation (`5` equations)
on the literal Kulkarni generators `T, G1, G2, G3, G4` of `Γ_0(14)/{±I}`, deriving every entry
of `U7_mat` and `W7_mat` inside the Lean 4 kernel. -/
theorem gamma0_14_Up_Wp_derived_from_SL2Z :
    let lookup : Nat → M2Z
      | 1 => (1, 1, 0, 1)
      | 2 => (9, -2, 14, -3)
      | 3 => (41, -11, 56, -15)
      | 4 => (29, -9, 42, -13)
      | 5 => (11, -4, 14, -5)
      | _ => (1, 0, 0, 1)
    let idxs : List Int := [1, 2, 3, 4, 5]
    checkUpRow 7 lookup idxs (lookup 1)
      [(0, 1, []), (1, 2, []), (2, 3, []), (3, 4, []), (4, 5, []), (5, 6, []), (6, 0, [1])]
      [1, 0, 0, 0, 0] = true ∧
    checkUpRow 7 lookup idxs (lookup 2)
      [(0, 6, [-2, 4, -5, 4, -5]), (1, 1, [-2, -5, 2]), (2, 3, [-5, 2, -3, 5]),
       (3, 5, [2, -3, 5, 2, -3]), (4, 0, [2, -1, 5, -4, 2, -1, 5, -4, 2]),
       (5, 2, [5, -2, 4]), (6, 4, [5, -4, 2, -1, 5, -2])]
      [-3, 4, -3, 0, 3] = true ∧
    checkUpRow 7 lookup idxs (lookup 3)
      [(0, 4, [-2, 4, 5, -2]), (1, 5, [-2, -5, 3, -2, -5, 3, -2, -5, 3, -2, -5]),
       (2, 6, [-5, 2, 4, -5]), (3, 0, [2, -3, 5, 5, -4, 2, -1, 5, -4, 2]),
       (4, 1, [4, -5, 1, -5, 2]), (5, 2, [5, -2, 1, -2, 4]),
       (6, 3, [5, -4, 2, -1, 5, -4, 2, 2, -3, 5])]
      [0, 0, 1, 0, 0] = true ∧
    checkUpRow 7 lookup idxs (lookup 4)
      [(0, 5, [-2, 4, -5, 3, -2, -5]), (1, 6, [-2, -5, 3, -2, 4, -5]),
       (2, 0, [-5, 2, -4, 2, -1, 5, -4, 2]), (3, 1, [2, -3, 5, 2, -5, 2]),
       (4, 2, [4, -5, 1, -2, 4, -5, 1, -2, 4]), (5, 3, [5, -2, 5, 2, -3, 5]),
       (6, 4, [5, -4, 2, -1, 5, -4, 5, -2])]
      [0, 0, 0, 1, 0] = true ∧
    checkUpRow 7 lookup idxs (lookup 5)
      [(0, 6, [-2, 4, -2, 4, -5]), (1, 3, [-3, 5, 2, -3, 5]),
       (2, 0, [-5, 2, -1, 5, -4, 2]), (3, 4, [2, -3, 5, -2]),
       (4, 1, [4, -5, 2]), (5, 5, [5, -2, -5]),
       (6, 2, [5, -4, 2, -1, 5, -4, 2, -1, 5])]
      [-3, 3, -3, 0, 4] = true ∧
    checkWpRow 7 4 lookup idxs (lookup 1) [-5, 3, -2] [0, -1, 1, 0, -1] = true ∧
    checkWpRow 7 4 lookup idxs (lookup 2) [-2] [0, -1, 0, 0, 0] = true ∧
    checkWpRow 7 4 lookup idxs (lookup 3) [-5, 1, -2] [1, -1, 0, 0, -1] = true ∧
    checkWpRow 7 4 lookup idxs (lookup 4) [-4] [0, 0, 0, -1, 0] = true ∧
    checkWpRow 7 4 lookup idxs (lookup 5) [-5] [0, 0, 0, 0, -1] = true := by
  decide

/-- **THEOREM (Intrinsic Seed-Independence of the Weight-`(2+ε)` Lifting Obstruction `(pI - U_p) ρ(b)`):**
For ANY matrix `U ∈ M_d(ℤ)` obeying `(U - I)(U - p I) = 0`, over ANY commutative ring `R`,
shifting a defect vector `b` by `(U - I) w` (corresponding to changing the initial weight-`(2+ε)`
cocycle seed by an untwisted weight-2 cocycle `δ` with specialization `w`) leaves `(pI - U) b`
(and hence the ordinary projection `e₁ b = (p-1)⁻¹ (pI - U) b`) IDENTICALLY UNCHANGED! -/
theorem deformed_obstruction_seed_independent
    {d : ℕ} {R : Type*} [CommRing R] (p : ℤ)
    (U : Matrix (Fin d) (Fin d) ℤ)
    (hU2 : (U - 1) * (U - p • (1 : Matrix (Fin d) (Fin d) ℤ)) = 0)
    (b w : Fin d → R) :
    let UR := U.map (Int.castRingHom R)
    let P := (p : R) • (1 : Matrix (Fin d) (Fin d) R) - UR
    P.mulVec (b + (UR - 1).mulVec w) = P.mulVec b := by
  intro UR P
  have hcomm : (U - p • (1 : Matrix (Fin d) (Fin d) ℤ)) * (U - 1) = 0 := by
    have hc : (U - p • (1 : Matrix (Fin d) (Fin d) ℤ)) * (U - 1) =
        (U - 1) * (U - p • (1 : Matrix (Fin d) (Fin d) ℤ)) := by
      ext i j
      simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hc, hU2]
  let f := RingHom.mapMatrix (m := Fin d) (Int.castRingHom R)
  have hPR : P * (UR - 1) = 0 := by
    have hm := congrArg f hcomm
    have hsm : f (p • (1 : Matrix (Fin d) (Fin d) ℤ)) = (p : R) • (1 : Matrix (Fin d) (Fin d) R) := by
      ext i j
      simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij]
    simp only [map_mul, map_sub, map_one, map_zero, hsm] at hm
    have hm' : (UR - (p : R) • (1 : Matrix (Fin d) (Fin d) R)) * (UR - 1) = 0 := hm
    have hneg : P * (UR - 1) = -((UR - (p : R) • (1 : Matrix (Fin d) (Fin d) R)) * (UR - 1)) := by
      dsimp only [P]
      rw [← neg_mul, neg_sub]
    rw [hneg, hm', neg_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hPR, Matrix.zero_mulVec, add_zero]

/-- **THEOREM (Unconditional Mod-`p` Divisibility of `μ₁(γ)(1) + μ₁(W_p γ W_p⁻¹)(1)` for ANY Lift):**
For ANY `U, W ∈ M_d(ℤ)` satisfying `(W + I)(U - p I) = 0`, and ANY integer vector `v : Fin d → ℤ`
whose mod-`p` reduction is `U`-fixed (`∀ i, p ∣ (U *ᵥ v - v) i`, as holds for the zeroth moment of
EVERY `U_p`-fixed weight-`(2+ε)` lift because `log_p(a + cz) ≡ 0 (mod p)`), the two-chart sum
`v + W *ᵥ v` is AUTOMATICALLY divisible by `p` (`∀ i, p ∣ (v + W *ᵥ v) i`) — even when individual
entries `v i` are NOT divisible by `p`! -/
theorem two_chart_m1_sum_div_by_p
    {d : ℕ} (p : ℤ)
    (U W : Matrix (Fin d) (Fin d) ℤ)
    (hWU : (W + 1) * (U - p • (1 : Matrix (Fin d) (Fin d) ℤ)) = 0)
    (v : Fin d → ℤ)
    (hUv : ∀ i : Fin d, p ∣ (U.mulVec v - v) i) :
    ∀ i : Fin d, p ∣ (v + W.mulVec v) i := by
  have h0 : ((W + 1) * (U - p • (1 : Matrix (Fin d) (Fin d) ℤ))).mulVec v = 0 := by
    rw [hWU, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_mulVec] at h0
  have hsplit : (U - p • (1 : Matrix (Fin d) (Fin d) ℤ)).mulVec v =
      (U.mulVec v - v) + (1 - p) • v := by
    ext i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul] at h0
  intro i
  have hi := congrFun h0 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  -- (W + 1) *ᵥ (U v - v) is divisible by p
  have hdvd1 : p ∣ ((W + 1).mulVec (U.mulVec v - v)) i := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (hUv j) _
  -- From hdvd1 + (1 - p) * ((W + 1) v) i = 0, get ((W + 1) v) i = p * ((W + 1) v) i - ((W + 1)(Uv-v)) i
  have heq : (v + W.mulVec v) i = p * ((W + 1).mulVec v) i - ((W + 1).mulVec (U.mulVec v - v)) i := by
    have hwi : ((W + 1).mulVec v) i = (v + W.mulVec v) i := by
      simp [Matrix.add_mulVec, Matrix.one_mulVec]; ring
    linarith [hi, hwi]
  rw [heq]
  exact dvd_sub (dvd_mul_right p _) hdvd1

end SpectralUniqueness

end Paper10
