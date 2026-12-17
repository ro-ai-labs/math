import TraceCriterion.StandardCartierPair
import TraceCriterion.QuadraticTraceResidue

/-! Reduction of marked sextic traces over arbitrary finite extensions at split primes. -/

namespace TraceCriterion.ExtensionTraceResidue

open Finset Polynomial SexticTraceCoefficients

/-- An exponent with the same base-`p` digit in every position selects a power of
one coefficient. The degree bound prevents carries between adjacent positions. -/
private theorem repeated_digit_coeff {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X])
    (hg : g.natDegree < p) (d : ℕ) (hd : d < p) (n : ℕ) :
    (g ^ (∑ i ∈ range n, p ^ i)).coeff (d * ∑ i ∈ range n, p ^ i) =
      (g.coeff d) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s := ∑ i ∈ range n, p ^ i
    have hs : ∑ i ∈ range (n+1), p ^ i = 1 + s * p := by
      rw [sum_range_succ']
      simp only [pow_succ, ← sum_mul, pow_zero, s, add_comm]
    have he : (g ^ s) ^ p = expand (ZMod p) p (g ^ s) := by
      rw [← map_frobenius_expand, ZMod.frobenius_zmod, map_id]
    rw [hs, pow_add, pow_one, pow_mul, he, show d * (1 + s*p) = d + (d*s)*p by ring,
      coeff_mul, sum_eq_single (d, (d*s)*p)]
    · rw [coeff_expand_mul (Fact.out : p.Prime).pos]
      change g.coeff d * (g ^ s).coeff (d*s) = _
      rw [ih, pow_succ']
    · rintro ⟨i,j⟩ hij hne
      rw [mem_antidiagonal] at hij
      change i + j = d + (d*s)*p at hij
      by_cases hi : i < p
      · apply mul_eq_zero_of_right
        rw [coeff_expand (Fact.out : p.Prime).pos, ite_eq_right]
        rintro ⟨t, rfl⟩
        have hmod := congrArg (· % p) hij
        simp [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hd] at hmod
        exact hne (Prod.ext hmod (by dsimp; omega))
      · exact mul_eq_zero_of_left (coeff_eq_zero_of_natDegree_lt (by omega)) _
    · simp [mem_antidiagonal]

private theorem sum_pow_field (K : Type*) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    (∑ x : K, x ^ n) = if 0 < n ∧ Fintype.card K - 1 ∣ n then -1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  let : Fintype (WithZero Kˣ) := inferInstanceAs (Fintype (Option Kˣ))
  have h := (WithZero.withZeroUnitsEquiv (G := K)).toEquiv.sum_comp (fun x => x ^ n)
  change (∑ x : Option Kˣ, _) = _ at h
  rw [← h, Fintype.sum_option]
  change (0 : K) ^ n + ∑ x : Kˣ, (x : K) ^ n = _
  rw [zero_pow hn, zero_add, FiniteField.sum_pow_units]
  simp [Nat.pos_of_ne_zero hn]

/-- At the Euler power of a sextic just three positive multiples of the group
order contribute to the finite-field sum. -/
private theorem sum_eval_three {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (f : K[X]) (hf : f.natDegree ≤ 3 * (Fintype.card K - 1)) :
    let q := Fintype.card K - 1
    ∑ x : K, f.eval x = -(f.coeff q + f.coeff (2*q) + f.coeff (3*q)) := by
  intro q
  have hq : 0 < q := by
    have := Fintype.one_lt_card (α := K)
    dsimp [q]; omega
  let S : Finset ℕ := {q, 2*q, 3*q}
  have hs : S ⊆ range (3*q+1) := by
    intro j hj
    simp only [S, mem_insert, mem_singleton] at hj
    rw [mem_range]
    rcases hj with rfl | rfl | rfl <;> omega
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  rw [sum_comm]
  simp_rw [← mul_sum]
  change (∑ i ∈ range (3*q+1), f.coeff i * ∑ x : K, x ^ i) = _
  rw [← sum_subset hs]
  · have hm (m : ℕ) (hm : 0 < m) : (∑ x : K, x ^ (m*q)) = -1 := by
      rw [sum_pow_field, ite_eq_left ⟨Nat.mul_pos hm hq, dvd_mul_left _ _⟩]
    have h₁ := hm 1 (by decide)
    simp only [one_mul] at h₁
    simp [S, h₁, hm 2 (by decide), hm 3 (by decide),
      show q ≠ 2*q by omega, show q ≠ 3*q by omega, show 2*q ≠ 3*q by omega]
    ring
  · intro j hj hjS
    rw [mem_range] at hj
    apply mul_eq_zero_of_right
    rw [sum_pow_field, ite_eq_right]
    rintro ⟨hj0, m, hm⟩
    change j = q*m at hm
    have hm' : m < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left q h
      omega
    interval_cases m <;> simp_all [S, Nat.mul_comm]

/-- Reduction of the point count, with coefficients still taken at the full
extension-field Euler exponent. -/
private theorem trace_coeff_field {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod p) K] (hp : 2 < p)
    (hodd : Odd (Fintype.card K)) (b c : ZMod p) :
    let q := Fintype.card K
    let F := sextic b c ^ (q/2)
    let φ := algebraMap (ZMod p) K
    (MarkedScales.sexticTrace (φ b) (φ c) : K) =
      φ (F.coeff (q-1) + F.coeff (2*(q-1))) := by
  intro q F φ
  have : CharP K p := charP_of_injective_algebraMap' (ZMod p) p
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K p]; omega
  obtain ⟨u, hu⟩ := hodd
  change q = 2*u+1 at hu
  have hexp : q / 2 * 6 = 3 * (q-1) := by omega
  let f := (sextic b c).map φ
  have hdeg : f.natDegree ≤ 6 := by
    apply natDegree_map_le.trans
    unfold sextic
    compute_degree
  have htop : f.coeff 6 = φ c := by
    dsimp [f]
    rw [coeff_map, sextic, show 6 = 3 + 3 by decide,
      coeff_mul_add_eq_of_natDegree_le (by compute_degree) (by compute_degree)]
    simp
  have he (x : K) : f.eval x = (φ b + x^3)*(φ b + φ c*x^3) := by simp [f, sextic]
  have hs : MarkedScales.sexticTrace (φ b) (φ c) =
      -(∑ x : K, quadraticChar K (f.eval x)) - quadraticChar K (φ c) := by
    simp only [MarkedScales.sexticTrace, MarkedScales.sexticPoints, MarkedScales.fiberSize,
      quadraticChar_card_sqrts hchar, he, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [hs, Int.cast_sub, Int.cast_neg, Int.cast_sum]
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hchar, ← eval_pow]
  have hd : (f^(q/2)).natDegree ≤ 3*(q-1) :=
    hexp ▸ natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdeg)
  rw [sum_eval_three _ hd]
  change -(-( (f^(q/2)).coeff (q-1) + (f^(q/2)).coeff (2*(q-1)) +
    (f^(q/2)).coeff (3*(q-1)))) - (φ c)^(q/2) = _
  rw [← hexp, coeff_pow_of_natDegree_le hdeg, htop, show f ^ (q/2) = F.map φ by simp [f, F],
    coeff_map, coeff_map, map_add]
  ring

/-- Over every positive-degree extension at a good split prime the reduced trace
is the sum of the corresponding powers of the two diagonal Cartier coefficients. -/
theorem sexticTrace_eq_sum_powers {p k n : ℕ} [Fact p.Prime] (K : Type*) [Field K]
    [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hp : p = 6*k+1) (hp7 : 7 < p) (hn : 0 < n) (hK : Fintype.card K = p^n) (b c : ZMod p) :
    (MarkedScales.sexticTrace (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c) : K) =
      algebraMap (ZMod p) K ((StandardCartierPair.coeffPair b c).1 ^ n +
        (StandardCartierPair.coeffPair b c).2 ^ n) := by
  let s := ∑ i ∈ range n, p^i
  let Q : (ZMod p)[X] := (C b + X) * (C b + C c * X)
  let g := Q^(p/2)
  have he : expand (ZMod p) 3 g = sextic b c ^ (p/2) := by simp [g, Q, sextic]
  have hQ : Q.natDegree ≤ 2 := by dsimp [Q]; compute_degree
  have hg : g.natDegree < p := by
    have := (natDegree_pow_le (p := Q) (n := p/2)).trans (Nat.mul_le_mul_left _ hQ)
    change (Q^(p/2)).natDegree < p
    omega
  have hq : p^n - 1 = s * (6*k) := by
    have h := geom_sum_mul_of_one_le (by omega : 1 ≤ p) n
    simpa only [s, show p-1 = 6*k by omega] using h.symm
  have hodd : Odd (p^n) := (show Odd p from ⟨3*k, by omega⟩).pow
  have hhalf : p^n / 2 = p/2*s := by
    have hpos : 1 < p^n := one_lt_pow₀ (by omega : 1 < p) hn.ne'
    have h : s*(6*k) = 2*((3*k)*s) := by ring
    rw [show p/2 = 3*k by omega]
    omega
  have hF : sextic b c ^ (p^n/2) = expand (ZMod p) 3 (g^s) := by
    rw [hhalf, pow_mul, ← he]
    exact ((expand (ZMod p) 3).map_pow g s).symm
  have h := trace_coeff_field K (by omega : 2 < p) (hK ▸ hodd) b c
  dsimp only at h
  rw [hK, hF, hq] at h
  rw [h]
  apply congrArg
  change _ = ((sextic b c ^ (p/2)).coeff (p-1))^n + ((sextic b c ^ (p/2)).coeff (2*(p-1)))^n
  rw [← he, show p-1 = (2*k)*3 by omega, show 2*((2*k)*3) = (4*k)*3 by omega,
    show s*(6*k) = ((2*k)*s)*3 by ring, show 2*(((2*k)*s)*3) = ((4*k)*s)*3 by ring]
  simp only [coeff_expand_mul (by decide : 0 < 3)]
  exact congrArg₂ (· + ·) (repeated_digit_coeff g hg (2*k) (by omega) n)
    (repeated_digit_coeff g hg (4*k) (by omega) n)

end TraceCriterion.ExtensionTraceResidue
