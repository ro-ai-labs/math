import TraceCriterion.SexticTraceCoefficients

/-! Quadratic-extension traces of the marked sextic, reduced in its characteristic. -/

namespace TraceCriterion.QuadraticTraceResidue

open Finset Polynomial
open SexticTraceCoefficients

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

/-- The nonzero moments have exponents equal to the first, second, or third multiple of
`p²−1`. Each multiple determines the two base-`p` digits uniquely. -/
private theorem weighted_moment {p : ℕ} (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hp : 2 < p) (hK : Fintype.card K = p ^ 2) (a : ℕ → K) (r s : ℕ × ℕ)
    (hr : r.1 < p ∧ r.2 < p) (hs : s.1 < p ∧ s.2 < p)
    (hr' : 3 * (r.1 + p * r.2) = p ^ 2 - 1)
    (hs' : 3 * (s.1 + p * s.2) = 2 * (p ^ 2 - 1)) :
    (∑ x : K, ∑ i ∈ range p, ∑ j ∈ range p, a i * a j * x ^ (3 * (i + p * j))) =
      -(a r.1 * a r.2 + a s.1 * a s.2 + a (p - 1) ^ 2) := by
  let e (z : ℕ × ℕ) := 3 * (z.1 + p * z.2)
  let t : ℕ × ℕ := (p - 1, p - 1)
  let S : Finset (ℕ × ℕ) := {r, s, t}
  let box := range p ×ˢ range p
  have ht : p - 1 + p * (p - 1) = p ^ 2 - 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    rw [hm, Nat.succ_sub_one]
    have h : m.succ ^ 2 = m + m.succ * m + 1 := by simp only [Nat.succ_eq_add_one]; ring
    omega
  have ht' : e t = 3 * (p ^ 2 - 1) := by dsimp [e, t]; rw [ht]
  change e r = _ at hr'
  change e s = _ at hs'
  have hpos : 0 < p ^ 2 - 1 := by omega
  have hrs : r ≠ s := fun h => by rw [h] at hr'; omega
  have hrt : r ≠ t := fun h => by rw [h] at hr'; omega
  have hst : s ≠ t := fun h => by rw [h] at hs'; omega
  have hS : S ⊆ box := by
    intro z hz
    simp only [S, mem_insert, mem_singleton] at hz
    simp only [box, mem_product, mem_range]
    rcases hz with rfl | rfl | rfl
    · exact hr
    · exact hs
    · dsimp [t]; omega
  have unique_digits (z w : ℕ × ℕ) (hz : z ∈ box) (hw : w ∈ box) (h : e z = e w) : z = w := by
    simp only [box, mem_product, mem_range] at hz hw
    have hh : z.1 + p * z.2 = w.1 + p * w.2 := by dsimp [e] at h; omega
    have hlo := congrArg (· % p) hh
    simp [Nat.add_mod, Nat.mod_eq_of_lt hz.1, Nat.mod_eq_of_lt hw.1] at hlo
    apply Prod.ext hlo
    rw [hlo] at hh
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel hh)
  have nonzero (m : ℕ) (hm : 0 < m) :
      (if 0 < m * (p ^ 2 - 1) ∧ p ^ 2 - 1 ∣ m * (p ^ 2 - 1) then (-1 : K) else 0) = -1 :=
    ite_eq_left ⟨Nat.mul_pos hm hpos, dvd_mul_left _ _⟩
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset K)), ← mul_sum, sum_pow_field, hK]
  rw [← sum_product']
  change (∑ z ∈ box, a z.1 * a z.2 * (if 0 < e z ∧ p ^ 2 - 1 ∣ e z then -1 else 0)) = _
  rw [← sum_subset hS]
  · have h₁ := nonzero 1 (by decide)
    simp only [one_mul] at h₁
    rw [show S = {r, s, t} by rfl, sum_insert (show r ∉ ({s, t} : Finset _) by simp [hrs, hrt]),
      sum_insert (show s ∉ ({t} : Finset _) by simp [hst]), sum_singleton]
    simp only [hr', hs', ht', h₁, nonzero 2 (by decide), nonzero 3 (by decide), t]
    ring
  · intro z hz hzS
    apply mul_eq_zero_of_right
    apply ite_eq_right
    rintro ⟨he, m, hm⟩
    have hb := hz
    simp only [box, mem_product, mem_range] at hb
    have hub : z.1 + p * z.2 ≤ p ^ 2 - 1 := by
      rw [← ht]
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
    have hmle : m ≤ 3 := by
      by_contra! h
      have := Nat.mul_le_mul_left (p ^ 2 - 1) (show 4 ≤ m by omega)
      dsimp [e] at hm
      omega
    have hmpos : 0 < m := by
      by_contra! h
      rw [show m = 0 by omega, Nat.mul_zero] at hm
      omega
    apply hzS
    interval_cases m
    · exact (unique_digits z r hz (hS (by simp [S])) (by omega)) ▸ (by simp [S])
    · exact (unique_digits z s hz (hS (by simp [S])) (by omega)) ▸ (by simp [S])
    · exact (unique_digits z t hz (hS (by simp [S])) (by omega)) ▸ (by simp [S])

private theorem frobenius_product {p : ℕ} [Fact p.Prime] (K : Type*) [Field K]
    [CharP K p] [Algebra (ZMod p) K] (g : (ZMod p)[X]) (hd : g.natDegree < p) (x : K) :
    let a := fun i => algebraMap (ZMod p) K (g.coeff i)
    let v := g.eval₂ (algebraMap (ZMod p) K) (x ^ 3)
    v * v ^ p = ∑ i ∈ range p, ∑ j ∈ range p, a i * a j * x ^ (3 * (i + p * j)) := by
  dsimp only
  rw [eval₂_eq_sum_range' _ hd, sum_pow_char, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← map_pow, ZMod.pow_card]
  ring

/-- The Euler power expressed in the variable `x³`. -/
private noncomputable def eulerPoly {p : ℕ} [Fact p.Prime] (b c : ZMod p) : (ZMod p)[X] :=
  ((C b + X) * (C b + C c * X)) ^ (p / 2)

private theorem expand_eulerPoly {p : ℕ} [Fact p.Prime] (b c : ZMod p) :
    expand (ZMod p) 3 (eulerPoly b c) = sextic b c ^ (p / 2) := by simp [eulerPoly, sextic]

private theorem trace_digits {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod p) K] (hp : 2 < p) (hK : Fintype.card K = p ^ 2)
    (b c : ZMod p) (r s : ℕ × ℕ) (hr : r.1 < p ∧ r.2 < p) (hs : s.1 < p ∧ s.2 < p)
    (hr' : 3 * (r.1 + p * r.2) = p ^ 2 - 1)
    (hs' : 3 * (s.1 + p * s.2) = 2 * (p ^ 2 - 1)) :
    (MarkedScales.sexticTrace (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c) : K) =
      algebraMap (ZMod p) K ((eulerPoly b c).coeff r.1 * (eulerPoly b c).coeff r.2 +
        (eulerPoly b c).coeff s.1 * (eulerPoly b c).coeff s.2) := by
  let φ := algebraMap (ZMod p) K
  obtain ⟨l, hl⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  let Q : (ZMod p)[X] := (C b + X) * (C b + C c * X)
  let g := eulerPoly b c
  have hQ : Q.natDegree ≤ 2 := by dsimp [Q]; compute_degree
  have hd : g.natDegree < p := by
    have := (natDegree_pow_le (p := Q) (n := p / 2)).trans (Nat.mul_le_mul_left _ hQ)
    change (Q ^ (p / 2)).natDegree < p
    omega
  have htop : g.coeff (p - 1) = c ^ (p / 2) := by
    have hc : Q.coeff 2 = c := by
      dsimp [Q]
      rw [show 2 = 1 + 1 by decide,
        coeff_mul_add_eq_of_natDegree_le (by compute_degree) (by compute_degree)]
      simp
    change (Q ^ (p / 2)).coeff (p - 1) = _
    rw [show p - 1 = p / 2 * 2 by omega, coeff_pow_of_natDegree_le hQ, hc]
  have : CharP K p := charP_of_injective_algebraMap' (ZMod p) p
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K p]; omega
  have hpower : Fintype.card K / 2 = p / 2 + p / 2 * p := by
    rw [hK, hl, show (2 * l + 1) / 2 = l by omega]
    have h : (2 * l + 1) ^ 2 = 2 * (l + l * (2 * l + 1)) + 1 := by ring
    omega
  let v (x : K) := (φ b + x ^ 3) * (φ b + φ c * x ^ 3)
  have hv (x : K) : v x ^ (p / 2) = g.eval₂ φ (x ^ 3) := by
    simp only [g, eulerPoly, v, eval₂_pow, eval₂_mul, eval₂_add, eval₂_C, eval₂_X]
  have htrace : MarkedScales.sexticTrace (φ b) (φ c) =
      -(∑ x : K, quadraticChar K (v x)) - quadraticChar K (φ c) := by
    simp only [MarkedScales.sexticTrace, MarkedScales.sexticPoints, MarkedScales.fiberSize,
      quadraticChar_card_sqrts hchar, v, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    ring
  change (MarkedScales.sexticTrace (φ b) (φ c) : K) = _
  rw [htrace, Int.cast_sub, Int.cast_neg, Int.cast_sum]
  have val (x : K) :
      ((quadraticChar K (v x) : ℤ) : K) =
        ∑ i ∈ range p, ∑ j ∈ range p, φ (g.coeff i) * φ (g.coeff j) * x ^ (3 * (i + p * j)) := by
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar, hpower, pow_add, pow_mul, hv]
    exact frobenius_product K g hd x
  have inf : ((quadraticChar K (φ c) : ℤ) : K) = (φ (c ^ (p / 2))) ^ 2 := by
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar, hpower, pow_add, pow_mul, ← map_pow φ,
      ← map_pow φ, ZMod.pow_card, pow_two]
  simp_rw [val]
  rw [weighted_moment K hp hK (fun i => φ (g.coeff i)) r s hr hs hr' hs', htop, inf]
  simp only [g, φ, map_add, map_mul, map_pow]
  ring

/-- The actual quadratic-extension trace reduces to the sum of squares of the two
prime-field trace coefficients. This identity allows arbitrary parameters, including zero. -/
theorem sexticTrace_eq_sum_squares {p k : ℕ} [Fact p.Prime] (K : Type*) [Field K]
    [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hp : p = 6 * k + 1) (hp7 : 7 < p) (hK : Fintype.card K = p ^ 2) (b c : ZMod p) :
    (MarkedScales.sexticTrace (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c) : K) =
      algebraMap (ZMod p) K (((sextic b c ^ (p / 2)).coeff (p - 1)) ^ 2 +
        ((sextic b c ^ (p / 2)).coeff (2 * (p - 1))) ^ 2) := by
  have horder : p ^ 2 - 1 = 3 * (2 * k + p * (2 * k)) := by
    have H : p ^ 2 = 3 * (2 * k + p * (2 * k)) + 1 := by rw [hp]; ring
    omega
  have h := trace_digits K (by omega : 2 < p) hK b c (2 * k, 2 * k) (4 * k, 4 * k)
    (by constructor <;> dsimp <;> omega) (by constructor <;> dsimp <;> omega) horder.symm
    (by dsimp only; rw [horder, hp]; ring)
  rw [h, ← expand_eulerPoly,
    show p - 1 = (2 * k) * 3 by omega, show 2 * ((2 * k) * 3) = (4 * k) * 3 by omega,
    coeff_expand_mul (by decide : 0 < 3), coeff_expand_mul (by decide : 0 < 3)]
  simp [pow_two]

/-- At inert primes the two nonleading pairs of base-`p` digits are transposes, so the
quadratic-extension trace reduces to twice the product of the off-diagonal coefficients. -/
theorem sexticTrace_eq_twice_product {p k : ℕ} [Fact p.Prime] (K : Type*) [Field K]
    [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hp : p = 6 * k + 5) (hK : Fintype.card K = p ^ 2) (b c : ZMod p) :
    (MarkedScales.sexticTrace (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c) : K) =
      algebraMap (ZMod p) K (2 * ((sextic b c ^ (p / 2)).coeff (p - 2)) *
        ((sextic b c ^ (p / 2)).coeff (2 * p - 1))) := by
  have horder : p ^ 2 - 1 = 3 * ((4 * k + 3) + p * (2 * k + 1)) := by
    have H : p ^ 2 = 3 * ((4 * k + 3) + p * (2 * k + 1)) + 1 := by rw [hp]; ring
    omega
  have h := trace_digits K (by omega : 2 < p) hK b c (4 * k + 3, 2 * k + 1) (2 * k + 1, 4 * k + 3)
    (by constructor <;> dsimp <;> omega) (by constructor <;> dsimp <;> omega) horder.symm
    (by dsimp only; rw [horder, hp]; ring)
  rw [h, ← expand_eulerPoly, show p - 2 = (2 * k + 1) * 3 by omega,
    show 2 * p - 1 = (4 * k + 3) * 3 by omega, coeff_expand_mul (by decide : 0 < 3),
    coeff_expand_mul (by decide : 0 < 3)]
  congr 1
  dsimp only
  ring

end TraceCriterion.QuadraticTraceResidue
