import TraceCriterion.ExtensionTraceResidue

/-! Vanishing of the reduced trace on the two standard secp256k1 sextics. -/

namespace TraceCriterion.Secp256k1ZeroResidue

open MarkedScales Secp256k1

private theorem omega_power (n : ℕ) : (-omega)^n = -1 ↔ n % 6 = 3 := by
  have period : (-omega)^6 = 1 := by decide
  have h : (-omega)^n = (-omega)^(n%6) := by
    conv_lhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul, period, one_pow, mul_one]
  rw [h]
  have bound := Nat.mod_lt n (by decide : 0 < 6)
  generalize n % 6 = r at *
  interval_cases r <;> decide

/-- On either standard curve the reduced extension trace vanishes precisely in
degrees congruent to three modulo six. -/
theorem trace_residue_zero_iff (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {n : ℕ} (hn : 0 < n) (hK : Fintype.card K = p^n) {s : F} (hs : s=-1 ∨ s=5/4) :
    (sexticTrace (7:K) (algebraMap F K s) : K) = 0 ↔ n % 6 = 3 := by
  let a := (-238911465918039986966665730306072050093 : F)
  let d := (432420386565659656852420866390673177327 : F)
  have ratio : d = -omega * a := by decide
  have ha : a ≠ 0 := by decide
  have H := ExtensionTraceResidue.sexticTrace_eq_sum_powers K (by decide : p=6*((p-1)/6)+1)
    (by decide) hn hK (7:F) s
  rw [StandardCartierPair.standard_coefficients hs, map_ofNat] at H
  change (sexticTrace (7:K) (algebraMap F K s) : K) = algebraMap F K (d^n + a^n) at H
  rw [H, map_eq_zero, ratio, mul_pow, ← add_one_mul, mul_eq_zero, or_iff_left (pow_ne_zero n ha),
    add_eq_zero_iff_eq_neg, omega_power]

/-- An integer trace of zero forces a degree congruent to three modulo six. -/
theorem trace_zero_requires_degree (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra F K] {n : ℕ} (hn : 0 < n) (hK : Fintype.card K = p^n) {s : F} (hs : s=-1 ∨ s=5/4)
    (hzero : sexticTrace (7:K) (algebraMap F K s) = 0) : n % 6 = 3 :=
  (trace_residue_zero_iff K hn hK hs).mp (by rw [hzero, Int.cast_zero])

end TraceCriterion.Secp256k1ZeroResidue
