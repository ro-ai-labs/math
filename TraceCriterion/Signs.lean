import TraceCriterion.Targets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TraceCriterion.Results

/-- For odd `p`, mathlib's Euler-criterion exponent equals the usual half of `p - 1`. -/
theorem odd_half (p : ℕ) (hodd : Odd p) : p / 2 = (p - 1) / 2 := by
  obtain ⟨k, hk⟩ := hodd
  omega

/-- An odd prime field detects a nonempty collection of negative signs of size below `p`. -/
theorem proveSignSum : Targets.SignSumStatement := by
  intro p r hp hodd hr ε hsign
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hp2 : 2 < p := by
    have := hp.two_le
    obtain ⟨k, hk⟩ := hodd
    omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by
      simpa only [Nat.cast_ofNat] using h)
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide : 0 < 2) hdvd)
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    rcases ZMod.neg_one_eq_one_iff.mp h with h | h <;> omega
  let negatives := Finset.univ.filter fun i => ε i = -1
  have hcount : (∑ i, ε i) = (r : ZMod p) - 2 * (negatives.card : ZMod p) := by
    calc
      (∑ i, ε i) = ∑ i, ((1 : ZMod p) - 2 * (if ε i = -1 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hsign i with hi | hi
        · simp [hi, hneg.symm]
        · simp [hi]; ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [negatives]
  constructor
  · intro hsum
    have hmul : (2 : ZMod p) * (negatives.card : ZMod p) = 0 := by
      rw [hsum] at hcount
      exact sub_eq_self.mp hcount.symm
    have hcardCast := (mul_eq_zero.mp hmul).resolve_left htwo
    have hdvd := (ZMod.natCast_eq_zero_iff negatives.card p).mp hcardCast
    have hle : negatives.card ≤ r := by
      simpa only [negatives, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_le Finset.univ (fun i => ε i = -1))
    have hlt := hle.trans_lt hr
    have hcard : negatives.card = 0 := by
      by_contra hn
      exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
    have hempty := Finset.card_eq_zero.mp hcard
    intro i
    rcases hsign i with hi | hi
    · exact hi
    · have hmem : i ∈ negatives := by simp [negatives, hi]
      simp [hempty] at hmem
  · intro h
    simp [h]

/-- Euler's criterion turns the tuple condition into the sign sum criterion. -/
theorem proveCharacterSum : Targets.CharacterSumStatement := by
  intro p r hp hodd hr u hu
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hsign (i : Fin r) : u i ^ (p / 2) = 1 ∨ u i ^ (p / 2) = -1 :=
    ZMod.pow_div_two_eq_neg_one_or_one p (hu i)
  rw [proveSignSum p r hp hodd hr _ hsign]
  constructor
  · intro h i
    obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq (u i)).mp ((ZMod.euler_criterion p (hu i)).mpr (h i))
    exact ⟨y, hy.symm⟩
  · intro h i
    obtain ⟨y, hy⟩ := h i
    exact (ZMod.euler_criterion p (hu i)).mp ((isSquare_iff_exists_sq (u i)).mpr ⟨y, hy.symm⟩)

/-- Five copies of `2` in `ZMod 5` give a false positive with `r = p`. -/
theorem size_guard_counterexample :
    ∃ u : Fin 5 → ZMod 5, (∀ i, u i ≠ 0) ∧
      (∑ i, u i ^ (5 / 2 : ℕ)) = (5 : ZMod 5) ∧
      ¬ (∀ i, ∃ y : ZMod 5, y ^ 2 = u i) := by
  refine ⟨fun _ => 2, fun _ => (by decide : (2 : ZMod 5) ≠ 0), by decide, ?_⟩
  intro h
  obtain ⟨y, hy⟩ := h 0
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpower := (ZMod.euler_criterion 5 (a := 2) (by decide)).mp
    ((isSquare_iff_exists_sq _).mpr ⟨y, hy.symm⟩)
  exact (by decide : (2 : ZMod 5) ^ (5 / 2 : ℕ) ≠ 1) hpower

private def nonvanishingExample (i : Fin 5) : ZMod 7 :=
  if i.val < 3 then 3 else if i.val = 3 then 0 else 1

/-- The tuple `(3,3,3,0,1)` gives a false positive in `ZMod 7` with `r < p`. -/
theorem nonvanishing_guard_counterexample :
    ∃ u : Fin 5 → ZMod 7, u 3 = 0 ∧
      (∑ i, u i ^ (7 / 2 : ℕ)) = (5 : ZMod 7) ∧
      ¬ (∀ i, ∃ y : ZMod 7, y ^ 2 = u i) := by
  refine ⟨nonvanishingExample, by decide, by decide, ?_⟩
  intro h
  obtain ⟨y, hy⟩ := h 0
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpower := (ZMod.euler_criterion 7 (a := 3) (by decide)).mp
    ((isSquare_iff_exists_sq _).mpr ⟨y, hy.symm⟩)
  exact (by decide : (3 : ZMod 7) ^ (7 / 2 : ℕ) ≠ 1) hpower

end TraceCriterion.Results
