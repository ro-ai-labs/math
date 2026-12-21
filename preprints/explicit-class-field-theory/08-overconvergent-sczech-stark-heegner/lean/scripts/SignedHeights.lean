import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
Arithmetic for the inertia witnesses, radical bound and one-sided return
example in the diversity companion. Heights, variety degrees and the
determinant method are not formalized here.
-/

namespace SignedHeights

private def box (Q e x : ℕ) := Q * (x % e) / e

private theorem close {Q e x y : ℕ} (he : 0 < e) (h : box Q e x = box Q e y) :
    Q * (x % e) < Q * (y % e) + e := by
  unfold box at h
  have hx := Nat.lt_div_mul_add (a := Q * (x % e)) he
  rw [h] at hx
  exact lt_of_lt_of_le hx (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

private theorem round_pair {Q e x y j : ℕ} (he : 0 < e) (hy : y < x)
    (h : box Q e (x*j) = box Q e (y*j)) :
    ∃ k : ℕ, Q*((x-y)*j) < Q*(e*k) + e ∧ Q*(e*k) < Q*((x-y)*j) + e := by
  let k := x*j/e - y*j/e
  have hk : k + y*j/e = x*j/e :=
    Nat.sub_add_cancel (Nat.div_le_div_right (Nat.mul_le_mul_right j hy.le))
  have hs : (x-y)*j + (y*j)%e = e*k + (x*j)%e := by
    have hu := Nat.mod_add_div (x*j) e
    rw [← hk, Nat.mul_add] at hu
    have hv := Nat.mod_add_div (y*j) e
    have hw : (x-y)*j + y*j = x*j := by rw [← Nat.add_mul, Nat.sub_add_cancel hy.le]
    omega
  have hp := congrArg (fun z => Q*z) hs
  simp only [Nat.mul_add] at hp
  have hx := close he h
  have hz := close he h.symm
  exact ⟨k, by omega, by omega⟩

/-- Simultaneous signed approximation on the integer grid, including m = 0.
The two inequalities express |a j_i / e - k_i| < 1 / Q. -/
theorem simultaneous {m Q e : ℕ} (hQ : 0 < Q) (he : 0 < e) (j : Fin m → ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ Q^m ∧ ∀ i, ∃ k : ℕ,
      Q*(a*j i) < Q*(e*k) + e ∧ Q*(e*k) < Q*(a*j i) + e := by
  let f : Fin (Q^m + 1) → Fin m → Fin Q := fun n i =>
    ⟨box Q e (n.val*j i), (Nat.div_lt_iff_lt_mul he).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ he) hQ)⟩
  have ht : Fintype.card (Fin m → Fin Q) < Fintype.card (Fin (Q^m + 1)) := by
    simp [Fintype.card_pi]
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f ht
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · refine ⟨y.val - x.val, by omega, by omega, fun i => ?_⟩
    exact round_pair he h (congrArg Fin.val (congrFun hf.symm i))
  · refine ⟨x.val - y.val, by omega, by omega, fun i => ?_⟩
    exact round_pair he h (congrArg Fin.val (congrFun hf i))

/-- Weighted error for visible primes, with the larger allowance for omitted primes. -/
theorem signed_budget {m : ℕ} (r δ s c : ℝ) (hr : 3 ≤ r) (hd : δ ≤ 1/4)
    (hs : 0 ≤ s) (hc : 8*r*c ≤ 1) (A err : Fin m → ℝ)
    (hA : ∀ i, 0 ≤ A i) (herr : ∀ i, 8*r*|err i| ≤ 1)
    (hmass : s + ∑ i, A i ≤ r + 7/2*δ) :
    c*s + ∑ i, A i * |err i| < 1/6 := by
  have hp : 0 < 8*r := by linarith
  have hsum : 8*r * ∑ i, A i * |err i| ≤ ∑ i, A i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hpos := hA i
    linear_combination A i * herr i
  have hsmall := mul_le_mul_of_nonneg_right hc hs
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith

/-- A nonzero rounded exponent forces repeated contact. -/
theorem contact {a e j k Q : ℕ} (hQ : 24 ≤ Q)
    (ha : Q*a ≤ e) (hk : 0 < k)
    (h : Q*(e*k) < Q*(a*j) + e) : 2 ≤ j := by
  have h₁ := Nat.mul_le_mul_right (e*k) hQ
  have h₂ : e ≤ e*k := Nat.le_mul_of_pos_right _ hk
  by_contra! hsmall
  have h₃ : Q*(a*j) ≤ e := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (show j ≤ 1 by omega)).trans (by simpa using ha)
  omega

/-- Curves with parameter degree below 16 retain at least 3/8 of e. -/
theorem poles (a e m : ℕ) (h : 24*a ≤ e) (hm : m < 16) :
    3*e + 8*(a*m) ≤ 8*e := by
  have := Nat.mul_le_mul_left a (show m ≤ 15 by omega)
  omega

/-- The divisibility induction in the one-sided return construction.
The window hypothesis includes the single perturbed suffix. -/
theorem suffix_induction (D : ℕ → ℤ) (z : ℕ → ℝ) (t : ℝ) (n : ℕ)
    (ht : 1 ≤ t) (hD : ∀ i, 0 < D i) (hd : D 0 = 1) (hz : z 0 = 1)
    (hstep : ∀ i < n, ∃ K : ℤ, 0 < K ∧ D (i+1) = K * D i ∧
        Int.fract (t * z (i+1)) ≤ Int.fract (t * z i) ∧
        0 ≤ 1 - D (i+1) * z (i+1) ∧
        (K - 1 : ℝ) * Int.fract t +
          t * ((1 - D (i+1) * z (i+1)) - K * (1 - D i * z i)) < D i) :
    ⌊t⌋ = D n * ⌊t * z n⌋ := by
  induction n with
  | zero => simp [hz, hd]
  | succ n ih =>
    have prev := ih (fun i hi => hstep i (by omega))
    obtain ⟨K, hK, hnext, hmono, hb, hw⟩ := hstep n (by omega)
    have hmul := mul_le_mul_of_nonneg_left hmono
      (show 0 ≤ (D (n+1) : ℝ) by exact_mod_cast (hD _).le)
    have hcast : (⌊t⌋ : ℝ) = D n * (⌊t * z n⌋ : ℝ) := by exact_mod_cast prev
    have hu : (⌊t⌋ : ℝ) - D (n+1) * (⌊t * z (n+1)⌋ : ℝ) < D n := by
      rw [hnext, Int.cast_mul] at hw hmul ⊢
      simp only [Int.fract] at hw hmul
      linear_combination hw + hmul + K * hcast
    have hlo : -1 < (⌊t⌋ : ℝ) - D (n+1) * (⌊t * z (n+1)⌋ : ℝ) := by
      have h₀ : 0 < (D (n+1) : ℝ) := by exact_mod_cast hD _
      have h₁ : 0 < t := by linarith
      have h₂ := mul_le_mul_of_nonneg_left (Int.floor_le (t * z (n+1))) h₀.le
      linarith [Int.lt_floor_add_one t, mul_nonneg h₁.le hb]
    have hi : ⌊t⌋ - D (n+1) * ⌊t * z (n+1)⌋ < D n := by exact_mod_cast hu
    have hl : -1 < ⌊t⌋ - D (n+1) * ⌊t * z (n+1)⌋ := by exact_mod_cast hlo
    have hdiv : D n ∣ ⌊t⌋ - D (n+1) * ⌊t * z (n+1)⌋ := by
      rw [prev, hnext]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    apply sub_eq_zero.mp
    exact Int.eq_zero_of_abs_lt_dvd hdiv (by rw [abs_of_nonneg (by omega)]; exact hi)

/-- The final perturbed suffix precludes the resulting divisibility. -/
theorem last_suffix (D : ℤ) (t z τ : ℝ) (hd : 0 < D) (ht : 1 ≤ t)
    (hv : Int.fract t < τ) (hz : D * (1 - D * z) = τ)
    (heq : ⌊t⌋ = D * ⌊t*z⌋) : False := by
  have hp : 0 < ⌊t⌋ := Int.le_floor.mpr (by simpa using ht)
  have hlo : D ≤ ⌊t⌋ := Int.le_of_dvd hp ⟨_, heq⟩
  have hdt : (D : ℝ) ≤ t :=
    le_trans (by exact_mod_cast hlo : (D : ℝ) ≤ ↑⌊t⌋) (Int.floor_le _)
  have hcast : (⌊t⌋ : ℝ) = D * (⌊t*z⌋ : ℝ) := by exact_mod_cast heq
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  have hτ : 0 < τ := lt_of_le_of_lt (Int.fract_nonneg t) hv
  have hf := mul_lt_mul_of_pos_left hv hd'
  have hg := mul_le_mul_of_nonneg_right hdt hτ.le
  have hr := mul_nonneg (sq_nonneg (D : ℝ)) (Int.fract_nonneg (t*z))
  simp only [Int.fract] at hf hr
  linarith [congrArg (fun x : ℝ => t*x) hz, congrArg (fun x : ℝ => D*x) hcast]

/-- Corollary 18. For each prime dividing the order, a contact
not divisible by that prime kills the corresponding part in a quotient. -/
theorem kill_inertia {G H : Type*} [Group G] [Group H]
    (f : G →* H) (σ : G) (a : ℕ) (ha : σ ^ a = 1)
    (witness : ∀ p : ℕ, Nat.Prime p → p ∣ a →
        ∃ j : ℕ, ¬p ∣ j ∧ f (σ ^ j) = 1) :
    f σ = 1 := by
  have h : f σ ^ a = 1 := by rw [← map_pow, ha, map_one]
  rw [← orderOf_eq_one_iff]
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨j, hj, hj'⟩ := witness p hp (hd.trans (orderOf_dvd_of_pow_eq_one h))
  rw [map_pow] at hj'
  exact hj (hd.trans (orderOf_dvd_of_pow_eq_one hj'))

/-- Corollary 12. Given the two inertia lifts and full specialization,
one conjugate of their commutator fixes every old splitting field and
the abelian base, yet moves a prescribed point in the new fibre. -/
theorem isolating_commutator {G H A X I : Type*} [Group G] [Group H]
    [CommGroup A] [MulAction H X] [MulAction.IsPretransitive H X] [FaithfulSMul H X]
    (newField : G →* H) (full : Function.Surjective newField)
    (old : I → G →* H) (abelian : G →* A) (s t : G)
    (hnew : newField s * newField t ≠ newField t * newField s)
    (hold : ∀ i, old i s = 1 ∨ old i t = 1) (x : X) :
    ∃ c : G, (∀ i, old i c = 1) ∧ abelian c = 1 ∧ newField c • x ≠ x := by
  let w := s*t*(t*s)⁻¹
  have hw : newField w ≠ 1 := by
    simpa only [w, map_mul, map_inv, ne_eq, mul_inv_eq_one] using hnew
  have hu : ∃ y : X, newField w • y ≠ y := by
    by_contra! h
    exact hw (FaithfulSMul.eq_of_smul_eq_smul (fun y => by rw [h, one_smul]))
  obtain ⟨y, hy⟩ := hu
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H y x
  obtain ⟨u, rfl⟩ := full g
  refine ⟨u*w*u⁻¹, ?_, ?_, ?_⟩
  · intro i
    have hi : old i w = 1 := by
      rcases hold i with h | h <;> simp [w, h]
    simp [hi]
  · have ha : abelian w = 1 := by
      rw [show w = s*t*(t*s)⁻¹ from rfl, map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one]
      exact mul_comm _ _
    simp [ha]
  · rw [← hg, map_mul, map_inv, map_mul, mul_smul, inv_smul_smul, mul_smul]
    exact (MulAction.bijective (newField u)).injective.ne hy

end SignedHeights
