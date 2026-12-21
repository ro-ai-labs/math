import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# One division by two in a product of cyclic orbits

For each index i the orbit has length 2 hᵢ. Only the simultaneous
translation by all hᵢ is assumed to fix the point. Pairing exponents
gives an integral half of the full weighted sum. We prove its coefficient
congruence and independence of the coordinate used to select representatives.
Cyclic summation then gives the correction formula. The final lemmas show
how the generator identities produce the descent cocycle.

The CM trace, inertia action on reduction and Galois actions are inputs.
-/

namespace HeegnerDerivative

variable {ι : Type*} (h : ι → ℕ)

/-- Exponent tuples for the full product of cyclic groups. -/
abbrev Exponents := (i : ι) → Fin (2 * h i)

/-- Translation by a half period in every coordinate at once. -/
def shift (j : Exponents h) : Exponents h := fun i =>
  ⟨if (j i).val < h i then (j i).val + h i else (j i).val - h i, by
    have := (j i).isLt
    split <;> omega⟩

theorem shift_involutive : Function.Involutive (shift h) := by
  intro j
  funext i
  apply Fin.ext
  have := (j i).isLt
  simp only [shift]
  split_ifs <;> omega

/-- Each pair has one member in the lower half of a chosen coordinate. -/
theorem shift_lower (q : ι) (j : Exponents h) :
    (shift h j q).val < h q ↔ ¬ (j q).val < h q := by
  have := (j q).isLt
  simp only [shift]
  split <;> omega

variable [Fintype ι]

def weight (j : Exponents h) : ℕ := ∏ i, (j i).val

def coefficient (j : Exponents h) : ℕ := (weight h j + weight h (shift h j)) / 2

/-- If every period is divisible by 4M, simultaneous translation preserves
the product of exponents modulo 2M, regardless of the number of primes. -/
theorem weight_mod {M : ℕ} (period : ∀ i, 2 * M ∣ h i) (j : Exponents h) :
    weight h (shift h j) ≡ weight h j [MOD 2 * M] := by
  classical
  have hc (i : ι) : (shift h j i).val ≡ (j i).val [MOD 2 * M] := by
    have d := Nat.modEq_zero_iff_dvd.mpr (period i)
    simp only [shift]
    split
    · simpa only [Nat.add_zero] using d.add_left (j i).val
    · rename_i ge
      have sub := Nat.sub_add_cancel (Nat.le_of_not_gt ge)
      simpa only [sub, Nat.add_zero] using (d.add_left ((j i).val - h i)).symm
  unfold weight
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.ModEq.refl]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (hc i).mul ih

/-- The sum of the two weights is exactly twice the specified coefficient.
The coefficient retains the original weight modulo M. -/
theorem coefficient_spec {M : ℕ} (period : ∀ i, 2 * M ∣ h i) (j : Exponents h) :
    2 * coefficient h j = weight h j + weight h (shift h j) ∧
      coefficient h j ≡ weight h j [MOD M] := by
  have hs := (weight_mod h period j).add_left (weight h j)
  rw [← two_mul] at hs
  have div := (hs.dvd_iff (Nat.dvd_mul_right 2 M)).mpr
    (Nat.dvd_mul_right 2 (weight h j))
  have eq : 2 * coefficient h j = weight h j + weight h (shift h j) :=
    Nat.mul_div_cancel' div
  refine ⟨eq, Nat.ModEq.mul_left_cancel' (by decide : (2 : ℕ) ≠ 0) ?_⟩
  rw [eq]
  exact hs

variable [DecidableEq ι] {G : Type*} [AddCommGroup G]

/-- The full derivative, with P giving the translates of the CM point. -/
def full (P : Exponents h → G) : G := ∑ j, weight h j • P j

/-- Sum over the representatives chosen by the q-coordinate. -/
def half (q : ι) (P : Exponents h → G) : G :=
  ∑ j : Exponents h with (j q).val < h q, coefficient h j • P j

/-- Only one division by two is used for the entire product. -/
theorem twice_half {M : ℕ} (period : ∀ i, 2 * M ∣ h i) (q : ι) (P : Exponents h → G)
    (fixed : ∀ j, P (shift h j) = P j) : (2 : ℕ) • half h q P = full h P := by
  let lower (j : Exponents h) := (j q).val < h q
  let f (j : Exponents h) := weight h j • P j
  have swap : (∑ j with lower j, f (shift h j)) = ∑ j with ¬ lower j, f j := by
    refine Finset.sum_bij' (fun j _ => shift h j) (fun j _ => shift h j) ?_ ?_
      (fun j _ => shift_involutive h j) (fun j _ => shift_involutive h j) (fun _ _ => rfl)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he =>
        (shift_lower h q j).mp he (Finset.mem_filter.mp hj).2⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (shift_lower h q j).mpr (Finset.mem_filter.mp hj).2⟩
  have step (j : Exponents h) : (2 : ℕ) • coefficient h j • P j = f j + f (shift h j) := by
    unfold f
    rw [← mul_nsmul, Nat.mul_comm, (coefficient_spec h period j).1, add_nsmul, fixed]
  unfold half
  rw [Finset.smul_sum]
  simp only [step, Finset.sum_add_distrib]
  rw [swap]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ lower f

/-- Changing the prime used to choose representatives leaves the point
unchanged when multiplication by two is injective. -/
theorem half_independent {M : ℕ} (period : ∀ i, 2 * M ∣ h i) (q r : ι)
    (P : Exponents h → G) (fixed : ∀ j, P (shift h j) = P j)
    (noTwo : Function.Injective fun X : G => (2 : ℕ) • X) :
    half h q P = half h r P := by
  apply noTwo
  exact (twice_half h period q P fixed).trans (twice_half h period r P fixed).symm

/-- Congruence of points modulo M, with the error expressed as a multiple
of M in the original group, even if it has torsion. -/
theorem half_mod {M : ℕ} (period : ∀ i, 2 * M ∣ h i) (q : ι) (P : Exponents h → G) :
    ∃ Z : G, half h q P - (∑ j : Exponents h with (j q).val < h q, weight h j • P j) =
      M • Z := by
  have diff (j : Exponents h) := (coefficient_spec h period j).2.symm.dvd
  choose t ht using diff
  refine ⟨∑ j : Exponents h with (j q).val < h q, t j • P j, ?_⟩
  rw [half, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← ht,
    sub_zsmul, sub_eq_add_neg]

/-- Decrement the q-coordinate cyclically. -/
def previous (q : ι) : Exponents h ≃ Exponents h where
  toFun j := Function.update j q
    ⟨if (j q).val = 0 then 2 * h q - 1 else (j q).val - 1, by
      have := (j q).isLt
      split <;> omega⟩
  invFun j := Function.update j q
    ⟨if (j q).val + 1 = 2 * h q then 0 else (j q).val + 1, by
      have := (j q).isLt
      split <;> omega⟩
  left_inv j := by
    have := (j q).isLt
    simp only [Function.update_self, Function.update_idem]
    rw [show (⟨_, _⟩ : Fin (2 * h q)) = j q from ?_, Function.update_eq_self]
    apply Fin.ext
    simp only
    split_ifs <;> omega
  right_inv j := by
    have := (j q).isLt
    simp only [Function.update_self, Function.update_idem]
    rw [show (⟨_, _⟩ : Fin (2 * h q)) = j q from ?_, Function.update_eq_self]
    apply Fin.ext
    simp only
    split_ifs <;> first | contradiction | omega

/-- Weight from the factors different from q. -/
def rest (q : ι) (j : Exponents h) : ℕ := ∏ i ∈ Finset.univ.erase q, (j i).val

/-- The derivative over the other factors applied to the original point. -/
def slice (q : ι) (P : Exponents h → G) : G :=
  ∑ j : Exponents h with (j q).val = 0, rest h q j • P j

/-- The trace in the q-coordinate weighted by the other factors. -/
def weightedTrace (q : ι) (P : Exponents h → G) : G :=
  ∑ j, rest h q j • P j

/-- The only boundary term in cyclic summation comes from the zero slice. -/
theorem full_step (q : ι) (P : Exponents h → G) (σ : G ≃+ G)
    (action : ∀ j, σ (P (previous h q j)) = P j) :
    σ (full h P) - full h P = (2 * h q) • slice h q P - weightedTrace h q P := by
  have fac (j : Exponents h) : weight h j = (j q).val * rest h q j :=
    (Finset.mul_prod_erase Finset.univ (fun i => (j i).val) (Finset.mem_univ q)).symm
  have step (j : Exponents h) :
      weight h (previous h q j) + rest h q j =
        weight h j + (if (j q).val = 0 then 2 * h q else 0) * rest h q j := by
    have keep : rest h q (previous h q j) = rest h q j := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [previous, Equiv.coe_fn_mk, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [fac, fac, keep, ← Nat.succ_mul, ← Nat.add_mul]
    congr 1
    have := (j q).isLt
    simp only [previous, Equiv.coe_fn_mk, Function.update_self]
    split <;> omega
  have rhs : σ (full h P) = ∑ j, weight h (previous h q j) • P j := by
    rw [full, map_sum, ← Equiv.sum_comp (previous h q)]
    simp only [map_nsmul, action]
  rw [rhs, sub_eq_sub_iff_add_eq_add, weightedTrace, full, slice, Finset.sum_filter,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_nsmul, step, add_nsmul]
  split <;> simp only [smul_smul, Nat.zero_mul, zero_smul, smul_zero] <;> exact add_comm _ _

/-- With h(q)=Mr and a(q)=Mb, the trace relation uses twice the
previous half A. Cancellation of two gives the integral correction. -/
theorem correction {M : ℕ} (period : ∀ i, 2 * M ∣ h i) (q : ι) (P : Exponents h → G)
    (fixed : ∀ j, P (shift h j) = P j)
    (noTwo : Function.Injective fun X : G => (2 : ℕ) • X)
    (σ : G ≃+ G) (action : ∀ j, σ (P (previous h q j)) = P j)
    (A : G) (r b : ℤ) (length : (h q : ℤ) = M * r)
    (trace_eq : weightedTrace h q P = ((M : ℤ) * b) • (2 : ℕ) • A) :
    σ (half h q P) - half h q P = (M : ℤ) • (r • slice h q P - b • A) := by
  apply noTwo
  change (2 : ℕ) • (_ - _) = (2 : ℕ) • _
  rw [nsmul_sub, ← map_nsmul, twice_half h period q P fixed, full_step h q P σ action,
    trace_eq, ← natCast_zsmul, Nat.cast_mul, length]
  simp only [← natCast_zsmul, Nat.cast_ofNat, mul_zsmul, zsmul_sub]
  rw [zsmul_comm A 2 b, zsmul_comm (b • A) 2 ↑M]

/-- The sum of the exponents in the lower half of a period is divisible by M. -/
theorem lower_sum {m M : ℕ} (period : 2 * M ∣ m) :
    M ∣ ∑ i : Fin (2 * m), if i.val < m then i.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then i else 0), two_mul,
    Finset.sum_range_add]
  have first : (∑ i ∈ Finset.range m, if i < m then i else 0) = ∑ i ∈ Finset.range m, i :=
    Finset.sum_congr rfl fun _ hi => ite_eq_left (Finset.mem_range.mp hi)
  have last : (∑ i ∈ Finset.range m, if m + i < m then m + i else 0) = 0 := by
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by omega)
  rw [first, last, Nat.add_zero, Finset.sum_range_id]
  obtain ⟨k, hk⟩ := period
  rw [hk, Nat.mul_assoc 2 M k, Nat.mul_assoc 2, Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_assoc]
  exact Nat.dvd_mul_right _ _

/-- At a prime q the reduction of P is independent of the q-coordinate.
The half therefore vanishes upon reduction modulo M. -/
theorem reduction {M : ℕ} (period : ∀ i, 2 * M ∣ h i) (q : ι) (P : Exponents h → G)
    {H : Type*} [AddCommGroup H] (red : G →+ H) (kill : ∀ X, M • red X = 0)
    (inertia : ∀ j k : Exponents h, (∀ i, i ≠ q → j i = k i) → red (P j) = red (P k)) :
    red (half h q P) = 0 := by
  obtain ⟨Z, hz⟩ := half_mod h period q P
  rw [sub_eq_iff_eq_add.mp hz, map_add, map_nsmul, kill, zero_add, Finset.sum_filter]
  let e := (Equiv.piSplitAt q fun i => Fin (2 * h i)).symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm, map_sum]
  apply Finset.sum_eq_zero
  intro t _
  let j (a : Fin (2 * h q)) := e (a, t)
  have same (a b : Fin (2 * h q)) (i : ι) (hi : i ≠ q) : j a i = j b i := by
    simp only [j, e, Equiv.piSplitAt_symm_apply, dite_eq_right hi]
  have index (a : Fin (2 * h q)) : j a q = a := by
    simp [j, e]
  by_cases pos : 0 < 2 * h q
  · let b : Fin (2 * h q) := ⟨0, pos⟩
    let W := rest h q (j b) • P (j b)
    have term (a : Fin (2 * h q)) :
        red (if (j a q).val < h q then weight h (j a) • P (j a) else 0) =
          (if a.val < h q then a.val else 0) • red W := by
      have eq : rest h q (j a) = rest h q (j b) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [same a b i (Finset.mem_erase.mp hi).1]
      have fac : weight h (j a) = (j a q).val * rest h q (j a) :=
        (Finset.mul_prod_erase Finset.univ (fun i => (j a i).val) (Finset.mem_univ q)).symm
      rw [fac, eq, index]
      split
      · rw [map_nsmul, inertia _ _ (same a b), ← smul_smul, ← map_nsmul]
      · rw [map_zero, zero_smul]
    rw [map_sum]
    change (∑ a, red (if (j a q).val < h q then weight h (j a) • P (j a) else 0)) = 0
    simp only [term, ← Finset.sum_smul]
    obtain ⟨k, hk⟩ := lower_sum (period q)
    rw [hk, mul_nsmul, kill, smul_zero]
  · have empty : IsEmpty (Fin (2 * h q)) := ⟨fun a => pos (Nat.zero_lt_of_lt a.isLt)⟩
    simp

/-- Divisibility on the generators of the product extends to a cocycle.
It vanishes on the stabilizer of Y, in particular on the simultaneous
half-period translation. Here G is the group over the ring class field. -/
theorem descent_cocycle {Γ : Type*} [Group Γ] (σ : Γ → G ≃+ G)
    (action : ∀ g h X, σ (g * h) X = σ g (σ h X))
    (S : Set Γ) (generate : ∀ g : Γ, ∃ l : List Γ, (∀ s ∈ l, s ∈ S) ∧ l.prod = g)
    (M : ℤ) (Y : G) (inj : Function.Injective fun X : G => M • X)
    (step : ∀ s ∈ S, ∃ U, σ s Y - Y = M • U) :
    ∃ d : Γ → G, (∀ g, σ g Y - Y = M • d g) ∧
      (∀ g h, d (g * h) = d g + σ g (d h)) ∧ (∀ g, σ g Y = Y → d g = 0) := by
  have div (l : List Γ) (mem : ∀ s ∈ l, s ∈ S) : ∃ U, σ l.prod Y - Y = M • U := by
    induction l with
    | nil =>
      have one : σ 1 Y = Y := by
        apply (σ 1).injective
        rw [← action, one_mul]
      exact ⟨0, by rw [List.prod_nil, one, sub_self, smul_zero]⟩
    | cons s l ih =>
      obtain ⟨hs, hl⟩ := List.forall_mem_cons.mp mem
      obtain ⟨U, hu⟩ := step s hs
      obtain ⟨V, hv⟩ := ih hl
      refine ⟨U + σ s V, ?_⟩
      rw [List.prod_cons, action, zsmul_add, ← map_zsmul, ← hu, ← hv,
        map_sub, sub_add_sub_cancel']
  have exists_div (g : Γ) : ∃ U, σ g Y - Y = M • U := by
    obtain ⟨l, hl, rfl⟩ := generate g
    exact div l hl
  choose d hd using exists_div
  refine ⟨d, hd, ?_, ?_⟩
  · intro g k
    apply inj
    change M • d (g * k) = M • _
    rw [← hd, action, zsmul_add, ← map_zsmul, ← hd, ← hd, map_sub, sub_add_sub_cancel']
  · intro g hg
    apply inj
    change M • d g = M • (0 : G)
    rw [← hd, hg, sub_self, smul_zero]

/-- Over the larger field one may choose a division point T. Subtracting
the inflated correction gives an M-torsion cocycle, even though the larger
point group H itself need not have injective multiplication by M. -/
theorem corrected_cocycle {Γ Δ H : Type*} [Group Γ] [Group Δ] [AddCommGroup H]
    (σ : Γ → G ≃+ G) (τ : Δ → H ≃+ H)
    (action : ∀ g h X, τ (g * h) X = τ g (τ h X))
    (π : Δ →* Γ) (ι : G →+ H) (equivariant : ∀ g X, ι (σ (π g) X) = τ g (ι X))
    (M : ℤ) (Y : G) (T : H) (division : M • T = ι Y)
    (d : Γ → G) (step : ∀ g, σ g Y - Y = M • d g)
    (cocycle : ∀ g h, d (g * h) = d g + σ g (d h)) :
    let κ := fun g => τ g T - T - ι (d (π g))
    (∀ g, M • κ g = 0) ∧ (∀ g h, κ (g * h) = κ g + τ g (κ h)) := by
  dsimp only
  constructor
  · intro g
    rw [zsmul_sub, zsmul_sub, ← map_zsmul, division, ← map_zsmul, ← step, map_sub,
      equivariant, sub_self]
  · intro g k
    rw [action, map_mul, cocycle, map_add, equivariant, map_sub, map_sub,
      sub_add_sub_comm, sub_add_sub_cancel']

#print axioms shift_involutive
#print axioms shift_lower
#print axioms weight_mod
#print axioms coefficient_spec
#print axioms twice_half
#print axioms half_independent
#print axioms half_mod
#print axioms full_step
#print axioms correction
#print axioms lower_sum
#print axioms reduction
#print axioms descent_cocycle
#print axioms corrected_cocycle

end HeegnerDerivative
