import Paper20.AngularTable

/-!
Grouping the 128 divisibility masks by their angular profiles. An absent
prime of norm q contributes q−1 residue choices. A present prime gives
one choice. All masses here are integer counts over the common denominator
9 · 13² · 17² · 37².
-/

namespace Paper20

/-- CRT count for a fixed mask, in the bit order of angularPrime. -/
def angularMass (m : Fin 128) : ℕ :=
  (if angularBit m 0 then 1 else 8) *
  (if angularBit m 1 then 1 else 12) *
  (if angularBit m 2 then 1 else 12) *
  (if angularBit m 3 then 1 else 16) *
  (if angularBit m 4 then 1 else 16) *
  (if angularBit m 5 then 1 else 36) *
  (if angularBit m 6 then 1 else 36)

/-- Zero-based row of the angular table. The first three profiles
use the additional slope from the prime 3−2i. -/
def angularProfileIndex (m : Fin 128) : Fin 12 :=
  if !angularBit m 2 then
    if !angularBit m 4 then 0 else if !angularBit m 3 then 1 else 2
  else if !angularBit m 4 then 3
  else if !angularBit m 3 then (if !angularBit m 0 then 4 else 7)
  else if !angularBit m 1 then (if !angularBit m 0 then 5 else 8)
  else if !angularBit m 0 then 6
  else if !angularBit m 6 then 9
  else if !angularBit m 5 then 10
  else 11

def angularProfileMass (j : Fin 12) : ℕ :=
  [522804672, 30753216, 1922076, 43567056, 2278016, 131424, 10952,
    284752, 16428, 1332, 36, 1].getD j.val 0

def angularProfileWeight (j : Fin 12) : ℚ :=
  [(192/221 : ℚ), 192/3757, 12/3757, 16/221, 128/33813, 32/146523, 8/439569,
    16/33813, 4/146523, 4/1807117, 4/66863329, 1/601769961].getD j.val 0

set_option maxHeartbeats 6000000 in
theorem angular_profile_mass (j : Fin 12) :
    (∑ m : Fin 128 with angularProfileIndex m = j, angularMass m) = angularProfileMass j := by
  rw [Finset.sum_filter, ← List.sum_ofFn]
  revert j; decide +kernel

theorem angular_profile_mass_total :
    ∑ j : Fin 12, angularProfileMass j = 601769961 := by
  rw [← List.sum_ofFn]; decide

theorem angular_mass_total : ∑ m : Fin 128, angularMass m = 601769961 := by
  rw [← Finset.sum_fiberwise Finset.univ angularProfileIndex]
  simp_rw [angular_profile_mass]
  exact angular_profile_mass_total

theorem angular_profile_weight (j : Fin 12) :
    angularProfileWeight j = (angularProfileMass j : ℚ) / 601769961 := by
  revert j; decide +kernel

theorem angular_profile_weight_total : ∑ j : Fin 12, angularProfileWeight j = 1 := by
  simp_rw [angular_profile_weight]
  rw [← Finset.sum_div, ← Nat.cast_sum, angular_profile_mass_total]
  norm_num

end Paper20
