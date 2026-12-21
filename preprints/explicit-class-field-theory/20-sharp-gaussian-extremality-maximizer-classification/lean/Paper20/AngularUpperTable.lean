import Paper20.AngularTableProfiles

/-!
For a primitive split write n and d for its two lower entries. Since
m ≡ n+d modulo the level, the product nd and the two entries modulo
the level determine both coefficients. It suffices to check a profile
only when none of its required prime divisors separates n and d.
-/

namespace Paper20
open Paper7

def angularSplitVector (n d : GInt) : GInt :=
  gmul (gmul n d) (L4Col1 (idx8 (gadd n d)) (idx8 n))

def angularSplitLine (n d : GInt) : AngularLine :=
  let v := angularSplitVector n d
  ⟨v.1, v.2, 4*(gnorm n * gnorm d)⟩

-- A bit set in this mask occurs in every mask giving profile j.
private def requiredBits (j : Fin 12) : Fin 128 :=
  [0,16,24,4,20,28,30,21,29,31,95,127].getD j.val 0

private lemma required_bits (m : Fin 128) (i : Fin 7) :
    angularBit (requiredBits (angularProfileIndex m)) i = true → angularBit m i = true := by
  revert m i; decide +kernel

private def agrees (p n d : GInt) : Bool := angularDivides p n == angularDivides p d

private def checkProfile (n d : GInt) (j : Fin 12) : Bool :=
  angularFits j (angularSplitLine n d) ||
    (List.ofFn id : List (Fin 7)).any (fun i =>
      angularBit (requiredBits j) i && !agrees (angularPrime i) n d)

private def checkPair (n d : GInt) : Bool :=
  let p := gnorm n * gnorm d
  if p < 5 ∨ 37 < p then true
  else if agrees (1,2) n d && agrees (1,-2) n d then
    (List.ofFn id : List (Fin 12)).all (checkProfile n d)
  else true

private def smallEntry (i j : Fin 13) : GInt := ((i : ℤ)-6, (j : ℤ)-6)

set_option maxHeartbeats 24000000 in
private lemma small_entries : ∀ i j k l : Fin 13,
    checkPair (smallEntry i j) (smallEntry k l) = true := by decide +kernel

private lemma entry_mem (z : GInt) (h : gnorm z ≤ 37) :
    ∃ i j, z = smallEntry i j := by
  have hx : -6 ≤ z.1 ∧ z.1 ≤ 6 := by unfold gnorm at h; constructor <;> nlinarith
  have hy : -6 ≤ z.2 ∧ z.2 ≤ 6 := by unfold gnorm at h; constructor <;> nlinarith
  let i : Fin 13 := ⟨(z.1+6).toNat, by omega⟩
  let j : Fin 13 := ⟨(z.2+6).toNat, by omega⟩
  exact ⟨i, j, by ext <;> simp only [smallEntry, i, j] <;> omega⟩

/-- Uniform real bound for a pair satisfying the simultaneous divisibility
conditions. No Euclidean reduction or choice of a matrix is needed here. -/
theorem angular_pair_bound (n d : GInt) (m : Fin 128)
    (hp : 5 ≤ gnorm n * gnorm d) (hu : gnorm n * gnorm d ≤ 37)
    (h5 : angularDivides (1,2) n = angularDivides (1,2) d)
    (h5' : angularDivides (1,-2) n = angularDivides (1,-2) d)
    (hm : ∀ i, angularBit m i = true →
      angularDivides (angularPrime i) n = angularDivides (angularPrime i) d)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(angularSplitLine n d).eval x y| ≤ angularEnvelope m x y := by
  have hn : 1 ≤ gnorm n := by
    have := gnorm_nonneg n
    by_contra h; rw [show gnorm n = 0 by omega, zero_mul] at hp; omega
  have hd : 1 ≤ gnorm d := by
    have := gnorm_nonneg d
    by_contra h; rw [show gnorm d = 0 by omega, mul_zero] at hp; omega
  obtain ⟨i,j,hij⟩ := entry_mem n (by nlinarith)
  obtain ⟨k,l,hkl⟩ := entry_mem d (by nlinarith)
  have hc := small_entries i j k l
  rw [← hij, ← hkl] at hc
  simp only [checkPair, not_lt.mpr hp, not_lt.mpr hu, false_or, ite_false, agrees, h5, h5',
    beq_self_eq_true, Bool.and_self, ite_true] at hc
  have h := List.all_eq_true.mp hc (angularProfileIndex m) (List.mem_ofFn.mpr ⟨_,rfl⟩)
  rw [angular_profile_eq m x y hx hy]
  apply angular_fits_bound _ _ _ _ _ hx hy
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact h
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  obtain ⟨hb,hn⟩ := Bool.and_eq_true_iff.mp ha
  have he := hm a (required_bits m a hb)
  simp [agrees, he] at hn

end Paper20
