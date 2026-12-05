import TraceCriterion.StandardCollision

/-! Exact ground-field point counts for the two scales. -/

namespace TraceCriterion.ScalePointComparison

open MarkedScales Finset

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

private theorem char_ne_two (hp : 7 < p) : ringChar K ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega

/-- The quadratic-character sum of a product of distinct affine linear
factors. The ratio (b/c-b)/(u+b)+1 permutes the field when the inverse of
zero is defined to be zero. At its pole one subtracts the missing summand. -/
theorem sum_character_linear_factors (hp : 7 < p) {b c : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (hc1 : c ≠ 1) :
    (∑ u : K, quadraticChar K ((b+u)*(b+c*u))) = -quadraticChar K c := by
  let r := b/c-b
  have hr : r ≠ 0 := by
    change b/c-b ≠ 0
    intro he
    have H := (div_eq_iff hc).mp (sub_eq_zero.mp he)
    exact hc1 (mul_left_cancel₀ hb (by simpa using H.symm : b*c=b*1))
  let e := (((Equiv.addRight b).trans (Equiv.inv K)).trans (Equiv.mulLeft₀ r hr)).trans
    (Equiv.addRight 1)
  have summand (u : K) : quadraticChar K ((b+u)*(b+c*u)) =
      quadraticChar K c * quadraticChar K (e u) - (if u = -b then quadraticChar K c else 0) := by
    change _ = _ * quadraticChar K (r*(u+b)⁻¹+1) - _
    by_cases hu : u = -b
    · simp [hu]
    · have hden : u+b ≠ 0 := fun h => hu (eq_neg_of_add_eq_zero_left h)
      have he : (b+u)*(b+c*u) = c*(u+b)^2*(r*(u+b)⁻¹+1) := by
        dsimp [r]
        field_simp [hc,hden]
        ring
      rw [he,map_mul,map_mul,quadraticChar_sq_one' hden, mul_one, ite_eq_right_iff.mpr (fun he => (hu he).elim), sub_zero]
  simp_rw [summand]
  rw [sum_sub_distrib, ← mul_sum, Equiv.sum_comp e, quadraticChar_sum_zero (char_ne_two hp)]
  simp

/-- At every inert prime both members of the collision family have exactly
p+1 points, including the infinity fiber. -/
theorem inert_points (hp : 7 < p) (hi : p % 3 = 2) {b c : K} (hb : b ≠ 0)
    (hc : c ≠ 0) (hc1 : c ≠ 1) : sexticPoints b c = p+1 := by
  let e := Equiv.ofBijective (fun x : K => x^3) (SexticTwist.cube_bijective hi)
  have he := e.sum_comp (fun u : K => quadraticChar K ((b+u)*(b+c*u)))
  simp only [sexticPoints, fiberSize, quadraticChar_card_sqrts (char_ne_two hp),
    sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  rw [show (∑ x : K, quadraticChar K ((b+x^3)*(b+c*x^3))) = _ from he,
    sum_character_linear_factors hp hb hc hc1]
  ring

private theorem fiber_bounds (hp : 7 < p) (z : K) : 0 ≤ fiberSize z ∧ fiberSize z ≤ 2 := by
  rw [fiberSize, quadraticChar_card_sqrts (char_ne_two hp)]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [quadraticChar_zero]; omega
  · rcases quadraticChar_dichotomy hz with h | h <;> rw [h] <;> omega

theorem point_bounds (hp : 7 < p) (b c : K) :
    0 ≤ sexticPoints b c ∧ sexticPoints b c ≤ 2*p+2 := by
  unfold sexticPoints
  constructor
  · exact add_nonneg (sum_nonneg fun _ _ => (fiber_bounds hp _).1) (fiber_bounds hp _).1
  · have H := sum_le_sum (s := (univ : Finset K))
        (f := fun x => fiberSize ((b+x^3)*(b+c*x^3))) (g := fun _ => (2 : ℤ))
        (fun _ _ => (fiber_bounds hp _).2)
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at H
    linarith [(fiber_bounds hp c).2]

theorem point_orbits (hs : p % 3 = 1) (b c : K) :
    ∃ n : ℤ, sexticPoints b c = fiberSize (b*b) + 3*n + fiberSize c := by
  have h3 : 3 ∣ Fintype.card K - 1 := by rw [ZMod.card]; omega
  let f (z : K) := fiberSize ((b+z)*(b+c*z))
  refine ⟨∑ u : CubeOrbit K, f (u.val : K), ?_⟩
  have H := MarkedScales.sum_cubes h3 (fun u : CubeOrbit K => f (u.val : K))
  change (∑ x : Kˣ, f ((x : K)^3)) = _ at H
  change (∑ x : K, f (x^3)) + fiberSize c = _
  rw [MarkedScales.sum_zero_units (fun x : K => f (x^3)),H]
  simp [f]

/-- At a split prime the two projective counts are determined by their
residue modulo p once their infinity fibers agree. The nonzero abscissae
come in triples, including the ones over branch points. -/
theorem points_eq_of_residue (hp : 7 < p) (hs : p % 3 = 1) {b c e : K}
    (hinf : fiberSize c = fiberSize e)
    (h : (sexticTrace b c : K) = (sexticTrace b e : K)) :
    sexticPoints b c = sexticPoints b e := by
  have hz : (sexticPoints b c : K) = (sexticPoints b e : K) := by
    simpa [sexticTrace] using h
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ p).mp hz
  obtain ⟨n,hn⟩ := point_orbits hs b c
  obtain ⟨m,hm⟩ := point_orbits hs b e
  have h3 : sexticPoints b c ≡ sexticPoints b e [ZMOD 3] := by
    change _ % 3 = _ % 3
    rw [hn,hm,hinf]
    omega
  have hcop : (3 : ℤ).natAbs.Coprime (p : ℤ).natAbs := by
    change Nat.Coprime 3 p
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  have he := (Int.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h3,hmod⟩
  have h1 := point_bounds hp b c
  have h2 := point_bounds hp b e
  change sexticPoints b c % (3*(p:ℤ)) = sexticPoints b e % (3*(p:ℤ)) at he
  exact (Int.emod_eq_of_lt h1.1 (by omega : sexticPoints b c < 3*(p:ℤ))).symm.trans <|
    he.trans (Int.emod_eq_of_lt h2.1 (by omega))


private theorem small_ne_zero (n : ℕ) (hn : 0 < n) (hnp : n < p) :
    (n : K) ≠ 0 := by
  intro h
  exact Nat.not_dvd_of_pos_of_lt hn hnp ((ZMod.natCast_eq_zero_iff _ _).1 h)

/-- The two genus-two ground-field point counts agree at exactly the
inert primes and the split primes satisfying the two residue tests of
the collision theorem. The elementary counting argument works for every
nonzero parameter b, including its specialization b=7. -/
theorem collision_points_iff (hp : 7 < p) {b : K} (hb : b ≠ 0) :
    sexticPoints b (-1) = sexticPoints b (5/4) ↔
    p % 3 = 2 ∨ (p % 3 = 1 ∧ (∃ a : K, a^3 = 5/4) ∧ IsSquare (-5 : K)) := by
  have h2 : (2 : K) ≠ 0 := small_ne_zero 2 (by decide) (by omega)
  have h4 : (4 : K) ≠ 0 := small_ne_zero 4 (by decide) (by omega)
  have h5 : (5 : K) ≠ 0 := small_ne_zero 5 (by decide) (by omega)
  by_cases hi : p % 3 = 2
  · have hm : (-1 : K) ≠ 1 := by intro h; apply h2; linear_combination -h
    have hf : (5/4 : K) ≠ 1 := by
      intro h
      have hh := (div_eq_iff h4).mp h
      exact one_ne_zero (by linear_combination hh : (1:K)=0)
    rw [inert_points hp hi hb (neg_ne_zero.mpr one_ne_zero) hm,
      inert_points hp hi hb (div_ne_zero h5 h4) hf]
    simp [hi]
  have hs : p % 3 = 1 := by
    have hmod : p % 3 ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
    omega
  let k := (p-1)/6
  obtain ⟨l,hl⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  have hpk : p = 6*k+1 := by dsimp [k]; omega
  rw [or_iff_right hi, and_iff_right hs, ← SexticTwist.ratio_sixth_power_iff hp]
  constructor
  · intro hn
    have hr : (sexticTrace b (-1) : K) = (sexticTrace b (5/4) : K) := by
      rw [sexticTrace,sexticTrace,hn]
    obtain ⟨h₁,h₂⟩ := StandardCollision.reduced_trace_formulas hp hpk hb
    rw [h₁,h₂] at hr
    have he := add_left_cancel (mul_left_cancel₀ (SexticTwist.choose_ne_zero hpk) hr)
    have hd : (-b^4 : K) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hb)
    have hratio : (4*b^4/5)/(-b^4) = -(4/5) := by field_simp
    apply SexticTwist.sixth_power_of_pow_eq_one hpk (by omega) (neg_ne_zero.mpr (div_ne_zero h4 h5))
    rw [← hratio,div_pow,← he,div_self (pow_ne_zero _ hd)]
  · intro hroot
    apply points_eq_of_residue hp hs _ (StandardCollision.trace_residue_collision hp hpk hb hroot)
    obtain ⟨t,ht⟩ := hroot
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact (neg_ne_zero.mpr (div_ne_zero h4 h5)) (by simpa using ht.symm)
    have hscale : (t^3)^2*(5/4) = (-1 : K) := by
      rw [← pow_mul,show 3*2=6 by decide, ht]
      field_simp
    rw [fiberSize,fiberSize,quadraticChar_card_sqrts (char_ne_two hp),
      quadraticChar_card_sqrts (char_ne_two hp),←hscale,map_mul,
      quadraticChar_sq_one' (pow_ne_zero _ ht0),one_mul]

/-- The parameter used for the marked conic family in the paper. -/
theorem collision_points_seven_iff (hp : 7 < p) :
    sexticPoints (7:K) (-1) = sexticPoints (7:K) (5/4) ↔
    p % 3 = 2 ∨ (p % 3 = 1 ∧ (∃ a : K, a^3 = 5/4) ∧ IsSquare (-5 : K)) :=
  collision_points_iff hp (small_ne_zero 7 (by decide) hp)

end TraceCriterion.ScalePointComparison
