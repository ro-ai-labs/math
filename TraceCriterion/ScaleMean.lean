import TraceCriterion.StandardCount

/-! The exact mean mixed fraction over distinct pairs of secp256k1 rotation orbits. -/
namespace TraceCriterion.ScaleMean

open Finset MarkedScales Secp256k1

noncomputable def rationalOrbits := Nat.card {u : CubeOrbit F // IsSquare (7 + (u.val : F))}
noncomputable def twistOrbits := Nat.card {u : CubeOrbit F // ¬ IsSquare (7 + (u.val : F))}

private theorem cubes : 3 ∣ Fintype.card F - 1 := by
  have h : 3 ∣ p-1 := ⟨(p-1)/3, by decide⟩
  simpa only [ZMod.card] using h

private theorem weighted_fibers {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (two : ringChar K ≠ 2) (three : 3 ∣ Fintype.card K-1) (b : K)
    (hn : ∀ u : CubeOrbit K, b+(u.val:K) ≠ 0) :
    ∑ x : K, fiberSize (x^3+b) = fiberSize b +
      6 * (Nat.card {u : CubeOrbit K // IsSquare (b+(u.val:K))} : ℤ) := by
  classical
  let P (u : CubeOrbit K) := IsSquare (b+(u.val:K))
  let I (u : CubeOrbit K) : ℤ := if P u then 1 else 0
  have fiber (u : CubeOrbit K) : fiberSize (b+(u.val:K)) = 2*I u := by
    rw [fiberSize, quadraticChar_card_sqrts two]
    by_cases h : P u
    · rw [(quadraticChar_one_iff_isSquare (hn u)).2 h]; simp [I,h]
    · rw [quadraticChar_neg_one_iff_not_isSquare.2 h]; simp [I,h]
  have sumI : ∑ u, I u = (Nat.card {u : CubeOrbit K // P u} : ℤ) := by
    simp [I, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have cu := sum_cubes three (fun u => fiberSize (b+(u.val:K)))
  change (∑ z : Kˣ, fiberSize (b+(z:K)^3)) = 3*∑ u : CubeOrbit K, fiberSize (b+(u.val:K)) at cu
  simp_rw [fiber] at cu
  rw [← mul_sum, sumI] at cu
  rw [sum_zero_units]
  simp only [zero_pow (by decide : 3 ≠ 0), zero_add]
  simp_rw [add_comm (_^3) b]
  rw [cu]
  dsimp only [P]
  ring

/-- Each rational starting orbit accounts for six affine rational points. -/
theorem rational_orbits : 6 * rationalOrbits = n - 1 := by
  have two : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have zero : fiberSize (7 : F) = 0 := by
    have ch : quadraticChar F 7 = -1 := by simpa only [legendreSym,Int.cast_ofNat] using quadratic_characters.2.1
    rw [fiberSize, quadraticChar_card_sqrts two, ch]; decide
  have hn (u : CubeOrbit F) : 7+(u.val:F) ≠ 0 := by
    obtain ⟨z,hz⟩ := u.property
    change z^3 = u.val at hz
    rw [← hz, Units.val_pow_eq_pow_val]
    intro h; apply seven_noncube (-(z:F)); linear_combination -h
  have cu := weighted_fibers two cubes (7:F) hn
  change _ = fiberSize (7:F) + 6*(rationalOrbits:ℤ) at cu
  rw [zero, zero_add] at cu
  have h := StandardCount.points_seven_eq_card (q:=p) (by decide)
  rw [show Nat.card (Results.shortWeierstrassSeven F).toAffine.Point = n from curve_order] at h
  change 1 + ∑ x : F, fiberSize (x^3+7) = (n:ℤ) at h
  rw [cu] at h
  omega

private theorem complement_card {A : Type*} [Fintype A] (P : A → Prop) :
    Nat.card {u : A // ¬P u} = Nat.card A - Nat.card {u : A // P u} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

private theorem div_six {u h : ℕ} (e : 6*u = h-1) : u = (h-1)/6 := by omega

/-- The two type counts and the numerator of the mean over the nonidentity scales. -/
theorem orbit_totals : rationalOrbits = (n-1)/6 ∧ twistOrbits = (2*p-1-n)/6 ∧
    ∑ c : CubeOrbit F, marked 7 c = 2*((n-1)/6)*((2*p-1-n)/6) := by
  classical
  have h := rational_orbits
  have hu : rationalOrbits = (n-1)/6 := div_six (u:=rationalOrbits) (h:=n) h
  have hv : twistOrbits = Nat.card (CubeOrbit F) - rationalOrbits :=
    complement_card (A:=CubeOrbit F) (fun u : CubeOrbit F => IsSquare (7 + (u.val:F)))
  have hl : Nat.card (CubeOrbit F) = (p-1)/3 :=
    (orbit_card (F:=F) cubes).trans (congrArg (fun z : ℕ => (z-1)/3) (ZMod.card p))
  have numeric : (p-1)/3 - (n-1)/6 = (2*p-1-n)/6 := by decide
  have v : twistOrbits = (2*p-1-n)/6 := hv.trans ((congrArg₂ Nat.sub hl hu).trans numeric)
  exact ⟨hu,v,(sum_marked (7:F)).trans (congrArg₂ (fun i j : ℕ => 2*i*j) hu v)⟩

private theorem marked_identity {K : Type*} [Field K] [Fintype K] [DecidableEq K] (b : K) : marked b 1 = 0 := by
  classical
  simp [marked, Nat.card_eq_fintype_card]

private theorem off_identity {K : Type*} [Field K] [Fintype K] [DecidableEq K] (b : K) :
    (∑ c ∈ (univ : Finset (CubeOrbit K)).erase 1, (marked b c : ℚ)) =
      ((∑ c : CubeOrbit K, marked b c : ℕ) : ℚ) := by
  classical
  rw [sum_erase_eq_sub (mem_univ (1 : CubeOrbit K))]
  simp only [marked_identity, Nat.cast_zero, sub_zero, Nat.cast_sum]

/-- Average mixed fraction over distinct pairs of rotation orbits, minus one half. -/
noncomputable def meanBias : ℚ :=
  (∑ c ∈ (univ : Finset (CubeOrbit F)).erase 1, (marked 7 c : ℚ)) /
    ((Nat.card (CubeOrbit F) : ℚ) * (Nat.card (CubeOrbit F) - 1 : ℚ)) - 1/2

/-- Difference of the mean mixed fraction from one half, as an exact rational. -/
theorem mean_excess : meanBias =
      (let L : ℚ := ((p-1)/3 : ℕ)
       let U : ℚ := ((n-1)/6 : ℕ)
       let V : ℚ := ((2*p-1-n)/6 : ℕ)
       (L-(U-V)^2)/(2*L*(L-1))) := by
  have l : Nat.card (CubeOrbit F) = (p-1)/3 :=
    (orbit_card (F:=F) cubes).trans (congrArg (fun z : ℕ => (z-1)/3) (ZMod.card p))
  have e := (off_identity (7:F)).trans (congrArg (fun t : ℕ => (t:ℚ)) orbit_totals.2.2)
  exact (congrArg₂ (fun (s : ℚ) (l : ℕ) => s/((l:ℚ)*(l-1:ℚ))-1/2) e l).trans (by decide +kernel)

/-- The signed mean bias rounds to +5.9812 × 10⁻⁷⁸. -/
theorem rounded_mean : (598115:ℚ)/10^83 < meanBias ∧ meanBias < (598125:ℚ)/10^83 := by
  rw [mean_excess]
  decide +kernel

end TraceCriterion.ScaleMean
