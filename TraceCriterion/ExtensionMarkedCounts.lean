import TraceCriterion.ReciprocalTrace

/-! Mixed starting orbits with the branch fibers omitted over arbitrary finite fields. -/
namespace TraceCriterion.ExtensionMarkedCounts

open MarkedScales Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- At branch starts the product character is zero. Only nonzero opposite signs
contribute to the mixed conics with six nonbranch abscissae. -/
noncomputable def mixedStarts (b : F) (c : CubeOrbit F) : ℕ :=
  Nat.card {u : CubeOrbit F // quadraticChar F ((b+(u.val:F))*(b+((c*u).val:F))) = -1}

private theorem branch_count {b : F} (c : CubeOrbit F) (hc : c ≠ 1) :
    Nat.card {u : CubeOrbit F // (b+(u.val:F))*(b+((c*u).val:F))=0} =
      if ∃ A : CubeOrbit F, (A.val:F) = -b then 2 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  split_ifs with h
  · obtain ⟨A,hA⟩ := h
    let D := c⁻¹*A
    have hcD : c*D = A := by simp [D]
    have hne : A ≠ D := by
      intro h
      exact hc (mul_right_cancel (b:=A) (by simpa [← h] using hcD : c*A=1*A))
    have van (u : CubeOrbit F) : b+(u.val:F)=0 ↔ u=A := by
      rw [add_eq_zero_iff_eq_neg', ← hA]
      exact ⟨fun h => Subtype.ext (Units.ext h), fun h => h ▸ rfl⟩
    have eq : (univ.filter fun u : CubeOrbit F => (b+(u.val:F))*(b+((c*u).val:F))=0) = {A,D} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mul_eq_zero, van, mem_insert, mem_singleton]
      rw [← hcD, mul_right_inj]
    rw [eq, card_pair hne]
  · have eq : (univ.filter fun u : CubeOrbit F => (b+(u.val:F))*(b+((c*u).val:F))=0) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u H
      rcases mul_eq_zero.mp (mem_filter.mp H).2 with e|e
      · exact h ⟨u,add_eq_zero_iff_eq_neg'.mp e⟩
      · exact h ⟨c*u,add_eq_zero_iff_eq_neg'.mp e⟩
    rw [eq, card_empty]

/-- The factor 6 accounts for three abscissae and two opposite signs. Each
of the two distinct branch starts, when present, contributes a correction of 3. -/
theorem six_mul_mixedStarts (h₂ : ringChar F ≠ 2) (h₃ : 3 ∣ Fintype.card F-1)
    {b : F} (hb : b ≠ 0) (c : CubeOrbit F) (hc : c ≠ 1) :
    6 * (mixedStarts b c : ℤ) = Fintype.card F + quadraticChar F (c.val:F)
      + sexticTrace b (c.val:F) - (if ∃ A : CubeOrbit F, (A.val:F) = -b then 6 else 0) := by
  classical
  let f (u : CubeOrbit F) := (b+(u.val:F))*(b+((c*u).val:F))
  let χ := quadraticChar F
  have term (u : CubeOrbit F) : χ (f u) = 1 - 2 * (if χ (f u) = -1 then 1 else 0 : ℤ)
      - (if f u = 0 then 1 else 0 : ℤ) := by
    rcases eq_or_ne (f u) 0 with h|h
    · simp [h,χ]
    · rcases quadraticChar_dichotomy h with H|H <;> simp [χ,H,h]
  have sum : (∑ u, χ (f u)) = (Nat.card (CubeOrbit F):ℤ) - 2 * mixedStarts b c
      - (Nat.card {u : CubeOrbit F // f u=0} : ℤ) := by
    rw [sum_congr rfl (fun u _ => term u)]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_boole]
    simp [mixedStarts, f, χ, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have bc := branch_count (b:=b) c hc
  change Nat.card {u : CubeOrbit F // f u=0} = _ at bc
  rw [bc, orbit_card h₃] at sum
  have units := sum_cubes h₃ (fun u => χ (f u))
  change (∑ x : Fˣ, χ ((b+(x:F)^3)*(b+(c.val:F)*(x:F)^3))) = _ at units
  rw [sum] at units
  have atZero : χ (b*b) = 1 := by simpa only [χ,sq] using quadraticChar_sq_one' hb
  simp only [sexticTrace, sexticPoints, fiberSize, quadraticChar_card_sqrts h₂, sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  dsimp only [χ] at atZero units
  rw [sum_zero_units]
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero, atZero, units]
  have pos := Fintype.card_pos (α:=F)
  split_ifs at * <;> push_cast at * <;> omega

/-- A nonzero cube with nonsquare cubed scale has exactly as many mixed
as nonmixed nonbranch starts. The two remaining starting orbits are branch orbits. -/
theorem balanced_nonsquare_scale (h₂ : ringChar F ≠ 2) (h₃ : 3 ∣ Fintype.card F-1)
    {b : F} (hb : b ≠ 0) (hcu : ∃ t : F, t^3=b) (c : CubeOrbit F)
    (hχ : quadraticChar F (c.val:F) = -1) :
    sexticTrace b (c.val:F) = 0 ∧
      6 * (mixedStarts b c : ℤ) = Fintype.card F - 7 ∧
      2 * mixedStarts b c + 2 = Nat.card (CubeOrbit F) := by
  obtain ⟨v,hv⟩ := hcu
  obtain ⟨t,ht⟩ := c.property
  have ht' : (t:F)^3 = (c.val:F) := congrArg Units.val ht
  have hroot : ∃ u : F, u^3=b^2/(c.val:F) :=
    ⟨v^2/(t:F), by rw [div_pow,ht',← hv]; ring⟩
  have hz := ReciprocalTrace.sexticTrace_eq_zero h₂ hb c.val.ne_zero hroot hχ
  have hv0 : v ≠ 0 := by rintro rfl; simp_all
  let A := (powMonoidHom 3 : Fˣ →* Fˣ).rangeRestrict (Units.mk0 (-v) (neg_ne_zero.mpr hv0))
  have hA : (A.val:F) = -b := by change (-v)^3 = -b; rw [← hv]; ring
  have hc : c ≠ 1 := by rintro rfl; change quadraticChar F 1 = -1 at hχ; simp at hχ
  have h := six_mul_mixedStarts h₂ h₃ hb c hc
  rw [hχ,hz,ite_cond_eq_true _ _ (eq_true ⟨A,hA⟩)] at h
  have pos := Fintype.card_pos (α:=F)
  rw [orbit_card h₃]
  exact ⟨hz, by omega, by omega⟩

/-- Exactly half the cube orbits are nonsquare scales. -/
theorem nonsquare_scale_card (h₂ : ringChar F ≠ 2) (h₃ : 3 ∣ Fintype.card F-1) :
    Nat.card {c : CubeOrbit F // quadraticChar F (c.val:F) = -1} = (Fintype.card F-1)/6 := by
  classical
  obtain ⟨t, ht⟩ := quadraticChar_exists_neg_one h₂
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  let C := (powMonoidHom 3 : Fˣ →* Fˣ).rangeRestrict (Units.mk0 t ht0)
  have hc : quadraticChar F (C.val:F) = -1 := by
    change quadraticChar F (t^3) = -1
    rw [map_pow,ht]; decide
  let neg (u : CubeOrbit F) : Prop := quadraticChar F (u.val:F) = -1
  have flip (u : CubeOrbit F) : neg (C*u) ↔ ¬ neg u := by
    change quadraticChar F ((C.val:F)*(u.val:F)) = -1 ↔ ¬quadraticChar F (u.val:F) = -1
    rw [map_mul,hc]
    rcases quadraticChar_dichotomy u.val.ne_zero with h|h <;> omega
  have eq := Equiv.sum_comp (Equiv.mulLeft C) (fun u : CubeOrbit F => if neg u then (1:ℕ) else 0)
  change (∑ u : CubeOrbit F, if neg (C*u) then 1 else 0) = _ at eq
  simp only [flip, sum_boole] at eq
  change ((univ : Finset (CubeOrbit F)).filter (fun u => ¬neg u)).card = (univ.filter neg).card at eq
  have count := (univ : Finset (CubeOrbit F)).card_filter_add_card_filter_not neg
  rw [card_univ, ← Nat.card_eq_fintype_card, orbit_card h₃] at count
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  change ((univ : Finset (CubeOrbit F)).filter neg).card = _
  omega

end TraceCriterion.ExtensionMarkedCounts
