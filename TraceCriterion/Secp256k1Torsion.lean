import TraceCriterion.StandardCount
import TraceCriterion.SixSubsetCounts
import Mathlib.GroupTheory.PGroup

/-! The two group orders and torsion parameters for the secp256k1 support histogram. -/

namespace TraceCriterion.Secp256k1

open SectionCounts

/-- The quadratic twist by the nonsquare `−1`, in short Weierstrass form. -/
abbrev twist : WeierstrassCurve.Affine F := ⟨0, 0, 0, 0, -7⟩

/-- SEC 2 quadratic-twist order. -/
abbrev m : ℕ := 2*p+2-n

private theorem twist_discriminant : twist.Δ ≠ 0 := by decide +kernel

private theorem twist_ns {x y : F} (h : y^2 = x^3 - 7) : twist.Nonsingular x y := by
  apply (twist.equation_iff_nonsingular_of_Δ_ne_zero twist_discriminant).mp
  simpa [WeierstrassCurve.Affine.equation_iff,twist,sub_eq_add_neg] using h

private def twistEquiv : twist.Point ≃ Option (Σ x : F, {y : F // y^2 = x^3 - 7}) where
  toFun P := match P with
    | .zero => none
    | .some x y h => some ⟨x, y, by simpa [WeierstrassCurve.Affine.equation_iff,twist,sub_eq_add_neg] using h.1⟩
  invFun P := match P with
    | none => .zero
    | some ⟨x,y,h⟩ => .some x y (twist_ns h)
  left_inv := by rintro (_ | ⟨x,y,h⟩) <;> rfl
  right_inv := by rintro (_ | ⟨x,y,h⟩) <;> rfl

/-- The twist has the order complementary to the certified base-group order. -/
theorem twist_order : Nat.card twist.Point = m := by
  have hc : SexticTwist.points (-7 : F) = Nat.card twist.Point := by
    rw [Nat.card_congr twistEquiv, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
    simp only [SexticTwist.points,Fintype.card_subtype,sub_eq_add_neg,Nat.cast_add,
      Nat.cast_sum,Nat.cast_one,Set.toFinset_ofPred]
    rw [add_comm]
  have ch : quadraticChar F (-1) = -1 := by
    simpa only [legendreSym,Int.cast_neg,Int.cast_one] using quadratic_characters.2.2.2.2.2.2.1
  have ht := SexticTwist.trace_mul_cube (p:=p) (by decide) 7 (-1) (by decide)
  rw [show (-1:F)^3*7 = -7 by ring,ch] at ht
  simp only [SexticTwist.trace,hc,StandardCount.points_seven_eq_card (q:=p) (by decide),curve_order] at ht
  have hs : (m:ℤ) = 2*(p:ℤ)+2-n := by decide
  omega

noncomputable instance basePointsFintype : Fintype curve.Point :=
  Fintype.ofFinite curve.Point

noncomputable instance twistPointsFintype : Fintype twist.Point :=
  Fintype.ofEquiv _ twistEquiv.symm

private theorem card_torsion_coprime {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (hk : (Nat.card G).Coprime k) : (multipleFiber k (0:G)).card = 1 := by
  have he : multipleFiber k (0:G) = {0} := by
    ext x
    simp only [mem_multipleFiber, Finset.mem_singleton]
    simpa only [nsmul_zero] using hk.nsmul_right_bijective.injective.eq_iff (a:=x) (b:=0)
  rw [he,Finset.card_singleton]

/-- Base-group 3- and 5-torsion are trivial. -/
theorem base_torsion_counts :
    (multipleFiber 3 (0:curve.Point)).card = 1 ∧ (multipleFiber 5 (0:curve.Point)).card = 1 := by
  constructor <;> apply card_torsion_coprime <;> rw [curve_order] <;> decide

/-- Five-torsion on the twist is trivial. -/
theorem twist_five_torsion : (multipleFiber 5 (0:twist.Point)).card = 1 := by
  apply card_torsion_coprime
  rw [twist_order]
  decide

private def pointOf (x y : F) (hy : y^2 = x^3 - 7) : twist.Point := .some x y (twist_ns hy)

/-- Nine distinct points of the twist annihilated by 3. -/
private def nine : Fin 9 → twist.Point := ![
  0,
  pointOf 0 64828261740814840065360381756190772627110652128289340260788836867053167272156 (by decide),
  pointOf 0 (-64828261740814840065360381756190772627110652128289340260788836867053167272156) (by decide),
  pointOf 68196403612440478919977242287232434364757959516708841971444456445381189618909
    78115474620543530155481786024143893542575388603779656053598340779146166387834 (by decide),
  pointOf 68196403612440478919977242287232434364757959516708841971444456445381189618909
    (-78115474620543530155481786024143893542575388603779656053598340779146166387834) (by decide),
  pointOf 104110579177560199430569002502718916337678333139087517225956890030255239064293
    78115474620543530155481786024143893542575388603779656053598340779146166387834 (by decide),
  pointOf 104110579177560199430569002502718916337678333139087517225956890030255239064293
    (-78115474620543530155481786024143893542575388603779656053598340779146166387834) (by decide),
  pointOf 59277195684631712496595725227424465004103676675484768881513821540181240660124
    78115474620543530155481786024143893542575388603779656053598340779146166387834 (by decide),
  pointOf 59277195684631712496595725227424465004103676675484768881513821540181240660124
    (-78115474620543530155481786024143893542575388603779656053598340779146166387834) (by decide)]

private theorem nine_injective : ∀ i j : Fin 9, nine i = nine j → i = j := by decide +kernel
private theorem nine_killed : ∀ i : Fin 9, 3 • nine i = 0 := by decide +kernel

/-- Exactly nine rational twist points are annihilated by 3. -/
theorem twist_three_torsion : (multipleFiber 3 (0:twist.Point)).card = 9 := by
  let S : AddSubgroup twist.Point := (nsmulAddMonoidHom (α:=twist.Point) 3).ker
  have hs : IsAddPGroup 3 S := by
    intro P
    exact ⟨1, Subtype.ext (show 3 • (P:twist.Point) = 0 from P.property)⟩
  obtain ⟨k,hk⟩ := IsAddPGroup.iff_card.mp hs
  have hd : 3^k ∣ m := by
    rw [← hk,← twist_order]
    exact S.card_addSubgroup_dvd_card
  have hk2 : k ≤ 2 := by
    by_contra! h
    have hh : 27 ∣ m := (pow_dvd_pow 3 h).trans hd
    exact (by decide : ¬27 ∣ m) hh
  have hhi : Nat.card S ≤ 9 := hk ▸ Nat.pow_le_pow_right (by decide) hk2
  let f (i : Fin 9) : S := ⟨nine i, nine_killed i⟩
  have hlo : 9 ≤ Nat.card S := by
    simpa using Nat.card_le_card_of_injective f (fun a b h => nine_injective a b (congrArg Subtype.val h))
  have he : (multipleFiber 3 (0:twist.Point)).card = Nat.card S := by
    rw [Nat.card_eq_fintype_card]
    change _ = Fintype.card {x : twist.Point // (nsmulAddMonoidHom (α:=twist.Point) 3) x = 0}
    rw [Fintype.card_subtype]
    rfl
  omega

/-- The two signed zero-sum six-subset counts in the ancillary record. -/
theorem signed_six_counts :
    (configurations 6 (0:curve.Point)).card =
      28910922762956664116459000909344682051169229047752238915145855905722590529726475409638994523173749228216657954978789008224569538285315942810936083293653057699453160118784653707045200697136398817981187536277054464710585288147047363080728984296044405666498299851952052007142254977795079683343022941689928367798212334414743469601687792112115136601470438230298177743298807349461150776448 ∧
    (configurations 6 (0:twist.Point)).card =
      28910922762956664116459000909344682052248894548173898892182546040953397253203077317733552963004589906719267313227532152246860506301066289303244983595515295063666520908316194527269849146218133470120221539179461887432210777035561005318667517144755680705177004297867084446991197225969092081614643024696173105184215572640945401136613905724983657548475633567841590830664969792187622885608 := by
  have hb : Fintype.card curve.Point = n := by rw [← Nat.card_eq_fintype_card,curve_order]
  have ht : Fintype.card twist.Point = m := by rw [← Nat.card_eq_fintype_card,twist_order]
  have b := SixSubsetCounts.six_count (G:=curve.Point) (hb ▸ (by decide : Odd n))
  have t := SixSubsetCounts.six_count (G:=twist.Point) (ht ▸ (by decide : Odd m))
  dsimp only at b t
  rw [hb,base_torsion_counts.1,base_torsion_counts.2] at b
  rw [ht,twist_three_torsion,twist_five_torsion] at t
  constructor <;> apply Int.ofNat.inj <;> apply mul_left_cancel₀ (by decide : (720:ℤ) ≠ 0)
  · exact b.trans (by decide)
  · exact t.trans (by decide)

end TraceCriterion.Secp256k1
