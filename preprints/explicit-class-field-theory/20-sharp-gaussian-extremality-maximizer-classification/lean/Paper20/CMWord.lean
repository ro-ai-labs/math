import Paper20.CMLifts
import Paper20.StateCocycle384

/-! The analytic word evaluator. Arguments are complex numbers throughout
the computation, including the branch of a shear at the origin. -/
namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate
noncomputable section

def cmMarked (L : PeriodPair) (u : ℂ) : Prop :=
  L.ω₂ = I * L.ω₁ ∧ L.g₂ = 4 ∧ L.g₃ = 0 ∧ cmParam L u = cmPoint 1

/-- All three scaled tables at every Gaussian multiple of the marked point. -/
theorem cm_analytic_tables (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (q : GInt) :
    let z := cmEmbed q*u
    (z ∈ L.lattice ↔ idx8 q = 0) ∧
    cmEmbed (wp4Tab (idx8 q)) = 4*℘[L] z ∧
    cmEmbed (z2Tab (idx8 q)) = 2*cmZStar L z ∧
    cmEmbed (f24Tab (idx8 q)) = 4*((cmZStar L z)^2 - ℘[L] z)/2 := by
  obtain ⟨hs,h2,h3,hu⟩ := h
  have he := cm_lift L hs h2 h3 u hu q
  have hz := cm_zeta_value L h2 h3 _ _ he
  have hx : cmX (cmPoint (idx8 q)) = ℘[L] (cmEmbed q*u) := by
    rw [← he]
    by_cases hn : cmEmbed q*u ∈ L.lattice
    · have ha : ℘[L] (cmEmbed q*u) = 0 := L.weierstrassP_coe ⟨_,hn⟩
      simp [cmParam,hn,cmX,ha]
    · simp [cmParam,hn,cmX]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← cm_injective.eq_iff,← he,show cmPoint 0 = none by rfl]
    simp [cmParam]
  · rw [cm_wp_table,hx]
  · rw [cm_z_table,hz]
  · rw [cm_f_table,cmF,hz,hx]
    ring

/-- The zero class is exactly the principal annihilator ideal. -/
theorem cm_analytic_ann (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (q : GInt) :
    cmEmbed q*u ∈ L.lattice ↔ ∃ w : GInt, q = gmul w (2,2) := by
  rw [(cm_analytic_tables _ _ h _).1,← cm_ann,cm_generate,
    ← show cmPoint 0 = none by rfl,cm_injective.eq_iff]

/-- The residues use actual half-period values of ℘. -/
def cmR (L : PeriodPair) (u : ℂ) (j : Fin 3) : ℂ :=
  let e := ℘[L] (cmEmbed (cmRep (cmRoot j))*u)
  (e-℘[L] u)/(3*e^2-1)

theorem cm_analytic_residue (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (j : Fin 3) :
    cmEmbed (facDiv4 j) = 2*cmR L u j/I := by
  obtain ⟨_,hx,_⟩ := (cm_param_some L u I (2-2*I)).mp h.2.2.2
  have he := (cm_analytic_tables _ _ h (cmRep (cmRoot j))).2.1
  rw [cm_rep,cm_wp_table] at he
  rw [cm_residue_table,cmR,cmResidue,hx,mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) he]

open scoped Classical in
def cmStep (L : PeriodPair) (s : SL2Zi.Gen) (p r : ℂ) : ℂ :=
  match s with
  | .S => cmZStar L p * cmZStar L r
  | .T q =>
    if p ∈ L.lattice then -cmEmbed q * ℘[L] r
    else -conj (cmEmbed q) * (((cmZStar L p)^2-℘[L] p)/2)

/-- Evaluate a generator word on an unreduced complex row. -/
def cmWord (L : PeriodPair) (w : List SL2Zi.Gen) : ℂ → ℂ → ℂ :=
  w.foldr (fun s tail p r => cmStep L s p r +
    match s with
    | .S => tail r (-p)
    | .T q => tail p (cmEmbed q*p+r)) (fun _ _ => 0)

private lemma embed_conj (a : GInt) : cmEmbed (gconj a) = conj (cmEmbed a) := by
  simp [cmEmbed,gconj]

private lemma shear (q : GInt) (j : Fin 3) (a b : Fin 8) :
    stepVal (.T q) j (a,b) =
      if a = 0 then gneg (gmul q (WPTab j b))
      else gneg (gmul (gconj q) (F2Tab j a)) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst a b
      have hz : WPTab j 0 = (0,0) := by revert j; decide
      simp [stepVal,hz,gmul,gneg]
    · simp [stepVal,ha,hb,gmul,gneg]
  · simp [stepVal,ha,gneg,gconj,gmul]
    ring

/-- The factor 8r/i converts each analytic step to the Gaussian integer
step. The two shears at p = O and p ≠ O have different conjugations. -/
theorem cm_step (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (s : SL2Zi.Gen)
    (j : Fin 3) (a b : GInt) :
    cmEmbed (stepVal s j (idx8 a,idx8 b)) =
      8*cmR L u j/I * cmStep L s (cmEmbed a*u) (cmEmbed b*u) := by
  obtain ⟨ha,_,hZ,hF⟩ := cm_analytic_tables _ _ h a
  obtain ⟨_,hX,hZ',_⟩ := cm_analytic_tables _ _ h b
  cases s with
  | S =>
    rw [stepVal]
    delta ZZTab
    simp only [cm_embed_mul,cm_analytic_residue _ _ h,hZ,hZ',cmStep]
    ring
  | T q =>
    rw [shear,cmStep]
    by_cases he : idx8 a = 0
    · rw [ite_eq_left he,ite_eq_left (ha.mpr he),cm_embed_neg,cm_embed_mul]
      delta WPTab
      rw [cm_embed_mul,cm_analytic_residue _ _ h,hX]
      ring
    · rw [ite_eq_right he,ite_eq_right (mt ha.mp he),cm_embed_neg,cm_embed_mul,embed_conj]
      delta F2Tab
      rw [cm_embed_mul,cm_analytic_residue _ _ h,hF]
      ring

theorem cm_word (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (w : List SL2Zi.Gen)
    (j : Fin 3) (a b : GInt) :
    cmEmbed (evalScalar w j (idx8 a,idx8 b)) =
      8*cmR L u j/I * cmWord L w (cmEmbed a*u) (cmEmbed b*u) := by
  induction w generalizing a b with
  | nil => simp [evalScalar,cmEmbed,cmWord]
  | cons s w ih =>
    rw [evalScalar,cm_embed_add,cm_step _ _ h]
    cases s with
    | S =>
      rw [stepAct,← idx8_gneg,ih,cm_embed_neg,neg_mul]
      simp only [cmWord,List.foldr_cons,mul_add]
    | T q =>
      rw [stepAct,← idx8_gmul,← idx8_gadd,ih,cm_embed_add,cm_embed_mul,add_mul,mul_assoc]
      simp only [cmWord,List.foldr_cons,mul_add]

end
end Paper20
