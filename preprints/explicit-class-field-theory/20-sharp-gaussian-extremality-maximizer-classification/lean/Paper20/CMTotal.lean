import Paper20.CMWord
import Paper20.CMLegendre
import Paper20.DiskMax

/-! Identification of the analytic divisor sum with the integer cocycle.
Only the twists use representatives of a residue matrix. The evaluator
itself works on ordinary complex arguments, with no table lookups. -/
namespace Paper20
open Paper7 Complex
open scoped PeriodPair
noncomputable section

def cmTwistWord (L : PeriodPair) (g : SL2Mod8) (w : List SL2Zi.Gen) (p r : ℂ) : ℂ :=
  cmWord L w (cmEmbed (cmRep g.a)*p + cmEmbed (cmRep g.c)*r)
    (cmEmbed (cmRep g.b)*p + cmEmbed (cmRep g.d)*r)

/-- The three residues and the two copies of 2(O)−(U)−(−U). -/
def cmTotal (L : PeriodPair) (u : ℂ) (g : SL2Mod8) (w : List SL2Zi.Gen) : ℂ :=
  ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
    let t := cmEmbed (cmRep (cmRoot j))*u
    (-8*cmR L u j/I * cmWeight a * cmWeight b) *
      cmTwistWord L g w (cmEmbed (cmRep (cmShift a))*u-t)
        (t+cmEmbed (cmRep (cmShift b))*u)

private lemma embed_smul (t : ℤ) (x : GInt) : cmEmbed (gsmul t x) = t*cmEmbed x := by
  simp only [cmEmbed,gsmul,Int.cast_mul]
  ring

private lemma embed_fold (f : Fin 3 → Fin 8 × Fin 8 → GInt)
    (s : List (Fin 3 × Fin 8 × Fin 8 × ℤ)) (y : GInt) :
    cmEmbed (s.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (f t.1 (t.2.1,t.2.2.1)))) y) =
      cmEmbed y + (s.map fun t => (t.2.2.2:ℂ)*cmEmbed (f t.1 (t.2.1,t.2.2.1))).sum := by
  induction s generalizing y with
  | nil => simp
  | cons t s ih =>
    rw [List.foldl_cons,ih,cm_embed_add,embed_smul,List.map_cons,List.sum_cons,add_assoc]

private lemma twist (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (g : SL2Mod8) (w : List SL2Zi.Gen) (j : Fin 3) (a b : GInt) :
    cmEmbed (evalMat (SL2Zi.wordMat w) j (g.act (idx8 a,idx8 b))) =
      8*cmR L u j/I * cmTwistWord L g w (cmEmbed a*u) (cmEmbed b*u) := by
  have hh := cm_word L u h w j
    (gadd (gmul (cmRep g.a) a) (gmul (cmRep g.c) b))
    (gadd (gmul (cmRep g.b) a) (gmul (cmRep g.d) b))
  simp only [idx8_gadd,idx8_gmul,cm_rep,cm_embed_add,cm_embed_mul,add_mul,mul_assoc] at hh
  rw [evalMat_eq_of_word]
  exact hh

/-- Agreement for every word and every one of the 384 twists. -/
theorem cm_total (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (g : SL2Mod8) (w : List SL2Zi.Gen) :
    cmTotal L u g w = cmEmbed (W128g g (SL2Zi.wordMat w)) := by
  rw [W128g]
  delta sumSt11
  rw [embed_fold (fun j ab => evalMat (SL2Zi.wordMat w) j (g.act ab)),
    show cmEmbed (0,0) = 0 by simp [cmEmbed],zero_add]
  rw [cm_rows (fun j a b => cmEmbed (evalMat (SL2Zi.wordMat w) j (g.act (a,b))))]
  unfold cmTotal
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  have he := twist L u h g w j (gsub (cmRep (cmShift a)) (cmRep (cmRoot j)))
    (gadd (cmRep (cmRoot j)) (cmRep (cmShift b)))
  simp only [idx8_gadd,idx8_gsub,cm_rep,cm_embed_add,cm_embed_sub,add_mul,sub_mul] at he
  rw [he]
  ring

theorem cm_total_integral (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (g : SL2Mod8) (w : List SL2Zi.Gen) :
    cmTotal L u g w = 32 * (W4g g (SL2Zi.wordMat w) : ℂ) := by
  rw [cm_total _ _ h,W128g_eq_32_W4g]
  simp [cmEmbed]

theorem cm_word_independent (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (L' : PeriodPair) (u' : ℂ) (h' : cmMarked L' u') (g : SL2Mod8)
    (w w' : List SL2Zi.Gen) (hw : SL2Zi.wordMat w = SL2Zi.wordMat w') :
    cmTotal L u g w = cmTotal L' u' g w' := by
  rw [cm_total _ _ h,cm_total _ _ h',hw]

/-- At the identity state, the analytic symbol on a primary column
agrees with the exact integer used in every extremality theorem. -/
theorem cm_symbol (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (w : List SL2Zi.Gen)
    (ha : IsPrimary (SL2Zi.wordMat w).a) (hc : IsPrimary (SL2Zi.wordMat w).c) :
    cmTotal L u SL2Mod8.one w / 128 = (KPlusMat (SL2Zi.wordMat w) : ℂ) := by
  rw [cm_total_integral _ _ h,W4g_one_eq_four_KPlus _ ha hc]
  push_cast
  ring

/-- The supremum over analytic words is the same real number as the
supremum over primary matrix lifts, for each modulus separately. -/
theorem cm_disk_eq (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (c : GInt) (hc : IsPrimary c) :
    sSup {v : ℝ | ∃ w : List SL2Zi.Gen, IsPrimary (SL2Zi.wordMat w).a ∧
      (SL2Zi.wordMat w).c = c ∧ ¬ InS5 (SL2Zi.wordMat w).a c ∧
        v = ‖cmTotal L u SL2Mod8.one w / 128‖} = diskMax c := by
  unfold diskMax
  congr 1
  ext v
  constructor
  · rintro ⟨w,ha,he,ho,rfl⟩
    refine ⟨SL2Zi.wordMat w,ha,he,ho,?_⟩
    rw [cm_symbol _ _ h w ha (he.symm ▸ hc)]
    simp
  · rintro ⟨M,ha,he,ho,rfl⟩
    refine ⟨factorSL2 M,by rwa [wordMat_factorSL2],by rwa [wordMat_factorSL2],
      by rwa [wordMat_factorSL2],?_⟩
    rw [cm_symbol _ _ h _ (by rwa [wordMat_factorSL2]) (by rwa [wordMat_factorSL2,he]),
      wordMat_factorSL2]
    simp

open scoped Classical in
/-- Simultaneous analytic realization. Neither the existence of the lattice
nor the value of its quasi-period needs to be assumed. -/
theorem cm_foundation :
    ∃ (L : PeriodPair) (u : ℂ), cmMarked L u ∧
      (∀ z : ℂ, cmZStar L z = if z ∈ L.lattice then 0 else
        cmZeta L z - (Real.pi : ℂ) * star z / (‖L.ω₁‖ : ℂ)^2) ∧
      ∀ (g : SL2Mod8) (w : List SL2Zi.Gen),
        cmTotal L u g w = 32 * (W4g g (SL2Zi.wordMat w) : ℂ) := by
  obtain ⟨L,u,h⟩ := cm_marked
  refine ⟨L,u,h,?_,cm_total_integral L u h⟩
  intro z
  simp only [cmZStar,cmCompleted,cm_correction_square L h.1]

end
end Paper20
