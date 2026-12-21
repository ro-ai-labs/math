import Paper20.OneFive
import Paper20.AngularTable
import Paper20.SharpGrid

/-! The two exceptional classes in the one-prime formula. The columns
below lift 3i in the two residue rings, with determinant one. -/
namespace Paper20
open Paper7

private lemma outside (a c : GInt) (hc : c ≠ (0,0))
    (h : angularDivides c (gsub a (-1,0)) = false ∧
      angularDivides c (gsub a (0,1)) = false ∧
      angularDivides c (gsub a (0,-1)) = false ∧
      angularDivides c (gsub (gmul (0,2) a) (1,0)) = false ∧
      angularDivides c (gsub (gmul (0,-2) a) (1,0)) = false) : ¬ InS5 a c := by
  intro hi
  simp only [InS5,GCong,GInvCong,← angular_divides_iff c _ hc,h.1,h.2.1,h.2.2.1,
    h.2.2.2.1,h.2.2.2.2] at hi
  contradiction

theorem one_exception_85 :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (-9,-2) ∧ ¬ InS5 M.a M.c ∧
      GCong M.c M.a (0,3) ∧ KPlusMat M = -2 := by
  let M : SL2Zi := ⟨(-15,28),(-6,9),(-9,-2),(-3,-1),by decide⟩
  have ha : IsPrimary M.a := by decide
  have hk : GCong M.c M.a (0,3) := ⟨(1,-3),by decide⟩
  refine ⟨M,ha,rfl,outside _ _ (by decide) (by decide),hk,?_⟩
  have he := gridValue_eq M ha (by decide) (by decide) _ hk
  rw [show gridValue M.c (0,3) = some (-8) by decide, Option.some.injEq] at he
  omega

theorem one_exception_505 :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (-19,-12) ∧ ¬ InS5 M.a M.c ∧
      GCong M.c M.a (0,3) ∧ KPlusMat M = -4 := by
  let M : SL2Zi := ⟨(-55,48),(15,18),(-19,-12),(-4,6),by decide⟩
  have ha : IsPrimary M.a := by decide
  have hk : GCong M.c M.a (0,3) := ⟨(1,-3),by decide⟩
  refine ⟨M,ha,rfl,outside _ _ (by decide) (by decide),hk,?_⟩
  have he := gridValue_eq M ha (by decide) (by decide) _ hk
  rw [show gridValue M.c (0,3) = some (-16) by decide, Option.some.injEq] at he
  omega

private lemma smallest (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (hu : gnorm c ≤ 32) (hp : (c.1+2*c.2)%5 ≠ 0) (hm : (c.1-2*c.2)%5 = 0) :
    c = (-3,-4) := by
  have hh : -5 ≤ c.1 ∧ c.1 ≤ 5 ∧ -5 ≤ c.2 ∧ c.2 ≤ 5 := by
    unfold gnorm at hu
    refine ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩
  let good := fun z : GInt => IsPrimary z → 5 < gnorm z → gnorm z ≤ 32 →
    (z.1+2*z.2)%5 ≠ 0 → (z.1-2*z.2)%5 = 0 → z = (-3,-4)
  have cases : ∀ i j : Fin 11, good ((i:ℤ)-5,(j:ℤ)-5) := by unfold good; decide +kernel
  let i : Fin 11 := ⟨(c.1+5).toNat,by omega⟩
  let j : Fin 11 := ⟨(c.2+5).toNat,by omega⟩
  have he : (((i:ℤ)-5,(j:ℤ)-5) : GInt) = c := by
    ext <;> simp only [i,j] <;> omega
  have h := cases i j
  rw [he] at h
  exact h hc hN hu hp hm

theorem one_target_attained (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (hp : (c.1+2*c.2)%5 ≠ 0) (hm : (c.1-2*c.2)%5 = 0) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧ 20*|KPlusMat M| = oneTarget c := by
  by_cases hx : c = (-9,-2)
  · subst c
    obtain ⟨M,ha,he,ho,_,hv⟩ := one_exception_85
    exact ⟨M,ha,he,he ▸ ho, by rw [hv]; decide⟩
  by_cases hy : c = (-19,-12)
  · subst c
    obtain ⟨M,ha,he,ho,_,hv⟩ := one_exception_505
    exact ⟨M,ha,he,he ▸ ho, by rw [hv]; decide⟩
  by_cases ht : 32 < gnorm c
  · simp only [oneTarget,hx,hy,or_self,ite_false,add_zero]
    exact one_attained c hc ht hp
  have he := smallest c hc hN (le_of_not_gt ht) hp hm
  have hb : oneTarget c = dirBase c := by rw [he]; decide
  rw [hb]
  exact dir_base_attained c hc hN

end Paper20
