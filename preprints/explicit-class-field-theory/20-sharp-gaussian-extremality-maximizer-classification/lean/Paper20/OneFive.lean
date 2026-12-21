import Paper20.SharpFive
import Paper20.DirectionalAttainment
import Paper20.OneFiveHeight

/-!
For norm product five at a modulus divisible by 1−2i only, the maximum
comes from one of four signed rows or the vertical term. The row with
slope (−1,3) is controlled by integrality, even at small moduli.
-/

namespace Paper20
open Paper7

-- A collision would make a nonzero cross difference of norm at most
-- 32 divisible by the modulus.
private lemma cross {a c v d v' d' : GInt}
    (hc : 32 < gnorm c)
    (h : GDiv c (gsub (gmul v a) d)) (h' : GDiv c (gsub (gmul v' a) d'))
    (hs : 0 < gnorm (gsub (gmul v d') (gmul v' d)) ∧
          gnorm (gsub (gmul v d') (gmul v' d)) ≤ 32) : False := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨q',hq'⟩ := h'
  let u := gsub (gmul v' q) (gmul v q')
  have he : gsub (gmul v d') (gmul v' d) = gmul u c := by
    calc
      _ = gsub (gmul v' (gsub (gmul v a) d)) (gmul v (gsub (gmul v' a) d')) := by
        ext <;> (simp only [gsub, gmul]; ring)
      _ = _ := by rw [hq, hq']; ext <;> (simp only [u, gsub, gmul]; ring)
  rw [he,gnorm_mul] at hs
  have hh : 1 ≤ gnorm u := by
    have := gnorm_nonneg u
    by_contra! h
    rw [show gnorm u = 0 by omega, zero_mul] at hs
    omega
  nlinarith

private lemma second_outside {a c : GInt} (hN : 32 < gnorm c) (inv : Bool)
    (hu : if inv then GInvCong c a (-2,1) else GCong c a (2,-1)) :
    ¬ InS5 a c := by
  have frac : GDiv c (gsub (gmul (if inv then (-2,1) else (1,0)) a)
      (if inv then (1,0) else (2,-1))) := by
    cases inv
    · simp only [Bool.false_eq_true, ite_false, one_gmul]
      exact hu
    · exact hu
  have unit {u : GInt} (h : GCong c a u) : GDiv c (gsub (gmul (1,0) a) u) := by
    rw [one_gmul]
    exact h
  rintro (hs | hs | hs | hs | hs) <;>
    first | apply cross hN frac (unit hs)
          | apply cross hN frac hs
  all_goals cases inv <;> decide

private def witnessed (c : GInt) (v : ℤ) : Prop :=
  ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧ 20*|KPlusMat M| = v

private lemma combine {c : GInt} {u v : ℤ} (hu : witnessed c u) (hv : witnessed c v) :
    witnessed c (max u v) := by
  rcases le_total u v with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- Every term defining Q(c) comes from an admissible matrix lift. -/
theorem one_attained (c : GInt) (hc : IsPrimary c) (hN : 32 < gnorm c)
    (hp : (c.1+2*c.2)%5 ≠ 0) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧ 20*|KPlusMat M| = oneQ c := by
  have hd : ¬ GDiv (1,2) c := by
    rintro ⟨q,rfl⟩
    simp only [gmul] at hp
    omega
  have first (inv : Bool) : witnessed c |dirValue c inv| := by
    obtain ⟨M,ha,he,hu,hv⟩ := dir_peak_lift_of_not_dvd c hc hd inv
    refine ⟨M,ha,he,?_,?_⟩
    · subst c
      exact dir_peak_outside M hN inv hu
    · rw [← hv, abs_mul, abs_of_pos (by decide : (0:ℤ) < 20)]
  have second (inv : Bool) : witnessed c |oneValue c inv| := by
    obtain ⟨M,ha,he,hu,hv⟩ := one_second_lift c hc hp inv
    refine ⟨M,ha,he,second_outside hN inv hu,?_⟩
    rw [← hv, abs_mul, abs_of_pos (by decide : (0:ℤ) < 20)]
  have base : witnessed c (dirBase c) := dir_base_attained c hc (by omega)
  exact combine (combine base (combine (first false) (first true)))
    (combine (second false) (second true))

/-- The nonprincipal rows are strictly below Q+20, so integrality of
the symbol and attainment of Q exclude any larger value. -/
theorem one_five (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : 32 < gnorm M.c) (hp : (M.c.1+2*M.c.2)%5 ≠ 0) (hm : (M.c.1-2*M.c.2)%5 = 0)
    (h5 : gnorm P.c * gnorm (P.inv*M).c = 5) : 20 * |KPlusMat M| ≤ oneQ M.c := by
  obtain ⟨A,_,_,_,hq⟩ := one_attained M.c hc hn hp
  obtain ⟨hb,hr⟩ := one_lower M.c
  rcases one_rows M P ha hc hm h5 with h | h | h
  · exact h
  · have hs : M.c.2 ≠ 0 := by omega
    have := abs_pos.mpr hs
    omega
  · have hh : 0 ≤ oneQ M.c := by linarith [abs_nonneg M.c.2]
    omega

end Paper20
