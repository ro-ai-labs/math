import Paper20.ClosedFormsAndClassification

/-!
# Sharpness of the uniform second-tier bound

The direct class 1 + 2i and its inverse both start at modulus −3 with value zero.
Insert a shear between the two factors. Each step adds 20 to the modulus
and 4 to the value while preserving the residue state. Conjugation supplies the other sign.
-/

namespace Paper20

open Paper7

/-- Translating between two factors leaves the state at the second factor unchanged.
The increment is read from the translation slope at the first factor. -/
private lemma sharp_translate (P Q : SL2Zi) (m : ℤ)
    (ha : IsPrimary (P * Q).a) (hc : IsPrimary (P * Q).c)
    (hk : KPlusMat (P * Q) = 0)
    (hl : -4 * L1Val4 (mod8 P) + 8 * LiVal4 (mod8 P) = 16) :
    let M := P * SL2Zi.T (-4*m, 8*m) * Q
    IsPrimary M.a ∧ KPlusMat M = 4*m := by
  let z : GInt := (-4*m, 8*m)
  let M := P * SL2Zi.T z * Q
  have hz : mod8 (SL2Zi.T z) = SL2Mod8.one := by
    rw [mod8_T, idx8_eq_mod4]
    have h₁ : mod4Fin z.1 = 0 := by apply Fin.ext; unfold mod4Fin; dsimp [z]; omega
    have h₂ : mod4Fin z.2 = 0 := by apply Fin.ext; unfold mod4Fin; dsimp [z]; omega
    rw [h₁, h₂]; decide
  have hstate : mod8 M = mod8 (P * Q) := by
    rw [show M = P * SL2Zi.T z * Q from rfl, mod8_mul, mod8_mul, hz, SL2Mod8.mul_one, mod8_mul]
  have hMa : IsPrimary M.a := (congrArg SL2Mod8.a hstate).trans ha
  have hMc : IsPrimary M.c := (congrArg SL2Mod8.c hstate).trans hc
  have hbase := W4g_one_eq_four_KPlus (P * Q) ha hc
  rw [W4g_mul, SL2Mod8.one_mul, hk] at hbase
  have hM := W4g_one_eq_four_KPlus M hMa hMc
  rw [show M = P * SL2Zi.T z * Q from rfl, W4g_mul, W4g_mul, SL2Mod8.one_mul,
      SL2Mod8.one_mul, mod8_mul, hz, SL2Mod8.mul_one, W4g_T] at hM
  refine ⟨hMa, ?_⟩
  change KPlusMat (P * SL2Zi.T z * Q) = 4*m
  dsimp only [z] at hM ⊢
  linarith [congrArg (fun x : ℤ => x*m) hl]

private lemma sharp_positive (t : ℤ) (inv : Bool) :
    let c : GInt := (17 + 20*t, 0)
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      (if inv then GInvCong c M.a (1, 2) else GCong c M.a (1, 2)) ∧
      KPlusMat M = 4 + 4*t := by
  cases inv
  · let P : SL2Zi := ⟨(0, -2), (-1, 0), (1, 0), (0, 0), by decide⟩
    let Q : SL2Zi := ⟨(-3, 0), (-1, 2), (-1, -2), (-2, 0), by decide⟩
    have hp : IsPrimary (P * Q).a ∧ IsPrimary (P * Q).c := by dsimp only [P, Q]; decide
    have hbase : KPlusMat (P * Q) = 0 := by
      have h := (KPlus_norm2_inv_exact (P * Q) hp.1 hp.2).2.2.2
        ⟨(-2, 3), by dsimp only [P, Q]; decide⟩
      exact h.trans (by dsimp only [P, Q]; decide)
    obtain ⟨ha, hk⟩ := sharp_translate P Q (t+1) hp.1 hp.2 hbase (by dsimp only [P]; decide)
    refine ⟨_, ha, ?_, ?_, hk.trans (by ring)⟩
    · ext <;> (simp only [P, Q, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
    · refine ⟨(0, -2), ?_⟩
      ext <;> (simp only [P, Q, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul, gsub]; ring)
  · let P : SL2Zi := ⟨(2, 0), (1, 0), (1, 2), (1, 1), by decide⟩
    let Q : SL2Zi := ⟨(0, 1), (1, 0), (-1, 0), (0, 0), by decide⟩
    have hp : IsPrimary (P * Q).a ∧ IsPrimary (P * Q).c := by dsimp only [P, Q]; decide
    have hbase : KPlusMat (P * Q) = 0 := by
      have h := (KPlus_norm2_inv_exact (P * Q) hp.1 hp.2).2.1
        ⟨(0, -1), by dsimp only [P, Q]; decide⟩
      exact h.trans (by dsimp only [P, Q]; decide)
    obtain ⟨ha, hk⟩ := sharp_translate P Q (t+1) hp.1 hp.2 hbase (by dsimp only [P]; decide)
    refine ⟨_, ha, ?_, ?_, hk.trans (by ring)⟩
    · ext <;> (simp only [P, Q, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
    · refine ⟨(2, 0), ?_⟩
      ext <;> (simp only [P, Q, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul, gsub]; ring)

/-- Two fractions having the same residue force the modulus to divide their
cross difference. Here a nonzero small cross difference rules this out. -/
private lemma sharp_disjoint {a c v d v' d' : GInt}
    (hc : 32 < gnorm c)
    (h : GDiv c (gsub (gmul v a) d)) (h' : GDiv c (gsub (gmul v' a) d'))
    (hs : 0 < gnorm (gsub (gmul v d') (gmul v' d)) ∧
          gnorm (gsub (gmul v d') (gmul v' d)) ≤ 32) : False := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  have heq : gsub (gmul v d') (gmul v' d) = gmul (gsub (gmul v' q) (gmul v q')) c := by
    calc
      _ = gsub (gmul v' (gsub (gmul v a) d)) (gmul v (gsub (gmul v' a) d')) := by
        ext <;> (simp only [gsub, gmul]; ring)
      _ = _ := by rw [hq, hq']; ext <;> (simp only [gsub, gmul]; ring)
  rw [heq, gnorm_mul] at hs
  have hp : 1 ≤ gnorm (gsub (gmul v' q) (gmul v q')) := by
    have := gnorm_nonneg (gsub (gmul v' q) (gmul v q'))
    by_contra! hlt
    rw [show gnorm (gsub (gmul v' q) (gmul v q')) = 0 by omega, zero_mul] at hs
    omega
  nlinarith

private lemma as_unit_den {c a u : GInt} (h : GCong c a u) :
    GDiv c (gsub (gmul (1, 0) a) u) := by
  rw [one_gmul]
  exact h

private lemma sharp_outside {a c z : GInt} {inv : Bool} (hc : 32 < gnorm c)
    (hz : z = (1, 2) ∨ z = (1, -2))
    (h : if inv then GInvCong c a z else GCong c a z) : ¬ InS5 a c := by
  have frac : GDiv c (gsub (gmul (if inv then z else (1, 0)) a)
              (if inv then (1, 0) else z)) := by
    cases inv
    · simp only [Bool.false_eq_true, ite_false, one_gmul]
      exact h
    · exact h
  rintro (hs | hs | hs | hs | hs) <;>
    first | apply sharp_disjoint hc frac (as_unit_den hs) | apply sharp_disjoint hc frac hs
  all_goals rcases hz with rfl | rfl <;> cases inv <;> decide

private lemma sharp_signed (t : ℤ) (hc : IsPrimary (17 + 20*t, 0))
    (z : GInt) (hz : z = (1, 2) ∨ z = (1, -2)) (inv : Bool) :
    let c : GInt := (17 + 20*t, 0)
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      (if inv then GInvCong c M.a z else GCong c M.a z) ∧
      KPlusMat M = z.2 * (2+2*t) := by
  obtain ⟨M, ha, hMc, hclass, hK⟩ := sharp_positive t inv
  rcases hz with rfl | rfl
  · exact ⟨M, ha, hMc, hclass, hK.trans (by dsimp; ring)⟩
  have hca : IsPrimary (conjMat M).a := by
    change idx8 (gconj M.a) = 1
    rw [idx8_gconj, show idx8 M.a = 1 from ha]; decide
  have hcc : (conjMat M).c = (17 + 20*t, 0) := by
    change gconj M.c = _
    rw [hMc]; simp [gconj]
  refine ⟨conjMat M, hca, hcc, ?_, ?_⟩
  · cases inv <;> obtain ⟨q, hq⟩ := hclass <;> refine ⟨gconj q, ?_⟩
    all_goals
      have h := congrArg gconj hq
      ext <;> [have he := congrArg Prod.fst h; have he := congrArg Prod.snd h] <;>
        (simp only [conjMat, gconj, gsub, gmul] at he ⊢; linarith)
  · have h := W4g_conj SL2Mod8.one M
    rw [show SL2Mod8.one.conjMat8 = SL2Mod8.one by decide,
        W4g_one_eq_four_KPlus _ hca (hcc.symm ▸ hc),
        W4g_one_eq_four_KPlus _ ha (hMc.symm ▸ hc), hK] at h
    dsimp; linarith

/-- All four sharp examples on the progression 17 + 20t, including the ties
at t = 0. The sign of the value is indexed by the sign of the imaginary
part of z, both for the direct class and for its inverse. -/
theorem sharp_four_attained (t : ℤ) (ht : 0 ≤ t) :
    let c : GInt := (17 + 20*t, 0)
    IsPrimary c ∧ MVal c = 4 + 5*t ∧
    ∀ z : GInt, z = (1, 2) ∨ z = (1, -2) → ∀ inv : Bool,
      ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
        (if inv then GInvCong c M.a z else GCong c M.a z) ∧ ¬ InS5 M.a c ∧
        KPlusMat M = z.2 * (2+2*t) ∧ 5*|KPlusMat M| = 4*MVal c + 4 := by
  let c : GInt := (17 + 20*t, 0)
  have hc : IsPrimary c := by
    unfold IsPrimary; rw [idx8_eq_mod4]
    have h : mod4Fin c.1 = 1 := by apply Fin.ext; unfold mod4Fin; dsimp [c]; omega
    rw [h]; rfl
  have hN : 32 < gnorm c := by unfold gnorm; dsimp only [c]; nlinarith
  have hM : MVal c = 4 + 5*t := by
    unfold MVal
    dsimp only [c]
    rw [abs_of_nonneg (show 0 ≤ 17 + 20*t - 0 - 1 by omega),
        abs_of_nonpos (show -(17 + 20*t) - 0 + 1 ≤ 0 by omega), abs_zero]
    omega
  refine ⟨hc, hM, ?_⟩
  intro z hz inv
  obtain ⟨M, ha, hMc, hclass, hK⟩ := sharp_signed t hc z hz inv
  refine ⟨M, ha, hMc, hclass, sharp_outside hN hz hclass, hK, ?_⟩
  change 5*|KPlusMat M| = 4*MVal c + 4
  rw [hM, hK, abs_mul, abs_of_nonneg (show 0 ≤ 2+2*t by omega)]
  have hs : |z.2| = 2 := by rcases hz with rfl | rfl <;> decide
  rw [hs]; ring

/-- The four displayed classes are pairwise disjoint as soon as the norm of
the modulus exceeds the largest of the six cross-difference norms. -/
theorem sharp_four_distinct (c a : GInt) (hN : 32 < gnorm c) :
    ¬ (GCong c a (1, 2) ∧ GCong c a (1, -2)) ∧
    ¬ (GInvCong c a (1, 2) ∧ GInvCong c a (1, -2)) ∧
    ¬ (GCong c a (1, 2) ∧ GInvCong c a (1, 2)) ∧
    ¬ (GCong c a (1, 2) ∧ GInvCong c a (1, -2)) ∧
    ¬ (GCong c a (1, -2) ∧ GInvCong c a (1, 2)) ∧
    ¬ (GCong c a (1, -2) ∧ GInvCong c a (1, -2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨hp, hq⟩
  · exact sharp_disjoint hN (as_unit_den hp) (as_unit_den hq) (by decide)
  · exact sharp_disjoint hN hp hq (by decide)
  all_goals exact sharp_disjoint hN (as_unit_den hp) hq (by decide)

private lemma sharp_same_class {a b c z : GInt} {inv : Bool}
    (ha : if inv then GInvCong c a z else GCong c a z)
    (hb : if inv then GInvCong c b z else GCong c b z) : GCong c a b := by
  cases inv <;> obtain ⟨q, hq⟩ := ha <;> obtain ⟨r, hr⟩ := hb
  · refine ⟨gsub q r, ?_⟩
    calc
      _ = gsub (gsub a z) (gsub b z) := by ext <;> (simp only [gsub]; ring)
      _ = _ := by rw [hq, hr]; ext <;> (simp only [gsub, gmul]; ring)
  · refine ⟨gsub (gmul b q) (gmul a r), ?_⟩
    calc
      _ = gsub (gmul b (gsub (gmul z a) (1, 0))) (gmul a (gsub (gmul z b) (1, 0))) := by
        ext <;> (simp only [gsub, gmul]; ring)
      _ = _ := by rw [hq, hr]; ext <;> (simp only [gsub, gmul]; ring)

/-- Every primary lift of a listed class at a positive real modulus
congruent to 17 modulo 20 attains the upper bound. -/
theorem sharp_four_suffices (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hs : M.c.2 = 0) (hr : M.c.1 % 20 = 17) (hpos : 1 < M.c.1)
    (hk : GCong M.c M.a (1, 2) ∨ GCong M.c M.a (1, -2) ∨
          GInvCong M.c M.a (1, 2) ∨ GInvCong M.c M.a (1, -2)) :
    5 * |KPlusMat M| = 4 * MVal M.c + 4 := by
  let t := M.c.1 / 20
  have ht : 0 ≤ t := by unfold t; omega
  have he : M.c = (17 + 20*t, 0) := by ext <;> dsimp only [t] <;> omega
  have h : ∃ (z : GInt) (inv : Bool), (z = (1, 2) ∨ z = (1, -2)) ∧
      (if inv then GInvCong M.c M.a z else GCong M.c M.a z) := by
    rcases hk with h | h | h | h
    · exact ⟨(1, 2), false, Or.inl rfl, h⟩
    · exact ⟨(1, -2), false, Or.inr rfl, h⟩
    · exact ⟨(1, 2), true, Or.inl rfl, h⟩
    · exact ⟨(1, -2), true, Or.inr rfl, h⟩
  obtain ⟨z, inv, hz, hclass⟩ := h
  obtain ⟨N, hNa, hNc, hres, _, _, hval⟩ := (sharp_four_attained t ht).2.2 z hz inv
  rw [← he] at hNc hres hval
  rw [KPlusMat_eq_of_cong M N ha hc hNa hNc.symm (sharp_same_class hclass hres)]
  exact hval

end Paper20
