import Paper20.ExactList

/-! Any primitive split with product in the short list avoids the five
excluded classes once the length of the modulus exceeds 14. -/

namespace Paper20
open Paper7

private lemma cross_norm (x y : GInt) (hy : gnorm y ≤ 148)
    (hx : gnorm x ≤ 37) (hp : gnorm x * gnorm y ≤ 148) :
    gnorm (gadd x y) ≤ 196 := by
  by_cases h : gnorm x ≤ 1
  · have hh := gnorm_nonneg (gsub (gmul (12,0) x) y)
    simp only [gnorm, gsub, gmul, gadd] at hx hy h hh ⊢
    linarith
  have hh : gnorm x + gnorm y ≤ 98 := by
    by_cases h' : gnorm x ≤ 24
    · have h2 : 2 ≤ gnorm x := by omega
      nlinarith [gnorm_nonneg y]
    · have he : 25 ≤ gnorm x := by omega
      nlinarith [gnorm_nonneg y]
  have hc := gnorm_nonneg (gsub x y)
  simp only [gnorm,gsub,gadd] at hc hh ⊢
  linarith

private lemma numerator_dvd (P : SL2Zi) (v q : GInt) (he : gmul v P.a = gmul P.c q) :
    GDiv P.c v := by
  have hh := congrArg (gmul v) P.det_eq
  rw [gmul_sub, ← gmul_assoc, he, gmul_comm v (1,0), one_gmul] at hh
  refine ⟨gsub (gmul q P.d) (gmul v P.b), ?_⟩
  conv_lhs => rw [← hh]
  ext <;> (simp only [gsub,gmul]; ring)

private lemma cross_exclude (M P : SL2Zi) (hN : 196 < gnorm M.c)
    (hl : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37)
    (u v : GInt) (hu' : gnorm u = 1) (hv : 1 ≤ gnorm v ∧ gnorm v ≤ 4) :
    ¬ GDiv M.c (gsub (gmul v M.a) u) := by
  rintro ⟨q,hq⟩
  let d := (P.inv * M).c
  have he : d = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [d,SL2Zi.mul_def,SL2Zi.mul,SL2Zi.inv,gadd,gsub,gmul,gneg]; ring)
  change 5 ≤ gnorm P.c * gnorm d at hl
  change gnorm P.c * gnorm d ≤ 37 at hu
  have hn : 1 ≤ gnorm P.c := by
    by_contra h
    rw [show gnorm P.c = 0 by have := gnorm_nonneg P.c; omega,zero_mul] at hl
    omega
  have hd : 1 ≤ gnorm d := by
    by_contra h
    rw [show gnorm d = 0 by have := gnorm_nonneg d; omega,mul_zero] at hl
    omega
  have hb : gnorm (gadd (gmul P.c u) (gmul v d)) ≤ 196 := by
    apply cross_norm <;> rw [gnorm_mul]
    · have : gnorm d ≤ 37 := by nlinarith
      nlinarith [hv.2]
    · rw [hu',mul_one]; nlinarith
    · rw [gnorm_mul, hu',mul_one,mul_left_comm]
      nlinarith [hv.2]
  let w := gsub (gmul v P.a) (gmul P.c q)
  have hc : gadd (gmul P.c u) (gmul v d) = gmul w M.c := by
    have hh := congrArg (gmul P.c) hq
    rw [he]
    ext <;> [have he' := congrArg Prod.fst hh; have he' := congrArg Prod.snd hh] <;>
      (simp only [w,gsub,gmul,gadd] at he' ⊢; linarith)
  rw [hc,gnorm_mul] at hb
  have hz : w = (0,0) := by
    by_contra h
    have hw : 1 ≤ gnorm w := (gnorm_pos_iff w).mpr h
    nlinarith
  have hw : gmul v P.a = gmul P.c q := by
    ext <;> [have h := congrArg Prod.fst hz; have h := congrArg Prod.snd hz] <;>
      (simp only [w,gsub] at h; omega)
  rw [hz,zero_gmul] at hc
  have hvd : gmul P.c u = gneg (gmul v d) := by
    ext <;> [have h := congrArg Prod.fst hc; have h := congrArg Prod.snd hc] <;>
      (simp only [gadd,gneg] at h ⊢; omega)
  have hh := congrArg gnorm hvd
  rw [gnorm_neg,gnorm_mul,gnorm_mul,hu',mul_one] at hh
  obtain ⟨t,ht⟩ := numerator_dvd P v q hw
  have ht' := congrArg gnorm ht
  rw [gnorm_mul] at ht'
  have ht'' : 1 ≤ gnorm t := by
    by_contra h
    rw [show gnorm t = 0 by have := gnorm_nonneg t; omega,zero_mul] at ht'
    omega
  have hv' : gnorm P.c ≤ gnorm v := by nlinarith
  have hd' : gnorm d = 1 := by nlinarith [hv.1]
  rw [hd',mul_one] at hl
  omega

/-- Beyond norm 196 the short-product condition excludes every collision
with a unit or one of the two norm-four inverses. -/
theorem list_auto (M P : SL2Zi) (hN : 196 < gnorm M.c)
    (hl : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) : ¬ InS5 M.a M.c := by
  have unit (u : GInt) (h : gnorm u = 1) : ¬ GCong M.c M.a u := by
    have hh := cross_exclude M P hN hl hu u (1,0) h (by decide)
    rw [one_gmul] at hh
    exact hh
  rintro (h | h | h | h | h)
  · exact unit _ (by decide) h
  · exact unit _ (by decide) h
  · exact unit _ (by decide) h
  · exact cross_exclude M P hN hl hu _ _ (by decide) (by decide) h
  · exact cross_exclude M P hN hl hu _ _ (by decide) (by decide) h

/-- Conjugation preserves both the base candidate and every short split. -/
theorem list_conj_le (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    listMax (gconj c) ≤ listMax c := by
  have hc' : IsPrimary (gconj c) := by
    unfold IsPrimary at hc ⊢
    rw [idx8_gconj, hc]
    rfl
  apply (list_le_iff _ hc' (by rwa [gnorm_conj]) _).mpr
  constructor
  · have hb : dirBase (gconj c) = dirBase c := by
      simp only [dirBase,eps4,gconj,abs_neg]
      split_ifs <;> omega
    rw [hb]
    exact list_base_le c hc hN
  rintro M ⟨ha,he,ho,P,hl,hu⟩
  have hm := dir_conj_symbol M ha (he.symm ▸ hc')
  have he' : (conjMat M).c = c := by
    change gconj M.c = c
    rw [he]
    simp [gconj]
  have ho' : ¬ InS5 (conjMat M).a c := by
    rw [← he']
    exact hm.2.2.2 (by rwa [he])
  have ht : listLift c (conjMat M) := by
    refine ⟨hm.1,he',ho',conjMat P,?_⟩
    have hi : (conjMat P).inv = conjMat P.inv := by
      ext <;> simp [conjMat,SL2Zi.inv,gneg,gconj]
    rw [hi,← conjMat_mul]
    change 5 ≤ gnorm (gconj P.c) * gnorm (gconj (P.inv * M).c) ∧
      gnorm (gconj P.c) * gnorm (gconj (P.inv * M).c) ≤ 37
    rw [gnorm_conj,gnorm_conj]
    exact ⟨hl,hu⟩
  have h := list_lift_le c hc hN _ ht
  rwa [hm.2.2.1, Int.cast_neg, abs_neg] at h

end Paper20
