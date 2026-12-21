import Paper20.SharpFive

/-!
Sharpness of the radial estimate. Along the line r+2s = −1 the direct
class 1+2i survives even when the conjugate prime divides the modulus.
The difference of two squares gives an exact error term for the limit.
-/

namespace Paper20
open Paper7

-- A vector of squared length at most twenty cannot be congruent
-- to a unit modulo c unless they are equal, once N(c) exceeds 42.
private lemma radial_separate (c x u : GInt) (hc : 42 < gnorm c)
    (hx : 1 < gnorm x) (hb : gnorm x ≤ 20) (hu : gnorm u = 1) :
    ¬ GDiv c (gsub x u) := by
  rintro ⟨q,hq⟩
  have hn : gsub x u ≠ (0,0) := by
    intro he
    have hxu : x = u := Prod.ext (sub_eq_zero.mp (congrArg Prod.fst he))
      (sub_eq_zero.mp (congrArg Prod.snd he))
    rw [hxu,hu] at hx; omega
  have ht : gnorm (gsub x u) ≤ 42 := by
    simp only [gnorm, gsub] at hb hu ⊢
    nlinarith [sq_nonneg (x.1+u.1), sq_nonneg (x.2+u.2)]
  have hp := (gnorm_pos_iff _).mpr hn
  rw [hq, gnorm_mul] at hp ht
  have hq1 : 1 ≤ gnorm q := by
    have := gnorm_nonneg q
    by_contra h
    rw [show gnorm q = 0 by omega, zero_mul] at hp; omega
  nlinarith

private lemma radial_outside (c a : GInt) (hc : 42 < gnorm c)
    (hk : GCong c a (1,2)) : ¬ InTwelve a c := by
  obtain ⟨q,hq⟩ := hk
  have hdir (u : GInt) (hu : gnorm u = 1) : ¬ GCong c a u := by
    rintro ⟨p,hp⟩
    apply radial_separate c (1,2) u hc (by decide) (by decide) hu
    refine ⟨gsub p q, ?_⟩
    rw [gmul_comm, gmul_sub, gmul_comm c p, gmul_comm c q, ← hp, ← hq]
    ext <;> simp [gsub]
  have hinv (n : GInt) (hn : gnorm n = 2 ∨ gnorm n = 4) : ¬ GInvCong c a n := by
    rintro ⟨p,hp⟩
    have hx : 1 < gnorm (gmul n (1,2)) ∧ gnorm (gmul n (1,2)) ≤ 20 := by
      rw [gnorm_mul, show gnorm (1,2) = 5 from rfl]; omega
    apply radial_separate c _ (1,0) hc hx.1 hx.2 rfl
    refine ⟨gsub p (gmul n q), ?_⟩
    rw [gmul_comm (gsub p (gmul n q)) c, gmul_sub, gmul_comm c p, gmul_comm c (gmul n q),
      gmul_assoc, ← hp, ← hq]
    ext <;> (simp only [gsub, gmul]; ring)
  rintro ((h | h | h | h | h) | h | ⟨n,hn,h⟩)
  · exact hdir _ rfl h
  · exact hdir _ rfl h
  · exact hdir _ rfl h
  · exact hinv _ (.inr rfl) h
  · exact hinv _ (.inr rfl) h
  · exact hdir _ rfl h
  · exact hinv n hn h

/-- An unbounded family outside the twelve classes, with the signed
symbol specified exactly for each parameter. -/
theorem dir_radial_family (t : ℤ) (ht : 1 ≤ t) :
    let c : GInt := (-5-8*t, 2+4*t)
    IsPrimary c ∧ gnorm c = 80*t^2+96*t+29 ∧
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a (1,2) ∧
      ¬ InTwelve M.a c ∧ KPlusMat M = -2-2*t := by
  let c : GInt := (-5-8*t, 2+4*t)
  have hc : IsPrimary c := by
    have hr : c.1 % 4 = 3 := by simp only [c]; omega
    have hs : c.2 % 4 = 2 := by simp only [c]; omega
    unfold IsPrimary
    rw [idx8_eq_mod4, show mod4Fin c.1 = 3 by apply Fin.ext; unfold mod4Fin; simp only [hr]; rfl,
      show mod4Fin c.2 = 2 by apply Fin.ext; unfold mod4Fin; simp only [hs]; rfl]
    rfl
  have hn : gnorm c = 80*t^2+96*t+29 := by simp only [c, gnorm]; ring
  have hd : ¬ GDiv (1,2) c := by
    rintro ⟨q,hq⟩
    have hx := congrArg Prod.fst hq
    have hy := congrArg Prod.snd hq
    simp only [c, gmul] at hx hy; omega
  obtain ⟨M,ha,hc',hk,hk'⟩ := dir_peak_lift_of_not_dvd c hc hd false
  change GCong c M.a (1,2) at hk
  refine ⟨hc, hn, M, ha, hc', hk, radial_outside c M.a (by nlinarith) hk, ?_⟩
  have hmod : (c.1+2*c.2)%5 = 4 := by simp only [c]; omega
  simp only [dirValue, hmod, c, Bool.false_eq_true, ite_false, ite_true] at hk'
  omega

open Filter Topology

/-- The gap to the homogeneous bound tends to four fifths. -/
theorem dir_radial_limit :
    Tendsto (fun t : ℕ => 2 + 2*(t : ℝ) -
        Real.sqrt (80*(t : ℝ)^2 + 96*t + 29) / (2 * Real.sqrt 5))
      atTop (𝓝 (4/5)) := by
  let A (t : ℕ) : ℝ := 6/5 + 2*t
  let B (t : ℕ) : ℝ := Real.sqrt (80*(t : ℝ)^2 + 96*t + 29) / (2 * Real.sqrt 5)
  have h : Tendsto (fun t => A t + B t) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro t
    have hb : 0 ≤ B t := by unfold B; positivity
    unfold A; linarith
  have hl : Tendsto (fun t => 4/5 - (1/100)/(A t + B t)) atTop (𝓝 (4/5)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (4/5 : ℝ))).sub (h.const_div_atTop (1/100))
  apply hl.congr'
  filter_upwards with t
  have hs : (B t)^2 - (A t)^2 = 1/100 := by
    unfold A B
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hp : 0 < A t + B t := by unfold A B; positivity
  have he : (1/100) / (A t + B t) = B t - A t := by
    apply (div_eq_iff hp.ne').mpr; linarith
  change 4/5 - (1/100)/(A t + B t) = 2 + 2*(t : ℝ) - B t
  rw [he]; unfold A; ring

end Paper20
