import Paper20.ExactAffineOutside

/-! The double split at 1+2i for a general multiple of five. -/
namespace Paper20
open Paper7


private lemma outside (t u b : ℤ) (ht : 196 < gnorm (5*t,5*u)) (hb : b = 2 ∨ b = -2) :
    ¬ InS5 (b*(t+2*u)-1,b*(u-2*t)) (5*t,5*u) := by
  have sep (v w : GInt) (hw : gnorm (gadd v w) ≤ 5)
      (hv : (b*v.1+2*b*v.2)%5 ≠ 0) :
      ¬ GDiv (5*t,5*u) (gsub (gmul v (b*(t+2*u)-1,b*(u-2*t))) w) := by
    rintro ⟨q,hq⟩
    let d := gsub (gmul v (b,-2*b)) (gmul (5,0) q)
    have hd : d ≠ (0,0) := by
      intro h
      have := congrArg Prod.fst h
      simp only [d,gmul,gsub] at this
      apply hv
      apply Int.emod_eq_zero_of_dvd
      exact ⟨q.1, by linarith⟩
    have hh : gadd v w = gmul d (t,u) := by
      ext <;> [have he := congrArg Prod.fst hq; have he := congrArg Prod.snd hq] <;>
        (simp only [d,gmul,gsub,gadd] at he ⊢; linarith)
    rw [hh,gnorm_mul] at hw
    have h : 7 < gnorm (t,u) := by simp only [gnorm] at ht ⊢; linarith
    have hh' : 1 ≤ gnorm d := (gnorm_pos_iff _).mpr hd
    nlinarith
  have hu (w : GInt) (hw : gnorm (gadd (1,0) w) ≤ 5) :
      ¬ GCong (5*t,5*u) (b*(t+2*u)-1,b*(u-2*t)) w := by
    have h := sep (1,0) w hw (by dsimp; omega)
    rw [one_gmul] at h
    exact h
  rintro (h | h | h | h | h)
  · exact hu _ (by decide) h
  · exact hu _ (by decide) h
  · exact hu _ (by decide) h
  · exact sep (0,2) (1,0) (by decide) (by dsimp; omega) h
  · exact sep (0,-2) (1,0) (by decide) (by dsimp; omega) h

private lemma product_five_columns (t u : ℤ) (hc : IsPrimary (5*t,5*u))
    (ht : 196 < gnorm (5*t,5*u)) :
    ∃ M P : SL2Zi, IsPrimary M.a ∧ M.c = (5*t,5*u) ∧ ¬ InS5 M.a (5*t,5*u) ∧
      P.c = (1,2) ∧ (P.inv * M).c = (1,2) ∧
      L1Val4 (mod8 P) = 0 ∧ LiVal4 (mod8 P) = 2 := by
  obtain ⟨e,he,hz⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ((t+2*u-e) + 2*(u-2*t-e))%5 ≠ 0 := by
    by_cases h : ((t+2*u-1)+2*(u-2*t-1))%5 = 0
    · exact ⟨-1, .inr rfl, by omega⟩
    · exact ⟨1, .inl rfl, h⟩
  let P : SL2Zi := ⟨(2*e,0), (1,0), (1,2), (e,e), by rcases he with rfl | rfl <;> decide⟩
  obtain ⟨Q,hqa,hqc⟩ := complete_five (t+2*u-e,u-2*t-e) hz
  have ha : (P * Q).a = (2*e*(t+2*u)-1,2*e*(u-2*t)) := by
    have he2 : e^2 = 1 := by rcases he with rfl | rfl <;> decide
    ext <;> simp only [P, SL2Zi.mul_def, SL2Zi.mul, hqa, hqc, gadd, gmul] <;> linarith
  refine ⟨P * Q, P, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [ha]
    obtain ⟨hr,hs⟩ := primary_coords _ hc
    dsimp only at hr hs
    have hx : (2*e*(t+2*u)-1)%4 = 1 := by rcases he with rfl | rfl <;> omega
    have hy : (2*e*(u-2*t))%4 = 0 := by rcases he with rfl | rfl <;> omega
    unfold IsPrimary
    rw [idx8_eq_mod4]
    dsimp only
    rw [show mod4Fin (2*e*(t+2*u)-1) = 1 by apply Fin.ext; unfold mod4Fin; simp only [hx]; rfl,
      show mod4Fin (2*e*(u-2*t)) = 0 by apply Fin.ext; unfold mod4Fin; simp only [hy]; rfl]
    rfl
  · ext <;> simp only [P, SL2Zi.mul_def, SL2Zi.mul, hqa, hqc, gadd, gmul] <;> ring
  · rw [ha]; exact outside t u (2*e) ht (by omega)
  · rw [← SL2Zi.mul_assoc', SL2Zi.inv_mul_self, SL2Zi.one_mul', hqc]
  · simp only [L1Val4, LiVal4, mod8, P]
    rcases he with rfl | rfl <;> decide


private lemma plus (r s : ℤ) (hc : IsPrimary (r,s)) (hr : 5 ∣ r) (hs : 5 ∣ s)
    (hN : 196 < gnorm (r,s)) :
    |4*(r:ℝ)+3*s|/50 ≤ listMax (r,s) + 12/5 := by
  obtain ⟨M,P,ha,hc',ho,hp,hq,h1,hi⟩ : ∃ M P : SL2Zi, IsPrimary M.a ∧ M.c = (r,s) ∧
      ¬ InS5 M.a (r,s) ∧ P.c = (1,2) ∧ (P.inv * M).c = (1,2) ∧
      L1Val4 (mod8 P) = 0 ∧ LiVal4 (mod8 P) = 2 := by
    obtain ⟨t,rfl⟩ := hr
    obtain ⟨u,rfl⟩ := hs
    exact product_five_columns t u hc hN
  have hm := list_lift_le _ hc (by omega) M ⟨ha,hc',ho,P,by rw [hp,hq]; decide,
    by rw [hp,hq]; decide⟩
  have hn : P.c ≠ (0,0) := by rw [hp]; decide
  have hd : (P.inv * M).c ≠ (0,0) := by rw [hq]; decide
  have hs := KPlus_splitting_identity M P ha (hc'.symm ▸ hc) hn hd
  have hL : L4 (mod8 P) (gmul M.c (gconj (gmul P.c (P.inv * M).c))) = -8*r-6*s := by
    simp only [L4, h1, hi, hc', hp, hq, gmul, gconj]; ring
  have hf := abs_FReal_bound_N5 SL2Mod8.one P (by rw [hp]; rfl)
  have hg := abs_FReal_bound_N5 (mod8 P) (P.inv * M) (by rw [hq]; rfl)
  rw [hL, hp, hq, show gnorm (1,2) = 5 from rfl] at hs
  push_cast at hs
  have hb := abs_le.mp hf
  have hb' := abs_le.mp hg
  have hk := le_abs_self (KPlusMat M : ℝ)
  have hk' := neg_le_abs (KPlusMat M : ℝ)

  rw [div_le_iff₀ (by norm_num : (0:ℝ)<50), abs_le]
  constructor <;> linarith

private lemma primary_bar (a : GInt) (ha : IsPrimary a) : IsPrimary (gconj a) := by
  unfold IsPrimary at *
  rw [idx8_gconj, ha]
  rfl

private lemma outside_bar (a c : GInt) (ha : ¬ InS5 a (gconj c)) :
    ¬ InS5 (gconj a) c := by
  have bar (z v : GInt) (hz : z = gconj v) (hd : GDiv c z) : GDiv (gconj c) v := by
    obtain ⟨q,hq⟩ := hd
    refine ⟨gconj q, ?_⟩
    rw [hz] at hq
    ext <;> [have he := congrArg Prod.fst hq; have he := congrArg Prod.snd hq] <;>
      (simp only [gconj,gmul] at he ⊢; linarith)
  intro h
  apply ha
  rcases h with h | h | h | h | h
  · left; apply bar _ _ _ h
    ext <;> simp [gsub,gconj]
  · right; right; left; apply bar _ _ _ h
    ext <;> simp [gsub,gconj]; ring
  · right; left; apply bar _ _ _ h
    ext <;> simp [gsub,gconj]; ring
  · right; right; right; right; apply bar _ _ _ h
    ext <;> simp [gsub,gconj,gmul]
  · right; right; right; left; apply bar _ _ _ h
    ext <;> simp [gsub,gconj,gmul]

theorem disk_conj_le (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    diskMax (gconj c) ≤ diskMax c := by
  apply (disk_le_iff _ (primary_bar c hc) (by rwa [gnorm_conj]) _).mpr
  intro M ha he ho
  have hc' : IsPrimary M.c := he.symm ▸ primary_bar c hc
  have he' : (conjMat M).c = c := by
    change gconj M.c = c
    rw [he]
    simp [gconj]
  have hk : KPlusMat (conjMat M) = -KPlusMat M := by
    have hh := W4g_conj SL2Mod8.one M
    rw [show SL2Mod8.one.conjMat8 = SL2Mod8.one from rfl,
      W4g_one_eq_four_KPlus (conjMat M) (primary_bar M.a ha) (primary_bar M.c hc'),
      W4g_one_eq_four_KPlus _ ha hc'] at hh
    omega
  have hm := disk_lift_le c hc hN (conjMat M) (primary_bar _ ha) he' (outside_bar _ _ ho)
  rwa [hk, Int.cast_neg, abs_neg] at hm

theorem list_five (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hs : 5 ∣ c.2)
    (hN : 196 < gnorm c) :
    (4*|(c.1:ℝ)|+3*|(c.2:ℝ)|)/50 ≤ listMax c + 12/5 := by
  have hp := plus c.1 c.2 hc hr hs hN
  have hm := plus c.1 (-c.2) (primary_bar _ hc) hr (dvd_neg.mpr hs)
    (show 196 < gnorm (gconj c) by rwa [gnorm_conj])
  have hh := list_conj_le c hc (by omega)
  change listMax (c.1,-c.2) ≤ _ at hh
  rw [Prod.mk.eta] at hp
  rw [Int.cast_neg] at hm
  have h1 := le_abs_self (4*(c.1:ℝ)+3*c.2)
  have h2 := neg_le_abs (4*(c.1:ℝ)+3*c.2)
  have h3 := le_abs_self (4*(c.1:ℝ)+3*(-(c.2:ℝ)))
  have h4 := neg_le_abs (4*(c.1:ℝ)+3*(-(c.2:ℝ)))
  rw [abs_eq_max_neg,abs_eq_max_neg, max_def, max_def]
  split_ifs <;> linarith

theorem angular_five (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hs : 5 ∣ c.2)
    (hN : 196 < gnorm c) :
    (4*|(c.1:ℝ)|+3*|(c.2:ℝ)|)/50 ≤ diskMax c + 3/4*(1+Real.sqrt 37) := by
  have h37 : 6 ≤ Real.sqrt 37 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith [list_five c hc hr hs hN, list_le_disk c hc (by omega)]

end Paper20
