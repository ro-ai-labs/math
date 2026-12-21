import Paper20.ExactAffineOutside

/-!
The finite affine presentation uses one common denominator 4q, where
q is divisible by 1 through 37. For a split M = P Q, write w = P.c Q.c.
Moving c by w t, with t a multiple of 2+2i, amounts to inserting T(t)
between the factors. Both factors' lower entries and the state before Q
are unchanged. Thus the change of the symbol is exactly linear.
-/

namespace Paper20
open Paper7 Set

private abbrev Coeff := ℤ × ℤ × ℤ

private def span37 (q : ℤ) := ∀ n : ℤ, 1 ≤ n → n ≤ 37 → n ∣ q

private def score (q : ℤ) (c w : GInt) (g : SL2Mod8) (k : ℤ) : Coeff :=
  let v := gmul w (L1Val4 g,LiVal4 g)
  let A := q/gnorm w * v.1
  let B := q/gnorm w * v.2
  (A,B,4*q*k-A*c.1-B*c.2)

private lemma score_step (q : ℤ) (c w t : GInt) (g : SL2Mod8) (k k' : ℤ)
    (hd : gnorm w ∣ q) (hk : 4*k' = 4*k + (t.1*L1Val4 g + t.2*LiVal4 g)) :
    score q (gadd c (gmul w t)) w g k' = score q c w g k := by
  have he := Int.ediv_mul_cancel hd
  simp only [score, gmul, gadd, Prod.mk.injEq, true_and]
  generalize q / gnorm w = b at he ⊢
  simp only [gnorm] at he
  linear_combination q*hk - (t.1*L1Val4 g+t.2*LiVal4 g)*he

private lemma shift_step (M P : SL2Zi) (t : GInt) (ht : idx8 t = 0)
    (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    ∃ B : SL2Zi, IsPrimary B.a ∧ B.c = gadd M.c (gmul (gmul P.c (P.inv * M).c) t) ∧
      (P.inv * B).c = (P.inv * M).c ∧
      4*KPlusMat B = 4*KPlusMat M + (t.1*L1Val4 (mod8 P) + t.2*LiVal4 (mod8 P)) := by
  let Q := P.inv * M
  let B := P * (SL2Zi.T t * Q)
  have he : P * Q = M := by
    rw [show Q = P.inv * M by rfl,← SL2Zi.mul_assoc', SL2Zi.mul_inv_self,SL2Zi.one_mul']
  have hb : (P.inv * B).c = Q.c := by
    unfold B
    rw [← SL2Zi.mul_assoc', SL2Zi.inv_mul_self, SL2Zi.one_mul']
    ext <;> simp [SL2Zi.mul_def,SL2Zi.mul,SL2Zi.T,gadd,gmul]
  have hc' : B.c = gadd M.c (gmul (gmul P.c Q.c) t) := by
    rw [← he]
    ext <;> (simp only [B,SL2Zi.mul_def,SL2Zi.mul,SL2Zi.T,gmul,gadd]; ring)
  have h8 : mod8 (SL2Zi.T t) = SL2Mod8.one := by
    rw [mod8_T,ht]
    rfl
  have hm : mod8 B = mod8 M := by
    unfold B
    rw [mod8_mul,mod8_mul,h8,SL2Mod8.one_mul,← mod8_mul,he]
  have ha' : IsPrimary B.a := (congrArg SL2Mod8.a hm).trans ha
  have hd : IsPrimary B.c := (congrArg SL2Mod8.c hm).trans hc
  refine ⟨B,ha',hc',hb,?_⟩
  rw [← W4g_one_eq_four_KPlus _ ha' hd, ← W4g_one_eq_four_KPlus _ ha hc]
  unfold B
  rw [← he,W4g_mul,W4g_mul,W4g_T,SL2Mod8.one_mul,h8,SL2Mod8.mul_one,
    W4g_mul SL2Mod8.one P Q,SL2Mod8.one_mul]
  ring

private lemma period_step (q : ℤ) (hq : span37 q) (w r c c' : GInt)
    (hp : 5 ≤ gnorm w) (hu : gnorm w ≤ 37)
    (h : GCong (gmul (2,2) (q,0)) c r) (h' : GCong (gmul (2,2) (q,0)) c' r) :
    ∃ t : GInt, idx8 t = 0 ∧ c' = gadd c (gmul w t) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨z',hz'⟩ := h'
  obtain ⟨d,hd⟩ := hq (gnorm w) (by omega) hu
  let y := gmul (2,2) (gmul (d,0) (gsub z' z))
  refine ⟨gmul y (gconj w),?_,?_⟩
  · have hy : idx8 y = 0 := by
      unfold y
      rw [idx8_gmul,show idx8 (2,2) = 0 by rfl]
      generalize idx8 _ = a
      revert a; decide
    rw [idx8_gmul,hy]
    generalize idx8 _ = a
    revert a; decide
  rw [gmul_comm y, ← gmul_assoc,gmul_conj_self]
  rw [hd] at hz hz'
  ext <;> [have h1 := congrArg Prod.fst hz; have h1 := congrArg Prod.snd hz] <;>
    [have h2 := congrArg Prod.fst hz'; have h2 := congrArg Prod.snd hz'] <;>
      (simp only [y,gsub,gadd,gmul] at h1 h2 ⊢; linarith)

private lemma period_eps (q : ℤ) (hq : span37 q) (r c : GInt)
    (h : GCong (gmul (2,2) (q,0)) c r) : eps4 c = eps4 r := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨d,hd⟩ := hq 4 (by norm_num) (by norm_num)
  have he := congrArg Prod.snd hz
  have hm : 4 ∣ c.2 - r.2 := by
    rw [hd] at he
    simp only [gsub,gmul] at he
    exact ⟨2*d*(z.1+z.2),by linarith⟩
  unfold eps4
  split_ifs <;> omega

private def data (q : ℤ) (c : GInt) : Set Coeff :=
  {v | ∃ M P : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
    5 ≤ gnorm P.c * gnorm (P.inv * M).c ∧ gnorm P.c * gnorm (P.inv * M).c ≤ 37 ∧
    v = score q c (gmul P.c (P.inv * M).c) (mod8 P) (KPlusMat M)}

private lemma data_subset (q : ℤ) (hq : span37 q) (r c c' : GInt)
    (hc : IsPrimary c) (hn : 196 < gnorm c')
    (h : GCong (gmul (2,2) (q,0)) c r) (h' : GCong (gmul (2,2) (q,0)) c' r) :
    data q c ⊆ data q c' := by
  rintro v ⟨M,P,ha,he,_,hl,hu,rfl⟩
  let w := gmul P.c (P.inv * M).c
  have hw : 5 ≤ gnorm w := by unfold w; rwa [gnorm_mul]
  have hw' : gnorm w ≤ 37 := by unfold w; rwa [gnorm_mul]
  obtain ⟨t,ht,ht'⟩ := period_step q hq w r c c' hw hw' h h'
  obtain ⟨B,hA,hB,hQ,hK⟩ := shift_step M P t ht ha (he.symm ▸ hc)
  rw [he] at hB
  have he' : B.c = c' := hB.trans ht'.symm
  have ho : ¬ InS5 B.a c' := by
    rw [← he']
    apply list_auto B P (by rwa [he']) <;> rwa [hQ]
  refine ⟨B,P,hA,he',ho,by rwa [hQ],by rwa [hQ],?_⟩
  rw [hQ,ht']
  exact (score_step q c w t (mod8 P) _ _ (hq _ (by omega) hw') hK).symm

-- At a fixed modulus a row is determined by the product w, a state
-- from the table of 384, and an integer symbol bounded by MVal c.
private lemma data_finite (q : ℤ) (c : GInt) (hc : IsPrimary c) (hn : 5 ≤ gnorm c) :
    (data q c).Finite := by
  have hb : {w : GInt | gnorm w ≤ 37}.Finite := by
    refine ((finite_Icc (-6:ℤ) 6).prod (finite_Icc (-6:ℤ) 6)).subset ?_
    intro z h
    change z.1*z.1+z.2*z.2 ≤ 37 at h
    change (-6 ≤ z.1 ∧ z.1 ≤ 6) ∧ -6 ≤ z.2 ∧ z.2 ≤ 6
    constructor <;> constructor <;> nlinarith
  have hg : (Set.univ : Set SL2Mod8).Finite := by
    exact allSL2Mod8.toFinset.finite_toSet.subset
      (fun x _ => List.mem_toFinset.mpr (mem_allSL2Mod8 x))
  have hk := finite_Icc (-MVal c) (MVal c)
  refine ((hb.prod (hg.prod hk)).image
    (fun z => score q c z.1 z.2.1 z.2.2)).subset ?_
  rintro v ⟨M,P,ha,he,_,_,hu,rfl⟩
  refine ⟨(gmul P.c (P.inv * M).c,mod8 P,KPlusMat M),⟨?_,mem_univ _,?_⟩,rfl⟩
  · change gnorm (gmul P.c (P.inv * M).c) ≤ 37
    rwa [gnorm_mul]
  · subst c
    exact abs_le.mp (sharp_maximum M ha hc hn)

private def family (q : ℤ) (c : GInt) : Set Coeff :=
  insert (0,q,2*q*eps4 c) (insert (0,-q,2*q*eps4 c)
    (data q c ∪ (fun v => -v) '' data q c))

private lemma family_finite (q : ℤ) (c : GInt) (hc : IsPrimary c) (hn : 5 ≤ gnorm c) :
    (family q c).Finite := by
  have hd := data_finite q c hc hn
  exact ((hd.union (hd.image _)).insert _).insert _

private lemma family_eq (q : ℤ) (hq : span37 q) (r c c' : GInt)
    (hc : IsPrimary c) (hn : 196 < gnorm c) (hc' : IsPrimary c') (hn' : 196 < gnorm c')
    (h : GCong (gmul (2,2) (q,0)) c r) (h' : GCong (gmul (2,2) (q,0)) c' r) :
    family q c = family q c' := by
  have hd := Set.Subset.antisymm (data_subset q hq r c c' hc hn' h h')
    (data_subset q hq r c' c hc' hn h' h)
  rw [family,family,hd,period_eps q hq r c h,period_eps q hq r c' h']

private noncomputable def evalRow (q : ℤ) (c : GInt) (v : Coeff) : ℝ :=
  ((v.1*c.1+v.2.1*c.2+v.2.2 : ℤ) : ℝ)/(4*q)

private lemma eval_score (q : ℤ) (hq : 0 < q) (c w : GInt) (g : SL2Mod8) (k : ℤ) :
    evalRow q c (score q c w g k) = k := by
  unfold score evalRow
  dsimp only
  rw [show ∀ a b : ℤ, a+b+(4*q*k-a-b) = 4*q*k by intros; ring]
  push_cast
  field_simp

private lemma eval_negative (q : ℤ) (c : GInt) (v : Coeff) :
    evalRow q c (-v) = -evalRow q c v := by
  simp [evalRow]
  ring

private lemma eval_base (q : ℤ) (hq : 0 < q) (c : GInt) :
    max (evalRow q c (0,q,2*q*eps4 c)) (evalRow q c (0,-q,2*q*eps4 c)) =
      (dirBase c:ℝ)/20 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  unfold evalRow dirBase
  dsimp only
  push_cast
  rw [max_div_div_right (by positivity)]
  by_cases hc : 0 ≤ (c.2:ℝ)
  · rw [max_eq_left (by nlinarith),abs_of_nonneg hc]
    field_simp
    ring
  · rw [max_eq_right (by nlinarith),abs_of_neg (lt_of_not_ge hc)]
    field_simp
    ring

private lemma eval_bound (q : ℤ) (hq : 0 < q) (c : GInt)
    (hc : IsPrimary c) (hn : 5 < gnorm c) (t : ℝ) :
    listMax c ≤ t ↔ ∀ v ∈ family q c, evalRow q c v ≤ t := by
  rw [list_le_iff c hc hn, ← eval_base q hq c, max_le_iff]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,hM⟩ v hv
    have hh (z : Coeff) (hz : z ∈ data q c) : |evalRow q c z| ≤ t := by
      obtain ⟨M,P,ha,he,ho,hl,hu,rfl⟩ := hz
      rw [eval_score _ hq]
      exact hM M ⟨ha,he,ho,P,hl,hu⟩
    rcases hv with rfl | rfl | hv | ⟨z,hz,rfl⟩
    · exact h₁
    · exact h₂
    · exact (le_abs_self _).trans (hh _ hv)
    · rw [eval_negative]; exact (neg_le_abs _).trans (hh z hz)
  intro h
  refine ⟨⟨h _ (mem_insert _ _),h _ (mem_insert_of_mem _ (mem_insert _ _))⟩,?_⟩
  rintro M ⟨ha,he,ho,P,hl,hu⟩
  let v := score q c (gmul P.c (P.inv * M).c) (mod8 P) (KPlusMat M)
  have hv : v ∈ data q c := ⟨M,P,ha,he,ho,hl,hu,rfl⟩
  have h₁ := h v (mem_insert_of_mem _ (mem_insert_of_mem _ (Or.inl hv)))
  have h₂ := h (-v) (mem_insert_of_mem _ (mem_insert_of_mem _ (Or.inr ⟨v,hv,rfl⟩)))
  rw [eval_negative] at h₂
  rw [← eval_score q hq c (gmul P.c (P.inv * M).c) (mod8 P)]
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

private lemma eval_max (q : ℤ) (hq : 0 < q) (c : GInt)
    (hc : IsPrimary c) (hn : 5 < gnorm c) :
    IsGreatest ((evalRow q c) '' family q c) (listMax c) := by
  classical
  have hf := family_finite q c hc hn.le
  have h : (family q c).Nonempty := ⟨_,mem_insert _ _⟩
  obtain ⟨v,hv,hv'⟩ := hf.toFinset.exists_max_image (evalRow q c)
    (by simpa only [Finite.toFinset_nonempty] using h)
  have he := (eval_bound q hq c hc hn _).mpr
    (fun z hz => hv' z (hf.mem_toFinset.mpr hz))
  have hl := (eval_bound q hq c hc hn _).mp le_rfl
  refine ⟨⟨v,hf.mem_toFinset.mp hv,le_antisymm (hl _ (hf.mem_toFinset.mp hv)) he⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hl _ hz

private lemma affine_period (q : ℤ) (hp : 0 < q) (hq : span37 q) (r : GInt) :
    ∃ S : Set Coeff, S.Finite ∧ S.Nonempty ∧
      ∀ c : GInt, IsPrimary c → 196 < gnorm c → GCong (gmul (2,2) (q,0)) c r →
        IsGreatest ((evalRow q c) '' S) (listMax c) := by
  by_cases h : ∃ c : GInt, IsPrimary c ∧ 196 < gnorm c ∧ GCong (gmul (2,2) (q,0)) c r
  · obtain ⟨c,hc,hn,hr⟩ := h
    refine ⟨family q c, family_finite q c hc (by omega), ⟨_,mem_insert _ _⟩, ?_⟩
    intro d hd hm hs
    rw [family_eq q hq r c d hc hn hd hm hr hs]
    exact eval_max q hp d hd (by omega)
  exact ⟨{(0,0,0)},finite_singleton _,singleton_nonempty _,fun c hc hn hr =>
    False.elim (h ⟨c,hc,hn,hr⟩)⟩

/-- On each residue class the finite list has a fixed collection of signed
affine forms with integer coefficients and common denominator 4 lcm(1,…,37).
The identity for the list itself does not require divisibility by five. -/
theorem list_affine (r : GInt) :
    let q : ℤ := ((Finset.range 37).lcm (fun i => i+1) : ℕ)
    ∃ S : Set (ℤ × ℤ × ℤ), S.Finite ∧ S.Nonempty ∧
      ∀ c : GInt, IsPrimary c → 196 < gnorm c → GCong (gmul (2,2) (q,0)) c r →
        IsGreatest ((fun v : ℤ × ℤ × ℤ =>
          ((v.1*c.1+v.2.1*c.2+v.2.2 : ℤ) : ℝ)/(4*q)) '' S) (listMax c) := by
  let m := (Finset.range 37).lcm (fun i => i+1)
  have he : m ≠ 0 := Finset.lcm_ne_zero_iff.mpr (by intro i _; omega)
  have hp : (0:ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero he
  apply affine_period m hp _ r
  intro n hl hu
  have hd : (n-1).toNat + 1 ∣ m :=
    Finset.dvd_lcm (f := fun i : ℕ => i+1)
      (Finset.mem_range.mpr (show (n-1).toNat < 37 by omega))
  rwa [← show (((n-1).toNat + 1 : ℕ):ℤ) = n by omega, Int.natCast_dvd_natCast]

end Paper20
