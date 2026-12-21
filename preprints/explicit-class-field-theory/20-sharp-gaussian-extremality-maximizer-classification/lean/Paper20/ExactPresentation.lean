import Paper20.ExactList

/-!
The matrix formulation and the explicit short list agree. Reducing the
first numerator m modulo (2+2i)n uses the same left translation on P
and M. This preserves the second factor and the symbol. -/

namespace Paper20
open Paper7 Set

private lemma split_eq (M P : SL2Zi) :
    gmul P.c M.a = gsub (gmul P.a M.c) (P.inv * M).c := by
  ext <;> (simp only [SL2Zi.mul_def,SL2Zi.mul,SL2Zi.inv,gadd,gsub,gmul,gneg]; ring)

/-- The short-list condition with the two primitive columns expressed
by the determinant of M and the Bézout identity for (m,n). -/
theorem list_lift_iff (c : GInt) (M : SL2Zi) :
    listLift c M ↔ IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      ∃ m n d : GInt, 5 ≤ gnorm (gmul n d) ∧ gnorm (gmul n d) ≤ 37 ∧
        (∃ x y : GInt, gsub (gmul m y) (gmul x n) = (1,0)) ∧
        gmul n M.a = gsub (gmul m c) d := by
  constructor
  · rintro ⟨ha,rfl,ho,P,hl,hu⟩
    exact ⟨ha,rfl,ho,P.a,P.c,(P.inv * M).c,by rwa [gnorm_mul],by rwa [gnorm_mul],
      ⟨P.b,P.d,P.det_eq⟩,split_eq M P⟩
  rintro ⟨ha,rfl,ho,m,n,d,hl,hu,⟨x,y,h⟩,he⟩
  let P : SL2Zi := ⟨m,x,n,y,h⟩
  have hh : (P.inv * M).c = d := by
    have hu' := split_eq M P
    change gmul n M.a = gsub (gmul m M.c) (P.inv * M).c at hu'
    rw [he] at hu'
    ext <;> [have hv := congrArg Prod.fst hu'; have hv := congrArg Prod.snd hu'] <;>
      (simp only [gsub] at hv; omega)
  refine ⟨ha,rfl,ho,P,?_⟩
  rw [hh,← gnorm_mul]
  exact ⟨hl,hu⟩

private lemma excluded_of_congr {a b c : GInt} (h : GCong c a b) :
    InS5 b c → InS5 a c := by
  obtain ⟨q,hq⟩ := h
  have direct (u : GInt) : GCong c b u → GCong c a u := by
    rintro ⟨r,hr⟩
    refine ⟨gadd q r,?_⟩
    rw [add_gmul,← hq,← hr]
    ext <;> (simp only [gadd,gsub]; ring)
  have inverse (u : GInt) : GInvCong c b u → GInvCong c a u := by
    rintro ⟨r,hr⟩
    refine ⟨gadd (gmul u q) r,?_⟩
    rw [add_gmul,gmul_assoc,← hq,← hr]
    ext <;> (simp only [gadd,gsub,gmul]; ring)
  exact Or.imp (direct _) (Or.imp (direct _) (Or.imp (direct _)
    (Or.imp (inverse _) (inverse _))))

private lemma list_size (n d : GInt) (hl : 5 ≤ gnorm n * gnorm d)
    (hu : gnorm n * gnorm d ≤ 37) :
    1 ≤ gnorm n ∧ gnorm n ≤ 37 ∧ gnorm d ≤ 37 := by
  have hn : 1 ≤ gnorm n := by
    by_contra h
    rw [show gnorm n = 0 by have := gnorm_nonneg n; omega,zero_mul] at hl
    omega
  have hd : 1 ≤ gnorm d := by
    by_contra h
    rw [show gnorm d = 0 by have := gnorm_nonneg d; omega,mul_zero] at hl
    omega
  exact ⟨hn,by nlinarith,by nlinarith⟩

/-- A representative of m modulo (2+2i)n gives a representative of
the same numerator class with the same signed symbol. -/
theorem list_reduce (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (ho : ¬ InS5 M.a M.c) (hl : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) :
    ∃ B R : SL2Zi, listLift M.c B ∧ GCong M.c M.a B.a ∧ KPlusMat B = KPlusMat M ∧
      R.c = P.c ∧ (R.inv * B).c = (P.inv * M).c ∧
      GCong (gmul (2,2) P.c) P.a R.a ∧
      R.a = (divmodNearest P.a (gmul (2,2) P.c)).2 ∧ 2*gnorm R.a ≤ 8*gnorm R.c := by
  let L := gmul (2,2) P.c
  let q := (divmodNearest P.a L).1
  let z := gmul q (2,2)
  let T := SL2Zi.T (gneg z)
  let B := T * M
  let R := T * P
  have ht : idx8 (gneg z) = 0 := by
    rw [show gneg z = gsub (0,0) z by ext <;> simp [gneg,gsub],
      idx8_gsub,show idx8 (0,0) = 0 by rfl,show z = gmul q (2,2) by rfl,
      idx8_gmul,show idx8 (2,2) = 0 by rfl]
    generalize idx8 _ = a
    revert a; decide
  have h8 : mod8 T = SL2Mod8.one := by
    unfold T
    rw [mod8_T,ht]
    rfl
  have hB : mod8 B = mod8 M := by
    unfold B
    rw [mod8_mul,h8,SL2Mod8.one_mul]
  have hA : IsPrimary B.a := (congrArg SL2Mod8.a hB).trans ha
  have hC (A : SL2Zi) : (T*A).c = A.c := by
    ext <;> simp [T,SL2Zi.T,SL2Zi.mul_def,SL2Zi.mul,gmul,gadd]
  have hQ : R.inv * B = P.inv * M := by
    have he : B = R * (P.inv * M) := by
      unfold R B
      rw [SL2Zi.mul_assoc',← SL2Zi.mul_assoc' P,SL2Zi.mul_inv_self,SL2Zi.one_mul']
    rw [he,← SL2Zi.mul_assoc',SL2Zi.inv_mul_self,SL2Zi.one_mul']
  have hz (A : SL2Zi) : gsub A.a (T*A).a = gmul z A.c := by
    ext <;> (simp only [T,SL2Zi.T,SL2Zi.mul_def,SL2Zi.mul,gadd,gsub,gmul,gneg]; ring)
  have he : GCong M.c M.a B.a := ⟨z,hz M⟩
  have hm : gsub P.a R.a = gmul q L := by
    rw [show R = T*P from rfl,hz]
    exact gmul_assoc _ _ _
  have hr : R.a = (divmodNearest P.a L).2 := by
    have he' : gadd (gmul q L) (divmodNearest P.a L).2 = P.a := divmodNearest_spec _ _
    rw [← hm] at he'
    ext <;> [have hu' := congrArg Prod.fst he'; have hu' := congrArg Prod.snd he'] <;>
      (simp only [gadd,gsub] at hu'; omega)
  have hbc : B.c = M.c := hC M
  have hrc : R.c = P.c := hC P
  refine ⟨B,R,⟨hA,hbc,fun h => ho (excluded_of_congr he h),R,?_⟩,he,?_,hrc,
    congrArg SL2Zi.c hQ,⟨q,hm⟩,hr,?_⟩
  · rw [hrc,hQ]
    exact ⟨hl,hu⟩
  · have hh := W4g_one_eq_four_KPlus B hA (hbc.symm ▸ hc)
    unfold B T at hh
    rw [W4g_mul,W4g_T,SL2Mod8.one_mul,show mod8 (SL2Zi.T (gneg z)) = _ from h8,
        W4g_one_eq_four_KPlus M ha hc,LVal4_one_zero.1,LVal4_one_zero.2] at hh
    change KPlusMat (SL2Zi.T (gneg z) * M) = KPlusMat M
    simp only [mul_zero,add_zero,zero_add] at hh
    omega
  · have hn := (list_size _ _ hl hu).1
    have hL : gnorm L = 8*gnorm P.c := gnorm_mul _ _
    have hpos : L ≠ (0,0) := (gnorm_pos_iff L).mp (by omega)
    rw [hr,hrc,← hL]
    exact divmodNearest_norm_le _ _ hpos

/-- Even before imposing primitivity and exclusion, the normalized
short-list condition leaves only finitely many possible numerators. -/
theorem list_representatives (c : GInt) :
    {a : GInt | ∃ m n d : GInt, 5 ≤ gnorm (gmul n d) ∧ gnorm (gmul n d) ≤ 37 ∧
      2*gnorm m ≤ 8*gnorm n ∧ gmul n a = gsub (gmul m c) d}.Finite := by
  let K := 296*gnorm c + 74
  refine ((finite_Icc (-K) K).prod (finite_Icc (-K) K)).subset ?_
  rintro a ⟨m,n,d,hl,hu,hm,he⟩
  rw [gnorm_mul] at hl hu
  obtain ⟨hn,hn',hd⟩ := list_size _ _ hl hu
  have hh : gnorm (gsub (gmul m c) d) ≤ 2*(gnorm (gmul m c) + gnorm d) := by
    have := gnorm_nonneg (gadd (gmul m c) d)
    generalize gmul m c = p at this ⊢
    simp only [gnorm,gadd,gsub] at this ⊢
    linarith
  rw [← he,gnorm_mul,gnorm_mul] at hh
  have ha : gnorm a ≤ K := by
    have ht : gnorm m ≤ 148 := by omega
    unfold K
    nlinarith [gnorm_nonneg a, gnorm_nonneg c]
  simp only [gnorm] at ha
  change (-K ≤ a.1 ∧ a.1 ≤ K) ∧ -K ≤ a.2 ∧ a.2 ≤ K
  constructor <;> constructor <;> nlinarith [sq_nonneg a.1,sq_nonneg a.2]

/-- At every modulus of norm above five the supremum of the formula
is attained by the base or by an actual short-list lift. -/
theorem list_attained (c : GInt) (hc : IsPrimary c) (hn : 5 < gnorm c) :
    listMax c = (dirBase c:ℝ)/20 ∨
    ∃ M : SL2Zi, listLift c M ∧ listMax c = |(KPlusMat M:ℝ)| := by
  classical
  let s := insert ((dirBase c:ℝ)/20) {v : ℝ | ∃ M, listLift c M ∧ v = |(KPlusMat M:ℝ)|}
  have hf : s.Finite := by
    apply Set.Finite.insert
    refine ((finite_Icc (-MVal c) (MVal c)).image (fun n : ℤ => |(n:ℝ)|)).subset ?_
    rintro v ⟨M,⟨ha,rfl,_⟩,rfl⟩
    exact ⟨KPlusMat M,abs_le.mp (sharp_maximum M ha hc hn.le),rfl⟩
  have h : s.Nonempty := ⟨_,mem_insert _ _⟩
  obtain ⟨v,hv,hh⟩ := hf.toFinset.exists_max_image id (hf.toFinset_nonempty.mpr h)
  have he : IsGreatest s v := ⟨hf.mem_toFinset.mp hv,fun z hz => hh z (hf.mem_toFinset.mpr hz)⟩
  have hm : listMax c = v := he.csSup_eq
  rw [hm]
  exact he.1

end Paper20
