import Paper20.ExactDisks
import Paper20.ExactSeventeen
import Paper20.ExactLarge
import Paper20.ExactCoarse
import Paper20.ExactAffine
import Paper20.ExactPresentation

/-! Theorem 7.4. The upper bound on the full maximum follows by a
shortest split. Products from five to 37 are already in the list. At
smaller products we use the base and at larger products we compare
against an entry of the list, without requiring that entry to win. -/
namespace Paper20
open Paper7

private lemma multiple_size (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) :
    5 < gnorm c := by
  obtain ⟨h4,h2⟩ := primary_coords _ hc
  have hx : c.1 ≤ -5 ∨ 5 ≤ c.1 := by omega
  unfold gnorm
  rcases hx with h|h <;> nlinarith

private lemma split_bound (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (ho : ¬ InS5 M.a M.c) (h1 : 1 ≤ listMax M.c)
    (hbig : ∀ P : SL2Zi, 37 < gnorm P.c * gnorm (P.inv * M).c →
      (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2*gnorm M.c →
      |(KPlusMat M:ℝ)| ≤ listMax M.c) :
    |(KPlusMat M:ℝ)| ≤ listMax M.c := by
  obtain ⟨P,hnz,hs⟩ := exists_short_gaussian_vector M.a M.c ((gnorm_pos_iff M.c).mp (by omega))
  obtain ⟨hn,hr⟩ := short_vector_both_nonzero M P (by omega) hnz hs
  have hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [SL2Zi.mul_def,SL2Zi.mul,SL2Zi.inv,gadd,gsub,gmul,gneg]; ring)
  rw [← hQ] at hr hs
  by_cases h4 : gnorm P.c * gnorm (P.inv*M).c ≤ 4
  · have hh := (dir_small M P ha hc hN ho hn hr h4).1
    have hu := list_base_le M.c hc hN
    rcases le_max_iff.mp hh with h|h
    · exact le_trans (by exact_mod_cast (show |KPlusMat M| ≤ 1 by omega)) h1
    · refine le_trans ?_ hu
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm]
      exact_mod_cast h
  by_cases h37 : 37 < gnorm P.c * gnorm (P.inv*M).c
  · exact hbig P h37 hs
  exact list_lift_le _ hc hN M ⟨ha,rfl,ho,P,by omega,by omega⟩

private lemma finite_bound (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (ho : ¬ InS5 M.a M.c) (hr : 5 ∣ M.c.1) (hi : 5 ∣ M.c.2)
    (hy : 0 ≤ M.c.2) (hz : gnorm M.c < 1000000) :
    |(KPlusMat M:ℝ)| ≤ listMax M.c := by
  have hN := multiple_size _ hc hr
  obtain ⟨k,hl,hu⟩ := list_cover _ hc hr hi hy hz
  have hk : (k:ℝ) ≤ listMax M.c := by
    rcases hl with rfl | ⟨hn,ht⟩ | ⟨hn,A,P,hA,he,hp,hq,hg⟩
    · refine le_trans ?_ (list_base_le _ hc hN)
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20)]
      exact_mod_cast (show dirBase M.c / 20 * 20 ≤ dirBase M.c by omega)
    · exact list_seventeen _ hc hn k ht
    · have hAc : IsPrimary A.c := he.symm ▸ hc
      have hAo := list_auto A P (by rwa [he]) hp hq
      have hw := gridLong_eq A hA hAc (by rw [he]; omega) A.a
        ⟨(0,0),by ext <;> simp [gsub,gmul]⟩
      rw [he] at hw hAo
      rw [hw,Option.map_some,Option.some.injEq,abs_mul,abs_of_pos (by decide : (0:ℤ)<4)] at hg
      rw [show k = |KPlusMat A| by omega,Int.cast_abs]
      exact list_lift_le _ hc hN A ⟨hA,he,hAo,P,hp,hq⟩
  rcases hu with ⟨h1,h⟩ | ⟨n,hn⟩
  · refine split_bound M ha hc hN ho ((show (1:ℝ) ≤ k by exact_mod_cast h1).trans hk) ?_
    intro P hp hs
    refine le_trans ?_ hk
    suffices h : |KPlusMat M| ≤ k by exact_mod_cast h
    rcases h with h | ⟨ht,h2,h3⟩
    · exact list_price_bound M P ha hc hr hi hp hs k (by omega) h
    · exact list_coarse M P ha hc hr hi hp hs k ht h2 h3
  · have hh := exact_disk_sound M ha hc ho hz.le _ _ (list_disk_verified _ _ _ hn)
    refine le_trans ?_ hk
    exact_mod_cast (show |KPlusMat M| ≤ k by omega)

private lemma upper (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2)
    (hy : 0 ≤ c.2) : diskMax c ≤ listMax c := by
  have hN := multiple_size _ hc hr
  apply (disk_le_iff _ hc hN _).mpr
  rintro M ha rfl ho
  by_cases hz : gnorm M.c < 1000000
  · exact finite_bound M ha hc ho hr hi hy hz
  have hC : 1000 ≤ Real.sqrt (gnorm M.c:ℝ) := by
    apply (Real.le_sqrt (by norm_num)
      (show (0:ℝ) ≤ gnorm M.c by exact_mod_cast gnorm_nonneg M.c)).mpr
    norm_num
    exact_mod_cast (show 1000000 ≤ gnorm M.c by omega)
  have h1 : 1 ≤ listMax M.c := by linarith [(list_floor _ hc hr hi (by omega)).1]
  exact split_bound M ha hc hN ho h1 fun P => list_large M P ha hc hr hi (by omega)

/-- The finite formula for every primary Gaussian multiple of five. -/
theorem list_exact (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2) :
    diskMax c = listMax c := by
  have hN := multiple_size c hc hr
  refine le_antisymm ?_ (list_le_disk c hc hN)
  by_cases hy : 0 ≤ c.2
  · exact upper c hc hr hi hy
  have hb : IsPrimary (gconj c) := by
    unfold IsPrimary at *
    rw [idx8_gconj,hc]
    rfl
  have he := disk_conj_le (gconj c) hb (by rwa [gnorm_conj])
  rw [show gconj (gconj c) = c by simp [gconj]] at he
  exact he.trans ((upper _ hb hr (dvd_neg.mpr hi) (neg_nonneg.mpr (le_of_not_ge hy))).trans
    (list_conj_le _ hc hN))

/-- The supremum is a maximum, including at the smallest modulus. -/
theorem list_maximum (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2) :
    IsGreatest (insert ((dirBase c:ℝ)/20)
      {v : ℝ | ∃ M, listLift c M ∧ v = |(KPlusMat M:ℝ)|}) (diskMax c) := by
  have hN := multiple_size c hc hr
  rw [list_exact _ hc hr hi]
  constructor
  · rcases list_attained c hc hN with h | ⟨M,hm,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨M,hm,h⟩
  · rintro _ (rfl | ⟨M,hm,rfl⟩)
    · exact list_base_le c hc hN
    · exact list_lift_le _ hc hN M hm

/-- The arithmetic form of the finite formula. The two determinants
encode primitivity. The bound on m comes from a nearest representative
modulo (2+2i)n. Repeated representatives do not affect the maximum. -/
theorem list_finite_formula (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2) :
    let A := {a : GInt | IsPrimary a ∧ ¬ InS5 a c ∧
      (∃ x y : GInt, gsub (gmul a y) (gmul x c) = (1,0)) ∧
      ∃ m n d : GInt, 5 ≤ gnorm (gmul n d) ∧ gnorm (gmul n d) ≤ 37 ∧
        2*gnorm m ≤ 8*gnorm n ∧ (∃ x y : GInt, gsub (gmul m y) (gmul x n) = (1,0)) ∧
        gmul n a = gsub (gmul m c) d}
    A.Finite ∧ IsGreatest (insert ((dirBase c:ℝ)/20)
      {v : ℝ | ∃ M : SL2Zi, M.c = c ∧ M.a ∈ A ∧ v = |(KPlusMat M:ℝ)|}) (diskMax c) := by
  refine ⟨(list_representatives c).subset ?_,?_,?_⟩
  · rintro a ⟨_,_,_,m,n,d,hl,hu,hm,_,he⟩
    exact ⟨m,n,d,hl,hu,hm,he⟩
  · rcases (list_maximum c hc hr hi).1 with h | ⟨M,⟨ha,rfl,ho,P,hl,hu⟩,hv⟩
    · exact Or.inl h
    obtain ⟨B,R,⟨hb,hcB,hoB,_⟩,_,he,hR,hQ,_,_,hm⟩ := list_reduce M P ha hc ho hl hu
    refine Or.inr ⟨B,hcB,⟨hb,hoB,⟨B.b,B.d,by rw [← hcB]; exact B.det_eq⟩,
      R.a,R.c,(R.inv * B).c,by rwa [gnorm_mul,hR,hQ],by rwa [gnorm_mul,hR,hQ],
      hm,⟨R.b,R.d,R.det_eq⟩,?_⟩,by rw [he,hv]⟩
    rw [← hcB]
    ext <;> (simp only [SL2Zi.mul_def,SL2Zi.mul,SL2Zi.inv,gadd,gsub,gmul,gneg]; ring)
  · rintro _ (rfl | ⟨M,he,⟨ha,ho,_⟩,rfl⟩)
    · exact (list_maximum c hc hr hi).2 (Set.mem_insert _ _)
    · exact disk_lift_le c hc (multiple_size _ hc hr) M ha he ho

/-- On each residue class, a fixed finite collection of affine forms
computes the actual maximum for all C > 14. -/
theorem list_exact_affine (r : GInt) :
    let q : ℤ := ((Finset.range 37).lcm (fun i => i+1) : ℕ)
    ∃ S : Set (ℤ × ℤ × ℤ), S.Finite ∧ S.Nonempty ∧
      ∀ c : GInt, IsPrimary c → (5 ∣ c.1) → (5 ∣ c.2) → 196 < gnorm c →
        GCong (gmul (2,2) (q,0)) c r →
        IsGreatest ((fun v : ℤ × ℤ × ℤ =>
          ((v.1*c.1+v.2.1*c.2+v.2.2 : ℤ) : ℝ)/(4*q)) '' S) (diskMax c) := by
  obtain ⟨S,hf,hn,h⟩ := list_affine r
  refine ⟨S,hf,hn,?_⟩
  intro c hc hr hi hN hg
  rw [list_exact _ hc hr hi]
  exact h c hc hN hg

end Paper20
