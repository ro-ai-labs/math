import Paper20.ExactList

/-! A direct norm-seventeen witness, with the integer rounding step. -/
namespace Paper20
open Paper7

-- Since c = (r+u*s,0)+(1,u)*(0,s), an ordinary Bézout relation
-- modulo 17 supplies the inverse of 1+u*i modulo c.
private lemma inverse_seventeen (c : GInt) (u : ℤ) (hu : u = 4 ∨ u = -4)
    (h : (c.1+u*c.2)%17 ≠ 0) : ∃ d : GInt, GInvCong c (1,u) d := by
  have hp : Prime (17:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hd : ¬ (17:ℤ) ∣ c.1+u*c.2 := by omega
  obtain ⟨x,y,hxy⟩ := hp.coprime_iff_not_dvd.mpr hd
  refine ⟨(x,-u*x-y*c.2), (-y,0), ?_⟩
  rcases hu with rfl | rfl <;> ext <;> simp only [gsub,gmul] <;> linarith

private lemma direct_seventeen (c : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c)
    (k u : ℤ) (hu : u = 4 ∨ u = -4) (hd : (c.1+u*c.2)%17 ≠ 0)
    (hk : 34*(k+5-1) < |4*c.1-u/4*c.2|) : (k:ℝ) ≤ listMax c := by
  have hw : gnorm (1,u) = 17 := by rcases hu with rfl | rfl <;> rfl
  obtain ⟨M,ha,he,⟨q,hq⟩,ho,hv⟩ := product_witness c (1,u) hc hN
    (by omega) (by omega) (inverse_seventeen c u hu hd)
  let P : SL2Zi := ⟨q,(-1,0),(1,0),(0,0),by ext <;> simp [gsub,gmul]⟩
  have hQ : (P.inv * M).c = (1,u) := by
    ext <;> [have h := congrArg Prod.fst hq; have h := congrArg Prod.snd hq] <;>
      (simp only [P,he,SL2Zi.mul_def,SL2Zi.mul,SL2Zi.inv,gadd,gsub,gmul,gneg] at h ⊢; linarith)
  have hp : gnorm P.c * gnorm (P.inv*M).c = 17 := by
    rw [hQ,hw,show gnorm P.c = 1 from rfl,one_mul]
  have hl : listLift c M := ⟨ha,he,ho,P,by omega,by omega⟩
  apply le_trans _ (list_lift_le c hc (by omega) M hl)
  let v := gmul (1,u) (L4Col1 (idx8 (gadd (1,0) (1,u))) 1)
  have hh : |c.1*v.1+c.2*v.2| = 2*|4*c.1-u/4*c.2| := by
    rcases hu with rfl | rfl
    · rw [show v = (-8,2) from rfl]
      norm_num
      simp only [abs_eq_max_neg]
      omega
    · rw [show v = (8,2) from rfl]
      norm_num
      simp only [abs_eq_max_neg]
      omega
  have hv' : |((c.1*v.1+c.2*v.2:ℤ):ℝ)| / (4 * (gnorm (1,u):ℝ)) - 5 ≤ |(KPlusMat M:ℝ)| := hv
  rw [hw,← Int.cast_abs,hh,← Int.cast_abs] at hv'
  have he' : (34:ℝ)*(k+5-1) < (|4*c.1-u/4*c.2|:ℤ) := by exact_mod_cast hk
  norm_num only [Int.cast_mul,Int.cast_ofNat] at hv'
  have hb : (k:ℝ)-1 < (|KPlusMat M|:ℤ) := by linarith only [hv',he']
  exact_mod_cast (show k ≤ |KPlusMat M| by
    have hh' : k-1 < |KPlusMat M| := by exact_mod_cast hb
    omega)

/-- A missing norm-17 prime gives a lower bound inside the split list.
The strict test saves one full step by integrality. -/
theorem list_seventeen (c : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c) (k : ℤ)
    (h : ((c.1+4*c.2)%17 ≠ 0 ∧ 34*(k+5-1) < |4*c.1-c.2|) ∨
         ((c.1-4*c.2)%17 ≠ 0 ∧ 34*(k+5-1) < |4*c.1+c.2|)) : (k:ℝ) ≤ listMax c := by
  rcases h with ⟨hd,hk⟩ | ⟨hd,hk⟩
  · exact direct_seventeen c hc hN k 4 (.inl rfl) hd (by simpa using hk)
  · exact direct_seventeen c hc hN k (-4) (.inr rfl)
      (by rw [neg_mul,← sub_eq_add_neg]; exact hd) (by norm_num; exact hk)

end Paper20
