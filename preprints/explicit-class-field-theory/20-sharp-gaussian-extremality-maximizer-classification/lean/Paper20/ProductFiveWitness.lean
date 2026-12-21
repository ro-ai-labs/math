import Paper20.ClosedFormsAndClassification

/-!
For a real modulus 5t, take both lower entries of the split equal to
π = 1+2i. We choose the first numerator among 2 and −2 to ensure that
the second numerator is a unit modulo π. The slope is the same either way.
-/

namespace Paper20
open Paper7

-- The four units represent the four nonzero residues modulo π.
theorem complete_five (z : GInt) (hz : (z.1+2*z.2)%5 ≠ 0) :
    ∃ Q : SL2Zi, Q.a = z ∧ Q.c = (1,2) := by
  obtain ⟨u,hu,hr⟩ : ∃ u : GInt, gnorm u = 1 ∧
      (z.1+2*z.2)%5 = (u.1+2*u.2)%5 := by
    have h : (z.1+2*z.2)%5 = 1 ∨ (z.1+2*z.2)%5 = 2 ∨
        (z.1+2*z.2)%5 = 3 ∨ (z.1+2*z.2)%5 = 4 := by omega
    rcases h with h | h | h | h
    · exact ⟨(1,0), rfl, h⟩
    · exact ⟨(0,1), rfl, h⟩
    · exact ⟨(0,-1), rfl, h.trans (by decide)⟩
    · exact ⟨(-1,0), rfl, h.trans (by decide)⟩
  let q : GInt := ((z.1-u.1 + 2*(z.2-u.2))/5, (z.2-u.2 - 2*(z.1-u.1))/5)
  have he : z = gadd u (gmul q (1,2)) := by
    ext <;> simp only [q, gmul, gadd] <;> omega
  refine ⟨⟨z, gmul q (gconj u), (1,2), gconj u, ?_⟩, rfl, rfl⟩
  rw [he, add_gmul, gmul_conj_self, hu, gmul_assoc, gmul_assoc, gmul_comm (1,2)]
  ext <;> simp [gsub, gadd]

private lemma outside_five (t b : ℤ) (ht : t < -1 ∨ 1 < t) (hb : b = 2 ∨ b = -2) :
    ¬ InS5 (b*t-1,-2*b*t) (5*t,0) := by
  have hn (k : ℤ) : t*k = 1 → False := by
    intro he
    have := Int.eq_one_or_neg_one_of_mul_eq_one he
    omega
  rintro (⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩) <;>
    have hq := congrArg Prod.fst h <;> simp only [gsub, gmul] at hq
  · have he : b = 5*q.1 := mul_right_cancel₀ (by omega : t ≠ 0) (by linarith)
    omega
  · exact hn (b-5*q.1) (by linarith)
  · exact hn (b-5*q.1) (by linarith)
  · exact hn (4*b-5*q.1) (by linarith)
  · exact hn (-4*b-5*q.1) (by linarith)

private lemma product_five_columns (t : ℤ) (hc : IsPrimary (5*t,0))
    (ht : t < -1 ∨ 1 < t) :
    ∃ M P : SL2Zi, IsPrimary M.a ∧ M.c = (5*t,0) ∧ ¬ InS5 M.a (5*t,0) ∧
      P.c = (1,2) ∧ (P.inv * M).c = (1,2) ∧
      L1Val4 (mod8 P) = 0 ∧ LiVal4 (mod8 P) = 2 := by
  obtain ⟨e,he,hz⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ((t-e) + 2*(-2*t-e))%5 ≠ 0 := by
    by_cases h : ((t-1)+2*(-2*t-1))%5 = 0
    · exact ⟨-1, .inr rfl, by omega⟩
    · exact ⟨1, .inl rfl, h⟩
  let P : SL2Zi := ⟨(2*e,0), (1,0), (1,2), (e,e), by rcases he with rfl | rfl <;> decide⟩
  obtain ⟨Q,hqa,hqc⟩ := complete_five (t-e,-2*t-e) hz
  have ha : (P * Q).a = (2*e*t-1,-2*(2*e)*t) := by
    have he2 : e^2 = 1 := by rcases he with rfl | rfl <;> decide
    ext <;> simp only [P, SL2Zi.mul_def, SL2Zi.mul, hqa, hqc, gadd, gmul] <;> linarith
  refine ⟨P * Q, P, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [ha]
    have hr := (primary_coords _ hc).1
    dsimp only at hr
    have hx : (2*e*t-1)%4 = 1 := by rcases he with rfl | rfl <;> omega
    have hy : (-2*(2*e)*t)%4 = 0 := by rcases he with rfl | rfl <;> omega
    unfold IsPrimary
    rw [idx8_eq_mod4]
    dsimp only
    rw [show mod4Fin (2*e*t-1) = 1 by apply Fin.ext; unfold mod4Fin; simp only [hx]; rfl,
      show mod4Fin (-2*(2*e)*t) = 0 by apply Fin.ext; unfold mod4Fin; simp only [hy]; rfl]
    rfl
  · ext <;> simp only [P, SL2Zi.mul_def, SL2Zi.mul, hqa, hqc, gadd, gmul] <;> ring
  · rw [ha]; exact outside_five t (2*e) ht (by omega)
  · rw [← SL2Zi.mul_assoc', SL2Zi.inv_mul_self, SL2Zi.one_mul', hqc]
  · simp only [L1Val4, LiVal4, mod8, P]
    rcases he with rfl | rfl <;> decide

/-- A real primary multiple of five always admits a split of norm
product 25 attaining the real slope 2/25 up to the uniform remainder. -/
theorem product_five_witness (r : ℤ) (hc : IsPrimary (r,0)) (hr : 5 ∣ r)
    (hN : 196 < gnorm (r,0)) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (r,0) ∧ ¬ InS5 M.a (r,0) ∧
      2/25 * |(r : ℝ)| - 3/4 * (1 + Real.sqrt 37) ≤ |(KPlusMat M : ℝ)| := by
  obtain ⟨M,P,ha,hc',ho,hp,hq,h1,hi⟩ : ∃ M P : SL2Zi, IsPrimary M.a ∧ M.c = (r,0) ∧
      ¬ InS5 M.a (r,0) ∧ P.c = (1,2) ∧ (P.inv * M).c = (1,2) ∧
      L1Val4 (mod8 P) = 0 ∧ LiVal4 (mod8 P) = 2 := by
    obtain ⟨t,rfl⟩ := hr
    apply product_five_columns t hc
    simp only [gnorm] at hN
    by_contra! h
    nlinarith
  refine ⟨M, ha, hc', ho, ?_⟩
  have hn : P.c ≠ (0,0) := by rw [hp]; decide
  have hd : (P.inv * M).c ≠ (0,0) := by rw [hq]; decide
  have hs := KPlus_splitting_identity M P ha (hc'.symm ▸ hc) hn hd
  have hL : L4 (mod8 P) (gmul M.c (gconj (gmul P.c (P.inv * M).c))) = -8*r := by
    simp only [L4, h1, hi, hc', hp, hq, gmul, gconj]; ring
  have hf := FReal_three_quarters SL2Mod8.one P hn
  have hg := FReal_three_quarters (mod8 P) (P.inv * M) hd
  rw [hL] at hs
  rw [hp, hq, show gnorm (1,2) = 5 from rfl] at hs
  rw [hp, show gnorm (1,2) = 5 from rfl] at hf
  rw [hq, show gnorm (1,2) = 5 from rfl] at hg
  push_cast at hs hf hg
  have h5 : Real.sqrt 5 ≤ 5/2 := (Real.sqrt_le_iff).mpr (by norm_num)
  have h37 : 6 ≤ Real.sqrt 37 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hb := abs_le.mp hf
  have hb' := abs_le.mp hg
  have hk := le_abs_self (KPlusMat M : ℝ)
  have hk' := neg_le_abs (KPlusMat M : ℝ)
  rcases le_or_gt 0 (r : ℝ) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg h]; linarith

end Paper20
