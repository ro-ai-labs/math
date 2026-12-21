import Paper20.ClosedFormsAndClassification

/-!
For a short-vector split with product of norms at most four, the second
factor either has unit denominator or gives a vanishing translation term.
The inverse classes in the first case are exactly the twelve closed forms.
-/

namespace Paper20

open Paper7

private lemma short_cases (z : GInt) (hl : 0 < gnorm z) (hu : gnorm z ≤ 4) :
    z = (1, 0) ∨ z = (-1, 0) ∨ z = (0, 1) ∨ z = (0, -1) ∨
    z = (0, 2) ∨ z = (0, -2) ∨ z = (1, 1) ∨ z = (1, -1) ∨
    z = (-1, 1) ∨ z = (-1, -1) ∨ z = (2, 0) ∨ z = (-2, 0) := by
  obtain ⟨x, y⟩ := z
  simp only [gnorm] at hl hu
  obtain ⟨hx, hx'⟩ : -2 ≤ x ∧ x ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hy, hy'⟩ : -2 ≤ y ∧ y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  interval_cases x <;> interval_cases y <;> revert hl hu <;> decide

private lemma unit_inv_cong {c a u : GInt} (h : GInvCong c a u) (hu : gnorm u = 1) :
    GCong c a (gconj u) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨gmul (gconj u) q, ?_⟩
  have h1 : gmul (gconj u) u = (1, 0) := by rw [gmul_comm, gmul_conj_self, hu]
  have h' := congrArg (gmul (gconj u)) hq
  rw [gmul_sub, ← gmul_assoc, h1, one_gmul, gmul_one, ← gmul_assoc] at h'
  exact h'

private lemma small_inverse_bound (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hnot : ¬ InS5 M.a M.c) (n : GInt) (hl : 0 < gnorm n) (hu : gnorm n ≤ 4)
    (hinv : GInvCong M.c M.a n) : 5 * |KPlusMat M| < 4 * MVal M.c + 4 := by
  have hB : 4 * |KPlusMat M| ≤ |M.c.2| + 2 := by
    rcases short_cases n hl hu with rfl | rfl | rfl | rfl | rfl | rfl | h
    · rw [(KPlus_unit_exact M ha hc).1 (unit_inv_cong hinv (by decide)), abs_zero]
      linarith [abs_nonneg M.c.2]
    · exact (hnot (Or.inl (unit_inv_cong hinv (by decide)))).elim
    · exact (hnot (Or.inr (Or.inr (Or.inl (unit_inv_cong hinv (by decide)))))).elim
    · exact (hnot (Or.inr (Or.inl (unit_inv_cong hinv (by decide))))).elim
    · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl hinv))))).elim
    · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inr hinv))))).elim
    · have hK := KPlus_nonS5_norm24_bound M ha hc (by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto)
      split_ifs at hK <;> omega
  have hM : |M.c.2| / 2 ≤ MVal M.c := le_max_left _ _
  have := abs_nonneg M.c.2
  omega

/-- Below norm product five the sharp relative bound is strict outside the five classes. -/
theorem sharp_small (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) (hn : P.c ≠ (0, 0))
    (hr : (P.inv * M).c ≠ (0, 0)) (hp : gnorm P.c * gnorm (P.inv * M).c ≤ 4) :
    5 * |KPlusMat M| < 4 * MVal M.c + 4 := by
  set Q := P.inv * M
  have hP : 1 ≤ gnorm P.c := (gnorm_pos_iff _).mpr hn
  have hQ : 1 ≤ gnorm Q.c := (gnorm_pos_iff _).mpr hr
  by_cases h : gnorm Q.c = 1
  · -- The inverse class is -conj(Q.c) * P.c since Q.c = P.a * M.c - P.c * M.a.
    let n := gneg (gmul (gconj Q.c) P.c)
    have hnorm : gnorm n = gnorm P.c := by
      unfold n
      rw [gnorm_neg, gnorm_mul, gnorm_conj, h, one_mul]
    apply small_inverse_bound M ha hc hnot n (by omega) (by nlinarith)
    refine ⟨gneg (gmul (gconj Q.c) P.a), ?_⟩
    have hqc : Q.c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
      ext <;> (simp only [Q, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
    have h1 : gmul (gconj Q.c) Q.c = (1, 0) := by rw [gmul_comm, gmul_conj_self, h]
    conv_lhs at h1 => rhs; rw [hqc]
    rw [gmul_sub, ← gmul_assoc, ← gmul_assoc] at h1
    ext
    · have := congrArg Prod.fst h1; simp only [n, gsub, gmul, gneg] at this ⊢; linarith
    · have := congrArg Prod.snd h1; simp only [n, gsub, gmul, gneg] at this ⊢; linarith
  · have h24 : gnorm Q.c = 2 ∨ gnorm Q.c = 4 := by
      have h4 : gnorm Q.c ≤ 4 := by nlinarith
      have h3 : gnorm Q.c ≠ 3 := by
        rcases short_cases Q.c hQ h4 with h | h | h | h | h | h | h | h | h | h | h | h <;>
          rw [h] <;> decide
      omega
    have h1 : gnorm P.c = 1 := by
      have himp := norm2_norm2_impossible M P ha hc
      by_contra hne
      have h2 : 2 ≤ gnorm P.c := by omega
      have hq2 : 2 ≤ gnorm Q.c := by omega
      apply himp <;> nlinarith
    have hM : 0 < MVal M.c := by
      have hC : 1 < Real.sqrt (gnorm M.c : ℝ) := by
        have h5 : (5 : ℝ) ≤ (gnorm M.c : ℝ) := by exact_mod_cast hN
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have : (0 : ℝ) < MVal M.c := by linarith [MVal_lower_bound M.c hc]
      exact_mod_cast this
    have hK := even_rprime_norm1_le_one M P ha hc h1 h24
    omega

end Paper20
