import Paper20.StateCocycle384

/-!
# Paper 20, Module 2: Global Normalized Remainder Bound `|F_g(P)| ≤ |c|`

Defines the exact integer-scaled normalized remainder
  `F4N g P := gnorm P.c * W4g g P - L4 g (P.a * conj P.c) - L4 (g * mod8 P) (P.d * conj P.c)`
  (`= 4 * N(c) * F_g(P)`)
and proves completely inside the pure Lean 4 kernel (`0` sorry, `0` nonstandard axioms):
1. Right-shear invariance `F4N g (P * T q) = F4N g P` and column-only dependence
   `F4N_eq_of_same_col`.
2. Left-shear equivariance `F4N g (T q * P) = F4N (g * T q) P`.
3. Unit-rotation invariance `F4N g (P * D_u) = F4N g P`, complex conjugation anti-symmetry
   `F4N g.conjMat8 (conjMat P) = -F4N g P`, and 8-fold left state symmetry `F4N_leftSym`.
4. Exact `S`-step recurrence for `FReal g P := F4N g P / (4 * N(c))`.
5. Exhaustive pure-kernel base-case certification for ALL `1 ≤ N(c) ≤ 20` (via reduction
   to the 121 first-octant coprime pairs × 48 state orbits = 5,808 evaluations), including
   the sharp small-norm bounds `|F_g(P)| ≤ 1/4` (`N = 1`), `3/4` (`N = 2`), `3/2` (`N = 4`),
   and `6/5` (`N = 5`).
6. Strong induction proving the global bound `|F_g(P)| ≤ √(N(P.c))` (equivalently
   `(F4N g P)^2 ≤ 16 * (gnorm P.c)^3`) for EVERY `g ∈ SL2Mod8` and EVERY `P ∈ SL_2(Z[i])`
   with `P.c ≠ 0`.
-/

namespace Paper20

open Paper7

/-! ## 1. Integer-Scaled Linear Functional `L4` and Normalized Remainder `F4N` -/

/-- Exact integer-scaled real-linear functional `4 * L_g(z)` on Gaussian integers `z`. -/
@[inline] def L4 (g : SL2Mod8) (z : GInt) : ℤ :=
  z.1 * L1Val4 g + z.2 * LiVal4 g

lemma L4_add (g : SL2Mod8) (z w : GInt) : L4 g (gadd z w) = L4 g z + L4 g w := by
  simp only [L4, gadd]; ring

lemma L4_sub (g : SL2Mod8) (z w : GInt) : L4 g (gsub z w) = L4 g z - L4 g w := by
  simp only [L4, gsub]; ring

lemma L4_neg (g : SL2Mod8) (z : GInt) : L4 g (gneg z) = -L4 g z := by
  simp only [L4, gneg]; ring

lemma L4_smul_int (g : SL2Mod8) (k : ℤ) (z : GInt) :
    L4 g (k * z.1, k * z.2) = k * L4 g z := by
  simp only [L4]; ring

lemma L4_mul_T (g : SL2Mod8) (q : Fin 8) (z : GInt) :
    L4 (g.mul (SL2Mod8.T q)) z = L4 g z := by
  have h := LVal4_mul_T g q
  simp only [L4, h.1, h.2]

lemma L4_mul_Dm1 (g : SL2Mod8) (z : GInt) :
    L4 (g.mul SL2Mod8.Dm1) z = L4 g z := by
  have h := LVal4_mul_Dm1 g
  simp only [L4, h.1, h.2]

lemma L4_mul_Di (g : SL2Mod8) (z : GInt) :
    L4 (g.mul SL2Mod8.Di) z = -L4 g z := by
  have h := LVal4_mul_Di g
  simp only [L4, h.1, h.2]; ring

lemma L4_mul_Dmi (g : SL2Mod8) (z : GInt) :
    L4 (g.mul SL2Mod8.Dmi) z = -L4 g z := by
  have h := LVal4_mul_Dmi g
  simp only [L4, h.1, h.2]; ring

lemma L4_conj (g : SL2Mod8) (z : GInt) :
    L4 g.conjMat8 (gconj z) = -L4 g z := by
  have h1 := W4g_conj g (SL2Zi.T (1, 0))
  have h2 := W4g_conj g (SL2Zi.T (0, 1))
  rw [conjMat_T, W4g_T, W4g_T] at h1 h2
  simp only [gconj] at h1 h2
  have hl1 : L1Val4 g.conjMat8 = -L1Val4 g := by linarith
  have hli : LiVal4 g.conjMat8 = LiVal4 g := by linarith
  simp only [L4, gconj, hl1, hli]; ring

lemma L4_leftSym (g : SL2Mod8) (hs : SL2Mod8 × Bool) (hmem : hs ∈ leftSymGroup) (z : GInt) :
    L4 (hs.1.mul g) z = if hs.2 then -L4 g z else L4 g z := by
  have h := LVal4_leftSym_action g hs hmem
  rcases hs with ⟨hmat, sgn⟩
  cases sgn
  · simp only [L4, h.1, h.2, Bool.false_eq_true, ↓reduceIte]
  · simp only [L4, h.1, h.2, ↓reduceIte]; ring

lemma L4_one (z : GInt) : L4 SL2Mod8.one z = 0 := by
  have h := LVal4_one_zero
  simp only [L4, h.1, h.2, mul_zero, add_zero]

lemma L4_odd_odd_zero (g : SL2Mod8) (ha : isOdd8 g.a = true) (hc : isOdd8 g.c = true) (z : GInt) :
    L4 g z = 0 := by
  have h := LVal4_odd_odd_zero g ha hc
  simp only [L4, h.1, h.2, mul_zero, add_zero]

/-- Exact Cauchy–Schwarz slope bound `(4 * L_g(z))^2 ≤ 4 * N(z)` (i.e. `|L_g(z)| ≤ |z|/2`). -/
theorem L4_sq_le (g : SL2Mod8) (z : GInt) : (L4 g z) ^ 2 ≤ 4 * gnorm z := by
  have hL := LVal4_norm_bound g
  have hN := gnorm_nonneg z
  have hCS : (z.1 * L1Val4 g + z.2 * LiVal4 g) ^ 2 + (z.1 * LiVal4 g - z.2 * L1Val4 g) ^ 2 =
      (z.1 * z.1 + z.2 * z.2) * ((L1Val4 g) ^ 2 + (LiVal4 g) ^ 2) := by ring
  have hsq : 0 ≤ (z.1 * LiVal4 g - z.2 * L1Val4 g) ^ 2 := sq_nonneg _
  unfold L4 gnorm at *
  nlinarith

lemma abs_L4_le_two_sqrt (g : SL2Mod8) (z : GInt) :
    |(L4 g z : ℝ)| ≤ 2 * Real.sqrt (gnorm z : ℝ) := by
  have hsq : (L4 g z : ℝ) ^ 2 ≤ (2 * Real.sqrt (gnorm z : ℝ)) ^ 2 := by
    have hN : (0 : ℝ) ≤ (gnorm z : ℝ) := by exact_mod_cast gnorm_nonneg z
    rw [mul_pow, Real.sq_sqrt hN]
    have hZ : ((L4 g z : ℝ)) ^ 2 ≤ 4 * (gnorm z : ℝ) := by exact_mod_cast L4_sq_le g z
    linarith
  have hpos : 0 ≤ 2 * Real.sqrt (gnorm z : ℝ) := by positivity
  exact abs_le_of_sq_le_sq hsq hpos

/-- Exact integer-scaled normalized remainder `4 * N(c) * F_g(P)`. -/
def F4N (g : SL2Mod8) (P : SL2Zi) : ℤ :=
  gnorm P.c * W4g g P - L4 g (gmul P.a (gconj P.c)) - L4 (g.mul (mod8 P)) (gmul P.d (gconj P.c))

/-- Real-valued normalized remainder `F_g(P) = F4N g P / (4 * N(P.c))`. -/
noncomputable def FReal (g : SL2Mod8) (P : SL2Zi) : ℝ :=
  (F4N g P : ℝ) / (4 * (gnorm P.c : ℝ))

/-! ## 2. Exact Shear, Unit-Rotation, Conjugation, and State Symmetries of `F4N` -/

theorem F4N_mul_T_right (g : SL2Mod8) (P : SL2Zi) (q : GInt) :
    F4N g (P * SL2Zi.T q) = F4N g P := by
  have ha : (P * SL2Zi.T q).a = P.a := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
  have hc : (P * SL2Zi.T q).c = P.c := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
  have hd : (P * SL2Zi.T q).d = gadd P.d (gmul P.c q) := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
  have hdc : gmul (gadd P.d (gmul P.c q)) (gconj P.c) =
      gadd (gmul P.d (gconj P.c)) (gnorm P.c * q.1, gnorm P.c * q.2) := by
    ext <;> (simp only [gadd, gmul, gconj, gnorm]; ring)
  unfold F4N
  rw [ha, hc, hd, W4g_mul, W4g_T, mod8_mul, mod8_T, ← SL2Mod8.mul_assoc, L4_mul_T, hdc, L4_add, L4_smul_int]
  simp only [L4]; ring

theorem F4N_T_mul_left (g : SL2Mod8) (q : GInt) (P : SL2Zi) :
    F4N g (SL2Zi.T q * P) = F4N (g.mul (SL2Mod8.T (idx8 q))) P := by
  have ha : (SL2Zi.T q * P).a = gadd P.a (gmul q P.c) := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
  have hc : (SL2Zi.T q * P).c = P.c := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
  have hd : (SL2Zi.T q * P).d = P.d := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
  have hac : gmul (gadd P.a (gmul q P.c)) (gconj P.c) =
      gadd (gmul P.a (gconj P.c)) (gnorm P.c * q.1, gnorm P.c * q.2) := by
    ext <;> (simp only [gadd, gmul, gconj, gnorm]; ring)
  unfold F4N
  rw [ha, hc, hd, W4g_mul, W4g_T, mod8_mul, mod8_T, ← SL2Mod8.mul_assoc, hac, L4_add, L4_smul_int, L4_mul_T]
  simp only [L4]; ring

theorem F4N_eq_of_same_col (g : SL2Mod8) (P Q : SL2Zi) (ha : P.a = Q.a) (hc : P.c = Q.c) :
    F4N g P = F4N g Q := by
  set k : GInt := gsub (gmul P.d Q.b) (gmul P.b Q.d)
  have hQ : Q = P * SL2Zi.T k := by
    have hP1 : P.a.1 * P.d.1 - P.a.2 * P.d.2 - (P.b.1 * P.c.1 - P.b.2 * P.c.2) = 1 :=
      congrArg Prod.fst P.det_eq
    have hP2 : P.a.1 * P.d.2 + P.a.2 * P.d.1 - (P.b.1 * P.c.2 + P.b.2 * P.c.1) = 0 :=
      congrArg Prod.snd P.det_eq
    have hQ1 : P.a.1 * Q.d.1 - P.a.2 * Q.d.2 - (Q.b.1 * P.c.1 - Q.b.2 * P.c.2) = 1 := by
      rw [ha, hc]; exact congrArg Prod.fst Q.det_eq
    have hQ2 : P.a.1 * Q.d.2 + P.a.2 * Q.d.1 - (Q.b.1 * P.c.2 + Q.b.2 * P.c.1) = 0 := by
      rw [ha, hc]; exact congrArg Prod.snd Q.det_eq
    apply SL2Zi.ext
    · rw [← ha]; ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
    · ext <;> (simp only [k, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gsub, gmul])
      · linear_combination -Q.b.1 * hP1 + Q.b.2 * hP2 + P.b.1 * hQ1 - P.b.2 * hQ2
      · linear_combination -Q.b.2 * hP1 - Q.b.1 * hP2 + P.b.2 * hQ1 + P.b.1 * hQ2
    · rw [← hc]; ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
    · ext <;> (simp only [k, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gsub, gmul])
      · linear_combination -Q.d.1 * hP1 + Q.d.2 * hP2 + P.d.1 * hQ1 - P.d.2 * hQ2
      · linear_combination -Q.d.2 * hP1 - Q.d.1 * hP2 + P.d.2 * hQ1 + P.d.1 * hQ2
  rw [hQ, F4N_mul_T_right]

theorem F4N_mul_Dm1_right (g : SL2Mod8) (P : SL2Zi) :
    F4N g (P * SL2Zi.Dm1) = F4N g P := by
  have ha : (P * SL2Zi.Dm1).a = gneg P.a := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
  have hc : (P * SL2Zi.Dm1).c = gneg P.c := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
  have hd : (P * SL2Zi.Dm1).d = gneg P.d := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
  have hac : gmul (gneg P.a) (gconj (gneg P.c)) = gmul P.a (gconj P.c) := by
    ext <;> (simp only [gmul, gconj, gneg]; ring)
  have hdc : gmul (gneg P.d) (gconj (gneg P.c)) = gmul P.d (gconj P.c) := by
    ext <;> (simp only [gmul, gconj, gneg]; ring)
  unfold F4N
  rw [ha, hc, hd, gnorm_neg, W4g_mul, (W4g_Du_zero _).1, add_zero,
      mod8_mul, mod8_Dm1, ← SL2Mod8.mul_assoc, L4_mul_Dm1, hac, hdc]

theorem F4N_mul_Di_right (g : SL2Mod8) (P : SL2Zi) :
    F4N g (P * SL2Zi.Di) = F4N g P := by
  have ha : (P * SL2Zi.Di).a = gmul (0, 1) P.a := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul]; ring)
  have hc : (P * SL2Zi.Di).c = gmul (0, 1) P.c := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul]; ring)
  have hd : (P * SL2Zi.Di).d = gmul (0, -1) P.d := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul]; ring)
  have hnc : gnorm (gmul (0, 1) P.c) = gnorm P.c := by rw [gnorm_mul]; simp [gnorm]
  have hac : gmul (gmul (0, 1) P.a) (gconj (gmul (0, 1) P.c)) = gmul P.a (gconj P.c) := by
    ext <;> (simp only [gmul, gconj]; ring)
  have hdc : gmul (gmul (0, -1) P.d) (gconj (gmul (0, 1) P.c)) = gneg (gmul P.d (gconj P.c)) := by
    ext <;> (simp only [gmul, gconj, gneg]; ring)
  unfold F4N
  rw [ha, hc, hd, hnc, W4g_mul, (W4g_Du_zero _).2.1, add_zero,
      mod8_mul, mod8_Di, ← SL2Mod8.mul_assoc, L4_mul_Di, hac, hdc, L4_neg]
  ring

theorem F4N_mul_Dmi_right (g : SL2Mod8) (P : SL2Zi) :
    F4N g (P * SL2Zi.Dmi) = F4N g P := by
  have ha : (P * SL2Zi.Dmi).a = gmul (0, -1) P.a := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul]; ring)
  have hc : (P * SL2Zi.Dmi).c = gmul (0, -1) P.c := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul]; ring)
  have hd : (P * SL2Zi.Dmi).d = gmul (0, 1) P.d := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul]; ring)
  have hnc : gnorm (gmul (0, -1) P.c) = gnorm P.c := by rw [gnorm_mul]; simp [gnorm]
  have hac : gmul (gmul (0, -1) P.a) (gconj (gmul (0, -1) P.c)) = gmul P.a (gconj P.c) := by
    ext <;> (simp only [gmul, gconj]; ring)
  have hdc : gmul (gmul (0, 1) P.d) (gconj (gmul (0, -1) P.c)) = gneg (gmul P.d (gconj P.c)) := by
    ext <;> (simp only [gmul, gconj, gneg]; ring)
  unfold F4N
  rw [ha, hc, hd, hnc, W4g_mul, (W4g_Du_zero _).2.2, add_zero,
      mod8_mul, mod8_Dmi, ← SL2Mod8.mul_assoc, L4_mul_Dmi, hac, hdc, L4_neg]
  ring

theorem F4N_conj (g : SL2Mod8) (P : SL2Zi) :
    F4N g.conjMat8 (conjMat P) = -F4N g P := by
  have hac : gmul (gconj P.a) (gconj (gconj P.c)) = gconj (gmul P.a (gconj P.c)) := by
    ext <;> (simp only [gmul, gconj]; ring)
  have hdc : gmul (gconj P.d) (gconj (gconj P.c)) = gconj (gmul P.d (gconj P.c)) := by
    ext <;> (simp only [gmul, gconj]; ring)
  unfold F4N
  change gnorm (gconj P.c) * W4g g.conjMat8 (conjMat P) -
      L4 g.conjMat8 (gmul (gconj P.a) (gconj (gconj P.c))) -
      L4 (g.conjMat8.mul (mod8 (conjMat P))) (gmul (gconj P.d) (gconj (gconj P.c))) = _
  rw [gnorm_conj, W4g_conj, mod8_conjMat, ← SL2Mod8.conjMat8_mul, hac, hdc, L4_conj, L4_conj]
  ring

theorem F4N_leftSym (g : SL2Mod8) (hs : SL2Mod8 × Bool) (hmem : hs ∈ leftSymGroup) (P : SL2Zi) :
    F4N (hs.1.mul g) P = if hs.2 then -F4N g P else F4N g P := by
  unfold F4N
  rw [W4g_leftSym_action g hs hmem P, SL2Mod8.mul_assoc,
      L4_leftSym g hs hmem, L4_leftSym (g.mul (mod8 P)) hs hmem]
  cases hs.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]; ring

/-! ## 3. Exact `S`-Step Recurrence for `FReal` -/

theorem FReal_S_recurrence (g : SL2Mod8) (P : SL2Zi) (ha : P.a ≠ (0, 0)) (hc : P.c ≠ (0, 0)) :
    FReal g P =
      (sVal4 g : ℝ) / 4 + FReal (g.mul SL2Mod8.S) (SL2Zi.S.inv * P) -
      (L4 g (gmul P.a (gconj P.c)) : ℝ) / (4 * (gnorm P.c : ℝ)) -
      (L4 (g.mul SL2Mod8.S) (gmul P.c (gconj P.a)) : ℝ) / (4 * (gnorm P.a : ℝ)) -
      (L4 (g.mul (mod8 P)) (gconj (gmul P.a P.c)) : ℝ) /
        (4 * (gnorm P.a : ℝ) * (gnorm P.c : ℝ)) := by
  set P' := SL2Zi.S.inv * P
  have hP : P = SL2Zi.S * P' := by
    simp only [P', ← SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.one_mul']
  have hP'a : P'.a = P.c := by
    ext <;> (simp only [P', SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, SL2Zi.S, gadd, gmul, gneg]; ring)
  have hP'c : P'.c = gneg P.a := by
    ext <;> (simp only [P', SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, SL2Zi.S, gadd, gmul, gneg]; ring)
  have hP'd : P'.d = gneg P.b := by
    ext <;> (simp only [P', SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, SL2Zi.S, gadd, gmul, gneg]; ring)
  have hW : W4g g P = sVal4 g + W4g (g.mul SL2Mod8.S) P' := by
    conv_lhs => rw [hP]
    rw [W4g_mul, W4g_S, mod8_S]
  have hmod : (g.mul SL2Mod8.S).mul (mod8 P') = g.mul (mod8 P) := by
    rw [SL2Mod8.mul_assoc, ← mod8_S, ← mod8_mul, ← hP]
  have hna_pos : (0 : ℝ) < (gnorm P.a : ℝ) := by exact_mod_cast (gnorm_pos_iff P.a).mpr ha
  have hnc_pos : (0 : ℝ) < (gnorm P.c : ℝ) := by exact_mod_cast (gnorm_pos_iff P.c).mpr hc
  have hna_ne : (gnorm P.a : ℝ) ≠ 0 := ne_of_gt hna_pos
  have hnc_ne : (gnorm P.c : ℝ) ≠ 0 := ne_of_gt hnc_pos
  have hP'ac : gmul P'.a (gconj P'.c) = gneg (gmul P.c (gconj P.a)) := by
    rw [hP'a, hP'c]; ext <;> (simp only [gmul, gconj, gneg]; ring)
  have hP'dc : gmul P'.d (gconj P'.c) = gmul P.b (gconj P.a) := by
    rw [hP'd, hP'c]; ext <;> (simp only [gmul, gconj, gneg]; ring)
  -- Key determinant identity: N(c)*(b*conj(a)) - N(a)*(d*conj(c)) = -conj(a*c) !
  have hdet_vec :
      gsub (gnorm P.c * (gmul P.b (gconj P.a)).1, gnorm P.c * (gmul P.b (gconj P.a)).2)
           (gnorm P.a * (gmul P.d (gconj P.c)).1, gnorm P.a * (gmul P.d (gconj P.c)).2) =
      gneg (gconj (gmul P.a P.c)) := by
    have h1 : P.a.1 * P.d.1 - P.a.2 * P.d.2 - (P.b.1 * P.c.1 - P.b.2 * P.c.2) = 1 :=
      congrArg Prod.fst P.det_eq
    have h2 : P.a.1 * P.d.2 + P.a.2 * P.d.1 - (P.b.1 * P.c.2 + P.b.2 * P.c.1) = 0 :=
      congrArg Prod.snd P.det_eq
    ext <;> (simp only [gsub, gmul, gconj, gneg, gnorm])
    · linear_combination -(P.a.1 * P.c.1 - P.a.2 * P.c.2) * h1 - (P.a.1 * P.c.2 + P.a.2 * P.c.1) * h2
    · linear_combination (P.a.1 * P.c.2 + P.a.2 * P.c.1) * h1 - (P.a.1 * P.c.1 - P.a.2 * P.c.2) * h2
  have hL_det :
      gnorm P.c * L4 (g.mul (mod8 P)) (gmul P.b (gconj P.a)) -
      gnorm P.a * L4 (g.mul (mod8 P)) (gmul P.d (gconj P.c)) =
      -L4 (g.mul (mod8 P)) (gconj (gmul P.a P.c)) := by
    rw [← L4_smul_int, ← L4_smul_int, ← L4_sub, hdet_vec, L4_neg]
  have hL_det_R :
      (gnorm P.c : ℝ) * (L4 (g.mul (mod8 P)) (gmul P.b (gconj P.a)) : ℝ) -
      (gnorm P.a : ℝ) * (L4 (g.mul (mod8 P)) (gmul P.d (gconj P.c)) : ℝ) =
      -(L4 (g.mul (mod8 P)) (gconj (gmul P.a P.c)) : ℝ) := by
    exact_mod_cast hL_det
  have hnc' : gnorm P'.c = gnorm P.a := by rw [hP'c, gnorm_neg]
  unfold FReal F4N
  rw [hnc', hP'ac, hP'dc, hmod, L4_neg, hW]
  push_cast
  field_simp [hna_ne, hnc_ne]
  linear_combination hL_det_R

/-! ## 4. Pure-Kernel Certification of the Finite Base Case `1 ≤ N(c) ≤ 20` -/

/-- Proof-free `Fin 8` 4-tuple state for ultra-fast kernel evaluation (no `det_eq` proof terms). -/
private abbrev M8Raw := Fin 8 × Fin 8 × Fin 8 × Fin 8

@[inline] private def mulS8Raw (m : M8Raw) : M8Raw :=
  (m.2.1, neg8 m.1, m.2.2.2, neg8 m.2.2.1)

@[inline] private def mulT8Raw (m : M8Raw) (q : Fin 8) : M8Raw :=
  (m.1, add8 (mul8 m.1 q) m.2.1, m.2.2.1, add8 (mul8 m.2.2.1 q) m.2.2.2)

/-- Pre-hashed generator word step: `none` = `S`, `some (q, idx8 q)` = `T q`
(precomputes `idx8 q` once per matrix rather than 48 times across orbit reps). -/
private abbrev GenStep := Option (GInt × Fin 8)

private def compileWord : List SL2Zi.Gen → List GenStep
  | [] => []
  | .S :: gs => none :: compileWord gs
  | .T q :: gs => some (q, idx8 q) :: compileWord gs

private def evalCompiledRaw (m : M8Raw) : List GenStep → ℤ × M8Raw
  | [] => (0, m)
  | none :: gs =>
    let res := evalCompiledRaw (mulS8Raw m) gs
    (deltaS (mul8 m.1 m.2.1) + deltaS (mul8 m.2.2.1 m.2.2.2) + res.1, res.2)
  | some (q, iq) :: gs =>
    let res := evalCompiledRaw (mulT8Raw m iq) gs
    let lv := L4Col1 m.1 m.2.2.1
    (q.1 * lv.1 + q.2 * lv.2 + res.1, res.2)

private lemma mulS8Raw_eq (g : SL2Mod8) :
    mulS8Raw (g.a, g.b, g.c, g.d) =
      ((g.mul SL2Mod8.S).a, (g.mul SL2Mod8.S).b, (g.mul SL2Mod8.S).c, (g.mul SL2Mod8.S).d) := by
  have h1 : ∀ x y : Fin 8, add8 (mul8 x 0) (mul8 y 1) = y := by decide
  have h2 : ∀ x y : Fin 8, add8 (mul8 x 3) (mul8 y 0) = neg8 x := by decide
  simp only [mulS8Raw, SL2Mod8.mul, SL2Mod8.S, h1, h2]

private lemma mulT8Raw_eq (g : SL2Mod8) (q : Fin 8) :
    mulT8Raw (g.a, g.b, g.c, g.d) q =
      ((g.mul (SL2Mod8.T q)).a, (g.mul (SL2Mod8.T q)).b, (g.mul (SL2Mod8.T q)).c, (g.mul (SL2Mod8.T q)).d) := by
  have h1 : ∀ x y : Fin 8, add8 x (mul8 y 0) = x := by decide
  have h2 : ∀ x : Fin 8, mul8 x 1 = x := by decide
  simp only [mulT8Raw, SL2Mod8.mul, SL2Mod8.T, h2, h1]

private lemma evalCompiledRaw_sound (g : SL2Mod8) (w : List SL2Zi.Gen) :
    let res := evalCompiledRaw (g.a, g.b, g.c, g.d) (compileWord w)
    let gP := g.mul (mod8 (SL2Zi.wordMat w))
    res.1 = W4g g (SL2Zi.wordMat w) ∧ res.2 = (gP.a, gP.b, gP.c, gP.d) := by
  induction w generalizing g with
  | nil =>
    simp only [compileWord, evalCompiledRaw, SL2Zi.wordMat, W4g_one_mat, mod8_one, SL2Mod8.mul_one, and_self]
  | cons gen gs ih =>
    cases gen with
    | S =>
      simp only [compileWord, evalCompiledRaw, mulS8Raw_eq, SL2Zi.wordMat, SL2Zi.genMat, W4g_mul, W4g_S,
        mod8_mul, mod8_S, ← SL2Mod8.mul_assoc]
      have hrec := ih (g.mul SL2Mod8.S)
      exact ⟨by rw [hrec.1]; rfl, hrec.2⟩
    | T q =>
      simp only [compileWord, evalCompiledRaw, mulT8Raw_eq, SL2Zi.wordMat, SL2Zi.genMat, W4g_mul, W4g_T,
        mod8_mul, mod8_T, ← SL2Mod8.mul_assoc]
      have hrec := ih (g.mul (SL2Mod8.T (idx8 q)))
      exact ⟨by rw [hrec.1]; rfl, hrec.2⟩

/-- Proof-free raw 48 orbit representatives matching `orbitReps48`. -/
private def orbitReps48Raw : List M8Raw :=
  orbitReps48.map fun g => (g.a, g.b, g.c, g.d)

/-- Exact bound checker on one base matrix `P` across all 48 orbit representatives `g ∈ orbitReps48`.
Simultaneously certifies sharp bounds `1/4` (`N=1`), `3/4` (`N=2`), `3/2` (`N=4`), `6/5` (`N=5`),
and the remaining eight upper bounds in Table 2 for `1 ≤ N ≤ 20`. -/
def baseBoundSq (nc : ℤ) : ℤ :=
  if nc == 1 then 1
  else if nc == 2 then 36
  else if nc == 4 then 576
  else if nc == 5 then 576
  else if nc == 8 then 32^2
  else if nc == 9 then 63^2
  else if nc == 10 then 70^2
  else if nc == 13 then 88^2
  else if nc == 16 then 128^2
  else if nc == 17 then 148^2
  else if nc == 18 then 126^2
  else if nc == 20 then 200^2
  else 0

private def checkBaseMat (P : SL2Zi) : Bool :=
  match factorSL2Fuel 8 P.a P.b P.c P.d with
  | none => false
  | some w =>
    let cw := compileWord w
    let nc := gnorm P.c
    let ac := gmul P.a (gconj P.c)
    let dc := gmul P.d (gconj P.c)
    let bsq := baseBoundSq nc
    orbitReps48Raw.all fun m =>
      let res := evalCompiledRaw m cw
      let lv1 := L4Col1 m.1 m.2.2.1
      let lv2 := L4Col1 res.2.1 res.2.2.2.1
      let f4n := nc * res.1 - (ac.1 * lv1.1 + ac.2 * lv1.2) - (dc.1 * lv2.1 + dc.2 * lv2.2)
      f4n * f4n ≤ bsq

private lemma checkBaseMat_sound (P : SL2Zi) (h : checkBaseMat P = true) (g : SL2Mod8) (hg : g ∈ orbitReps48) :
    (F4N g P) ^ 2 ≤ baseBoundSq (gnorm P.c) := by
  unfold checkBaseMat at h
  cases hw : factorSL2Fuel 8 P.a P.b P.c P.d with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    have hfac : factorSL2 P = w := factorSL2Fuel_sound 8 P w hw
    have hP : SL2Zi.wordMat w = P := by rw [← hfac]; exact wordMat_factorSL2 P
    have hm_mem : (g.a, g.b, g.c, g.d) ∈ orbitReps48Raw := List.mem_map_of_mem hg
    have hg_ok := List.all_eq_true.mp h (g.a, g.b, g.c, g.d) hm_mem
    simp only [decide_eq_true_eq] at hg_ok
    have hsnd := evalCompiledRaw_sound g w
    rw [hP] at hsnd
    have h2a : (evalCompiledRaw (g.a, g.b, g.c, g.d) (compileWord w)).2.1 = (g.mul (mod8 P)).a :=
      congrArg Prod.fst hsnd.2
    have h2c : (evalCompiledRaw (g.a, g.b, g.c, g.d) (compileWord w)).2.2.2.1 = (g.mul (mod8 P)).c :=
      congrArg (fun t => t.2.2.1) hsnd.2
    unfold F4N L4 L1Val4 LiVal4
    rw [← hsnd.1, ← h2a, ← h2c]
    nlinarith

-- The 121 first-octant coprime reduced base matrices (`1 ≤ N(c) ≤ 20`, `0 ≤ c.2 ≤ c.1`, `2*N(a) ≤ N(c)`),
-- split into 4 batches for fast pure-kernel `decide` verification.
private def octantBatch1 : List SL2Zi := [
  ⟨(0, 0), (-1, 0), (1, 0), (0, 0), by decide⟩,
  ⟨(-1, 0), (-1, 0), (1, 1), (0, 1), by decide⟩,
  ⟨(0, -1), (0, 0), (1, 1), (0, 1), by decide⟩,
  ⟨(0, 1), (-1, 1), (1, 1), (0, 1), by decide⟩,
  ⟨(1, 0), (0, 1), (1, 1), (0, 1), by decide⟩,
  ⟨(-1, 0), (0, 0), (2, 0), (-1, 0), by decide⟩,
  ⟨(0, -1), (0, 0), (2, 0), (0, 1), by decide⟩,
  ⟨(0, 1), (-1, 0), (2, 0), (0, 1), by decide⟩,
  ⟨(1, 0), (-1, 0), (2, 0), (-1, 0), by decide⟩,
  ⟨(-1, -1), (-1, 0), (2, 1), (1, 0), by decide⟩,
  ⟨(-1, 0), (0, 0), (2, 1), (-1, 0), by decide⟩,
  ⟨(-1, 1), (-1, 0), (2, 1), (0, 1), by decide⟩,
  ⟨(0, -1), (0, 0), (2, 1), (0, 1), by decide⟩,
  ⟨(0, 1), (0, 0), (2, 1), (0, -1), by decide⟩,
  ⟨(1, -1), (-1, 0), (2, 1), (0, -1), by decide⟩,
  ⟨(1, 0), (0, 0), (2, 1), (1, 0), by decide⟩,
  ⟨(1, 1), (-1, 0), (2, 1), (-1, 0), by decide⟩,
  ⟨(-1, 0), (0, 0), (2, 2), (-1, 0), by decide⟩,
  ⟨(0, -1), (0, 0), (2, 2), (0, 1), by decide⟩,
  ⟨(0, 1), (0, 0), (2, 2), (0, -1), by decide⟩,
  ⟨(1, 0), (0, 0), (2, 2), (1, 0), by decide⟩,
  ⟨(-2, 0), (-1, 0), (3, 0), (1, 0), by decide⟩,
  ⟨(-1, -1), (0, 1), (3, 0), (-2, -1), by decide⟩,
  ⟨(-1, 0), (0, 0), (3, 0), (-1, 0), by decide⟩,
  ⟨(-1, 1), (-1, 0), (3, 0), (1, 1), by decide⟩,
  ⟨(0, -2), (-1, 0), (3, 0), (0, -1), by decide⟩,
  ⟨(0, -1), (0, 0), (3, 0), (0, 1), by decide⟩,
  ⟨(0, 1), (0, 0), (3, 0), (0, -1), by decide⟩,
  ⟨(0, 2), (-1, 0), (3, 0), (0, 1), by decide⟩,
  ⟨(1, -1), (1, 0), (3, 0), (2, 2), by decide⟩
]

private def octantBatch2 : List SL2Zi := [
  ⟨(1, 0), (0, 0), (3, 0), (1, 0), by decide⟩,
  ⟨(1, 1), (0, -1), (3, 0), (-1, -2), by decide⟩,
  ⟨(2, 0), (-1, 0), (3, 0), (-1, 0), by decide⟩,
  ⟨(-2, -1), (-1, 0), (3, 1), (1, 0), by decide⟩,
  ⟨(-1, 0), (0, 0), (3, 1), (-1, 0), by decide⟩,
  ⟨(-1, 2), (-1, 0), (3, 1), (0, 1), by decide⟩,
  ⟨(0, -1), (0, 0), (3, 1), (0, 1), by decide⟩,
  ⟨(0, 1), (0, 0), (3, 1), (0, -1), by decide⟩,
  ⟨(1, -2), (-1, 0), (3, 1), (0, -1), by decide⟩,
  ⟨(1, 0), (0, 0), (3, 1), (1, 0), by decide⟩,
  ⟨(2, 1), (-1, 0), (3, 1), (-1, 0), by decide⟩,
  ⟨(-2, -1), (0, 2), (3, 2), (0, -3), by decide⟩,
  ⟨(-2, 0), (-1, 0), (3, 2), (1, 1), by decide⟩,
  ⟨(-2, 1), (-1, -1), (3, 2), (-1, 2), by decide⟩,
  ⟨(-1, -2), (-1, -1), (3, 2), (2, 1), by decide⟩,
  ⟨(-1, -1), (0, 1), (3, 2), (-1, -2), by decide⟩,
  ⟨(-1, 0), (0, 0), (3, 2), (-1, 0), by decide⟩,
  ⟨(-1, 1), (-1, 0), (3, 2), (0, 2), by decide⟩,
  ⟨(-1, 2), (-2, 1), (3, 2), (1, 3), by decide⟩,
  ⟨(0, -2), (1, 0), (3, 2), (-1, 2), by decide⟩,
  ⟨(0, -1), (0, 0), (3, 2), (0, 1), by decide⟩,
  ⟨(0, 1), (0, 0), (3, 2), (0, -1), by decide⟩,
  ⟨(0, 2), (-1, 0), (3, 2), (-1, 1), by decide⟩,
  ⟨(1, -2), (1, 0), (3, 2), (0, 2), by decide⟩,
  ⟨(1, -1), (1, 0), (3, 2), (1, 3), by decide⟩,
  ⟨(1, 0), (0, 0), (3, 2), (1, 0), by decide⟩,
  ⟨(1, 1), (0, -1), (3, 2), (0, -3), by decide⟩,
  ⟨(1, 2), (0, 1), (3, 2), (1, 1), by decide⟩,
  ⟨(2, -1), (0, 1), (3, 2), (-1, 1), by decide⟩,
  ⟨(2, 0), (1, 0), (3, 2), (2, 1), by decide⟩
]

private def octantBatch3 : List SL2Zi := [
  ⟨(2, 1), (-1, -1), (3, 2), (-1, -2), by decide⟩,
  ⟨(-2, -1), (0, -1), (3, 3), (-1, 2), by decide⟩,
  ⟨(-2, 1), (-1, 1), (3, 3), (2, 1), by decide⟩,
  ⟨(-1, -2), (1, 0), (3, 3), (-2, 1), by decide⟩,
  ⟨(-1, 0), (0, 0), (3, 3), (-1, 0), by decide⟩,
  ⟨(-1, 2), (-1, 1), (3, 3), (1, 2), by decide⟩,
  ⟨(0, -1), (0, 0), (3, 3), (0, 1), by decide⟩,
  ⟨(0, 1), (0, 0), (3, 3), (0, -1), by decide⟩,
  ⟨(1, -2), (0, -1), (3, 3), (2, 1), by decide⟩,
  ⟨(1, 0), (0, 0), (3, 3), (1, 0), by decide⟩,
  ⟨(1, 2), (-1, 1), (3, 3), (-1, 2), by decide⟩,
  ⟨(2, -1), (1, 0), (3, 3), (1, 2), by decide⟩,
  ⟨(2, 1), (-1, 1), (3, 3), (-2, 1), by decide⟩,
  ⟨(-2, -1), (1, 0), (4, 0), (-2, 1), by decide⟩,
  ⟨(-2, 1), (1, 0), (4, 0), (-2, -1), by decide⟩,
  ⟨(-1, -2), (1, 0), (4, 0), (-1, 2), by decide⟩,
  ⟨(-1, 0), (0, 0), (4, 0), (-1, 0), by decide⟩,
  ⟨(-1, 2), (-1, -1), (4, 0), (-1, 2), by decide⟩,
  ⟨(0, -1), (0, 0), (4, 0), (0, 1), by decide⟩,
  ⟨(0, 1), (0, 0), (4, 0), (0, -1), by decide⟩,
  ⟨(1, -2), (1, 0), (4, 0), (1, 2), by decide⟩,
  ⟨(1, 0), (0, 0), (4, 0), (1, 0), by decide⟩,
  ⟨(1, 2), (-1, 1), (4, 0), (1, 2), by decide⟩,
  ⟨(2, -1), (-1, 1), (4, 0), (-2, 1), by decide⟩,
  ⟨(2, 1), (-1, -1), (4, 0), (-2, -1), by decide⟩,
  ⟨(-2, -2), (0, 1), (4, 1), (-1, -1), by decide⟩,
  ⟨(-2, -1), (-1, 1), (4, 1), (1, -2), by decide⟩,
  ⟨(-2, 0), (0, 1), (4, 1), (0, -2), by decide⟩,
  ⟨(-2, 1), (-1, 0), (4, 1), (1, 1), by decide⟩,
  ⟨(-2, 2), (0, 1), (4, 1), (1, -1), by decide⟩
]

private def octantBatch4 : List SL2Zi := [
  ⟨(-1, -2), (-1, 0), (4, 1), (1, -1), by decide⟩,
  ⟨(-1, -1), (0, 1), (4, 1), (-2, -2), by decide⟩,
  ⟨(-1, 0), (0, 0), (4, 1), (-1, 0), by decide⟩,
  ⟨(-1, 1), (-1, 0), (4, 1), (1, 2), by decide⟩,
  ⟨(-1, 2), (0, -1), (4, 1), (-2, 0), by decide⟩,
  ⟨(0, -2), (0, 1), (4, 1), (-2, 0), by decide⟩,
  ⟨(0, -1), (0, 0), (4, 1), (0, 1), by decide⟩,
  ⟨(0, 1), (0, 0), (4, 1), (0, -1), by decide⟩,
  ⟨(0, 2), (0, -1), (4, 1), (-2, -1), by decide⟩,
  ⟨(1, -2), (-1, 1), (4, 1), (-2, -1), by decide⟩,
  ⟨(1, -1), (1, 0), (4, 1), (2, 3), by decide⟩,
  ⟨(1, 0), (0, 0), (4, 1), (1, 0), by decide⟩,
  ⟨(1, 1), (0, -1), (4, 1), (-1, -3), by decide⟩,
  ⟨(1, 2), (-1, 0), (4, 1), (-1, 1), by decide⟩,
  ⟨(2, -2), (0, 1), (4, 1), (-1, 1), by decide⟩,
  ⟨(2, -1), (-1, 0), (4, 1), (-1, -1), by decide⟩,
  ⟨(2, 0), (0, -1), (4, 1), (1, -2), by decide⟩,
  ⟨(2, 1), (0, -1), (4, 1), (0, -2), by decide⟩,
  ⟨(2, 2), (0, 1), (4, 1), (1, 1), by decide⟩,
  ⟨(-3, 0), (1, 1), (4, 2), (-1, -2), by decide⟩,
  ⟨(-2, 1), (0, -1), (4, 2), (-2, 1), by decide⟩,
  ⟨(-1, -2), (0, -1), (4, 2), (1, 2), by decide⟩,
  ⟨(-1, 0), (0, 0), (4, 2), (-1, 0), by decide⟩,
  ⟨(0, -3), (1, 1), (4, 2), (-2, 1), by decide⟩,
  ⟨(0, -1), (0, 0), (4, 2), (0, 1), by decide⟩,
  ⟨(0, 1), (0, 0), (4, 2), (0, -1), by decide⟩,
  ⟨(0, 3), (1, 1), (4, 2), (2, -1), by decide⟩,
  ⟨(1, 0), (0, 0), (4, 2), (1, 0), by decide⟩,
  ⟨(1, 2), (0, -1), (4, 2), (-1, -2), by decide⟩,
  ⟨(2, -1), (0, -1), (4, 2), (2, -1), by decide⟩,
  ⟨(3, 0), (1, 1), (4, 2), (1, 2), by decide⟩
]

private def octantBaseMats : List SL2Zi :=
  octantBatch1 ++ octantBatch2 ++ octantBatch3 ++ octantBatch4

private lemma batch1a_ok : (octantBatch1.take 15).all checkBaseMat = true := by decide
private lemma batch1b_ok : (octantBatch1.drop 15).all checkBaseMat = true := by decide
private lemma batch2a_ok : (octantBatch2.take 15).all checkBaseMat = true := by decide
private lemma batch2b_ok : (octantBatch2.drop 15).all checkBaseMat = true := by decide
private lemma batch3a_ok : (octantBatch3.take 15).all checkBaseMat = true := by decide
private lemma batch3b_ok : (octantBatch3.drop 15).all checkBaseMat = true := by decide
private lemma batch4a_ok : (octantBatch4.take 15).all checkBaseMat = true := by decide
private lemma batch4b_ok : (octantBatch4.drop 15).all checkBaseMat = true := by decide

private lemma batch_split_ok (L : List SL2Zi) (k : Nat)
    (h1 : (L.take k).all checkBaseMat = true) (h2 : (L.drop k).all checkBaseMat = true) :
    L.all checkBaseMat = true := by
  rw [← List.take_append_drop k L, List.all_append, h1, h2]; rfl

private lemma octantBaseMats_ok : octantBaseMats.all checkBaseMat = true := by
  unfold octantBaseMats
  simp only [List.all_append, Bool.and_eq_true,
    batch_split_ok _ 15 batch1a_ok batch1b_ok,
    batch_split_ok _ 15 batch2a_ok batch2b_ok,
    batch_split_ok _ 15 batch3a_ok batch3b_ok,
    batch_split_ok _ 15 batch4a_ok batch4b_ok, and_self]

/-- Helper: `gnorm (gcdG a c) = 1` whenever `a*d - b*c = 1` (re-proved cleanly from `Paper7.gcdG`). -/
private lemma gcdG_norm_one_of_det (a b c d : GInt) (hdet : gsub (gmul a d) (gmul b c) = (1, 0)) :
    gnorm (gcdG a c) = 1 := by
  rw [gcdG.eq_def]
  split_ifs with hc
  · rw [hc, gmul_zero] at hdet
    have hmul : gmul a d = (1, 0) := by
      ext
      · have := congrArg Prod.fst hdet; dsimp [gsub] at this; linarith
      · have := congrArg Prod.snd hdet; dsimp [gsub] at this; linarith
    have hn : gnorm a * gnorm d = 1 := by rw [← gnorm_mul, hmul]; decide
    have ha0 := gnorm_nonneg a; have hd0 := gnorm_nonneg d
    have hd1 : 1 ≤ gnorm d := by
      rcases (by omega : gnorm d = 0 ∨ 1 ≤ gnorm d) with h0 | h1
      · rw [h0, mul_zero] at hn; omega
      · exact h1
    nlinarith
  · set q := (divmodNearest a c).1; set r := (divmodNearest a c).2
    have hspec := divmodNearest_spec a c
    have hdet' : gsub (gmul c (gsub (gmul q d) b)) (gmul (gneg d) r) = (1, 0) := by
      have h1 : a.1 * d.1 - a.2 * d.2 - (b.1 * c.1 - b.2 * c.2) = 1 := congrArg Prod.fst hdet
      have h2 : a.1 * d.2 + a.2 * d.1 - (b.1 * c.2 + b.2 * c.1) = 0 := congrArg Prod.snd hdet
      have s1 : (q.1 * c.1 - q.2 * c.2) + r.1 = a.1 := congrArg Prod.fst hspec
      have s2 : (q.1 * c.2 + q.2 * c.1) + r.2 = a.2 := congrArg Prod.snd hspec
      ext
      · simp only [gsub, gmul, gneg]
        linear_combination h1 + d.1 * s1 - d.2 * s2
      · simp only [gsub, gmul, gneg]
        linear_combination h2 + d.2 * s1 + d.1 * s2
    exact gcdG_norm_one_of_det c (gneg d) r (gsub (gmul q d) b) hdet'
termination_by gnormNat c
decreasing_by exact divmodNearest_normNat_lt a c hc

private def hasOctantCol (a c : GInt) : Bool :=
  octantBaseMats.any fun Q => (Q.a == a) && (Q.c == c)

private def checkOctantComplete : Bool :=
  ([1, 2, 3, 4] : List ℤ).all fun cr =>
    ([0, 1, 2, 3, 4] : List ℤ).all fun ci =>
      let c : GInt := (cr, ci)
      let nc := gnorm c
      if ci ≤ cr && 1 ≤ nc && nc ≤ 20 then
        ([-3, -2, -1, 0, 1, 2, 3] : List ℤ).all fun ar =>
          ([-3, -2, -1, 0, 1, 2, 3] : List ℤ).all fun ai =>
            let a : GInt := (ar, ai)
            if 2 * gnorm a ≤ nc then
              match gcdGFuel 8 a c with
              | none => false
              | some g => if gnorm g == 1 then hasOctantCol a c else true
            else true
      else true

private lemma octant_complete_ok : checkOctantComplete = true := by decide

private lemma mem_octant_of_bounds (P : SL2Zi)
    (hnc_lo : 1 ≤ gnorm P.c) (hnc_hi : gnorm P.c ≤ 20)
    (hred : 2 * gnorm P.a ≤ gnorm P.c) (hc2_lo : 0 ≤ P.c.2) (hc2_hi : P.c.2 ≤ P.c.1) :
    ∃ Q ∈ octantBaseMats, Q.a = P.a ∧ Q.c = P.c := by
  have hc1_mem : P.c.1 ∈ ([1, 2, 3, 4] : List ℤ) := by
    unfold gnorm at hnc_lo hnc_hi
    have h1a : 1 ≤ P.c.1 := by by_contra h; nlinarith
    have h1b : P.c.1 ≤ 4 := by by_contra h; nlinarith
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hc2_mem : P.c.2 ∈ ([0, 1, 2, 3, 4] : List ℤ) := by
    unfold gnorm at hnc_hi
    have h2b : P.c.2 ≤ 4 := by by_contra h; nlinarith
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have ha1_mem : P.a.1 ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) := by
    unfold gnorm at hred hnc_hi
    have h3a : -3 ≤ P.a.1 := by by_contra h; nlinarith
    have h3b : P.a.1 ≤ 3 := by by_contra h; nlinarith
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have ha2_mem : P.a.2 ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) := by
    unfold gnorm at hred hnc_hi
    have h4a : -3 ≤ P.a.2 := by by_contra h; nlinarith
    have h4b : P.a.2 ≤ 3 := by by_contra h; nlinarith
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hcomp := octant_complete_ok
  unfold checkOctantComplete at hcomp
  have h1 := List.all_eq_true.mp hcomp P.c.1 hc1_mem
  have h2 := List.all_eq_true.mp h1 P.c.2 hc2_mem
  have hcond1 : (decide (P.c.2 ≤ P.c.1) && decide (1 ≤ gnorm P.c) && decide (gnorm P.c ≤ 20)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hc2_hi, hnc_lo⟩, hnc_hi⟩
  change (if (decide (P.c.2 ≤ P.c.1) && decide (1 ≤ gnorm P.c) && decide (gnorm P.c ≤ 20)) = true then _ else true) = true at h2
  rw [hcond1] at h2
  simp only [↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 P.a.1 ha1_mem
  have h4 := List.all_eq_true.mp h3 P.a.2 ha2_mem
  have hred' : 2 * gnorm (P.a.1, P.a.2) ≤ gnorm (P.c.1, P.c.2) := hred
  rw [ite_eq_left_iff.mpr (fun h => absurd hred' h)] at h4
  cases hg : gcdGFuel 8 (P.a.1, P.a.2) (P.c.1, P.c.2) with
  | none => simp [hg] at h4
  | some g =>
    simp only [hg] at h4
    have hgn : gnorm g = 1 := by
      rw [← gcdGFuel_sound 8 P.a P.c g hg]
      exact gcdG_norm_one_of_det P.a P.b P.c P.d P.det_eq
    have hgn_b : (gnorm g == 1) = true := by simp [hgn]
    rw [hgn_b] at h4
    simp only [↓reduceIte] at h4
    unfold hasOctantCol at h4
    rw [List.any_eq_true] at h4
    obtain ⟨Q, hQm, hQeq⟩ := h4
    simp only [Bool.and_eq_true, beq_iff_eq] at hQeq
    exact ⟨Q, hQm, hQeq.1, hQeq.2⟩

/-- Reduction of ANY `P : SL2Zi` with `P.c ≠ 0` to `2 * N(a) ≤ N(c)` and first octant `0 ≤ c.2 ≤ c.1`,
preserving `gnorm c` and `(F4N g P)^2`. -/
private lemma reduce_to_octant (g : SL2Mod8) (P : SL2Zi) (hc : P.c ≠ (0, 0)) :
    ∃ (g' : SL2Mod8) (P' : SL2Zi),
      gnorm P'.c = gnorm P.c ∧
      2 * gnorm P'.a ≤ gnorm P'.c ∧
      0 ≤ P'.c.2 ∧ P'.c.2 ≤ P'.c.1 ∧
      (F4N g P) ^ 2 = (F4N g' P') ^ 2 := by
  -- Step 1: Left-shear by `T(-q)` where `q = (divmodNearest P.a P.c).1`
  set q := (divmodNearest P.a P.c).1
  set P1 := SL2Zi.T (gneg q) * P
  set g1 := g.mul (SL2Mod8.T (idx8 q))
  have hP_eq : P = SL2Zi.T q * P1 := by
    have hT0 : SL2Zi.T q * SL2Zi.T (gneg q) = 1 := by
      rw [SL2Zi.T_mul, show gadd q (gneg q) = (0, 0) by ext <;> (simp [gadd, gneg]), SL2Zi.T_zero]
    simp only [P1, ← SL2Zi.mul_assoc', hT0, SL2Zi.one_mul']
  have hF1 : F4N g P = F4N g1 P1 := by
    conv_lhs => rw [hP_eq]
    exact F4N_T_mul_left g q P1
  have hP1c : P1.c = P.c := by
    ext <;> (simp only [P1, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
  have hP1a : P1.a = (divmodNearest P.a P.c).2 := by
    have hsp := divmodNearest_spec P.a P.c
    have h1 : (q.1 * P.c.1 - q.2 * P.c.2) + (divmodNearest P.a P.c).2.1 = P.a.1 := congrArg Prod.fst hsp
    have h2 : (q.1 * P.c.2 + q.2 * P.c.1) + (divmodNearest P.a P.c).2.2 = P.a.2 := congrArg Prod.snd hsp
    ext <;> (simp only [P1, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul, gneg]; linarith)
  have hred1 : 2 * gnorm P1.a ≤ gnorm P1.c := by
    rw [hP1a, hP1c]; exact divmodNearest_norm_le P.a P.c hc
  -- Step 2: Rotate `P1.c` into the first quadrant `c.1 > 0 ∧ c.2 ≥ 0` via right-multiplication by `D_u`
  have hex_quad : ∃ P2 : SL2Zi,
      gnorm P2.c = gnorm P1.c ∧ 2 * gnorm P2.a ≤ gnorm P2.c ∧
      0 < P2.c.1 ∧ 0 ≤ P2.c.2 ∧ F4N g1 P1 = F4N g1 P2 := by
    have hc1_ne : P1.c ≠ (0, 0) := by rw [hP1c]; exact hc
    by_cases h1 : 0 < P1.c.1 ∧ 0 ≤ P1.c.2
    · exact ⟨P1, rfl, hred1, h1.1, h1.2, rfl⟩
    · by_cases h2 : P1.c.1 < 0 ∧ P1.c.2 ≤ 0
      · refine ⟨P1 * SL2Zi.Dm1, ?_, ?_, ?_, ?_, (F4N_mul_Dm1_right g1 P1).symm⟩
        · change gnorm (gadd (gmul P1.c (-1, 0)) (gmul P1.d (0, 0))) = _
          rw [gmul_zero, gadd_zero, gnorm_mul]; simp [gnorm]
        · have ha2 : (P1 * SL2Zi.Dm1).a = gneg P1.a := by
            ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
          have hc2 : (P1 * SL2Zi.Dm1).c = gneg P1.c := by
            ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
          rw [ha2, hc2, gnorm_neg, gnorm_neg]; exact hred1
        · change (gadd (gmul P1.c (-1, 0)) (gmul P1.d (0, 0))).1 > 0
          simp only [gadd, gmul]; omega
        · change (gadd (gmul P1.c (-1, 0)) (gmul P1.d (0, 0))).2 ≥ 0
          simp only [gadd, gmul]; omega
      · by_cases h3 : P1.c.1 ≤ 0 ∧ 0 < P1.c.2
        · -- Multiply by Dmi: (-i)*(r + si) = s - ri has s > 0, -r ≥ 0!
          refine ⟨P1 * SL2Zi.Dmi, ?_, ?_, ?_, ?_, (F4N_mul_Dmi_right g1 P1).symm⟩
          · have hc2 : (P1 * SL2Zi.Dmi).c = gmul (0, -1) P1.c := by
              ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul]; ring)
            rw [hc2, gnorm_mul]; simp [gnorm]
          · have ha2 : (P1 * SL2Zi.Dmi).a = gmul (0, -1) P1.a := by
              ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul]; ring)
            have hc2 : (P1 * SL2Zi.Dmi).c = gmul (0, -1) P1.c := by
              ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul]; ring)
            rw [ha2, hc2, gnorm_mul, gnorm_mul, show gnorm (0, -1) = 1 by decide, one_mul, one_mul]; exact hred1
          · change (gadd (gmul P1.c (0, -1)) (gmul P1.d (0, 0))).1 > 0
            simp only [gadd, gmul]; omega
          · change (gadd (gmul P1.c (0, -1)) (gmul P1.d (0, 0))).2 ≥ 0
            simp only [gadd, gmul]; omega
        · -- Remaining case: P1.c.1 ≥ 0 ∧ P1.c.2 < 0 -> Multiply by Di: i*(r + si) = -s + ri!
          have h4 : 0 ≤ P1.c.1 ∧ P1.c.2 < 0 := by
            have hne : P1.c.1 ≠ 0 ∨ P1.c.2 ≠ 0 := by
              by_contra h0
              exact hc1_ne (Prod.ext (by tauto) (by tauto))
            omega
          refine ⟨P1 * SL2Zi.Di, ?_, ?_, ?_, ?_, (F4N_mul_Di_right g1 P1).symm⟩
          · have hc2 : (P1 * SL2Zi.Di).c = gmul (0, 1) P1.c := by
              ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul]; ring)
            rw [hc2, gnorm_mul]; simp [gnorm]
          · have ha2 : (P1 * SL2Zi.Di).a = gmul (0, 1) P1.a := by
              ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul]; ring)
            have hc2 : (P1 * SL2Zi.Di).c = gmul (0, 1) P1.c := by
              ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul]; ring)
            rw [ha2, hc2, gnorm_mul, gnorm_mul, show gnorm (0, 1) = 1 by decide, one_mul, one_mul]; exact hred1
          · change (gadd (gmul P1.c (0, 1)) (gmul P1.d (0, 0))).1 > 0
            simp only [gadd, gmul]; omega
          · change (gadd (gmul P1.c (0, 1)) (gmul P1.d (0, 0))).2 ≥ 0
            simp only [gadd, gmul]; omega
  obtain ⟨P2, hnc2, hred2, hq1, hq2, hF2⟩ := hex_quad
  -- Step 3: If `P2.c.2 ≤ P2.c.1`, done! Otherwise reflect `(r, s) ↦ (s, r)` via `conjMat (P2 * Dmi)`!
  by_cases hoct : P2.c.2 ≤ P2.c.1
  · exact ⟨g1, P2, by rw [hnc2, hP1c], hred2, hq2, hoct, by rw [hF1, hF2]⟩
  · set P3 := conjMat (P2 * SL2Zi.Dmi)
    have hP3c : P3.c = (P2.c.2, P2.c.1) := by
      ext <;> (simp only [P3, conjMat, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul, gconj]; ring)
    have hP3a : gnorm P3.a = gnorm P2.a := by
      have ha3 : P3.a = gconj (gmul (0, -1) P2.a) := by
        ext <;> (simp only [P3, conjMat, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul, gconj]; ring)
      rw [ha3, gnorm_conj, gnorm_mul]; simp [gnorm]
    have hP3nc : gnorm P3.c = gnorm P2.c := by
      rw [hP3c]; unfold gnorm; ring
    have hF3 : F4N g1.conjMat8 P3 = -F4N g1 P2 := by
      unfold P3; rw [F4N_conj, F4N_mul_Dmi_right]
    refine ⟨g1.conjMat8, P3, by rw [hP3nc, hnc2, hP1c], by rw [hP3a, hP3nc]; exact hred2, ?_, ?_, ?_⟩
    · rw [hP3c]; omega
    · rw [hP3c]; omega
    · rw [hF1, hF2, hF3]; ring

/-- Complete pure-kernel certification of the finite base case `1 ≤ N(c) ≤ 20` (with sharp bounds
at `N = 1, 2, 4, 5`). -/
theorem F4N_base_le_20 (g : SL2Mod8) (P : SL2Zi) (hlo : 1 ≤ gnorm P.c) (hhi : gnorm P.c ≤ 20) :
    (F4N g P) ^ 2 ≤ baseBoundSq (gnorm P.c) := by
  have hc : P.c ≠ (0, 0) := (gnorm_pos_iff P.c).mp (by omega)
  obtain ⟨g', P', hnc, hred, hc2_lo, hc2_hi, hFsq⟩ := reduce_to_octant g P hc
  obtain ⟨Q, hQm, hQa, hQc⟩ := mem_octant_of_bounds P' (by omega) (by omega) hred hc2_lo hc2_hi
  obtain ⟨r, hr_mem, hs, hhs, hgr⟩ := exists_orbitRep48 g'
  have hF_col : F4N g' P' = F4N g' Q := F4N_eq_of_same_col g' P' Q hQa.symm hQc.symm
  have hF_orb : (F4N g' Q) ^ 2 = (F4N r Q) ^ 2 := by
    rw [← hgr, F4N_leftSym g' hs hhs Q]
    cases hs.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]; ring
  have hQ_ok : checkBaseMat Q = true := List.all_eq_true.mp octantBaseMats_ok Q hQm
  have hbd := checkBaseMat_sound Q hQ_ok r hr_mem
  rw [hFsq, hF_col, hF_orb, ← hnc, ← hQc]
  exact hbd

theorem F4N_bound_N1 (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 1) :
    (F4N g P) ^ 2 ≤ 1 := by
  have h := F4N_base_le_20 g P (by omega) (by omega)
  rw [hN] at h; exact h

theorem F4N_bound_N2 (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 2) :
    (F4N g P) ^ 2 ≤ 36 := by
  have h := F4N_base_le_20 g P (by omega) (by omega)
  rw [hN] at h; exact h

theorem F4N_bound_N4 (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 4) :
    (F4N g P) ^ 2 ≤ 576 := by
  have h := F4N_base_le_20 g P (by omega) (by omega)
  rw [hN] at h; exact h

theorem F4N_bound_N5 (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 5) :
    (F4N g P) ^ 2 ≤ 576 := by
  have h := F4N_base_le_20 g P (by omega) (by omega)
  rw [hN] at h; exact h

theorem abs_FReal_bound_N1 (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 1) :
    |FReal g P| ≤ 1 / 4 := by
  have h := F4N_bound_N1 g P hN
  unfold FReal; rw [hN]
  have hR : ((F4N g P : ℝ)) ^ 2 ≤ 1 := by exact_mod_cast h
  have habs : |(F4N g P : ℝ)| ≤ 1 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  rw [abs_div, show |(4 : ℝ) * ((1 : ℤ) : ℝ)| = 4 by norm_num]
  linarith

theorem abs_FReal_bound_N2 (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 2) :
    |FReal g P| ≤ 3 / 4 := by
  have h := F4N_bound_N2 g P hN
  unfold FReal; rw [hN]
  have hR : ((F4N g P : ℝ)) ^ 2 ≤ 6 ^ 2 := by exact_mod_cast h
  have habs : |(F4N g P : ℝ)| ≤ 6 := abs_le_of_sq_le_sq hR (by norm_num)
  rw [abs_div, show |(4 : ℝ) * ((2 : ℤ) : ℝ)| = 8 by norm_num]
  linarith

theorem abs_FReal_bound_N4 (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 4) :
    |FReal g P| ≤ 3 / 2 := by
  have h := F4N_bound_N4 g P hN
  unfold FReal; rw [hN]
  have hR : ((F4N g P : ℝ)) ^ 2 ≤ 24 ^ 2 := by exact_mod_cast h
  have habs : |(F4N g P : ℝ)| ≤ 24 := abs_le_of_sq_le_sq hR (by norm_num)
  rw [abs_div, show |(4 : ℝ) * ((4 : ℤ) : ℝ)| = 16 by norm_num]
  linarith

theorem abs_FReal_bound_N5 (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 5) :
    |FReal g P| ≤ 6 / 5 := by
  have h := F4N_bound_N5 g P hN
  unfold FReal; rw [hN]
  have hR : ((F4N g P : ℝ)) ^ 2 ≤ 24 ^ 2 := by exact_mod_cast h
  have habs : |(F4N g P : ℝ)| ≤ 24 := abs_le_of_sq_le_sq hR (by norm_num)
  rw [abs_div, show |(4 : ℝ) * ((5 : ℤ) : ℝ)| = 20 by norm_num]
  linarith

private lemma F4N_wordMat_eq (g : SL2Mod8) (w : List SL2Zi.Gen) :
    let P := SL2Zi.wordMat w
    let res := evalCompiledRaw (g.a, g.b, g.c, g.d) (compileWord w)
    let ac := gmul P.a (gconj P.c)
    let dc := gmul P.d (gconj P.c)
    let lv1 := L4Col1 g.a g.c
    let lv2 := L4Col1 res.2.1 res.2.2.2.1
    F4N g P = gnorm P.c * res.1 - (ac.1 * lv1.1 + ac.2 * lv1.2) - (dc.1 * lv2.1 + dc.2 * lv2.2) := by
  have hs := evalCompiledRaw_sound g w
  dsimp only at hs ⊢
  unfold F4N L4 L1Val4 LiVal4
  rw [hs.1]
  have h2a : (evalCompiledRaw (g.a, g.b, g.c, g.d) (compileWord w)).2.1 =
      (g.mul (mod8 (SL2Zi.wordMat w))).a := congrArg Prod.fst hs.2
  have h2c : (evalCompiledRaw (g.a, g.b, g.c, g.d) (compileWord w)).2.2.2.1 =
      (g.mul (mod8 (SL2Zi.wordMat w))).c := congrArg (fun x => x.2.2.1) hs.2
  rw [h2a, h2c]

/-- Explicit pure-kernel sharpness witnesses for `N(c) ∈ {1, 2, 4, 5}`, proving that the small-norm
upper bounds `1/4, 3/4, 3/2, 6/5` of `abs_FReal_bound_N{1,2,4,5}` are exact maxima. -/
theorem F4N_sharp_attained_N1_N2_N4_N5 :
    (∃ g : SL2Mod8, ∃ P : SL2Zi, gnorm P.c = 1 ∧ (F4N g P) ^ 2 = 1 ∧ |FReal g P| = 1 / 4) ∧
    (∃ g : SL2Mod8, ∃ P : SL2Zi, gnorm P.c = 2 ∧ (F4N g P) ^ 2 = 36 ∧ |FReal g P| = 3 / 4) ∧
    (∃ g : SL2Mod8, ∃ P : SL2Zi, gnorm P.c = 4 ∧ (F4N g P) ^ 2 = 576 ∧ |FReal g P| = 3 / 2) ∧
    (∃ g : SL2Mod8, ∃ P : SL2Zi, gnorm P.c = 5 ∧ (F4N g P) ^ 2 = 576 ∧ |FReal g P| = 6 / 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, 1, 3, 4, by decide⟩, SL2Zi.wordMat [.S], by decide, ?_, ?_⟩
    · rw [F4N_wordMat_eq]; decide
    · have hf : F4N ⟨0, 1, 3, 4, by decide⟩ (SL2Zi.wordMat [.S]) = 1 := by
        rw [F4N_wordMat_eq]; decide
      have hn : gnorm (SL2Zi.wordMat [.S]).c = 1 := by decide
      unfold FReal; rw [hf, hn]; norm_num
  · refine ⟨⟨1, 2, 1, 3, by decide⟩, SL2Zi.wordMat [.T (0, 1), .S, .T (1, -1), .S], by decide, ?_, ?_⟩
    · rw [F4N_wordMat_eq]; decide
    · have hf : F4N ⟨1, 2, 1, 3, by decide⟩ (SL2Zi.wordMat [.T (0, 1), .S, .T (1, -1), .S]) = 6 := by
        rw [F4N_wordMat_eq]; decide
      have hn : gnorm (SL2Zi.wordMat [.T (0, 1), .S, .T (1, -1), .S]).c = 2 := by decide
      unfold FReal; rw [hf, hn]; norm_num
  · refine ⟨⟨1, 2, 6, 3, by decide⟩, SL2Zi.wordMat [.S, .T (0, -2), .S], by decide, ?_, ?_⟩
    · rw [F4N_wordMat_eq]; decide
    · have hf : F4N ⟨1, 2, 6, 3, by decide⟩ (SL2Zi.wordMat [.S, .T (0, -2), .S]) = -24 := by
        rw [F4N_wordMat_eq]; decide
      have hn : gnorm (SL2Zi.wordMat [.S, .T (0, -2), .S]).c = 4 := by decide
      unfold FReal; rw [hf, hn]; norm_num
  · refine ⟨⟨1, 2, 4, 3, by decide⟩, SL2Zi.wordMat [.T (0, 1), .S, .T (1, -2), .S], by decide, ?_, ?_⟩
    · rw [F4N_wordMat_eq]; decide
    · have hf : F4N ⟨1, 2, 4, 3, by decide⟩ (SL2Zi.wordMat [.T (0, 1), .S, .T (1, -2), .S]) = 24 := by
        rw [F4N_wordMat_eq]; decide
      have hn : gnorm (SL2Zi.wordMat [.T (0, 1), .S, .T (1, -2), .S]).c = 5 := by decide
      unfold FReal; rw [hf, hn]; norm_num

/-! ## 5. Global Strong Induction: `|F_g(P)| ≤ √(N(P.c))` for All `P.c ≠ 0` -/

/-- No Gaussian integer has norm in `{21, 22, 23, 24}`, so `N(c) > 20` implies `N(c) ≥ 25`. -/
private lemma gnorm_ge_25_of_gt_20 (c : GInt) (h : 20 < gnorm c) : 25 ≤ gnorm c := by
  by_contra hlt
  unfold gnorm at h hlt
  have h1a : -4 ≤ c.1 := by by_contra hb; nlinarith
  have h1b : c.1 ≤ 4 := by by_contra hb; nlinarith
  have h2a : -4 ≤ c.2 := by by_contra hb; nlinarith
  have h2b : c.2 ≤ 4 := by by_contra hb; nlinarith
  have hfin : ∀ r s : Fin 9,
      let x : ℤ := (r.1 : ℤ) - 4
      let y : ℤ := (s.1 : ℤ) - 4
      ¬ (20 < x * x + y * y ∧ x * x + y * y < 25) := by decide
  have hf := hfin ⟨(c.1 + 4).toNat, by omega⟩ ⟨(c.2 + 4).toNat, by omega⟩
  simp only at hf
  have hx : ((c.1 + 4).toNat : ℤ) - 4 = c.1 := by omega
  have hy : ((c.2 + 4).toNat : ℤ) - 4 = c.2 := by omega
  rw [hx, hy] at hf
  exact hf ⟨h, by omega⟩

/- After clearing 4xy the inequality is concave in x. Check both endpoints
of [1,r]. Near the start of the induction the small table permits k=3/5. -/
private lemma step_interval {x y k r : ℝ} (hy : 5 ≤ y) (hx : 1 ≤ x)
    (ht : x ≤ r) (hk : 0 ≤ k) (hr : 1 < r)
    (h1 : 0 ≤ (3*y^2-y) - (4*k*y+2) - (2*y^2+2))
    (h2 : 0 ≤ (3*y^2-y)*r - (4*k*y+2)*r^2 - (2*y^2+2)) :
    1/4 + k*x + 1/2*(x/y+y/x+1/(x*y)) ≤ 3/4*y := by
  have hp : 0 < 4*x*y := by
    have : 0 < x := by linarith
    have : 0 < y := by linarith
    positivity
  have hl := add_nonneg (mul_nonneg h1 (sub_nonneg.mpr ht))
    (mul_nonneg h2 (sub_nonneg.mpr hx))
  have hs : 0 ≤ (4*k*y+2)*(r-1)*(x-1)*(r-x) := by
    have : 0 < y := by linarith
    have : 0 ≤ x - 1 := by linarith
    have : 0 ≤ r - x := by linarith
    have : 0 ≤ r - 1 := by linarith
    positivity
  have hq : 0 ≤ (3*y^2-y)*x - (4*k*y+2)*x^2 - (2*y^2+2) := by
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hr)
    linarith only [hl, hs]
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [← sub_nonneg]
  convert div_nonneg hq hp.le using 1
  field_simp
  ring

private lemma step_estimate {x y z : ℝ} (hy : 5 ≤ y) (hx : 1 ≤ x)
    (hred : 2*x^2 ≤ y^2) (hz : z ≤ 3/4*x)
    (hb : 2 < x → y < 25/4 → z ≤ 3/5*x) :
    1/4 + z + 1/2*(x/y+y/x+1/(x*y)) ≤ 3/4*y := by
  have ht : x ≤ 71/100*y := by nlinarith
  by_cases h : x ≤ 2
  · have h' := step_interval (k := 3/4) hy hx h (by norm_num) (by norm_num)
      (by nlinarith) (by nlinarith)
    linarith
  by_cases hbig : 25/4 ≤ y
  · have h' := step_interval (k := 3/4) hy hx ht (by norm_num) (by linarith)
      (by nlinarith) (by
        have hsq : 0 ≤ (y-25/4)^2 := sq_nonneg _
        have hcu := mul_nonneg hsq (sub_nonneg.mpr hbig)
        linarith)
    linarith
  have hz' := hb (by linarith) (by linarith)
  have h' := step_interval (k := 3/5) hy hx ht (by norm_num) (by linarith)
    (by nlinarith) (by
      have hsq : 0 ≤ (y-5)^2 := sq_nonneg _
      have hcu := mul_nonneg hsq (sub_nonneg.mpr hy)
      linarith)
  linarith

private lemma base_coefficient (g : SL2Mod8) (P : SL2Zi)
    (hlo : 1 ≤ gnorm P.c) (hhi : gnorm P.c ≤ 20) :
    |FReal g P| ≤ 3/4 * Real.sqrt (gnorm P.c : ℝ) ∧
    (4 < gnorm P.c → |FReal g P| ≤ 3/5 * Real.sqrt (gnorm P.c : ℝ)) := by
  have hb := F4N_base_le_20 g P hlo hhi
  have hd : (0 : ℝ) < gnorm P.c := by exact_mod_cast hlo
  have table : ∀ i : Fin 21, baseBoundSq i ≤ 9 * (i : ℤ)^3 ∧
      (4 < (i : ℤ) → 25 * baseBoundSq i ≤ 144 * (i : ℤ)^3) := by decide
  let i : Fin 21 := ⟨(gnorm P.c).toNat, by omega⟩
  have hi : (i : ℤ) = gnorm P.c := by simp only [i]; omega
  have hh := table i
  rw [hi] at hh
  constructor
  · have h : (F4N g P : ℝ)^2 ≤ 9 * (gnorm P.c : ℝ)^3 := by exact_mod_cast hb.trans hh.1
    apply abs_le_of_sq_le_sq _ (by positivity)
    unfold FReal
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le, div_le_iff₀ (by positivity)]
    nlinarith
  · intro hn
    have h : (25:ℝ) * (F4N g P : ℝ)^2 ≤ 144 * (gnorm P.c : ℝ)^3 := by
      exact_mod_cast (mul_le_mul_of_nonneg_left hb (by decide : (0:ℤ) ≤ 25)).trans (hh.2 hn)
    apply abs_le_of_sq_le_sq _ (by positivity)
    unfold FReal
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le, div_le_iff₀ (by positivity)]
    nlinarith

private lemma FReal_global_bound_aux :
    ∀ (N : ℕ) (g : SL2Mod8) (P : SL2Zi),
      gnormNat P.c ≤ N → P.c ≠ (0, 0) → |FReal g P| ≤ 3/4 * Real.sqrt (gnorm P.c : ℝ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro g P hN hc
    have hnc_pos : 0 < gnorm P.c := (gnorm_pos_iff P.c).mpr hc
    by_cases hbase : gnorm P.c ≤ 20
    · exact (base_coefficient g P (by omega) hbase).1
    · have hge25 : 25 ≤ gnorm P.c := gnorm_ge_25_of_gt_20 P.c (by omega)
      -- Left-shear `P` so `2 * N(a') ≤ N(c)` while preserving `FReal`!
      set q := (divmodNearest P.a P.c).1
      set P1 := SL2Zi.T (gneg q) * P
      set g1 := g.mul (SL2Mod8.T (idx8 q))
      have hP_eq : P = SL2Zi.T q * P1 := by
        have hT0 : SL2Zi.T q * SL2Zi.T (gneg q) = 1 := by
          rw [SL2Zi.T_mul, show gadd q (gneg q) = (0, 0) by ext <;> (simp [gadd, gneg]), SL2Zi.T_zero]
        simp only [P1, ← SL2Zi.mul_assoc', hT0, SL2Zi.one_mul']
      have hP1c : P1.c = P.c := by
        ext <;> (simp only [P1, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
      have hF_eq : FReal g P = FReal g1 P1 := by
        unfold FReal; rw [hP1c]; congr 1
        have h := F4N_T_mul_left g q P1
        rw [← hP_eq] at h
        exact_mod_cast h
      have hP1a_eq : P1.a = (divmodNearest P.a P.c).2 := by
        have hsp := divmodNearest_spec P.a P.c
        have h1 : (q.1 * P.c.1 - q.2 * P.c.2) + (divmodNearest P.a P.c).2.1 = P.a.1 := congrArg Prod.fst hsp
        have h2 : (q.1 * P.c.2 + q.2 * P.c.1) + (divmodNearest P.a P.c).2.2 = P.a.2 := congrArg Prod.snd hsp
        ext <;> (simp only [P1, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul, gneg]; linarith)
      have hred : 2 * gnorm P1.a ≤ gnorm P1.c := by
        rw [hP1a_eq, hP1c]; exact divmodNearest_norm_le P.a P.c hc
      have ha1_ne : P1.a ≠ (0, 0) := by
        intro ha0
        have hdet := P1.det_eq
        rw [ha0, zero_gmul] at hdet
        have hmul : gmul (gneg P1.b) P1.c = (1, 0) := by
          ext
          · have := congrArg Prod.fst hdet; dsimp [gsub, gmul, gneg] at this ⊢; linarith
          · have := congrArg Prod.snd hdet; dsimp [gsub, gmul, gneg] at this ⊢; linarith
        have hn : gnorm (gneg P1.b) * gnorm P1.c = 1 := by rw [← gnorm_mul, hmul]; decide
        have hb0 := gnorm_nonneg (gneg P1.b)
        rw [hP1c] at hn
        rcases (by omega : gnorm (gneg P1.b) = 0 ∨ 1 ≤ gnorm (gneg P1.b)) with h0 | h1
        · rw [h0, zero_mul] at hn; omega
        · nlinarith
      have hna_pos : 0 < gnorm P1.a := (gnorm_pos_iff P1.a).mpr ha1_ne
      -- Apply the `S`-step recurrence to `(g1, P1)`!
      set P' := SL2Zi.S.inv * P1
      have hP'c : P'.c = gneg P1.a := by
        ext <;> (simp only [P', SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, SL2Zi.S, gadd, gmul, gneg]; ring)
      have hP'nc : gnorm P'.c = gnorm P1.a := by rw [hP'c, gnorm_neg]
      have hP'nat_lt : gnormNat P'.c < N := by
        have hlt : gnorm P'.c < gnorm P.c := by rw [hP'nc]; rw [hP1c] at hred; omega
        rw [← gnormNat_coe P'.c, ← gnormNat_coe P.c] at hlt
        omega
      have hP'c_ne : P'.c ≠ (0, 0) := (gnorm_pos_iff P'.c).mp (by rw [hP'nc]; exact hna_pos)
      have hIH := ih (gnormNat P'.c) hP'nat_lt (g1.mul SL2Mod8.S) P' (le_refl _) hP'c_ne
      rw [hP'nc] at hIH
      have hrec := FReal_S_recurrence g1 P1 ha1_ne (by rw [hP1c]; exact hc)
      -- Bound each term by triangle inequality!
      set x : ℝ := Real.sqrt (gnorm P1.a : ℝ)
      set y : ℝ := Real.sqrt (gnorm P.c : ℝ)
      have hnaR : (0 : ℝ) < (gnorm P1.a : ℝ) := by exact_mod_cast hna_pos
      have hncR : (0 : ℝ) < (gnorm P.c : ℝ) := by exact_mod_cast hnc_pos
      have hx_pos : 0 < x := Real.sqrt_pos.mpr hnaR
      have hy_pos : 0 < y := Real.sqrt_pos.mpr hncR
      have hx_sq : x ^ 2 = (gnorm P1.a : ℝ) := Real.sq_sqrt (le_of_lt hnaR)
      have hy_sq : y ^ 2 = (gnorm P.c : ℝ) := Real.sq_sqrt (le_of_lt hncR)
      have hx1 : 1 ≤ x := by
        have h1 : (1 : ℝ) ≤ (gnorm P1.a : ℝ) := by exact_mod_cast hna_pos
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      have hy5 : 5 ≤ y := by
        have h25 : (25 : ℝ) ≤ (gnorm P.c : ℝ) := by exact_mod_cast hge25
        rw [show (5 : ℝ) = Real.sqrt 25 by norm_num]; exact Real.sqrt_le_sqrt h25
      have hx2 : 2 * x ^ 2 ≤ y ^ 2 := by
        rw [hx_sq, hy_sq]; rw [hP1c] at hred; exact_mod_cast hred
      -- Bound |sVal4 g1 / 4| ≤ 1/4
      have hs_bnd : |(sVal4 g1 : ℝ) / 4| ≤ 1 / 4 := by
        have hs := sVal4_bound g1
        rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
        have habs : |(sVal4 g1 : ℝ)| ≤ 1 := abs_le.mpr ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
        linarith
      -- Bound the three `L4` terms using `abs_L4_le_two_sqrt`!
      have hL1 : |(L4 g1 (gmul P1.a (gconj P1.c)) : ℝ) / (4 * (gnorm P1.c : ℝ))| ≤ x / (2 * y) := by
        rw [abs_div, abs_of_pos (by rw [hP1c]; positivity : (0 : ℝ) < 4 * (gnorm P1.c : ℝ))]
        have h1 := abs_L4_le_two_sqrt g1 (gmul P1.a (gconj P1.c))
        rw [gnorm_mul, gnorm_conj, hP1c] at h1
        have hsq' : Real.sqrt ((gnorm P1.a * gnorm P.c : ℤ) : ℝ) = x * y := by
          push_cast; rw [Real.sqrt_mul (le_of_lt hnaR)]
        rw [hsq'] at h1
        rw [hP1c, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hy_sq]
      have hL2 : |(L4 (g1.mul SL2Mod8.S) (gmul P1.c (gconj P1.a)) : ℝ) / (4 * (gnorm P1.a : ℝ))| ≤ y / (2 * x) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (gnorm P1.a : ℝ))]
        have h1 := abs_L4_le_two_sqrt (g1.mul SL2Mod8.S) (gmul P1.c (gconj P1.a))
        rw [gnorm_mul, gnorm_conj, hP1c] at h1
        have hsq' : Real.sqrt ((gnorm P.c * gnorm P1.a : ℤ) : ℝ) = y * x := by
          push_cast; rw [Real.sqrt_mul (le_of_lt hncR)]
        rw [hsq'] at h1
        rw [div_le_div_iff₀ (by positivity) (by positivity), hP1c]
        nlinarith [hx_sq]
      have hL3 : |(L4 (g1.mul (mod8 P1)) (gconj (gmul P1.a P1.c)) : ℝ) /
          (4 * (gnorm P1.a : ℝ) * (gnorm P1.c : ℝ))| ≤ 1 / (2 * (x * y)) := by
        rw [abs_div, abs_of_pos (by rw [hP1c]; positivity : (0 : ℝ) < 4 * (gnorm P1.a : ℝ) * (gnorm P1.c : ℝ))]
        have h1 := abs_L4_le_two_sqrt (g1.mul (mod8 P1)) (gconj (gmul P1.a P1.c))
        rw [gnorm_conj, gnorm_mul, hP1c] at h1
        have hsq' : Real.sqrt ((gnorm P1.a * gnorm P.c : ℤ) : ℝ) = x * y := by
          push_cast; rw [Real.sqrt_mul (le_of_lt hnaR)]
        rw [hsq'] at h1
        have hxy2 : (x * y) ^ 2 = (gnorm P1.a : ℝ) * (gnorm P.c : ℝ) := by
          rw [mul_pow, hx_sq, hy_sq]
        rw [div_le_div_iff₀ (by rw [hP1c]; positivity) (by positivity), hP1c]
        have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (x * y))
        nlinarith [hmul, hxy2]
      -- Combine via triangle inequality and the improved coefficient!
      have htri : |FReal g1 P1| ≤ (1 : ℝ) / 4 + |FReal (g1.mul SL2Mod8.S) P'| + (1 / 2) * (x / y + y / x + 1 / (x * y)) := by
        rw [hrec]
        have ht1 := abs_sub ((sVal4 g1 : ℝ) / 4 + FReal (g1.mul SL2Mod8.S) P' -
            (L4 g1 (gmul P1.a (gconj P1.c)) : ℝ) / (4 * (gnorm P1.c : ℝ)) -
            (L4 (g1.mul SL2Mod8.S) (gmul P1.c (gconj P1.a)) : ℝ) / (4 * (gnorm P1.a : ℝ)))
            ((L4 (g1.mul (mod8 P1)) (gconj (gmul P1.a P1.c)) : ℝ) /
              (4 * (gnorm P1.a : ℝ) * (gnorm P1.c : ℝ)))
        have ht2 := abs_sub ((sVal4 g1 : ℝ) / 4 + FReal (g1.mul SL2Mod8.S) P' -
            (L4 g1 (gmul P1.a (gconj P1.c)) : ℝ) / (4 * (gnorm P1.c : ℝ)))
            ((L4 (g1.mul SL2Mod8.S) (gmul P1.c (gconj P1.a)) : ℝ) / (4 * (gnorm P1.a : ℝ)))
        have ht3 := abs_sub ((sVal4 g1 : ℝ) / 4 + FReal (g1.mul SL2Mod8.S) P')
            ((L4 g1 (gmul P1.a (gconj P1.c)) : ℝ) / (4 * (gnorm P1.c : ℝ)))
        have ht4 := abs_add_le ((sVal4 g1 : ℝ) / 4) (FReal (g1.mul SL2Mod8.S) P')
        have hsum : x / (2 * y) + y / (2 * x) + 1 / (2 * (x * y)) =
            (1 / 2) * (x / y + y / x + 1 / (x * y)) := by ring
        linarith
      rw [hF_eq]
      refine htri.trans (step_estimate hy5 hx1 hx2 hIH ?_)
      intro h1 h2
      have h4 : 4 < gnorm P'.c := by
        rw [hP'nc]
        have : (4:ℝ) < (gnorm P1.a : ℝ) := by nlinarith
        exact_mod_cast this
      have h20 : gnorm P'.c ≤ 20 := by
        rw [hP'nc]
        have : (gnorm P1.a : ℝ) ≤ 20 := by nlinarith
        exact_mod_cast this
      have hbase' := (base_coefficient (g1.mul SL2Mod8.S) P' (by omega) h20).2 h4
      rw [hP'nc] at hbase'
      exact hbase'

/-- The uniform three-quarter coefficient is attained at denominator norm four. -/
theorem FReal_three_quarters (g : SL2Mod8) (P : SL2Zi) (hc : P.c ≠ (0, 0)) :
    |FReal g P| ≤ 3/4 * Real.sqrt (gnorm P.c : ℝ) :=
  FReal_global_bound_aux (gnormNat P.c) g P (le_refl _) hc

/-- **MAIN THEOREM OF MODULE 2 (Global Normalized Remainder Bound).**
For EVERY state `g ∈ SL_2(Z[i]/(2+2i))` and EVERY matrix `P ∈ SL_2(Z[i])` with `P.c ≠ 0`:
    `|F_g(P)| ≤ √(N(P.c))`! -/
theorem FReal_global_bound (g : SL2Mod8) (P : SL2Zi) (hc : P.c ≠ (0, 0)) :
    |FReal g P| ≤ Real.sqrt (gnorm P.c : ℝ) := by
  linarith [FReal_three_quarters g P hc, Real.sqrt_nonneg (gnorm P.c : ℝ)]

/-- Pure-integer equivalent of `FReal_global_bound`: `(F4N g P)^2 ≤ 16 * N(P.c)^3`. -/
theorem F4N_global_bound (g : SL2Mod8) (P : SL2Zi) (hc : P.c ≠ (0, 0)) :
    (F4N g P) ^ 2 ≤ 16 * (gnorm P.c) ^ 3 := by
  have hR := FReal_global_bound g P hc
  have hnc_pos : (0 : ℝ) < (gnorm P.c : ℝ) := by exact_mod_cast (gnorm_pos_iff P.c).mpr hc
  have hsq : (FReal g P) ^ 2 ≤ (Real.sqrt (gnorm P.c : ℝ)) ^ 2 := by
    nlinarith [abs_nonneg (FReal g P), sq_abs (FReal g P)]
  rw [Real.sq_sqrt (le_of_lt hnc_pos)] at hsq
  unfold FReal at hsq
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (4 * (gnorm P.c : ℝ)) ^ 2)] at hsq
  have hZ : ((F4N g P : ℝ)) ^ 2 ≤ 16 * (gnorm P.c : ℝ) ^ 3 := by nlinarith
  exact_mod_cast hZ

end Paper20
