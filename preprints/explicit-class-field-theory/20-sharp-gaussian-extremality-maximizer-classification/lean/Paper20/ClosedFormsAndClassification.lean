import Paper20.ShortestVectorSplitting

/-!
# Paper 20, Module 4: Exact 12 Closed Forms, Sharp Extremality, Complete Maximizer Classification, and Sharp `4/5` Spectral Gap

Proves completely end-to-end inside the pure Lean 4 kernel (`0` sorry, `0` nonstandard axioms):
1. Unified 3-term cocycle factorization `M(u, n, t) = T(u) * [[-1, 0], [n, -1]] * T(-t) * S^{-1}`
   establishing ALL 12 exact closed forms `K_+(n^{-1}, r + s*i)` simultaneously for all primary
   `c = r + s*i` and all `n ∈ {1, -1, i, -i, ±1 ± i, ±2, ±2i}`.
2. Sharp lower bound `(√N(c) - 1) / 4 ≤ M(c)` and unconditional attainment of `M(c)` by at least
   one unit in `{-1, i, -i}` for all primary `c`.
3. **Theorem A (`sharp_gaussian_extremality_large`):** For EVERY `M ∈ SL_2(Z[i])` with primary
   first column `(a, c)` and `N(c) ≥ 4225`: `|K_+(M)| ≤ M(c)`.
4. **Theorem B (`maximizer_classification_large`, `maximizer_iff_large`,
   `maximizer_purely_unit_of_abs_s_ge_4`, `maximizer_five_regimes_large`):**
   For EVERY `M ∈ SL_2(Z[i])` with primary first column `(a, c)` and `N(c) ≥ 4225`,
   exact `↔` classification of all maximizers `|K_+(M)| = M(c)` inside
   `S_5 = {-1, i, -i, (2i)^{-1}, (-2i)^{-1}}` across all 5 regimes of `(r, s)`.
5. **Theorem C (`s5_pairwise_distinct`):** For every primary `c` with `N(c) > 9`, the 5 residue
   classes `{-1, i, -i, (2i)^{-1}, (-2i)^{-1}}` are pairwise distinct modulo `c`.
6. **Theorem D (`second_tier_four_fifths_upper_all`, `second_tier_four_fifths_attained`,
   `second_tier_strict_gap_large`):**
   - Unconditional ALL-`N(c) ≥ 5` second-tier upper bound
     `|K_+(M)| ≤ (4/5) * M(c) + 2 * N(c)^{1/4} + 2` for every `a mod c ∉ S_5`.
   - Unconditional infinite matching lower-bound family `c_m = 1 + 20*m` (`m ≥ 1`) with
     `a_m ≡ (1 + 2i)^{-1} (mod c_m)`, `a_m ∉ S_5`, `M(c_m) = 5*m`, and `K_+(M_m) = 4*m = (4/5)*M(c_m)`.
   - Strict gap `|K_+(M)| < M(c)` outside `S_5` for all `N(c) ≥ 4225`.
-/

namespace Paper20

open Paper7

/-! ## 1. Sharp Piecewise Envelope `MVal`, Arithmetic Helpers, and Residue Congruence Predicates -/

/-- Exact sharp piecewise extremal envelope
`M(r + s*i) = max(|s|/2, |r - s - 1|/4, |-r - s + 1|/4)`. -/
def MVal (c : GInt) : ℤ :=
  max (|c.2| / 2) (max (|c.1 - c.2 - 1| / 4) (|-c.1 - c.2 + 1| / 4))

/-- Exact mod-4 parity indicator `ε_4(c) ∈ {0, 1}` (`0` if `4 ∣ s`, `1` if `s ≡ 2 (mod 4)`). -/
def eps4 (c : GInt) : ℤ :=
  if c.2 % 4 = 0 then 0 else 1

/-- Exact mod-8 sign indicator `δ_2(c) ∈ {-1, 0, 1}` (scaled by `2` in closed forms) for primary `c = r + s*i`. -/
def delta2Twice (c : GInt) : ℤ :=
  if c.2 % 4 = 0 then 0
  else if ((c.1 - c.2 - 1) / 4) % 2 = 0 then 1 else -1

/-- Divisibility in `Z[i]`: `c ∣ z` iff `∃ q, z = q * c`. -/
def GDiv (c z : GInt) : Prop := ∃ q : GInt, z = gmul q c

/-- Congruence `a ≡ k (mod c)` in `Z[i]`. -/
def GCong (c a k : GInt) : Prop := GDiv c (gsub a k)

/-- Inverse-congruence `n * a ≡ 1 (mod c)` in `Z[i]`. -/
def GInvCong (c a n : GInt) : Prop := GDiv c (gsub (gmul n a) (1, 0))

/-- Membership of `a mod c` in the 5-class candidate superset
`S_5 = {-1, i, -i, (2i)^{-1}, (-2i)^{-1}}` (which contains the exact maximizer set `M(c)` for all `N(c) > 289`). -/
def InS5 (a c : GInt) : Prop :=
  GCong c a (-1, 0) ∨ GCong c a (0, 1) ∨ GCong c a (0, -1) ∨
  GInvCong c a (0, 2) ∨ GInvCong c a (0, -2)

/-- Membership of `a mod c` in the 3-unit locus `{-1, i, -i}`. -/
def InUnits3 (a c : GInt) : Prop :=
  GCong c a (-1, 0) ∨ GCong c a (0, 1) ∨ GCong c a (0, -1)

private lemma mul_abs_ediv (x d : ℤ) (hd : 0 < d) (hm : x % d = 0) :
    d * (|x| / d) = |x| := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hm
  rw [hk, abs_mul, abs_of_pos hd, Int.mul_ediv_cancel_left _ (ne_of_gt hd)]

private lemma abs_ediv_eq (x d : ℤ) (hd : 0 < d) (hm : x % d = 0) :
    |x / d| = |x| / d := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hm
  rw [hk, abs_mul, abs_of_pos hd, Int.mul_ediv_cancel_left _ (ne_of_gt hd),
      Int.mul_ediv_cancel_left _ (ne_of_gt hd)]

private lemma MVal_nonneg (c : GInt) : 0 ≤ MVal c := by
  unfold MVal
  exact le_trans (Int.ediv_nonneg (abs_nonneg c.2) (by decide)) (le_max_left _ _)

private lemma MVal_bounds_coords (c : GInt) (hc : IsPrimary c) :
    2 * |c.2| ≤ 4 * MVal c ∧
    |c.1 - c.2 - 1| ≤ 4 * MVal c ∧
    |-c.1 - c.2 + 1| ≤ 4 * MVal c ∧
    |c.1 - 1| + |c.2| ≤ 4 * MVal c := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords c hc
  have hd0 : 2 * (|c.2| / 2) = |c.2| := mul_abs_ediv c.2 2 (by decide) hmod2
  have hd1 : 4 * (|c.1 - c.2 - 1| / 4) = |c.1 - c.2 - 1| :=
    mul_abs_ediv (c.1 - c.2 - 1) 4 (by decide) hmod4
  have hd2 : 4 * (|-c.1 - c.2 + 1| / 4) = |-c.1 - c.2 + 1| :=
    mul_abs_ediv (-c.1 - c.2 + 1) 4 (by decide) (by omega)
  have hM0 : |c.2| / 2 ≤ MVal c := by unfold MVal; exact le_max_left _ _
  have hM1 : |c.1 - c.2 - 1| / 4 ≤ MVal c := by
    unfold MVal; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hM2 : |-c.1 - c.2 + 1| / 4 ≤ MVal c := by
    unfold MVal; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h0 : 2 * |c.2| ≤ 4 * MVal c := by linarith
  have h1 : |c.1 - c.2 - 1| ≤ 4 * MVal c := by linarith
  have h2 : |-c.1 - c.2 + 1| ≤ 4 * MVal c := by linarith
  have hsum : |c.1 - 1| + |c.2| ≤ 4 * MVal c := by
    have ha1 := le_abs_self (c.1 - c.2 - 1)
    have ha2 := neg_le_abs (c.1 - c.2 - 1)
    have hb1 := le_abs_self (-c.1 - c.2 + 1)
    have hb2 := neg_le_abs (-c.1 - c.2 + 1)
    rcases le_or_gt 0 (c.1 - 1) with hx | hx <;> rcases le_or_gt 0 c.2 with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
    · rw [abs_of_nonneg hx, abs_of_neg hy]; linarith
    · rw [abs_of_neg hx, abs_of_nonneg hy]; linarith
    · rw [abs_of_neg hx, abs_of_neg hy]; linarith
  exact ⟨h0, h1, h2, hsum⟩

theorem MVal_lower_bound (c : GInt) (hc : IsPrimary c) :
    (Real.sqrt (gnorm c : ℝ) - 1) / 4 ≤ (MVal c : ℝ) := by
  have hsum := (MVal_bounds_coords c hc).2.2.2
  have htri : |c.1| + |c.2| ≤ 4 * MVal c + 1 := by
    have h1 : |c.1| ≤ |c.1 - 1| + 1 := by
      rcases le_or_gt 0 c.1 with hx | hx <;> rcases le_or_gt 0 (c.1 - 1) with hy | hy
      · rw [abs_of_nonneg hx, abs_of_nonneg hy]; omega
      · rw [abs_of_nonneg hx, abs_of_neg hy]; omega
      · rw [abs_of_neg hx, abs_of_nonneg hy]; omega
      · rw [abs_of_neg hx, abs_of_neg hy]; omega
    linarith
  have htriR : |(c.1 : ℝ)| + |(c.2 : ℝ)| ≤ 4 * (MVal c : ℝ) + 1 := by
    have h : ((|c.1| + |c.2| : ℤ) : ℝ) ≤ ((4 * MVal c + 1 : ℤ) : ℝ) := by exact_mod_cast htri
    simpa only [Int.cast_add, Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using h
  have hM_nn : (0 : ℝ) ≤ 4 * (MVal c : ℝ) + 1 := by
    have : 0 ≤ |(c.1 : ℝ)| + |(c.2 : ℝ)| := by positivity
    linarith
  have hsq : Real.sqrt (gnorm c : ℝ) ≤ 4 * (MVal c : ℝ) + 1 := by
    have hle : (gnorm c : ℝ) ≤ (4 * (MVal c : ℝ) + 1) ^ 2 := by
      have h1 : (gnorm c : ℝ) ≤ (|(c.1 : ℝ)| + |(c.2 : ℝ)|) ^ 2 := by
        unfold gnorm; push_cast
        have := sq_abs (c.1 : ℝ); have := sq_abs (c.2 : ℝ)
        nlinarith [abs_nonneg (c.1 : ℝ), abs_nonneg (c.2 : ℝ)]
      nlinarith [abs_nonneg (c.1 : ℝ), abs_nonneg (c.2 : ℝ)]
    rw [← Real.sqrt_sq hM_nn]
    exact Real.sqrt_le_sqrt hle
  linarith

/-! ## 2. Unified 3-Term Cocycle Engine for All 12 Closed Forms -/

/-- Exact canonical representatives `rep8G : Fin 8 → GInt` of `Z[i]/(2+2i)`. -/
def rep8G (k : Fin 8) : GInt :=
  match k.1 with
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (-1, 0)
  | 4 => (0, 1) | 5 => (1, 1) | 6 => (0, -1) | _ => (-1, 1)

lemma idx8_rep8G (k : Fin 8) : idx8 (rep8G k) = k := by revert k; decide

/-- Base matrix `P_n = [[-1, 0], [n, -1]] ∈ SL_2(Z[i])`. -/
def matPn (n : GInt) : SL2Zi :=
  ⟨(-1, 0), (0, 0), n, (-1, 0), by ext <;> simp [gsub, gmul]⟩

/-- Unified 3-term witness matrix `M(u, n, t) = T(u) * P_n * T(-t) * S^{-1}` with first column
`(u * (n * t + 1) - t, n * t + 1)`. -/
def matInvWitness (u n t : GInt) : SL2Zi :=
  SL2Zi.T u * matPn n * SL2Zi.T (gneg t) * SL2Zi.S.inv

lemma matInvWitness_col1 (u n t : GInt) :
    (matInvWitness u n t).a = gsub (gmul u (gadd (gmul n t) (1, 0))) t ∧
    (matInvWitness u n t).c = gadd (gmul n t) (1, 0) := by
  constructor <;>
    (ext <;> (simp only [matInvWitness, matPn, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, SL2Zi.inv, SL2Zi.S,
      gadd, gsub, gmul, gneg]; ring))

/-- Exact closed-form 5-term cocycle value `W4g 1 (matInvWitness u n t)` for ALL `u, n, t : GInt`. -/
theorem W4g_matInvWitness (u n t : GInt) :
    let gu := SL2Mod8.T (idx8 u)
    let guS := (gu.mul SL2Mod8.S).mul SL2Mod8.Dm1
    let gun := ((guS.mul (SL2Mod8.T (idx8 n))).mul SL2Mod8.S).mul SL2Mod8.Dm1
    let gunt := gun.mul (SL2Mod8.T (idx8 (gneg t)))
    W4g SL2Mod8.one (matInvWitness u n t) =
      sVal4 gu + (n.1 * L1Val4 guS + n.2 * LiVal4 guS) +
      sVal4 (guS.mul (SL2Mod8.T (idx8 n))) +
      ((-t.1) * L1Val4 gun + (-t.2) * LiVal4 gun) + sVal4 gunt := by
  have hSinv : SL2Zi.S.inv = SL2Zi.S * SL2Zi.Dm1 := by ext <;> decide
  have hPn : matPn n = SL2Zi.S * SL2Zi.Dm1 * SL2Zi.T n * SL2Zi.S * SL2Zi.Dm1 := by
    ext <;> (simp only [matPn, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, SL2Zi.Dm1, SL2Zi.T, gadd, gmul]; ring)
  unfold matInvWitness
  rw [hPn, hSinv]
  simp only [W4g_mul, W4g_S, W4g_T, (W4g_Du_zero _).1, mod8_mul, mod8_T, mod8_S, mod8_Dm1,
    SL2Mod8.one_mul, ← SL2Mod8.mul_assoc, LVal4_one_zero, gneg]
  ring

/-- Helper: if two matrices `M1, M2` have primary first columns with `M1.c = M2.c` and
`c ∣ (M1.a - M2.a)`, then `KPlusMat M1 = KPlusMat M2`. -/
lemma KPlusMat_eq_of_cong (M1 M2 : SL2Zi)
    (ha1 : IsPrimary M1.a) (hc1 : IsPrimary M1.c)
    (ha2 : IsPrimary M2.a) (hc_eq : M1.c = M2.c)
    (hcong : GCong M1.c M1.a M2.a) :
    KPlusMat M1 = KPlusMat M2 := by
  obtain ⟨q, hq⟩ := hcong
  have hq0 : idx8 q = 0 := by
    have h := congrArg idx8 hq
    rw [idx8_gsub, idx8_gmul] at h
    unfold IsPrimary at ha1 ha2 hc1
    rw [ha1, ha2, hc1] at h
    generalize idx8 q = iq at h ⊢; revert iq h; decide
  have hcoord : (q.1 + q.2) % 4 = 0 ∧ (-q.1 + q.2) % 4 = 0 := by
    rw [idx8_eq_mod4] at hq0
    have hfin : ∀ u0 v0 : Fin 4, idx8Mod4 u0 v0 = 0 → (u0.1 = 0 ∧ v0.1 = 0) ∨ (u0.1 = 2 ∧ v0.1 = 2) := by decide
    have hm := hfin (mod4Fin q.1) (mod4Fin q.2) hq0
    unfold mod4Fin at hm; simp only at hm
    have := Int.emod_nonneg q.1 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos q.1 (by decide : (0 : ℤ) < 4)
    have := Int.emod_nonneg q.2 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos q.2 (by decide : (0 : ℤ) < 4)
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  set w : GInt := ((q.1 + q.2) / 4, (-q.1 + q.2) / 4)
  have hw : gmul (2, 2) w = q := by ext <;> (simp only [w, gmul]; omega)
  set M1' := SL2Zi.T (gmul (2, 2) w) * M2
  have hM1'a : M1'.a = M1.a := by
    have ha1_eq : M1.a = gadd M2.a (gmul q M1.c) := by
      have h1 := congrArg Prod.fst hq; have h2 := congrArg Prod.snd hq
      ext <;> (simp only [gadd, gsub, gmul] at h1 h2 ⊢; linarith)
    rw [ha1_eq, ← hw, hc_eq]
    ext <;> (simp only [M1', SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
  have hM1'c : M1'.c = M1.c := by
    rw [hc_eq]; ext <;> (simp only [M1', SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)
  have hW : W128 M1 = W128 M2 := by
    have hsame := W128_eq_of_same_col M1 M1' ha1 hc1 hM1'a.symm hM1'c.symm
    rw [hsame, W128_shift_21i w M2]
  unfold KPlusMat; rw [hW]

/-- General residue-class lifting bridge: every primary modulus `c` and invertible residue class
`k mod c` (witnessed by `d * k ≡ 1 (mod c)`) lifts to a matrix `M ∈ SL_2(Z[i])` with primary
first column `(M.a, c)` and `M.a ≡ k (mod c)`. -/
theorem lift_coprime_to_primary_SL2 (c k : GInt) (hc : IsPrimary c)
    (hu : ∃ d : GInt, GInvCong c k d) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a k := by
  obtain ⟨d, q, hq⟩ := hu
  set t : GInt := gsub (1, 0) k
  set a : GInt := gadd k (gmul t c)
  set b : GInt := gadd q (gmul d t)
  have hdet : gsub (gmul a d) (gmul b c) = (1, 0) := by
    have h1 : d.1 * k.1 - d.2 * k.2 - 1 = q.1 * c.1 - q.2 * c.2 := congrArg Prod.fst hq
    have h2 : d.1 * k.2 + d.2 * k.1 - 0 = q.1 * c.2 + q.2 * c.1 := congrArg Prod.snd hq
    ext
    · simp only [a, b, t, gadd, gsub, gmul]; linarith
    · simp only [a, b, t, gadd, gsub, gmul]; linarith
  have ha_prim : IsPrimary a := by
    unfold IsPrimary at hc ⊢
    simp only [a, t, idx8_gadd, idx8_gmul, idx8_gsub, hc]
    have h1 : idx8 (1, 0) = 1 := by decide
    rw [h1]
    generalize idx8 k = ik; revert ik; decide
  have hcong : GCong c a k := by
    refine ⟨t, ?_⟩
    ext <;> (simp only [a, gadd, gsub, gmul]; ring)
  exact ⟨⟨a, b, c, d, hdet⟩, ha_prim, rfl, hcong⟩

/-- Well-definedness of the residue-class symbol `K_+(k, c)` on `(Z[i]/cZ[i])^×`:
every primary modulus `c` and invertible residue class `k mod c` admits a primary `SL_2(Z[i])`
lift, and all such lifts yield the same integer `KPlusMat M`. -/
theorem exists_unique_KPlus_of_coprime (c k : GInt) (hc : IsPrimary c)
    (hu : ∃ d : GInt, GInvCong c k d) :
    ∃ v : ℤ,
      (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a k ∧ KPlusMat M = v) ∧
      (∀ M : SL2Zi, IsPrimary M.a → M.c = c → GCong c M.a k → KPlusMat M = v) := by
  obtain ⟨M0, ha0, hc0, hcong0⟩ := lift_coprime_to_primary_SL2 c k hc hu
  refine ⟨KPlusMat M0, ⟨M0, ha0, hc0, hcong0, rfl⟩, ?_⟩
  intro M haM hcM hcongM
  have hdiff : GCong M.c M.a M0.a := by
    rw [hcM]
    obtain ⟨q1, hq1⟩ := hcongM
    obtain ⟨q2, hq2⟩ := hcong0
    refine ⟨gsub q1 q2, ?_⟩
    have h1 : M.a.1 - k.1 = q1.1 * c.1 - q1.2 * c.2 := congrArg Prod.fst hq1
    have h2 : M.a.2 - k.2 = q1.1 * c.2 + q1.2 * c.1 := congrArg Prod.snd hq1
    have h3 : M0.a.1 - k.1 = q2.1 * c.1 - q2.2 * c.2 := congrArg Prod.fst hq2
    have h4 : M0.a.2 - k.2 = q2.1 * c.2 + q2.2 * c.1 := congrArg Prod.snd hq2
    ext <;> (simp only [gsub, gmul]; linarith)
  exact KPlusMat_eq_of_cong M M0 haM (by rw [hcM]; exact hc) ha0 (hcM.trans hc0.symm) hdiff

/-- Cancellation of `2` modulo any primary Gaussian integer `c`: `c ∣ 2*z → c ∣ z`. -/
lemma GDiv_cancel_two (c z : GInt) (hc : IsPrimary c) (h2 : GDiv c (gmul (2, 0) z)) :
    GDiv c z := by
  obtain ⟨q, hq⟩ := h2
  have h1 : 2 * z.1 = q.1 * c.1 - q.2 * c.2 := by
    have := congrArg Prod.fst hq; dsimp [gmul] at this; linarith
  have h2' : 2 * z.2 = q.1 * c.2 + q.2 * c.1 := by
    have := congrArg Prod.snd hq; dsimp [gmul] at this; linarith
  obtain ⟨hc1, hc2⟩ := primary_coords c hc
  have hc1_odd : c.1 % 2 = 1 := by omega
  have hq1_ev : q.1 % 2 = 0 := by
    have hm1 : (q.1 * c.1 - q.2 * c.2) % 2 = 0 := by rw [← h1]; omega
    have hmul1 : (q.1 * c.1) % 2 = q.1 % 2 := by
      rw [Int.mul_emod, hc1_odd]; omega
    have hmul2 : (q.2 * c.2) % 2 = 0 := by
      rw [Int.mul_emod, hc2]; simp
    omega
  have hq2_ev : q.2 % 2 = 0 := by
    have hm2 : (q.1 * c.2 + q.2 * c.1) % 2 = 0 := by rw [← h2']; omega
    have hmul1 : (q.1 * c.2) % 2 = 0 := by
      rw [Int.mul_emod, hc2]; simp
    have hmul2 : (q.2 * c.1) % 2 = q.2 % 2 := by
      rw [Int.mul_emod, hc1_odd]; omega
    omega
  have hq1_eq : q.1 = 2 * (q.1 / 2) := by omega
  have hq2_eq : q.2 = 2 * (q.2 / 2) := by omega
  refine ⟨(q.1 / 2, q.2 / 2), ?_⟩
  ext
  · simp only [gmul]; rw [hq1_eq, hq2_eq] at h1; linarith
  · simp only [gmul]; rw [hq1_eq, hq2_eq] at h2'; linarith

/-- Cancellation of any norm-`1, 2, 4` factor `n` modulo any primary `c`. -/
lemma GDiv_cancel_of_norm124 (c n z : GInt) (hc : IsPrimary c)
    (hn : gnorm n = 1 ∨ gnorm n = 2 ∨ gnorm n = 4) (h : GDiv c (gmul n z)) :
    GDiv c z := by
  obtain ⟨q, hq⟩ := h
  have hmul_conj : gmul (gnorm n, 0) z = gmul (gmul q (gconj n)) c := by
    have h1 : gmul (gconj n) (gmul n z) = gmul (gconj n) (gmul q c) := congrArg (gmul (gconj n)) hq
    have h2 : gmul (gconj n) (gmul n z) = gmul (gnorm n, 0) z := by
      ext <;> (simp only [gmul, gconj, gnorm]; ring)
    have h3 : gmul (gconj n) (gmul q c) = gmul (gmul q (gconj n)) c := by
      ext <;> (simp only [gmul]; ring)
    rw [← h2, ← h3]; exact h1
  rcases hn with h1 | h2 | h4
  · refine ⟨gmul q (gconj n), ?_⟩
    rw [h1, one_gmul] at hmul_conj; exact hmul_conj
  · apply GDiv_cancel_two c z hc
    refine ⟨gmul q (gconj n), ?_⟩
    rw [h2] at hmul_conj; exact hmul_conj
  · apply GDiv_cancel_two c z hc
    apply GDiv_cancel_two c (gmul (2, 0) z) hc
    refine ⟨gmul q (gconj n), ?_⟩
    rw [h4] at hmul_conj
    have h22 : gmul (2, 0) (gmul (2, 0) z) = gmul (4, 0) z := by ext <;> (simp only [gmul]; ring)
    rw [h22]; exact hmul_conj

/-- Given primary `c` and any `n` with `c - 1 = n * t`, `matInvWitness (rep8G (idx8 (1 + t))) n t`
has primary first column `(a, c)` with `n * a ≡ 1 (mod c)`. -/
lemma matInvWitness_valid (n t : GInt) (hc : IsPrimary (gadd (gmul n t) (1, 0))) :
    let u := rep8G (idx8 (gadd (1, 0) t))
    let W := matInvWitness u n t
    IsPrimary W.a ∧ W.c = gadd (gmul n t) (1, 0) ∧ GInvCong W.c W.a n := by
  set u := rep8G (idx8 (gadd (1, 0) t))
  set W := matInvWitness u n t
  obtain ⟨hWa, hWc⟩ := matInvWitness_col1 u n t
  refine ⟨?_, hWc, ?_⟩
  · unfold IsPrimary at hc ⊢
    rw [hWa, idx8_gsub, idx8_gmul, hc, show idx8 u = idx8 (gadd (1, 0) t) from idx8_rep8G _, idx8_gadd]
    generalize idx8 t = it; revert it; decide
  · refine ⟨gsub (gmul u n) (1, 0), ?_⟩
    rw [hWa, hWc]; ext <;> (simp only [gadd, gsub, gmul]; ring)

/-- Helper: reduce `KPlusMat M` to `W4g 1 (matInvWitness u n t) / 4` whenever `GInvCong M.c M.a n`
and `M.c = n * t + 1` for `gnorm n ∈ {1, 2, 4}`. -/
private lemma KPlusMat_eq_witness (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (n t : GInt) (hn : gnorm n = 1 ∨ gnorm n = 2 ∨ gnorm n = 4)
    (ht : gadd (gmul n t) (1, 0) = M.c) (hinv : GInvCong M.c M.a n) :
    4 * KPlusMat M = W4g SL2Mod8.one (matInvWitness (rep8G (idx8 (gadd (1, 0) t))) n t) := by
  have hc' : IsPrimary (gadd (gmul n t) (1, 0)) := by rw [ht]; exact hc
  obtain ⟨hWa, hWc, hWinv⟩ := matInvWitness_valid n t hc'
  set W := matInvWitness (rep8G (idx8 (gadd (1, 0) t))) n t
  have hWc_eq : M.c = W.c := by rw [hWc, ht]
  have hcong : GCong M.c M.a W.a := by
    apply GDiv_cancel_of_norm124 M.c n (gsub M.a W.a) hc hn
    obtain ⟨q1, hq1⟩ := hinv
    obtain ⟨q2, hq2⟩ := hWinv
    rw [← hWc_eq] at hq2
    refine ⟨gsub q1 q2, ?_⟩
    have h1 : gmul n (gsub M.a W.a) = gsub (gsub (gmul n M.a) (1, 0)) (gsub (gmul n W.a) (1, 0)) := by
      ext <;> (simp only [gsub, gmul]; ring)
    rw [h1, hq1, hq2]
    ext <;> (simp only [gsub, gmul]; ring)
  have hK := KPlusMat_eq_of_cong M W ha hc hWa hWc_eq hcong
  rw [hK, ← W4g_one_eq_four_KPlus W hWa (by rw [← hWc_eq]; exact hc)]

/-! ### Exact Evaluation of All 12 Closed Forms via Pure-Kernel `decide` on `idx8 t : Fin 8` -/

/-- Pure `Fin 8` formula evaluator for the constant part + linear slopes `(A, B)` of
`W4g 1 (matInvWitness (rep8G (idx8 (1 + t))) n t) = A*t.1 + B*t.2 + C(idx8 t)`. -/
private def witnessEval4 (n : GInt) (it : Fin 8) : ℤ × ℤ × ℤ :=
  let u8 := add8 1 it
  let gu := SL2Mod8.T u8
  let guS := (gu.mul SL2Mod8.S).mul SL2Mod8.Dm1
  let gun := ((guS.mul (SL2Mod8.T (idx8 n))).mul SL2Mod8.S).mul SL2Mod8.Dm1
  let gunt := gun.mul (SL2Mod8.T (neg8 it))
  let c0 := sVal4 gu + (n.1 * L1Val4 guS + n.2 * LiVal4 guS) +
            sVal4 (guS.mul (SL2Mod8.T (idx8 n))) + sVal4 gunt
  (-L1Val4 gun, -LiVal4 gun, c0)

private lemma W4g_matInvWitness_eq_eval4 (n t : GInt) :
    let ev := witnessEval4 n (idx8 t)
    W4g SL2Mod8.one (matInvWitness (rep8G (idx8 (gadd (1, 0) t))) n t) =
      ev.1 * t.1 + ev.2.1 * t.2 + ev.2.2 := by
  have hu : idx8 (rep8G (idx8 (gadd (1, 0) t))) = add8 1 (idx8 t) := by
    rw [idx8_rep8G, idx8_gadd]; rfl
  have hnt : idx8 (gneg t) = neg8 (idx8 t) := idx8_gneg t
  rw [W4g_matInvWitness]
  simp only [witnessEval4, hu, hnt]
  ring

/-- **Exact Closed Forms for ALL 4 Unit Residues `k ∈ {1, -1, i, -i}`.** -/
theorem KPlus_unit_exact (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    (GCong M.c M.a (1, 0) → KPlusMat M = 0) ∧
    (GCong M.c M.a (-1, 0) → KPlusMat M = M.c.2 / 2) ∧
    (GCong M.c M.a (0, 1) → KPlusMat M = (M.c.1 - M.c.2 - 1) / 4) ∧
    (GCong M.c M.a (0, -1) → KPlusMat M = (-M.c.1 - M.c.2 + 1) / 4) := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords M.c hc
  have h_1 : ∀ it : Fin 8, idx8 (gadd (1, 0) (rep8G it)) = 1 → witnessEval4 (1, 0) it = (0, 0, 0) := by decide
  have h_m1 : ∀ it : Fin 8, idx8 (gsub (1, 0) (rep8G it)) = 1 → witnessEval4 (-1, 0) it = (0, -2, 0) := by decide
  have h_mi : ∀ it : Fin 8, idx8 (gadd (gmul (0, -1) (rep8G it)) (1, 0)) = 1 →
      witnessEval4 (0, -1) it = (1, 1, 0) := by decide
  have h_i : ∀ it : Fin 8, idx8 (gadd (gmul (0, 1) (rep8G it)) (1, 0)) = 1 →
      witnessEval4 (0, 1) it = (-1, 1, 0) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hcong
    set t : GInt := gsub M.c (1, 0)
    have ht : gadd (gmul (1, 0) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gsub, gmul]; ring)
    have hinv : GInvCong M.c M.a (1, 0) := by
      obtain ⟨q, hq⟩ := hcong; exact ⟨q, by rw [one_gmul]; exact hq⟩
    have h4 := KPlusMat_eq_witness M ha hc (1, 0) t (Or.inl (by decide)) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    have hit : idx8 (gadd (1, 0) (rep8G (idx8 t))) = 1 := by
      rw [idx8_gadd, idx8_rep8G, ← idx8_gadd]; have : gadd (1, 0) t = M.c := by
        ext <;> (simp only [t, gadd, gsub]; ring)
      rw [this]; exact hc
    rw [h_1 (idx8 t) hit] at h4; simp only at h4; omega
  · intro hcong
    set t : GInt := gsub (1, 0) M.c
    have ht : gadd (gmul (-1, 0) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gsub, gmul]; ring)
    have hinv : GInvCong M.c M.a (-1, 0) := by
      obtain ⟨q, hq⟩ := hcong; refine ⟨gneg q, ?_⟩
      have h1 : gsub (gmul (-1, 0) M.a) (1, 0) = gneg (gsub M.a (-1, 0)) := by
        ext <;> (simp only [gsub, gmul, gneg]; ring)
      rw [h1, hq]; ext <;> (simp only [gmul, gneg]; ring)
    have h4 := KPlusMat_eq_witness M ha hc (-1, 0) t (Or.inl (by decide)) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    have hit : idx8 (gsub (1, 0) (rep8G (idx8 t))) = 1 := by
      rw [idx8_gsub, idx8_rep8G, ← idx8_gsub]; have : gsub (1, 0) t = M.c := by
        ext <;> (simp only [t, gsub]; ring)
      rw [this]; exact hc
    rw [h_m1 (idx8 t) hit] at h4; simp only [t, gsub] at h4; omega
  · intro hcong
    set t : GInt := gmul (0, 1) (gsub M.c (1, 0))
    have ht : gadd (gmul (0, -1) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gsub, gmul]; ring)
    have hinv : GInvCong M.c M.a (0, -1) := by
      obtain ⟨q, hq⟩ := hcong; refine ⟨gmul (0, -1) q, ?_⟩
      have h1 : gsub (gmul (0, -1) M.a) (1, 0) = gmul (0, -1) (gsub M.a (0, 1)) := by
        ext <;> (simp only [gsub, gmul]; ring)
      rw [h1, hq]; ext <;> (simp only [gmul]; ring)
    have h4 := KPlusMat_eq_witness M ha hc (0, -1) t (Or.inl (by decide)) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    have hit : idx8 (gadd (gmul (0, -1) (rep8G (idx8 t))) (1, 0)) = 1 := by
      rw [idx8_gadd, idx8_gmul, idx8_rep8G, ← idx8_gmul, ← idx8_gadd, ht]; exact hc
    rw [h_mi (idx8 t) hit] at h4; simp only [t, gmul, gsub] at h4; omega
  · intro hcong
    set t : GInt := gmul (0, -1) (gsub M.c (1, 0))
    have ht : gadd (gmul (0, 1) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gsub, gmul]; ring)
    have hinv : GInvCong M.c M.a (0, 1) := by
      obtain ⟨q, hq⟩ := hcong; refine ⟨gmul (0, 1) q, ?_⟩
      have h1 : gsub (gmul (0, 1) M.a) (1, 0) = gmul (0, 1) (gsub M.a (0, -1)) := by
        ext <;> (simp only [gsub, gmul]; ring)
      rw [h1, hq]; ext <;> (simp only [gmul]; ring)
    have h4 := KPlusMat_eq_witness M ha hc (0, 1) t (Or.inl (by decide)) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    have hit : idx8 (gadd (gmul (0, 1) (rep8G (idx8 t))) (1, 0)) = 1 := by
      rw [idx8_gadd, idx8_gmul, idx8_rep8G, ← idx8_gmul, ← idx8_gadd, ht]; exact hc
    rw [h_i (idx8 t) hit] at h4; simp only [t, gmul, gsub] at h4; omega

/-- Helper: exact `Fin 8` classification of `idx8 t` when both coordinates of `t` are even. -/
private lemma idx8_of_both_even (t : GInt) (h1 : t.1 % 2 = 0) (h2 : t.2 % 2 = 0) :
    ((t.1 + t.2) % 4 = 0 → idx8 t = 0) ∧ ((t.1 + t.2) % 4 ≠ 0 → idx8 t = 2) := by
  rw [idx8_eq_mod4]
  have ha := Int.emod_nonneg t.1 (by decide : (4 : ℤ) ≠ 0); have hb := Int.emod_lt_of_pos t.1 (by decide : (0 : ℤ) < 4)
  have hc := Int.emod_nonneg t.2 (by decide : (4 : ℤ) ≠ 0); have hd := Int.emod_lt_of_pos t.2 (by decide : (0 : ℤ) < 4)
  have hf0 : ∀ u0 v0 : Fin 4, u0.1 % 2 = 0 → v0.1 % 2 = 0 → (u0.1 + v0.1) % 4 = 0 → idx8Mod4 u0 v0 = 0 := by decide
  have hf2 : ∀ u0 v0 : Fin 4, u0.1 % 2 = 0 → v0.1 % 2 = 0 → (u0.1 + v0.1) % 4 ≠ 0 → idx8Mod4 u0 v0 = 2 := by decide
  constructor <;> intro hsum
  · exact hf0 (mod4Fin t.1) (mod4Fin t.2) (by unfold mod4Fin; dsimp; omega)
      (by unfold mod4Fin; dsimp; omega) (by unfold mod4Fin; dsimp; omega)
  · exact hf2 (mod4Fin t.1) (mod4Fin t.2) (by unfold mod4Fin; dsimp; omega)
      (by unfold mod4Fin; dsimp; omega) (by unfold mod4Fin; dsimp; omega)

/-- **Exact Closed Forms for ALL 4 Norm-2 Inverses `n ∈ {1+i, 1-i, -1+i, -1-i}`.** -/
theorem KPlus_norm2_inv_exact (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    (GInvCong M.c M.a (1, 1) → KPlusMat M = (M.c.2 + 2 * eps4 M.c) / 4) ∧
    (GInvCong M.c M.a (1, -1) → KPlusMat M = (M.c.2 - 2 * eps4 M.c) / 4) ∧
    (GInvCong M.c M.a (-1, 1) → KPlusMat M = (-M.c.2 - 2 * eps4 M.c) / 4) ∧
    (GInvCong M.c M.a (-1, -1) → KPlusMat M = (-M.c.2 + 2 * eps4 M.c) / 4) := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords M.c hc
  have h11 : witnessEval4 (1, 1) 0 = (1, 1, 0) ∧ witnessEval4 (1, 1) 2 = (1, 1, 2) := by decide
  have h1m : witnessEval4 (1, -1) 0 = (-1, 1, 0) ∧ witnessEval4 (1, -1) 2 = (-1, 1, -2) := by decide
  have hm1 : witnessEval4 (-1, 1) 0 = (-1, 1, 0) ∧ witnessEval4 (-1, 1) 2 = (-1, 1, -2) := by decide
  have hmm : witnessEval4 (-1, -1) 0 = (1, 1, 0) ∧ witnessEval4 (-1, -1) 2 = (1, 1, 2) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hinv
    set t : GInt := ((M.c.1 - 1 + M.c.2) / 2, (M.c.2 - (M.c.1 - 1)) / 2)
    have ht : gadd (gmul (1, 1) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gmul]; omega)
    have h4 := KPlusMat_eq_witness M ha hc (1, 1) t (Or.inr (Or.inl (by decide))) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    have hev1 : t.1 % 2 = 0 := by dsimp [t]; omega
    have hev2 : t.2 % 2 = 0 := by dsimp [t]; omega
    unfold eps4
    by_cases hs4 : M.c.2 % 4 = 0
    · have h0 := (idx8_of_both_even t hev1 hev2).1 (by dsimp [t]; omega)
      rw [h0, h11.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
    · have h2 := (idx8_of_both_even t hev1 hev2).2 (by dsimp [t]; omega)
      rw [h2, h11.2] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
  · intro hinv
    set t : GInt := ((M.c.1 - 1 - M.c.2) / 2, (M.c.1 - 1 + M.c.2) / 2)
    have ht : gadd (gmul (1, -1) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gmul]; omega)
    have h4 := KPlusMat_eq_witness M ha hc (1, -1) t (Or.inr (Or.inl (by decide))) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    have hev1 : t.1 % 2 = 0 := by dsimp [t]; omega
    have hev2 : t.2 % 2 = 0 := by dsimp [t]; omega
    unfold eps4
    by_cases hs4 : M.c.2 % 4 = 0
    · have h0 := (idx8_of_both_even t hev1 hev2).1 (by dsimp [t]; omega)
      rw [h0, h1m.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
    · have h2 := (idx8_of_both_even t hev1 hev2).2 (by dsimp [t]; omega)
      rw [h2, h1m.2] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
  · intro hinv
    set t : GInt := ((M.c.2 - (M.c.1 - 1)) / 2, -(M.c.1 - 1 + M.c.2) / 2)
    have ht : gadd (gmul (-1, 1) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gmul]; omega)
    have h4 := KPlusMat_eq_witness M ha hc (-1, 1) t (Or.inr (Or.inl (by decide))) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    have hev1 : t.1 % 2 = 0 := by dsimp [t]; omega
    have hev2 : t.2 % 2 = 0 := by dsimp [t]; omega
    unfold eps4
    by_cases hs4 : M.c.2 % 4 = 0
    · have h0 := (idx8_of_both_even t hev1 hev2).1 (by dsimp [t]; omega)
      rw [h0, hm1.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
    · have h2 := (idx8_of_both_even t hev1 hev2).2 (by dsimp [t]; omega)
      rw [h2, hm1.2] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
  · intro hinv
    set t : GInt := (-(M.c.1 - 1 + M.c.2) / 2, ((M.c.1 - 1) - M.c.2) / 2)
    have ht : gadd (gmul (-1, -1) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gmul]; omega)
    have h4 := KPlusMat_eq_witness M ha hc (-1, -1) t (Or.inr (Or.inl (by decide))) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    have hev1 : t.1 % 2 = 0 := by dsimp [t]; omega
    have hev2 : t.2 % 2 = 0 := by dsimp [t]; omega
    unfold eps4
    by_cases hs4 : M.c.2 % 4 = 0
    · have h0 := (idx8_of_both_even t hev1 hev2).1 (by dsimp [t]; omega)
      rw [h0, hmm.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
    · have h2 := (idx8_of_both_even t hev1 hev2).2 (by dsimp [t]; omega)
      rw [h2, hmm.2] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega

/-- Exact `Fin 8` value of `idx8 t` when `t` has both coordinates even or both odd (for norm-4 inverses). -/
private lemma idx8_norm4_parity (t : GInt) :
    (t.1 % 2 = 0 ∧ t.2 % 2 = 0 → idx8 t = 0 ∨ idx8 t = 2) ∧
    (t.1 % 2 = 1 ∧ t.2 % 2 = 1 →
      ((t.1 - t.2) % 4 = 0 → idx8 t = 5) ∧
      ((t.1 - t.2) % 4 ≠ 0 → idx8 t = 7)) := by
  constructor
  · intro ⟨h1, h2⟩
    by_cases hs : (t.1 + t.2) % 4 = 0
    · exact Or.inl ((idx8_of_both_even t h1 h2).1 hs)
    · exact Or.inr ((idx8_of_both_even t h1 h2).2 hs)
  · intro ⟨hp1, hp2⟩
    rw [idx8_eq_mod4]
    have h1 := Int.emod_nonneg t.1 (by decide : (4 : ℤ) ≠ 0); have h2 := Int.emod_lt_of_pos t.1 (by decide : (0 : ℤ) < 4)
    have h3 := Int.emod_nonneg t.2 (by decide : (4 : ℤ) ≠ 0); have h4 := Int.emod_lt_of_pos t.2 (by decide : (0 : ℤ) < 4)
    have hf5 : ∀ u0 v0 : Fin 4, u0.1 % 2 = 1 → v0.1 % 2 = 1 → (u0.1 + 4 - v0.1) % 4 = 0 → idx8Mod4 u0 v0 = 5 := by decide
    have hf7 : ∀ u0 v0 : Fin 4, u0.1 % 2 = 1 → v0.1 % 2 = 1 → (u0.1 + 4 - v0.1) % 4 ≠ 0 → idx8Mod4 u0 v0 = 7 := by decide
    constructor <;> intro hdiff
    · exact hf5 (mod4Fin t.1) (mod4Fin t.2) (by unfold mod4Fin; dsimp; omega)
        (by unfold mod4Fin; dsimp; omega) (by unfold mod4Fin; dsimp; omega)
    · exact hf7 (mod4Fin t.1) (mod4Fin t.2) (by unfold mod4Fin; dsimp; omega)
        (by unfold mod4Fin; dsimp; omega) (by unfold mod4Fin; dsimp; omega)

/-- **Exact Closed Forms for ALL 4 Norm-4 Inverses `n ∈ {2, -2, 2i, -2i}`.** -/
theorem KPlus_norm4_inv_exact (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    (GInvCong M.c M.a (2, 0) → KPlusMat M = (-M.c.2 + 2 * delta2Twice M.c) / 4) ∧
    (GInvCong M.c M.a (-2, 0) → KPlusMat M = (M.c.2 + 2 * delta2Twice M.c) / 4) ∧
    (GInvCong M.c M.a (0, 2) → KPlusMat M = (M.c.1 - 1 - 2 * delta2Twice M.c) / 4) ∧
    (GInvCong M.c M.a (0, -2) → KPlusMat M = (1 - M.c.1 - 2 * delta2Twice M.c) / 4) := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords M.c hc
  have h20 : witnessEval4 (2, 0) 0 = (0, -2, 0) ∧ witnessEval4 (2, 0) 2 = (0, -2, 0) ∧
      witnessEval4 (2, 0) 5 = (0, -2, 2) ∧ witnessEval4 (2, 0) 7 = (0, -2, -2) := by decide
  have hm20 : witnessEval4 (-2, 0) 0 = (0, -2, 0) ∧ witnessEval4 (-2, 0) 2 = (0, -2, 0) ∧
      witnessEval4 (-2, 0) 5 = (0, -2, 2) ∧ witnessEval4 (-2, 0) 7 = (0, -2, -2) := by decide
  have h02 : witnessEval4 (0, 2) 0 = (0, -2, 0) ∧ witnessEval4 (0, 2) 2 = (0, -2, 0) ∧
      witnessEval4 (0, 2) 5 = (0, -2, 2) ∧ witnessEval4 (0, 2) 7 = (0, -2, -2) := by decide
  have h0m2 : witnessEval4 (0, -2) 0 = (0, -2, 0) ∧ witnessEval4 (0, -2) 2 = (0, -2, 0) ∧
      witnessEval4 (0, -2) 5 = (0, -2, 2) ∧ witnessEval4 (0, -2) 7 = (0, -2, -2) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hinv
    set t : GInt := ((M.c.1 - 1) / 2, M.c.2 / 2)
    have ht : gadd (gmul (2, 0) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gmul]; omega)
    have h4 := KPlusMat_eq_witness M ha hc (2, 0) t (Or.inr (Or.inr (by decide))) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    unfold delta2Twice
    by_cases hs4 : M.c.2 % 4 = 0
    · have hpar : t.1 % 2 = 0 ∧ t.2 % 2 = 0 := by dsimp [t]; omega
      rcases (idx8_norm4_parity t).1 hpar with h0 | h2
      · rw [h0, h20.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
      · rw [h2, h20.2.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
    · have hpar : t.1 % 2 = 1 ∧ t.2 % 2 = 1 := by dsimp [t]; omega
      by_cases hq : ((M.c.1 - M.c.2 - 1) / 4) % 2 = 0
      · have h5 := (idx8_norm4_parity t).2 hpar |>.1 (by dsimp [t]; omega)
        rw [h5, h20.2.2.1] at h4; simp only [hs4, hq, ↓reduceIte]; simp only [t] at h4; omega
      · have h7 := (idx8_norm4_parity t).2 hpar |>.2 (by dsimp [t]; omega)
        rw [h7, h20.2.2.2] at h4; simp only [hs4, hq, ↓reduceIte]; simp only [t] at h4; omega
  · intro hinv
    set t : GInt := (-(M.c.1 - 1) / 2, -M.c.2 / 2)
    have ht : gadd (gmul (-2, 0) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gmul]; omega)
    have h4 := KPlusMat_eq_witness M ha hc (-2, 0) t (Or.inr (Or.inr (by decide))) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    unfold delta2Twice
    by_cases hs4 : M.c.2 % 4 = 0
    · have hpar : t.1 % 2 = 0 ∧ t.2 % 2 = 0 := by dsimp [t]; omega
      rcases (idx8_norm4_parity t).1 hpar with h0 | h2
      · rw [h0, hm20.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
      · rw [h2, hm20.2.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
    · have hpar : t.1 % 2 = 1 ∧ t.2 % 2 = 1 := by dsimp [t]; omega
      by_cases hq : ((M.c.1 - M.c.2 - 1) / 4) % 2 = 0
      · have h5 := (idx8_norm4_parity t).2 hpar |>.1 (by dsimp [t]; omega)
        rw [h5, hm20.2.2.1] at h4; simp only [hs4, hq, ↓reduceIte]; simp only [t] at h4; omega
      · have h7 := (idx8_norm4_parity t).2 hpar |>.2 (by dsimp [t]; omega)
        rw [h7, hm20.2.2.2] at h4; simp only [hs4, hq, ↓reduceIte]; simp only [t] at h4; omega
  · intro hinv
    set t : GInt := (M.c.2 / 2, -(M.c.1 - 1) / 2)
    have ht : gadd (gmul (0, 2) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gmul]; omega)
    have h4 := KPlusMat_eq_witness M ha hc (0, 2) t (Or.inr (Or.inr (by decide))) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    unfold delta2Twice
    by_cases hs4 : M.c.2 % 4 = 0
    · have hpar : t.1 % 2 = 0 ∧ t.2 % 2 = 0 := by dsimp [t]; omega
      rcases (idx8_norm4_parity t).1 hpar with h0 | h2
      · rw [h0, h02.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
      · rw [h2, h02.2.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
    · have hpar : t.1 % 2 = 1 ∧ t.2 % 2 = 1 := by dsimp [t]; omega
      by_cases hq : ((M.c.1 - M.c.2 - 1) / 4) % 2 = 0
      · have h7 := (idx8_norm4_parity t).2 hpar |>.2 (by dsimp [t]; omega)
        rw [h7, h02.2.2.2] at h4; simp only [hs4, hq, ↓reduceIte]; simp only [t] at h4; omega
      · have h5 := (idx8_norm4_parity t).2 hpar |>.1 (by dsimp [t]; omega)
        rw [h5, h02.2.2.1] at h4; simp only [hs4, hq, ↓reduceIte]; simp only [t] at h4; omega
  · intro hinv
    set t : GInt := (-M.c.2 / 2, (M.c.1 - 1) / 2)
    have ht : gadd (gmul (0, -2) t) (1, 0) = M.c := by ext <;> (simp only [t, gadd, gmul]; omega)
    have h4 := KPlusMat_eq_witness M ha hc (0, -2) t (Or.inr (Or.inr (by decide))) ht hinv
    rw [W4g_matInvWitness_eq_eval4] at h4
    unfold delta2Twice
    by_cases hs4 : M.c.2 % 4 = 0
    · have hpar : t.1 % 2 = 0 ∧ t.2 % 2 = 0 := by dsimp [t]; omega
      rcases (idx8_norm4_parity t).1 hpar with h0 | h2
      · rw [h0, h0m2.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
      · rw [h2, h0m2.2.1] at h4; simp only [hs4, ↓reduceIte]; simp only [t] at h4; omega
    · have hpar : t.1 % 2 = 1 ∧ t.2 % 2 = 1 := by dsimp [t]; omega
      by_cases hq : ((M.c.1 - M.c.2 - 1) / 4) % 2 = 0
      · have h7 := (idx8_norm4_parity t).2 hpar |>.2 (by dsimp [t]; omega)
        rw [h7, h0m2.2.2.2] at h4; simp only [hs4, hq, ↓reduceIte]; simp only [t] at h4; omega
      · have h5 := (idx8_norm4_parity t).2 hpar |>.1 (by dsimp [t]; omega)
        rw [h5, h0m2.2.2.1] at h4; simp only [hs4, hq, ↓reduceIte]; simp only [t] at h4; omega

/-! ## 3. Attainment on Units, Strict Bounds for Norm-2/4 Inverses, and Pairwise Distinctness -/

/-- For EVERY primary `c`, `MVal c` is attained by at least one unit in `{-1, i, -i}`. -/
theorem MVal_attained_on_units (c : GInt) (hc : IsPrimary c) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ InUnits3 M.a c ∧ |KPlusMat M| = MVal c := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords c hc
  set t_m1 := gsub (1, 0) c
  have ht_m1 : gadd (gmul (-1, 0) t_m1) (1, 0) = c := by ext <;> (simp only [t_m1, gadd, gsub, gmul]; ring)
  set W_m1 := matInvWitness (rep8G (idx8 (gadd (1, 0) t_m1))) (-1, 0) t_m1
  obtain ⟨hWa_m1, hWc_m1, hWi_m1⟩ := matInvWitness_valid (-1, 0) t_m1 (by rw [ht_m1]; exact hc)
  rw [ht_m1] at hWc_m1
  have hCg_m1 : GCong W_m1.c W_m1.a (-1, 0) := by
    obtain ⟨q, hq⟩ := hWi_m1; refine ⟨gneg q, ?_⟩
    have h1 : gsub W_m1.a (-1, 0) = gneg (gsub (gmul (-1, 0) W_m1.a) (1, 0)) := by
      ext <;> (simp only [gsub, gmul, gneg]; ring)
    rw [h1, hq]; ext <;> (simp only [gmul, gneg]; ring)
  have hK_m1 : KPlusMat W_m1 = c.2 / 2 := by
    have := (KPlus_unit_exact W_m1 hWa_m1 (by rw [hWc_m1]; exact hc)).2.1 hCg_m1
    rw [hWc_m1] at this; exact this
  set t_i := gmul (0, 1) (gsub c (1, 0))
  have ht_i : gadd (gmul (0, -1) t_i) (1, 0) = c := by ext <;> (simp only [t_i, gadd, gsub, gmul]; ring)
  set W_i := matInvWitness (rep8G (idx8 (gadd (1, 0) t_i))) (0, -1) t_i
  obtain ⟨hWa_i, hWc_i, hWi_i⟩ := matInvWitness_valid (0, -1) t_i (by rw [ht_i]; exact hc)
  rw [ht_i] at hWc_i
  have hCg_i : GCong W_i.c W_i.a (0, 1) := by
    obtain ⟨q, hq⟩ := hWi_i; refine ⟨gmul (0, 1) q, ?_⟩
    have h1 : gsub W_i.a (0, 1) = gmul (0, 1) (gsub (gmul (0, -1) W_i.a) (1, 0)) := by
      ext <;> (simp only [gsub, gmul]; ring)
    rw [h1, hq]; ext <;> (simp only [gmul]; ring)
  have hK_i : KPlusMat W_i = (c.1 - c.2 - 1) / 4 := by
    have := (KPlus_unit_exact W_i hWa_i (by rw [hWc_i]; exact hc)).2.2.1 hCg_i
    rw [hWc_i] at this; exact this
  set t_mi := gmul (0, -1) (gsub c (1, 0))
  have ht_mi : gadd (gmul (0, 1) t_mi) (1, 0) = c := by ext <;> (simp only [t_mi, gadd, gsub, gmul]; ring)
  set W_mi := matInvWitness (rep8G (idx8 (gadd (1, 0) t_mi))) (0, 1) t_mi
  obtain ⟨hWa_mi, hWc_mi, hWi_mi⟩ := matInvWitness_valid (0, 1) t_mi (by rw [ht_mi]; exact hc)
  rw [ht_mi] at hWc_mi
  have hCg_mi : GCong W_mi.c W_mi.a (0, -1) := by
    obtain ⟨q, hq⟩ := hWi_mi; refine ⟨gmul (0, -1) q, ?_⟩
    have h1 : gsub W_mi.a (0, -1) = gmul (0, -1) (gsub (gmul (0, 1) W_mi.a) (1, 0)) := by
      ext <;> (simp only [gsub, gmul]; ring)
    rw [h1, hq]; ext <;> (simp only [gmul]; ring)
  have hK_mi : KPlusMat W_mi = (-c.1 - c.2 + 1) / 4 := by
    have := (KPlus_unit_exact W_mi hWa_mi (by rw [hWc_mi]; exact hc)).2.2.2 hCg_mi
    rw [hWc_mi] at this; exact this
  have habs_m1 : |c.2 / 2| = |c.2| / 2 := abs_ediv_eq c.2 2 (by decide) hmod2
  have habs_i : |(c.1 - c.2 - 1) / 4| = |c.1 - c.2 - 1| / 4 :=
    abs_ediv_eq (c.1 - c.2 - 1) 4 (by decide) hmod4
  have habs_mi : |(-c.1 - c.2 + 1) / 4| = |-c.1 - c.2 + 1| / 4 :=
    abs_ediv_eq (-c.1 - c.2 + 1) 4 (by decide) (by omega)
  unfold MVal
  by_cases h1 : max (|c.1 - c.2 - 1| / 4) (|-c.1 - c.2 + 1| / 4) ≤ |c.2| / 2
  · refine ⟨W_m1, hWa_m1, hWc_m1, Or.inl (by rw [← hWc_m1]; exact hCg_m1), ?_⟩
    rw [hK_m1, habs_m1, max_eq_left h1]
  · by_cases h2 : |-c.1 - c.2 + 1| / 4 ≤ |c.1 - c.2 - 1| / 4
    · refine ⟨W_i, hWa_i, hWc_i, Or.inr (Or.inl (by rw [← hWc_i]; exact hCg_i)), ?_⟩
      rw [hK_i, habs_i, max_eq_right (le_of_not_ge h1), max_eq_left h2]
    · refine ⟨W_mi, hWa_mi, hWc_mi, Or.inr (Or.inr (by rw [← hWc_mi]; exact hCg_mi)), ?_⟩
      rw [hK_mi, habs_mi, max_eq_right (le_of_not_ge h1), max_eq_right (le_of_not_ge h2)]

/-- Existence of a primary-first-column matrix `M ∈ SL_2(Z[i])` realizing ANY of the 5 classes in `S_5`. -/
lemma exists_S5_witnesses (c : GInt) (hc : IsPrimary c) :
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a (-1, 0)) ∧
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a (0, 1)) ∧
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a (0, -1)) ∧
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GInvCong c M.a (0, 2)) ∧
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GInvCong c M.a (0, -2)) := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords c hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · set t := gsub (1, 0) c
    have ht : gadd (gmul (-1, 0) t) (1, 0) = c := by ext <;> (simp only [t, gadd, gsub, gmul]; ring)
    set W := matInvWitness (rep8G (idx8 (gadd (1, 0) t))) (-1, 0) t
    obtain ⟨hWa, hWc, hWi⟩ := matInvWitness_valid (-1, 0) t (by rw [ht]; exact hc)
    rw [ht] at hWc; rw [hWc] at hWi
    refine ⟨W, hWa, hWc, ?_⟩
    obtain ⟨q, hq⟩ := hWi; refine ⟨gneg q, ?_⟩
    have h1 : gsub W.a (-1, 0) = gneg (gsub (gmul (-1, 0) W.a) (1, 0)) := by
      ext <;> (simp only [gsub, gmul, gneg]; ring)
    rw [h1, hq]; ext <;> (simp only [gmul, gneg]; ring)
  · set t := gmul (0, 1) (gsub c (1, 0))
    have ht : gadd (gmul (0, -1) t) (1, 0) = c := by ext <;> (simp only [t, gadd, gsub, gmul]; ring)
    set W := matInvWitness (rep8G (idx8 (gadd (1, 0) t))) (0, -1) t
    obtain ⟨hWa, hWc, hWi⟩ := matInvWitness_valid (0, -1) t (by rw [ht]; exact hc)
    rw [ht] at hWc; rw [hWc] at hWi
    refine ⟨W, hWa, hWc, ?_⟩
    obtain ⟨q, hq⟩ := hWi; refine ⟨gmul (0, 1) q, ?_⟩
    have h1 : gsub W.a (0, 1) = gmul (0, 1) (gsub (gmul (0, -1) W.a) (1, 0)) := by
      ext <;> (simp only [gsub, gmul]; ring)
    rw [h1, hq]; ext <;> (simp only [gmul]; ring)
  · set t := gmul (0, -1) (gsub c (1, 0))
    have ht : gadd (gmul (0, 1) t) (1, 0) = c := by ext <;> (simp only [t, gadd, gsub, gmul]; ring)
    set W := matInvWitness (rep8G (idx8 (gadd (1, 0) t))) (0, 1) t
    obtain ⟨hWa, hWc, hWi⟩ := matInvWitness_valid (0, 1) t (by rw [ht]; exact hc)
    rw [ht] at hWc; rw [hWc] at hWi
    refine ⟨W, hWa, hWc, ?_⟩
    obtain ⟨q, hq⟩ := hWi; refine ⟨gmul (0, -1) q, ?_⟩
    have h1 : gsub W.a (0, -1) = gmul (0, -1) (gsub (gmul (0, 1) W.a) (1, 0)) := by
      ext <;> (simp only [gsub, gmul]; ring)
    rw [h1, hq]; ext <;> (simp only [gmul]; ring)
  · set t : GInt := (c.2 / 2, -(c.1 - 1) / 2)
    have ht : gadd (gmul (0, 2) t) (1, 0) = c := by ext <;> (simp only [t, gadd, gmul]; omega)
    obtain ⟨hWa, hWc, hWi⟩ := matInvWitness_valid (0, 2) t (by rw [ht]; exact hc)
    rw [ht] at hWc; rw [hWc] at hWi
    exact ⟨_, hWa, hWc, hWi⟩
  · set t : GInt := (-c.2 / 2, (c.1 - 1) / 2)
    have ht : gadd (gmul (0, -2) t) (1, 0) = c := by ext <;> (simp only [t, gadd, gmul]; omega)
    obtain ⟨hWa, hWc, hWi⟩ := matInvWitness_valid (0, -2) t (by rw [ht]; exact hc)
    rw [ht] at hWc; rw [hWc] at hWi
    exact ⟨_, hWa, hWc, hWi⟩

private lemma abs_four_div_bound (k a b : ℤ) (hk : k = (a + b) / 4) (hm : (a + b) % 4 = 0) :
    4 * |k| ≤ |a| + |b| := by
  have h1 : 4 * k = a + b := by omega
  have h2 : 4 * |k| = |a + b| := by
    rw [← h1, abs_mul, show |(4 : ℤ)| = 4 by decide]
  rw [h2]
  exact abs_add_le a b

/-- Every class `a ≡ (±2i)^{-1} (mod c)` ALWAYS satisfies `|K_+(M)| ≤ MVal c`, with strict
inequality `|K_+(M)| < MVal c` whenever `4 ≤ |c.2|`. -/
theorem KPlus_pm2i_bound (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (h2i : GInvCong M.c M.a (0, 2) ∨ GInvCong M.c M.a (0, -2)) :
    |KPlusMat M| ≤ MVal M.c ∧ (4 ≤ |M.c.2| → |KPlusMat M| < MVal M.c) := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords M.c hc
  have hM_sum := (MVal_bounds_coords M.c hc).2.2.2
  have hcf := KPlus_norm4_inv_exact M ha hc
  have hK_le : 4 * |KPlusMat M| ≤ |M.c.1 - 1| + (if M.c.2 % 4 = 0 then 0 else 2) := by
    rcases h2i with h | h
    · have hK := hcf.2.2.1 h
      unfold delta2Twice at hK
      by_cases hs4 : M.c.2 % 4 = 0
      · simp only [hs4, ↓reduceIte] at hK ⊢
        have h1 := abs_four_div_bound (KPlusMat M) (M.c.1 - 1) 0 (by simpa using hK) (by omega)
        simpa using h1
      · simp only [hs4, ↓reduceIte] at hK ⊢
        split_ifs at hK
        · have h1 := abs_four_div_bound (KPlusMat M) (M.c.1 - 1) (-2) (by simpa [sub_eq_add_neg] using hK) (by omega)
          have : |(-2 : ℤ)| = 2 := by decide
          linarith
        · have h1 := abs_four_div_bound (KPlusMat M) (M.c.1 - 1) 2 (by simpa [sub_eq_add_neg] using hK) (by omega)
          have : |(2 : ℤ)| = 2 := by decide
          linarith
    · have hK := hcf.2.2.2 h
      unfold delta2Twice at hK
      have habs_neg : |1 - M.c.1| = |M.c.1 - 1| := by
        rw [show (1 - M.c.1 : ℤ) = -(M.c.1 - 1) by ring, abs_neg]
      by_cases hs4 : M.c.2 % 4 = 0
      · simp only [hs4, ↓reduceIte] at hK ⊢
        have h1 := abs_four_div_bound (KPlusMat M) (1 - M.c.1) 0 (by simpa using hK) (by omega)
        rw [habs_neg] at h1; simpa using h1
      · simp only [hs4, ↓reduceIte] at hK ⊢
        split_ifs at hK
        · have h1 := abs_four_div_bound (KPlusMat M) (1 - M.c.1) (-2) (by simpa [sub_eq_add_neg] using hK) (by omega)
          rw [habs_neg] at h1
          have : |(-2 : ℤ)| = 2 := by decide
          linarith
        · have h1 := abs_four_div_bound (KPlusMat M) (1 - M.c.1) 2 (by simpa [sub_eq_add_neg] using hK) (by omega)
          rw [habs_neg] at h1
          have : |(2 : ℤ)| = 2 := by decide
          linarith
  constructor
  · by_cases hs4 : M.c.2 % 4 = 0
    · simp only [hs4, ↓reduceIte] at hK_le
      have : 0 ≤ |M.c.2| := abs_nonneg _
      linarith
    · simp only [hs4, ↓reduceIte] at hK_le
      have hs2 : 2 ≤ |M.c.2| := by
        rcases le_or_gt 0 M.c.2 with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      linarith
  · intro hs_ge4
    by_cases hs4 : M.c.2 % 4 = 0
    · simp only [hs4, ↓reduceIte] at hK_le; linarith
    · simp only [hs4, ↓reduceIte] at hK_le; linarith

/-- Every non-`S_5` norm-2 or real norm-4 inverse `n ∈ {±1 ± i, ±2}` obeys
`4 * |K_+(M)| ≤ |s| + 2` for ALL primary `c`, and strictly `|K_+(M)| < MVal c` whenever `N(c) > 13`. -/
theorem KPlus_nonS5_norm24_bound (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : GInvCong M.c M.a (1, 1) ∨ GInvCong M.c M.a (1, -1) ∨
          GInvCong M.c M.a (-1, 1) ∨ GInvCong M.c M.a (-1, -1) ∨
          GInvCong M.c M.a (2, 0) ∨ GInvCong M.c M.a (-2, 0)) :
    4 * |KPlusMat M| ≤ |M.c.2| + (if M.c.2 % 4 = 0 then 0 else 2) := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords M.c hc
  have h2 := KPlus_norm2_inv_exact M ha hc
  have h4 := KPlus_norm4_inv_exact M ha hc
  have habs_neg : |-M.c.2| = |M.c.2| := abs_neg M.c.2
  have habs2 : |(2 : ℤ)| = 2 := by decide
  have habsm2 : |(-2 : ℤ)| = 2 := by decide
  rcases hn with h | h | h | h | h | h
  · have hK := h2.1 h; unfold eps4 at hK
    by_cases hs4 : M.c.2 % 4 = 0
    · simp only [hs4, ↓reduceIte] at hK ⊢
      have := abs_four_div_bound (KPlusMat M) M.c.2 0 (by simpa using hK) (by omega); simpa using this
    · simp only [hs4, ↓reduceIte] at hK ⊢
      have := abs_four_div_bound (KPlusMat M) M.c.2 2 (by simpa using hK) (by omega)
      linarith
  · have hK := h2.2.1 h; unfold eps4 at hK
    by_cases hs4 : M.c.2 % 4 = 0
    · simp only [hs4, ↓reduceIte] at hK ⊢
      have := abs_four_div_bound (KPlusMat M) M.c.2 0 (by simpa using hK) (by omega); simpa using this
    · simp only [hs4, ↓reduceIte] at hK ⊢
      have := abs_four_div_bound (KPlusMat M) M.c.2 (-2) (by simpa [sub_eq_add_neg] using hK) (by omega)
      linarith
  · have hK := h2.2.2.1 h; unfold eps4 at hK
    by_cases hs4 : M.c.2 % 4 = 0
    · simp only [hs4, ↓reduceIte] at hK ⊢
      have := abs_four_div_bound (KPlusMat M) (-M.c.2) 0 (by simpa using hK) (by omega)
      rw [habs_neg] at this; simpa using this
    · simp only [hs4, ↓reduceIte] at hK ⊢
      have := abs_four_div_bound (KPlusMat M) (-M.c.2) (-2) (by simpa [sub_eq_add_neg] using hK) (by omega)
      rw [habs_neg] at this; linarith
  · have hK := h2.2.2.2 h; unfold eps4 at hK
    by_cases hs4 : M.c.2 % 4 = 0
    · simp only [hs4, ↓reduceIte] at hK ⊢
      have := abs_four_div_bound (KPlusMat M) (-M.c.2) 0 (by simpa using hK) (by omega)
      rw [habs_neg] at this; simpa using this
    · simp only [hs4, ↓reduceIte] at hK ⊢
      have := abs_four_div_bound (KPlusMat M) (-M.c.2) 2 (by simpa using hK) (by omega)
      rw [habs_neg] at this; linarith
  · have hK := h4.1 h; unfold delta2Twice at hK
    by_cases hs4 : M.c.2 % 4 = 0
    · simp only [hs4, ↓reduceIte] at hK ⊢
      have := abs_four_div_bound (KPlusMat M) (-M.c.2) 0 (by simpa using hK) (by omega)
      rw [habs_neg] at this; simpa using this
    · simp only [hs4, ↓reduceIte] at hK ⊢
      split_ifs at hK
      · have := abs_four_div_bound (KPlusMat M) (-M.c.2) 2 (by simpa using hK) (by omega)
        rw [habs_neg] at this; linarith
      · have := abs_four_div_bound (KPlusMat M) (-M.c.2) (-2) (by simpa [sub_eq_add_neg] using hK) (by omega)
        rw [habs_neg] at this; linarith
  · have hK := h4.2.1 h; unfold delta2Twice at hK
    by_cases hs4 : M.c.2 % 4 = 0
    · simp only [hs4, ↓reduceIte] at hK ⊢
      have := abs_four_div_bound (KPlusMat M) M.c.2 0 (by simpa using hK) (by omega); simpa using this
    · simp only [hs4, ↓reduceIte] at hK ⊢
      split_ifs at hK
      · have := abs_four_div_bound (KPlusMat M) M.c.2 2 (by simpa using hK) (by omega)
        linarith
      · have := abs_four_div_bound (KPlusMat M) M.c.2 (-2) (by simpa [sub_eq_add_neg] using hK) (by omega)
        linarith

theorem KPlus_nonS5_norm24_lt_M (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 13 < gnorm M.c)
    (hn : GInvCong M.c M.a (1, 1) ∨ GInvCong M.c M.a (1, -1) ∨
          GInvCong M.c M.a (-1, 1) ∨ GInvCong M.c M.a (-1, -1) ∨
          GInvCong M.c M.a (2, 0) ∨ GInvCong M.c M.a (-2, 0)) :
    4 * |KPlusMat M| ≤ |M.c.2| + 2 ∧ |KPlusMat M| < MVal M.c := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords M.c hc
  have hK_le := KPlus_nonS5_norm24_bound M ha hc hn
  obtain ⟨hM_s, _, _, hM_sum⟩ := MVal_bounds_coords M.c hc
  refine ⟨by split_ifs at hK_le <;> linarith, ?_⟩
  by_cases hs4 : M.c.2 % 4 = 0
  · simp only [hs4, ↓reduceIte] at hK_le
    by_cases hs0 : M.c.2 = 0
    · have hr_ne : M.c.1 ≠ 1 := by
        intro hr1; unfold gnorm at hN; rw [hr1, hs0] at hN; norm_num at hN
      have hr_ge : 4 ≤ |M.c.1 - 1| := by
        rcases le_or_gt 0 (M.c.1 - 1) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      rw [hs0, abs_zero] at hK_le hM_sum; linarith
    · have hs_pos : 0 < |M.c.2| := abs_pos.mpr hs0
      linarith
  · simp only [hs4, ↓reduceIte] at hK_le
    by_cases hs_ge4 : 4 ≤ |M.c.2|
    · linarith
    · have hs_eq2 : M.c.2 = 2 ∨ M.c.2 = -2 := by
        rcases le_or_gt 0 M.c.2 with h | h
        · rw [abs_of_nonneg h] at hs_ge4; omega
        · rw [abs_of_neg h] at hs_ge4; omega
      have hcsq : M.c.2 * M.c.2 = 4 := by rcases hs_eq2 with h | h <;> rw [h] <;> decide
      have hr_sq : 9 < M.c.1 * M.c.1 := by unfold gnorm at hN; linarith
      have hnot : ¬ (-3 ≤ M.c.1 ∧ M.c.1 ≤ 3) := by intro ⟨hlo, hhi⟩; nlinarith
      have hr_big : 4 ≤ |M.c.1 - 1| := by
        rcases le_or_gt 0 (M.c.1 - 1) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      linarith

/-- **Theorem C (`s5_pairwise_distinct`):** For EVERY primary `c` with `N(c) > 9`, no matrix
column `a` can simultaneously belong to two distinct classes of `S_5 = {-1, i, -i, (2i)^{-1}, (-2i)^{-1}}`. -/
theorem s5_pairwise_distinct (c a : GInt) (hN : 9 < gnorm c) :
    ¬ (GCong c a (-1, 0) ∧ GCong c a (0, 1)) ∧
    ¬ (GCong c a (-1, 0) ∧ GCong c a (0, -1)) ∧
    ¬ (GCong c a (0, 1) ∧ GCong c a (0, -1)) ∧
    ¬ (GInvCong c a (0, 2) ∧ GInvCong c a (0, -2)) ∧
    ¬ (GCong c a (-1, 0) ∧ GInvCong c a (0, 2)) ∧
    ¬ (GCong c a (-1, 0) ∧ GInvCong c a (0, -2)) ∧
    ¬ (GCong c a (0, 1) ∧ GInvCong c a (0, 2)) ∧
    ¬ (GCong c a (0, 1) ∧ GInvCong c a (0, -2)) ∧
    ¬ (GCong c a (0, -1) ∧ GInvCong c a (0, 2)) ∧
    ¬ (GCong c a (0, -1) ∧ GInvCong c a (0, -2)) := by
  have no_div : ∀ z : GInt, z ≠ (0, 0) → gnorm z ≤ 9 → ¬ GDiv c z := by
    intro z hz hle ⟨q, hq⟩
    have hq_ne : q ≠ (0, 0) := by intro h0; apply hz; rw [hq, h0, zero_gmul]
    have hq_pos : 1 ≤ gnorm q := (gnorm_pos_iff q).mpr hq_ne
    have hn : gnorm z = gnorm q * gnorm c := by rw [hq, gnorm_mul]
    nlinarith
  have sub_div : ∀ u v : GInt, GDiv c u → GDiv c v → GDiv c (gsub u v) := by
    intro u v ⟨q1, hq1⟩ ⟨q2, hq2⟩
    exact ⟨gsub q1 q2, by rw [hq1, hq2]; ext <;> (simp only [gsub, gmul]; ring)⟩
  have mul_div : ∀ m u : GInt, GDiv c u → GDiv c (gmul m u) := by
    intro m u ⟨q, hq⟩
    exact ⟨gmul m q, by rw [hq]; ext <;> (simp only [gmul]; ring)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    exact no_div (-1, -1) (by decide) (by decide) (by
      have h := sub_div _ _ h2 h1
      rwa [show gsub (gsub a (0, 1)) (gsub a (-1, 0)) = (-1, -1) by ext <;> simp [gsub]] at h)
  · intro ⟨h1, h2⟩
    exact no_div (-1, 1) (by decide) (by decide) (by
      have h := sub_div _ _ h2 h1
      rwa [show gsub (gsub a (0, -1)) (gsub a (-1, 0)) = (-1, 1) by ext <;> simp [gsub]] at h)
  · intro ⟨h1, h2⟩
    exact no_div (0, 2) (by decide) (by decide) (by
      have h := sub_div _ _ h2 h1
      rwa [show gsub (gsub a (0, -1)) (gsub a (0, 1)) = (0, 2) by ext <;> simp [gsub]] at h)
  · intro ⟨h1, h2⟩
    obtain ⟨q1, hq1⟩ := h1; obtain ⟨q2, hq2⟩ := h2
    exact no_div (-2, 0) (by decide) (by decide) ⟨gadd q1 q2, by
      have h : gadd (gsub (gmul (0, 2) a) (1, 0)) (gsub (gmul (0, -2) a) (1, 0)) = (-2, 0) := by
        ext <;> (simp only [gadd, gsub, gmul]; ring)
      rw [← h, hq1, hq2]; ext <;> (simp only [gadd, gmul]; ring)⟩
  · intro ⟨h1, h2⟩
    have h := sub_div _ _ (mul_div (0, 2) _ h1) h2
    exact no_div (1, 2) (by decide) (by decide) (by
      rwa [show gsub (gmul (0, 2) (gsub a (-1, 0))) (gsub (gmul (0, 2) a) (1, 0)) = (1, 2) by
        ext <;> (simp only [gsub, gmul]; ring)] at h)
  · intro ⟨h1, h2⟩
    have h := sub_div _ _ (mul_div (0, -2) _ h1) h2
    exact no_div (1, -2) (by decide) (by decide) (by
      rwa [show gsub (gmul (0, -2) (gsub a (-1, 0))) (gsub (gmul (0, -2) a) (1, 0)) = (1, -2) by
        ext <;> (simp only [gsub, gmul]; ring)] at h)
  · intro ⟨h1, h2⟩
    have h := sub_div _ _ (mul_div (0, 2) _ h1) h2
    exact no_div (3, 0) (by decide) (by decide) (by
      rwa [show gsub (gmul (0, 2) (gsub a (0, 1))) (gsub (gmul (0, 2) a) (1, 0)) = (3, 0) by
        ext <;> (simp only [gsub, gmul]; ring)] at h)
  · intro ⟨h1, h2⟩
    have h := sub_div _ _ (mul_div (0, -2) _ h1) h2
    exact no_div (-1, 0) (by decide) (by decide) (by
      rwa [show gsub (gmul (0, -2) (gsub a (0, 1))) (gsub (gmul (0, -2) a) (1, 0)) = (-1, 0) by
        ext <;> (simp only [gsub, gmul]; ring)] at h)
  · intro ⟨h1, h2⟩
    have h := sub_div _ _ (mul_div (0, 2) _ h1) h2
    exact no_div (-1, 0) (by decide) (by decide) (by
      rwa [show gsub (gmul (0, 2) (gsub a (0, -1))) (gsub (gmul (0, 2) a) (1, 0)) = (-1, 0) by
        ext <;> (simp only [gsub, gmul]; ring)] at h)
  · intro ⟨h1, h2⟩
    have h := sub_div _ _ (mul_div (0, -2) _ h1) h2
    exact no_div (3, 0) (by decide) (by decide) (by
      rwa [show gsub (gmul (0, -2) (gsub a (0, -1))) (gsub (gmul (0, -2) a) (1, 0)) = (3, 0) by
        ext <;> (simp only [gsub, gmul]; ring)] at h)

/-! ## 4. Small-Norm Enumeration Helpers and Exact `4/5` Norm-5 Splitting Lemma -/

private lemma gnorm_eq_1_cases (z : GInt) (h : gnorm z = 1) :
    z = (1, 0) ∨ z = (-1, 0) ∨ z = (0, 1) ∨ z = (0, -1) := by
  unfold gnorm at h
  have h1 : -1 ≤ z.1 ∧ z.1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have h2 : -1 ≤ z.2 ∧ z.2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : z.1 = -1 ∨ z.1 = 0 ∨ z.1 = 1) with hx | hx | hx <;>
    rcases (by omega : z.2 = -1 ∨ z.2 = 0 ∨ z.2 = 1) with hy | hy | hy <;>
    first | (exfalso; nlinarith) | (simp [Prod.ext_iff, hx, hy])

private lemma gnorm_eq_2_cases (z : GInt) (h : gnorm z = 2) :
    z = (1, 1) ∨ z = (1, -1) ∨ z = (-1, 1) ∨ z = (-1, -1) := by
  unfold gnorm at h
  have h1 : -1 ≤ z.1 ∧ z.1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have h2 : -1 ≤ z.2 ∧ z.2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : z.1 = -1 ∨ z.1 = 0 ∨ z.1 = 1) with hx | hx | hx <;>
    rcases (by omega : z.2 = -1 ∨ z.2 = 0 ∨ z.2 = 1) with hy | hy | hy <;>
    first | (exfalso; nlinarith) | (simp [Prod.ext_iff, hx, hy])

private lemma gnorm_eq_4_cases (z : GInt) (h : gnorm z = 4) :
    z = (2, 0) ∨ z = (-2, 0) ∨ z = (0, 2) ∨ z = (0, -2) := by
  unfold gnorm at h
  have h1 : -2 ≤ z.1 ∧ z.1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h2 : -2 ≤ z.2 ∧ z.2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : z.1 = -2 ∨ z.1 = -1 ∨ z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2) with hx | hx | hx | hx | hx <;>
    rcases (by omega : z.2 = -2 ∨ z.2 = -1 ∨ z.2 = 0 ∨ z.2 = 1 ∨ z.2 = 2) with hy | hy | hy | hy | hy <;>
    first | (exfalso; nlinarith) | (simp [Prod.ext_iff, hx, hy])

private lemma gnorm_eq_5_cases (z : GInt) (h : gnorm z = 5) :
    z = (1, 2) ∨ z = (1, -2) ∨ z = (-1, 2) ∨ z = (-1, -2) ∨
    z = (2, 1) ∨ z = (2, -1) ∨ z = (-2, 1) ∨ z = (-2, -1) := by
  unfold gnorm at h
  have h1 : -2 ≤ z.1 ∧ z.1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h2 : -2 ≤ z.2 ∧ z.2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : z.1 = -2 ∨ z.1 = -1 ∨ z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2) with hx | hx | hx | hx | hx <;>
    rcases (by omega : z.2 = -2 ∨ z.2 = -1 ∨ z.2 = 0 ∨ z.2 = 1 ∨ z.2 = 2) with hy | hy | hy | hy | hy <;>
    first | (exfalso; nlinarith) | (simp [Prod.ext_iff, hx, hy])

private lemma gnorm_not_3_6_7 (z : GInt) : gnorm z ≠ 3 ∧ gnorm z ≠ 6 ∧ gnorm z ≠ 7 := by
  unfold gnorm
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
  · have h1 : -2 ≤ z.1 ∧ z.1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have h2 : -2 ≤ z.2 ∧ z.2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    rcases (by omega : z.1 = -2 ∨ z.1 = -1 ∨ z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2) with hx | hx | hx | hx | hx <;>
      rcases (by omega : z.2 = -2 ∨ z.2 = -1 ∨ z.2 = 0 ∨ z.2 = 1 ∨ z.2 = 2) with hy | hy | hy | hy | hy <;>
      nlinarith

private lemma prod_cases_of_gnorms (u v : GInt) (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) :
    let prod := gnorm u * gnorm v
    prod = 1 ∨ prod = 2 ∨ prod = 4 ∨ prod = 5 ∨ 8 ≤ prod := by
  have hu1 : 1 ≤ gnorm u := (gnorm_pos_iff u).mpr hu
  have hv1 : 1 ≤ gnorm v := (gnorm_pos_iff v).mpr hv
  have hne3 : gnorm u * gnorm v ≠ 3 := by
    intro h3
    have hle : gnorm u ≤ 3 := by nlinarith
    rcases (by omega : gnorm u = 1 ∨ gnorm u = 2 ∨ gnorm u = 3) with h1 | h2 | h3'
    · exact (gnorm_not_3_6_7 v).1 (by nlinarith)
    · rw [h2] at h3; omega
    · exact (gnorm_not_3_6_7 u).1 h3'
  have hne6 : gnorm u * gnorm v ≠ 6 := by
    intro h6
    have hle : gnorm u ≤ 6 := by nlinarith
    rcases (by omega : gnorm u = 1 ∨ gnorm u = 2 ∨ gnorm u = 3 ∨ gnorm u = 4 ∨ gnorm u = 5 ∨ gnorm u = 6)
      with h1 | h2 | h3 | h4 | h5 | h6'
    · exact (gnorm_not_3_6_7 v).2.1 (by nlinarith)
    · exact (gnorm_not_3_6_7 v).1 (by nlinarith)
    · exact (gnorm_not_3_6_7 u).1 h3
    · rw [h4] at h6; omega
    · rw [h5] at h6; omega
    · exact (gnorm_not_3_6_7 u).2.1 h6'
  have hne7 : gnorm u * gnorm v ≠ 7 := by
    intro h7
    have hle : gnorm u ≤ 7 := by nlinarith
    rcases (by omega : gnorm u = 1 ∨ gnorm u = 2 ∨ gnorm u = 3 ∨ gnorm u = 4 ∨ gnorm u = 5 ∨ gnorm u = 6 ∨ gnorm u = 7)
      with h1 | h2 | h3 | h4 | h5 | h6 | h7'
    · exact (gnorm_not_3_6_7 v).2.2 (by nlinarith)
    · rw [h2] at h7; omega
    · rw [h3] at h7; omega
    · rw [h4] at h7; omega
    · rw [h5] at h7; omega
    · rw [h6] at h7; omega
    · exact (gnorm_not_3_6_7 u).2.2 h7'
  have hpos : 1 ≤ gnorm u * gnorm v := by nlinarith
  omega

/-- Exact 7-value image of `(L1Val4 g, LiVal4 g)` across all 384 states (never `(±2, 0)`!). -/
lemma LVal4_seven_values (g : SL2Mod8) :
    (L1Val4 g = 0 ∧ LiVal4 g = 0) ∨
    (L1Val4 g = 0 ∧ LiVal4 g = 2) ∨ (L1Val4 g = 0 ∧ LiVal4 g = -2) ∨
    (L1Val4 g = 1 ∧ LiVal4 g = 1) ∨ (L1Val4 g = 1 ∧ LiVal4 g = -1) ∨
    (L1Val4 g = -1 ∧ LiVal4 g = 1) ∨ (L1Val4 g = -1 ∧ LiVal4 g = -1) := by
  have hall : ∀ a c : Fin 8,
      let p := L4Col1 a c
      (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 0 ∧ p.2 = -2) ∨
      (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = -1) ∨
      (p.1 = -1 ∧ p.2 = 1) ∨ (p.1 = -1 ∧ p.2 = -1) := by decide
  exact hall g.a g.c

/-- Sharp norm-5 linear functional bound: from the discrete integral constraint
`L_{1,4}^2 + L_{i,4}^2 ≤ 4` (verified here across the 7-value image `LVal4_seven_values`) and the
piecewise `ℓ^1` geometry of `MVal c`, for EVERY state `g`, EVERY primary `c`, and EVERY `w` of norm `5`:
    `|L4 g (c * conj(w))| ≤ 16 * MVal c + 4`,
so dividing by `4 * 5 = 20` yields the exact sharp `4/5` slope `|L4 / 20| ≤ (4/5) * MVal c + 1/5`. -/
theorem L4_norm5_sharp_bound (g : SL2Mod8) (c w : GInt) (hc : IsPrimary c) (hw : gnorm w = 5) :
    |L4 g (gmul c (gconj w))| ≤ 16 * MVal c + 4 := by
  obtain ⟨hM_s, _, _, hM_sum⟩ := MVal_bounds_coords c hc
  have hM_nn := MVal_nonneg c
  have hc1_le : |c.1| ≤ |c.1 - 1| + 1 := by
    rcases le_or_gt 0 c.1 with hx | hx <;> rcases le_or_gt 0 (c.1 - 1) with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; omega
    · rw [abs_of_nonneg hx, abs_of_neg hy]; omega
    · rw [abs_of_neg hx, abs_of_nonneg hy]; omega
    · rw [abs_of_neg hx, abs_of_neg hy]; omega
  have hlin : ∀ A B : ℤ, |A * c.1 + B * c.2| ≤ |A| * |c.1| + |B| * |c.2| := by
    intro A B
    calc |A * c.1 + B * c.2| ≤ |A * c.1| + |B * c.2| := abs_add_le _ _
      _ = |A| * |c.1| + |B| * |c.2| := by rw [abs_mul, abs_mul]
  have hA1 : ∀ A B : ℤ, |A| ≤ 4 → |B| ≤ 2 → |A * c.1 + B * c.2| ≤ 16 * MVal c + 4 := by
    intro A B hA hB
    have h1 := hlin A B
    have hA_c1 : |A| * |c.1| ≤ 4 * |c.1| := mul_le_mul_of_nonneg_right hA (abs_nonneg _)
    have hB_c2 : |B| * |c.2| ≤ 2 * |c.2| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
    have h2 : 4 * |c.1| + 2 * |c.2| ≤ 4 * (|c.1 - 1| + |c.2|) + 4 := by
      have := abs_nonneg c.2; linarith
    linarith
  have hA2 : ∀ A B : ℤ, |A| ≤ 3 → |B| ≤ 4 → |A * c.1 + B * c.2| ≤ 16 * MVal c + 4 := by
    intro A B hA hB
    have h1 := hlin A B
    have hA_c1 : |A| * |c.1| ≤ 3 * |c.1| := mul_le_mul_of_nonneg_right hA (abs_nonneg _)
    have hB_c2 : |B| * |c.2| ≤ 4 * |c.2| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
    have h2 : 3 * |c.1| + 4 * |c.2| ≤ 3 * (|c.1 - 1| + |c.2|) + |c.2| + 3 := by linarith
    linarith
  have hL_eq : L4 g (gmul c (gconj w)) =
      (L1Val4 g * w.1 - LiVal4 g * w.2) * c.1 + (L1Val4 g * w.2 + LiVal4 g * w.1) * c.2 := by
    unfold L4 gmul gconj; dsimp; ring
  rw [hL_eq]
  rcases LVal4_seven_values g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases gnorm_eq_5_cases w hw with hw' | hw' | hw' | hw' | hw' | hw' | hw' | hw' <;>
    (rw [h1, h2, hw']; dsimp only;
     first | (apply hA1 <;> decide) | (apply hA2 <;> decide))

/-! ## 5. Main Theorems A, B, C, and D -/

/-- Master dichotomy for ALL `M : SL2Zi` with primary `(M.a, M.c)` and `N(c) ≥ 4225`:
- Always `|KPlusMat M| ≤ MVal M.c`,
- Whenever `¬ InS5 M.a M.c`, strictly `|KPlusMat M| < MVal M.c`. -/
theorem sharp_extremality_and_classification_master (M : SL2Zi)
    (ha : IsPrimary M.a) (hc : IsPrimary M.c) (hN : 4225 ≤ gnorm M.c) :
    |KPlusMat M| ≤ MVal M.c ∧ (¬ InS5 M.a M.c → |KPlusMat M| < MVal M.c) := by
  have hc_ne : M.c ≠ (0, 0) := (gnorm_pos_iff M.c).mp (by omega)
  obtain ⟨P, hnz, hshort⟩ := exists_short_gaussian_vector M.a M.c hc_ne
  obtain ⟨hn, hr⟩ := short_vector_both_nonzero M P (by omega) hnz hshort
  set Q := P.inv * M
  have hQc_eq : Q.c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [Q, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  have hQne : Q.c ≠ (0, 0) := by rw [hQc_eq]; exact hr
  have hshortQ : (gnorm P.c + gnorm Q.c) ^ 2 ≤ 2 * gnorm M.c := by rw [hQc_eq]; exact hshort
  have hnn_pos : 1 ≤ gnorm P.c := (gnorm_pos_iff P.c).mpr hn
  have hnr_pos : 1 ≤ gnorm Q.c := (gnorm_pos_iff Q.c).mpr hQne
  have hM_lb := MVal_lower_bound M.c hc
  have hM_ge16 : 16 ≤ MVal M.c := by
    have hC65 : (65 : ℝ) ≤ Real.sqrt (gnorm M.c : ℝ) := by
      have : (4225 : ℝ) ≤ (gnorm M.c : ℝ) := by exact_mod_cast hN
      rw [show (65 : ℝ) = Real.sqrt 4225 by norm_num]; exact Real.sqrt_le_sqrt this
    have : (16 : ℝ) ≤ (MVal M.c : ℝ) := by linarith
    exact_mod_cast this
  have from_strict_C :
      |(KPlusMat M : ℝ)| < (Real.sqrt (gnorm M.c : ℝ) - 1) / 4 →
      |KPlusMat M| ≤ MVal M.c ∧ (¬ InS5 M.a M.c → |KPlusMat M| < MVal M.c) := by
    intro hlt
    have hltM_R : ((|KPlusMat M| : ℤ) : ℝ) < (MVal M.c : ℝ) := by
      rw [Int.cast_abs]; linarith
    have hltM : |KPlusMat M| < MVal M.c := by exact_mod_cast hltM_R
    exact ⟨le_of_lt hltM, fun _ => hltM⟩
  rcases prod_cases_of_gnorms P.c Q.c hn hQne with hp1 | hp2 | hp4 | hp5 | hp8
  · have hn1 : gnorm P.c = 1 := by nlinarith
    have hr1 : gnorm Q.c = 1 := by nlinarith
    set u : GInt := gneg (gmul (gconj P.c) Q.c)
    have hu1 : gnorm u = 1 := by rw [gnorm_neg, gnorm_mul, gnorm_conj, hn1, hr1]; decide
    have hcong_u : GCong M.c M.a u := by
      refine ⟨gmul (gconj P.c) P.a, ?_⟩
      have hpc : gmul (gconj P.c) P.c = (1, 0) := by rw [gmul_comm, gmul_conj_self, hn1]
      have h1 : gmul (gconj P.c) Q.c = gsub (gmul (gmul (gconj P.c) P.a) M.c) M.a := by
        rw [hQc_eq, gmul_sub, ← gmul_assoc, ← gmul_assoc, hpc, one_gmul]
      ext
      · have := congrArg Prod.fst h1; simp only [u, gsub, gneg] at this ⊢; linarith
      · have := congrArg Prod.snd h1; simp only [u, gsub, gneg] at this ⊢; linarith
    have hcf := KPlus_unit_exact M ha hc
    obtain ⟨hmod4, hmod2⟩ := primary_coords M.c hc
    rcases gnorm_eq_1_cases u hu1 with hu | hu | hu | hu
    · rw [hu] at hcong_u
      have hK0 := hcf.1 hcong_u
      rw [hK0, abs_zero]; exact ⟨by omega, fun _ => by omega⟩
    · rw [hu] at hcong_u
      have hK := hcf.2.1 hcong_u
      refine ⟨?_, fun hnot => absurd (Or.inl hcong_u) hnot⟩
      rw [hK, abs_ediv_eq M.c.2 2 (by decide) hmod2]; unfold MVal; exact le_max_left _ _
    · rw [hu] at hcong_u
      have hK := hcf.2.2.1 hcong_u
      refine ⟨?_, fun hnot => absurd (Or.inr (Or.inl hcong_u)) hnot⟩
      rw [hK, abs_ediv_eq (M.c.1 - M.c.2 - 1) 4 (by decide) hmod4]
      unfold MVal; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [hu] at hcong_u
      have hK := hcf.2.2.2 hcong_u
      refine ⟨?_, fun hnot => absurd (Or.inr (Or.inr (Or.inl hcong_u))) hnot⟩
      rw [hK, abs_ediv_eq (-M.c.1 - M.c.2 + 1) 4 (by decide) (by omega)]
      unfold MVal; exact le_trans (le_max_right _ _) (le_max_right _ _)
  · have hsplit2 : (gnorm P.c = 1 ∧ gnorm Q.c = 2) ∨ (gnorm P.c = 2 ∧ gnorm Q.c = 1) := by
      have hle : gnorm P.c ≤ 2 := by nlinarith
      rcases (by omega : gnorm P.c = 1 ∨ gnorm P.c = 2) with h1 | h2
      · exact Or.inl ⟨h1, by nlinarith⟩
      · exact Or.inr ⟨h2, by nlinarith⟩
    rcases hsplit2 with ⟨hn1, hr2⟩ | ⟨hn2, hr1⟩
    · have hle1 := even_rprime_norm1_le_one M P ha hc hn1 (Or.inl hr2)
      exact ⟨by linarith, fun _ => by linarith⟩
    · set n0 : GInt := gneg (gmul (gconj Q.c) P.c)
      have hn0_2 : gnorm n0 = 2 := by rw [gnorm_neg, gnorm_mul, gnorm_conj, hr1, hn2]; decide
      have hinv_n0 : GInvCong M.c M.a n0 := by
        refine ⟨gneg (gmul (gconj Q.c) P.a), ?_⟩
        have hqc : gmul (gconj Q.c) Q.c = (1, 0) := by rw [gmul_comm, gmul_conj_self, hr1]
        have h1 : gmul (gconj Q.c) Q.c = gsub (gmul (gmul (gconj Q.c) P.a) M.c) (gmul (gmul (gconj Q.c) P.c) M.a) := by
          rw [hQc_eq, gmul_sub, gmul_assoc, gmul_assoc]
        rw [hqc] at h1
        ext
        · have := congrArg Prod.fst h1; simp only [n0, gsub, gmul, gneg] at this ⊢; linarith
        · have := congrArg Prod.snd h1; simp only [n0, gsub, gmul, gneg] at this ⊢; linarith
      have hns := KPlus_nonS5_norm24_lt_M M ha hc (by omega) (by
        rcases gnorm_eq_2_cases n0 hn0_2 with hn0 | hn0 | hn0 | hn0 <;> rw [hn0] at hinv_n0
        · exact Or.inl hinv_n0
        · exact Or.inr (Or.inl hinv_n0)
        · exact Or.inr (Or.inr (Or.inl hinv_n0))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hinv_n0))))
      exact ⟨le_of_lt hns.2, fun _ => hns.2⟩
  · have hsplit4 : (gnorm P.c = 1 ∧ gnorm Q.c = 4) ∨ (gnorm P.c = 2 ∧ gnorm Q.c = 2) ∨
        (gnorm P.c = 4 ∧ gnorm Q.c = 1) := by
      have hle : gnorm P.c ≤ 4 := by nlinarith
      rcases (by omega : gnorm P.c = 1 ∨ gnorm P.c = 2 ∨ gnorm P.c = 3 ∨ gnorm P.c = 4) with h1 | h2 | h3 | h4
      · exact Or.inl ⟨h1, by nlinarith⟩
      · exact Or.inr (Or.inl ⟨h2, by nlinarith⟩)
      · exfalso; exact (gnorm_not_3_6_7 P.c).1 h3
      · exact Or.inr (Or.inr ⟨h4, by nlinarith⟩)
    rcases hsplit4 with ⟨hn1, hr4⟩ | ⟨hn2, hr2⟩ | ⟨hn4, hr1⟩
    · have hle1 := even_rprime_norm1_le_one M P ha hc hn1 (Or.inr hr4)
      exact ⟨by linarith, fun _ => by linarith⟩
    · exact absurd (norm2_norm2_impossible M P ha hc hn2 hr2) id
    · set n0 : GInt := gneg (gmul (gconj Q.c) P.c)
      have hn0_4 : gnorm n0 = 4 := by rw [gnorm_neg, gnorm_mul, gnorm_conj, hr1, hn4]; decide
      have hinv_n0 : GInvCong M.c M.a n0 := by
        refine ⟨gneg (gmul (gconj Q.c) P.a), ?_⟩
        have hqc : gmul (gconj Q.c) Q.c = (1, 0) := by rw [gmul_comm, gmul_conj_self, hr1]
        have h1 : gmul (gconj Q.c) Q.c = gsub (gmul (gmul (gconj Q.c) P.a) M.c) (gmul (gmul (gconj Q.c) P.c) M.a) := by
          rw [hQc_eq, gmul_sub, gmul_assoc, gmul_assoc]
        rw [hqc] at h1
        ext
        · have := congrArg Prod.fst h1; simp only [n0, gsub, gmul, gneg] at this ⊢; linarith
        · have := congrArg Prod.snd h1; simp only [n0, gsub, gmul, gneg] at this ⊢; linarith
      rcases gnorm_eq_4_cases n0 hn0_4 with hn0 | hn0 | hn0 | hn0 <;> rw [hn0] at hinv_n0
      · have hns := KPlus_nonS5_norm24_lt_M M ha hc (by omega)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hinv_n0)))))
        exact ⟨le_of_lt hns.2, fun _ => hns.2⟩
      · have hns := KPlus_nonS5_norm24_lt_M M ha hc (by omega)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hinv_n0)))))
        exact ⟨le_of_lt hns.2, fun _ => hns.2⟩
      · have hb := KPlus_pm2i_bound M ha hc (Or.inl hinv_n0)
        exact ⟨hb.1, fun hnot => absurd (Or.inr (Or.inr (Or.inr (Or.inl hinv_n0)))) hnot⟩
      · have hb := KPlus_pm2i_bound M ha hc (Or.inr hinv_n0)
        exact ⟨hb.1, fun hnot => absurd (Or.inr (Or.inr (Or.inr (Or.inr hinv_n0)))) hnot⟩
  · exact from_strict_C (splitting_bound_norm5 M P ha hc hN hp5)
  · exact from_strict_C (splitting_bound_generic M P ha hc hN hn hQne hshortQ hp8)

/-- **MAIN THEOREM A (`sharp_gaussian_extremality_large`).**
For EVERY `M ∈ SL_2(Z[i])` with primary first column `(a, c)` and `N(c) ≥ 4225`:
    `|K_+(M)| ≤ M(c)`. -/
theorem sharp_gaussian_extremality_large (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) :
    |KPlusMat M| ≤ MVal M.c :=
  (sharp_extremality_and_classification_master M ha hc hN).1

/-- **MAIN THEOREM B (`maximizer_classification_large`).**
For EVERY `M ∈ SL_2(Z[i])` with primary first column `(a, c)` and `N(c) ≥ 4225`,
every maximizer `|K_+(M)| = M(c)` belongs to `S_5 = {-1, i, -i, (2i)^{-1}, (-2i)^{-1}}`. -/
theorem maximizer_classification_large (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) (hmax : |KPlusMat M| = MVal M.c) :
    InS5 M.a M.c := by
  by_contra hnot
  have hlt := (sharp_extremality_and_classification_master M ha hc hN).2 hnot
  omega

/-- **EXACT IFF MAXIMIZER CHARACTERIZATION (`maximizer_iff_large`).**
For EVERY `M ∈ SL_2(Z[i])` with primary `(a, c)` and `N(c) ≥ 4225`, `|K_+(M)| = M(c)` holds
IF AND ONLY IF `a mod c` is one of the 5 classes in `S_5` AND that class's closed form equals `M(c)`. -/
theorem maximizer_iff_large (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) :
    |KPlusMat M| = MVal M.c ↔
      (GCong M.c M.a (-1, 0) ∧ |M.c.2| / 2 = MVal M.c) ∨
      (GCong M.c M.a (0, 1) ∧ |M.c.1 - M.c.2 - 1| / 4 = MVal M.c) ∨
      (GCong M.c M.a (0, -1) ∧ |-M.c.1 - M.c.2 + 1| / 4 = MVal M.c) ∨
      (GInvCong M.c M.a (0, 2) ∧ |M.c.1 - 1 - 2 * delta2Twice M.c| / 4 = MVal M.c) ∨
      (GInvCong M.c M.a (0, -2) ∧ |1 - M.c.1 - 2 * delta2Twice M.c| / 4 = MVal M.c) := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords M.c hc
  have hu := KPlus_unit_exact M ha hc
  have h4 := KPlus_norm4_inv_exact M ha hc
  have hd_mod : (M.c.1 - 1 - 2 * delta2Twice M.c) % 4 = 0 ∧
      (1 - M.c.1 - 2 * delta2Twice M.c) % 4 = 0 := by
    unfold delta2Twice; split_ifs <;> omega
  constructor
  · intro hmax
    rcases maximizer_classification_large M ha hc hN hmax with h | h | h | h | h
    · left; refine ⟨h, ?_⟩
      rw [hu.2.1 h, abs_ediv_eq M.c.2 2 (by decide) hmod2] at hmax; exact hmax
    · right; left; refine ⟨h, ?_⟩
      rw [hu.2.2.1 h, abs_ediv_eq (M.c.1 - M.c.2 - 1) 4 (by decide) hmod4] at hmax; exact hmax
    · right; right; left; refine ⟨h, ?_⟩
      rw [hu.2.2.2 h, abs_ediv_eq (-M.c.1 - M.c.2 + 1) 4 (by decide) (by omega)] at hmax; exact hmax
    · right; right; right; left; refine ⟨h, ?_⟩
      rw [h4.2.2.1 h, abs_ediv_eq _ 4 (by decide) hd_mod.1] at hmax; exact hmax
    · right; right; right; right; refine ⟨h, ?_⟩
      rw [h4.2.2.2 h, abs_ediv_eq _ 4 (by decide) hd_mod.2] at hmax; exact hmax
  · rintro (⟨h, heq⟩ | ⟨h, heq⟩ | ⟨h, heq⟩ | ⟨h, heq⟩ | ⟨h, heq⟩)
    · rw [hu.2.1 h, abs_ediv_eq M.c.2 2 (by decide) hmod2, heq]
    · rw [hu.2.2.1 h, abs_ediv_eq (M.c.1 - M.c.2 - 1) 4 (by decide) hmod4, heq]
    · rw [hu.2.2.2 h, abs_ediv_eq (-M.c.1 - M.c.2 + 1) 4 (by decide) (by omega), heq]
    · rw [h4.2.2.1 h, abs_ediv_eq _ 4 (by decide) hd_mod.1, heq]
    · rw [h4.2.2.2 h, abs_ediv_eq _ 4 (by decide) hd_mod.2, heq]

/-- **COROLLARY (`maximizer_purely_unit_of_abs_s_ge_4`).**
For EVERY `M ∈ SL_2(Z[i])` with primary first column `(a, c)`, `N(c) ≥ 4225`, and `|Im(c)| ≥ 4`,
every maximizer `|K_+(M)| = M(c)` is a unit `a ∈ {-1, i, -i} (mod c)`. -/
theorem maximizer_purely_unit_of_abs_s_ge_4 (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) (hs : 4 ≤ |M.c.2|) (hmax : |KPlusMat M| = MVal M.c) :
    InUnits3 M.a M.c := by
  have hin5 := maximizer_classification_large M ha hc hN hmax
  rcases hin5 with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · exfalso; have hlt := (KPlus_pm2i_bound M ha hc (Or.inl h4)).2 hs; omega
  · exfalso; have hlt := (KPlus_pm2i_bound M ha hc (Or.inr h5)).2 hs; omega

/-- **COMPLETE 5-REGIME CLASSIFICATION (`maximizer_five_regimes_large`).**
For EVERY `M ∈ SL_2(Z[i])` with primary `(a, c)` and `N(c) ≥ 4225`:
- Regime 1 (`s = 0`, real axis): `|K_+(M)| = M(c) ↔ a ∈ {i, -i, (2i)^{-1}, (-2i)^{-1}}` (multiplicity 4).
- Regime 2 (`|s| = 2`, near-real strip): `|K_+(M)| = M(c)` iff `a` is the unique sign-aligned unit in
  `{i, -i}` OR the unique sign-aligned inverse in `{(2i)^{-1}, (-2i)^{-1}}` (multiplicity 2).
- Regime 3 (`|s| ≥ 4 ∧ |r - 1| > |s|`): unique unit maximizer in `{i, -i}` (multiplicity 1).
- Regime 4 (`|s| ≥ 4 ∧ |r - 1| = |s|`): two unit maximizers, `-1` and the unique sign-aligned `±i` (multiplicity 2).
- Regime 5 (`|s| ≥ 4 ∧ |r - 1| < |s|`): unique unit maximizer `-1` (multiplicity 1). -/
theorem maximizer_five_regimes_large (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) :
    -- Regime 1: real axis `s = 0` (multiplicity 4)
    (M.c.2 = 0 →
      (|KPlusMat M| = MVal M.c ↔
        GCong M.c M.a (0, 1) ∨ GCong M.c M.a (0, -1) ∨
        GInvCong M.c M.a (0, 2) ∨ GInvCong M.c M.a (0, -2))) ∧
    -- Regime 2: near-real strip `|s| = 2` (multiplicity 2: one of `±i` and one of `(±2i)^{-1}`)
    (|M.c.2| = 2 →
      (|KPlusMat M| = MVal M.c ↔
        (if (M.c.1 - 1) * M.c.2 < 0 then GCong M.c M.a (0, 1) else GCong M.c M.a (0, -1)) ∨
        (if (M.c.1 - 1) * delta2Twice M.c < 0 then GInvCong M.c M.a (0, 2) else GInvCong M.c M.a (0, -2)))) ∧
    -- Regime 3: `|s| ≥ 4 ∧ |r - 1| > |s|` (multiplicity 1: unique unit `±i`)
    (4 ≤ |M.c.2| → |M.c.2| < |M.c.1 - 1| →
      (|KPlusMat M| = MVal M.c ↔
        if (M.c.1 - 1) * M.c.2 < 0 then GCong M.c M.a (0, 1) else GCong M.c M.a (0, -1))) ∧
    -- Regime 4: diagonal `|s| ≥ 4 ∧ |r - 1| = |s|` (multiplicity 2: `-1` and unique `±i`)
    (4 ≤ |M.c.2| → |M.c.1 - 1| = |M.c.2| →
      (|KPlusMat M| = MVal M.c ↔
        GCong M.c M.a (-1, 0) ∨
        if (M.c.1 - 1) * M.c.2 < 0 then GCong M.c M.a (0, 1) else GCong M.c M.a (0, -1))) ∧
    -- Regime 5: imaginary cone `|s| ≥ 4 ∧ |r - 1| < |s|` (multiplicity 1: unique unit `-1`)
    (4 ≤ |M.c.2| → |M.c.1 - 1| < |M.c.2| →
      (|KPlusMat M| = MVal M.c ↔ GCong M.c M.a (-1, 0))) := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords M.c hc
  have hiff := maximizer_iff_large M ha hc hN
  have hM_ge16 : 16 ≤ MVal M.c := by
    have hC65 : (65 : ℝ) ≤ Real.sqrt (gnorm M.c : ℝ) := by
      have : (4225 : ℝ) ≤ (gnorm M.c : ℝ) := by exact_mod_cast hN
      rw [show (65 : ℝ) = Real.sqrt 4225 by norm_num]; exact Real.sqrt_le_sqrt this
    have := MVal_lower_bound M.c hc
    have : (16 : ℝ) ≤ (MVal M.c : ℝ) := by linarith
    exact_mod_cast this
  have hmul_div : 2 * (|M.c.2| / 2) = |M.c.2| ∧
      4 * (|M.c.1 - M.c.2 - 1| / 4) = |M.c.1 - M.c.2 - 1| ∧
      4 * (|-M.c.1 - M.c.2 + 1| / 4) = |-M.c.1 - M.c.2 + 1| :=
    ⟨mul_abs_ediv _ 2 (by decide) hmod2,
     mul_abs_ediv _ 4 (by decide) hmod4,
     mul_abs_ediv _ 4 (by decide) (by omega)⟩
  -- Helper: compute `4 * MVal c` from `|r - 1|` and `|s|`!
  have h4M_eq : 4 * MVal M.c = max (2 * |M.c.2|) (|M.c.1 - 1| + |M.c.2|) := by
    obtain ⟨h0, h1, h2, hsum⟩ := MVal_bounds_coords M.c hc
    have hmax_ge : max (2 * |M.c.2|) (|M.c.1 - 1| + |M.c.2|) ≤ 4 * MVal M.c := max_le h0 hsum
    have hM_le : 4 * MVal M.c ≤ max (2 * |M.c.2|) (|M.c.1 - 1| + |M.c.2|) := by
      unfold MVal
      have heq1 : |M.c.1 - M.c.2 - 1| ≤ |M.c.1 - 1| + |M.c.2| := by
        have := abs_sub (M.c.1 - 1) M.c.2
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      have heq2 : |-M.c.1 - M.c.2 + 1| ≤ |M.c.1 - 1| + |M.c.2| := by
        have := abs_add_le (-(M.c.1 - 1)) (-M.c.2)
        rw [abs_neg, abs_neg] at this
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      rcases le_total (|M.c.2| / 2) (max (|M.c.1 - M.c.2 - 1| / 4) (|-M.c.1 - M.c.2 + 1| / 4)) with h | h
      · rw [max_eq_right h]
        rcases le_total (|M.c.1 - M.c.2 - 1| / 4) (|-M.c.1 - M.c.2 + 1| / 4) with h' | h'
        · rw [max_eq_right h']; linarith [le_max_right (2 * |M.c.2|) (|M.c.1 - 1| + |M.c.2|)]
        · rw [max_eq_left h']; linarith [le_max_right (2 * |M.c.2|) (|M.c.1 - 1| + |M.c.2|)]
      · rw [max_eq_left h]
        linarith [le_max_left (2 * |M.c.2|) (|M.c.1 - 1| + |M.c.2|)]
    exact le_antisymm hM_le hmax_ge
  -- Helper: when `r - 1 ≠ 0` and `s ≠ 0`, exact values of `|r - s - 1|` and `|-r - s + 1|` vs `|r - 1| + |s|`!
  have hsign_i : M.c.1 - 1 ≠ 0 → M.c.2 ≠ 0 →
      (((M.c.1 - 1) * M.c.2 < 0 → |M.c.1 - M.c.2 - 1| = |M.c.1 - 1| + |M.c.2| ∧ |-M.c.1 - M.c.2 + 1| < |M.c.1 - 1| + |M.c.2|) ∧
       (¬ (M.c.1 - 1) * M.c.2 < 0 → |-M.c.1 - M.c.2 + 1| = |M.c.1 - 1| + |M.c.2| ∧ |M.c.1 - M.c.2 - 1| < |M.c.1 - 1| + |M.c.2|)) := by
    intro hr0 hs0
    rcases lt_or_gt_of_ne hr0 with hr | hr <;> rcases lt_or_gt_of_ne hs0 with hs | hs
    · have hp : 0 < (M.c.1 - 1) * M.c.2 := mul_pos_of_neg_of_neg hr hs
      refine ⟨fun h => absurd h (not_lt.mpr (le_of_lt hp)), fun _ => ?_⟩
      rw [abs_of_neg hr, abs_of_neg hs, abs_of_pos (by omega : 0 < -M.c.1 - M.c.2 + 1)]
      refine ⟨by ring, ?_⟩
      rcases le_or_gt 0 (M.c.1 - M.c.2 - 1) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    · have hn : (M.c.1 - 1) * M.c.2 < 0 := mul_neg_of_neg_of_pos hr hs
      refine ⟨fun _ => ?_, fun h => absurd hn h⟩
      rw [abs_of_neg hr, abs_of_pos hs, abs_of_neg (by omega : M.c.1 - M.c.2 - 1 < 0)]
      refine ⟨by ring, ?_⟩
      rcases le_or_gt 0 (-M.c.1 - M.c.2 + 1) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    · have hn : (M.c.1 - 1) * M.c.2 < 0 := mul_neg_of_pos_of_neg hr hs
      refine ⟨fun _ => ?_, fun h => absurd hn h⟩
      rw [abs_of_pos hr, abs_of_neg hs, abs_of_pos (by omega : 0 < M.c.1 - M.c.2 - 1)]
      refine ⟨by ring, ?_⟩
      rcases le_or_gt 0 (-M.c.1 - M.c.2 + 1) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    · have hp : 0 < (M.c.1 - 1) * M.c.2 := mul_pos hr hs
      refine ⟨fun h => absurd h (not_lt.mpr (le_of_lt hp)), fun _ => ?_⟩
      rw [abs_of_pos hr, abs_of_pos hs, abs_of_neg (by omega : -M.c.1 - M.c.2 + 1 < 0)]
      refine ⟨by ring, ?_⟩
      rcases le_or_gt 0 (M.c.1 - M.c.2 - 1) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Regime 1: `s = 0`
    intro hs0
    have hd0 : delta2Twice M.c = 0 := by unfold delta2Twice; simp [hs0]
    have h4M : 4 * MVal M.c = |M.c.1 - 1| := by
      rw [h4M_eq, hs0, abs_zero, mul_zero, add_zero, max_eq_right (abs_nonneg _)]
    have h_m1 : |M.c.2| / 2 ≠ MVal M.c := by rw [hs0, abs_zero]; omega
    have h_i : |M.c.1 - M.c.2 - 1| / 4 = MVal M.c := by
      have : |M.c.1 - M.c.2 - 1| = |M.c.1 - 1| := by rw [hs0]; ring_nf
      omega
    have h_mi : |-M.c.1 - M.c.2 + 1| / 4 = MVal M.c := by
      have : |-M.c.1 - M.c.2 + 1| = |M.c.1 - 1| := by
        rw [hs0, show (-M.c.1 - 0 + 1 : ℤ) = -(M.c.1 - 1) by ring, abs_neg]
      omega
    have h_2i : |M.c.1 - 1 - 2 * delta2Twice M.c| / 4 = MVal M.c := by
      rw [hd0]; simp only [mul_zero, sub_zero]
      have := mul_abs_ediv (M.c.1 - 1) 4 (by decide) (by omega); omega
    have h_m2i : |1 - M.c.1 - 2 * delta2Twice M.c| / 4 = MVal M.c := by
      rw [hd0]; simp only [mul_zero, sub_zero, show (1 - M.c.1 : ℤ) = -(M.c.1 - 1) by ring, abs_neg]
      have := mul_abs_ediv (M.c.1 - 1) 4 (by decide) (by omega); omega
    rw [hiff]
    simp only [h_m1, h_i, h_mi, h_2i, h_m2i, and_false, false_or, and_true]
  · -- Regime 2: `|s| = 2`
    intro hs2
    have hcsq : M.c.2 * M.c.2 = 4 := by
      rcases le_or_gt 0 M.c.2 with h | h
      · rw [abs_of_nonneg h] at hs2; rw [hs2]; decide
      · rw [abs_of_neg h] at hs2; have h2 : M.c.2 = -2 := by omega
        rw [h2]; decide
    have hr_big : 4 ≤ |M.c.1 - 1| := by
      unfold gnorm at hN
      have hr2 : 4221 ≤ M.c.1 * M.c.1 := by linarith
      have hnot : ¬ (-4 ≤ M.c.1 ∧ M.c.1 ≤ 4) := by intro ⟨h1, h2⟩; nlinarith
      rcases le_or_gt 0 (M.c.1 - 1) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    have hr0 : M.c.1 - 1 ≠ 0 := by intro h; rw [h, abs_zero] at hr_big; omega
    have hs0 : M.c.2 ≠ 0 := by intro h; rw [h, abs_zero] at hs2; omega
    have h4M : 4 * MVal M.c = |M.c.1 - 1| + 2 := by
      rw [h4M_eq, hs2, max_eq_right (by omega)]
    have h_m1 : |M.c.2| / 2 ≠ MVal M.c := by rw [hs2]; omega
    have hs4 : M.c.2 % 4 ≠ 0 := by
      rcases le_or_gt 0 M.c.2 with h | h
      · rw [abs_of_nonneg h] at hs2; omega
      · rw [abs_of_neg h] at hs2; omega
    have hd_pm : delta2Twice M.c = 1 ∨ delta2Twice M.c = -1 := by
      unfold delta2Twice; simp only [hs4, ↓reduceIte]; split_ifs <;> simp
    have hd_mod : (M.c.1 - 1 - 2 * delta2Twice M.c) % 4 = 0 ∧
        (1 - M.c.1 - 2 * delta2Twice M.c) % 4 = 0 := by
      rcases hd_pm with hd | hd <;> rw [hd] <;> omega
    have hmul_d1 := mul_abs_ediv _ 4 (by decide) hd_mod.1
    have hmul_d2 := mul_abs_ediv _ 4 (by decide) hd_mod.2
    have hsign_d :
        ((M.c.1 - 1) * delta2Twice M.c < 0 →
          |M.c.1 - 1 - 2 * delta2Twice M.c| / 4 = MVal M.c ∧
          |1 - M.c.1 - 2 * delta2Twice M.c| / 4 ≠ MVal M.c) ∧
        (¬ (M.c.1 - 1) * delta2Twice M.c < 0 →
          |1 - M.c.1 - 2 * delta2Twice M.c| / 4 = MVal M.c ∧
          |M.c.1 - 1 - 2 * delta2Twice M.c| / 4 ≠ MVal M.c) := by
      rcases lt_or_gt_of_ne hr0 with hr | hr <;> rcases hd_pm with hd | hd
      · have hn : (M.c.1 - 1) * delta2Twice M.c < 0 := by rw [hd]; linarith
        refine ⟨fun _ => ?_, fun h => absurd hn h⟩
        rw [hd] at hmul_d1 hmul_d2 ⊢
        rw [abs_of_neg hr] at h4M hr_big
        rw [abs_of_neg (by omega : M.c.1 - 1 - 2 * 1 < 0)] at hmul_d1 ⊢
        rw [abs_of_pos (by omega : 0 < 1 - M.c.1 - 2 * 1)] at hmul_d2 ⊢
        omega
      · have hp : 0 < (M.c.1 - 1) * delta2Twice M.c := by rw [hd]; linarith
        refine ⟨fun h => absurd h (not_lt.mpr (le_of_lt hp)), fun _ => ?_⟩
        rw [hd] at hmul_d1 hmul_d2 ⊢
        rw [abs_of_neg hr] at h4M hr_big
        rw [abs_of_neg (by omega : M.c.1 - 1 - 2 * (-1) < 0)] at hmul_d1 ⊢
        rw [abs_of_pos (by omega : 0 < 1 - M.c.1 - 2 * (-1))] at hmul_d2 ⊢
        omega
      · have hp : 0 < (M.c.1 - 1) * delta2Twice M.c := by rw [hd]; linarith
        refine ⟨fun h => absurd h (not_lt.mpr (le_of_lt hp)), fun _ => ?_⟩
        rw [hd] at hmul_d1 hmul_d2 ⊢
        rw [abs_of_pos hr] at h4M hr_big
        rw [abs_of_pos (by omega : 0 < M.c.1 - 1 - 2 * 1)] at hmul_d1 ⊢
        rw [abs_of_neg (by omega : 1 - M.c.1 - 2 * 1 < 0)] at hmul_d2 ⊢
        omega
      · have hn : (M.c.1 - 1) * delta2Twice M.c < 0 := by rw [hd]; linarith
        refine ⟨fun _ => ?_, fun h => absurd hn h⟩
        rw [hd] at hmul_d1 hmul_d2 ⊢
        rw [abs_of_pos hr] at h4M hr_big
        rw [abs_of_pos (by omega : 0 < M.c.1 - 1 - 2 * (-1))] at hmul_d1 ⊢
        rw [abs_of_neg (by omega : 1 - M.c.1 - 2 * (-1) < 0)] at hmul_d2 ⊢
        omega
    rw [hiff]
    by_cases hsi : (M.c.1 - 1) * M.c.2 < 0 <;> by_cases hsd : (M.c.1 - 1) * delta2Twice M.c < 0
    · obtain ⟨hi1, hi2⟩ := (hsign_i hr0 hs0).1 hsi
      obtain ⟨hd1, hd2⟩ := hsign_d.1 hsd
      have hi_eq : |M.c.1 - M.c.2 - 1| / 4 = MVal M.c := by omega
      have hmi_ne : |-M.c.1 - M.c.2 + 1| / 4 ≠ MVal M.c := by omega
      simp only [hsi, hsd, ↓reduceIte, h_m1, hi_eq, hmi_ne, hd1, hd2, and_false, false_or, or_false, and_true]
    · obtain ⟨hi1, hi2⟩ := (hsign_i hr0 hs0).1 hsi
      obtain ⟨hd1, hd2⟩ := hsign_d.2 hsd
      have hi_eq : |M.c.1 - M.c.2 - 1| / 4 = MVal M.c := by omega
      have hmi_ne : |-M.c.1 - M.c.2 + 1| / 4 ≠ MVal M.c := by omega
      simp only [hsi, hsd, ↓reduceIte, h_m1, hi_eq, hmi_ne, hd1, hd2, and_false, false_or, and_true]
    · obtain ⟨hmi1, hmi2⟩ := (hsign_i hr0 hs0).2 hsi
      obtain ⟨hd1, hd2⟩ := hsign_d.1 hsd
      have hmi_eq : |-M.c.1 - M.c.2 + 1| / 4 = MVal M.c := by omega
      have hi_ne : |M.c.1 - M.c.2 - 1| / 4 ≠ MVal M.c := by omega
      simp only [hsi, hsd, ↓reduceIte, h_m1, hi_ne, hmi_eq, hd1, hd2, and_false, false_or, or_false, and_true]
    · obtain ⟨hmi1, hmi2⟩ := (hsign_i hr0 hs0).2 hsi
      obtain ⟨hd1, hd2⟩ := hsign_d.2 hsd
      have hmi_eq : |-M.c.1 - M.c.2 + 1| / 4 = MVal M.c := by omega
      have hi_ne : |M.c.1 - M.c.2 - 1| / 4 ≠ MVal M.c := by omega
      simp only [hsi, hsd, ↓reduceIte, h_m1, hi_ne, hmi_eq, hd1, hd2, and_false, false_or, and_true]
  · -- Regime 3: `|s| ≥ 4 ∧ |r - 1| > |s|`
    intro hs4 hgt
    have hr0 : M.c.1 - 1 ≠ 0 := by intro h; rw [h, abs_zero] at hgt; linarith
    have hs0 : M.c.2 ≠ 0 := by intro h; rw [h, abs_zero] at hs4; omega
    have h4M : 4 * MVal M.c = |M.c.1 - 1| + |M.c.2| := by rw [h4M_eq, max_eq_right (by linarith)]
    have h_m1 : |M.c.2| / 2 ≠ MVal M.c := by omega
    have hno2i : ¬ (GInvCong M.c M.a (0, 2) ∧ |M.c.1 - 1 - 2 * delta2Twice M.c| / 4 = MVal M.c) := by
      intro ⟨h, heq⟩
      have hlt := (KPlus_pm2i_bound M ha hc (Or.inl h)).2 hs4
      have h4k := (KPlus_norm4_inv_exact M ha hc).2.2.1 h
      have hd_mod : (M.c.1 - 1 - 2 * delta2Twice M.c) % 4 = 0 := by unfold delta2Twice; split_ifs <;> omega
      rw [h4k, abs_ediv_eq _ 4 (by decide) hd_mod] at hlt; omega
    have hnom2i : ¬ (GInvCong M.c M.a (0, -2) ∧ |1 - M.c.1 - 2 * delta2Twice M.c| / 4 = MVal M.c) := by
      intro ⟨h, heq⟩
      have hlt := (KPlus_pm2i_bound M ha hc (Or.inr h)).2 hs4
      have h4k := (KPlus_norm4_inv_exact M ha hc).2.2.2 h
      have hd_mod : (1 - M.c.1 - 2 * delta2Twice M.c) % 4 = 0 := by unfold delta2Twice; split_ifs <;> omega
      rw [h4k, abs_ediv_eq _ 4 (by decide) hd_mod] at hlt; omega
    rw [hiff]
    by_cases hsi : (M.c.1 - 1) * M.c.2 < 0
    · obtain ⟨hi1, hi2⟩ := (hsign_i hr0 hs0).1 hsi
      have hi_eq : |M.c.1 - M.c.2 - 1| / 4 = MVal M.c := by omega
      have hmi_ne : |-M.c.1 - M.c.2 + 1| / 4 ≠ MVal M.c := by omega
      simp only [hsi, ↓reduceIte, h_m1, hi_eq, hmi_ne, hno2i, hnom2i, and_false, false_or, or_false, and_true]
    · obtain ⟨hmi1, hmi2⟩ := (hsign_i hr0 hs0).2 hsi
      have hmi_eq : |-M.c.1 - M.c.2 + 1| / 4 = MVal M.c := by omega
      have hi_ne : |M.c.1 - M.c.2 - 1| / 4 ≠ MVal M.c := by omega
      simp only [hsi, ↓reduceIte, h_m1, hi_ne, hmi_eq, hno2i, hnom2i, and_false, false_or, or_false, and_true]
  · -- Regime 4: `|s| ≥ 4 ∧ |r - 1| = |s|`
    intro hs4 heq_rs
    have hr0 : M.c.1 - 1 ≠ 0 := by intro h; rw [h, abs_zero] at heq_rs; linarith
    have hs0 : M.c.2 ≠ 0 := by intro h; rw [h, abs_zero] at hs4; omega
    have h4M : 4 * MVal M.c = 2 * |M.c.2| := by rw [h4M_eq, heq_rs, max_eq_left (by linarith)]
    have h_m1 : |M.c.2| / 2 = MVal M.c := by omega
    have hno2i : ¬ (GInvCong M.c M.a (0, 2) ∧ |M.c.1 - 1 - 2 * delta2Twice M.c| / 4 = MVal M.c) := by
      intro ⟨h, heq⟩
      have hlt := (KPlus_pm2i_bound M ha hc (Or.inl h)).2 hs4
      have h4k := (KPlus_norm4_inv_exact M ha hc).2.2.1 h
      have hd_mod : (M.c.1 - 1 - 2 * delta2Twice M.c) % 4 = 0 := by unfold delta2Twice; split_ifs <;> omega
      rw [h4k, abs_ediv_eq _ 4 (by decide) hd_mod] at hlt; omega
    have hnom2i : ¬ (GInvCong M.c M.a (0, -2) ∧ |1 - M.c.1 - 2 * delta2Twice M.c| / 4 = MVal M.c) := by
      intro ⟨h, heq⟩
      have hlt := (KPlus_pm2i_bound M ha hc (Or.inr h)).2 hs4
      have h4k := (KPlus_norm4_inv_exact M ha hc).2.2.2 h
      have hd_mod : (1 - M.c.1 - 2 * delta2Twice M.c) % 4 = 0 := by unfold delta2Twice; split_ifs <;> omega
      rw [h4k, abs_ediv_eq _ 4 (by decide) hd_mod] at hlt; omega
    rw [hiff]
    by_cases hsi : (M.c.1 - 1) * M.c.2 < 0
    · obtain ⟨hi1, hi2⟩ := (hsign_i hr0 hs0).1 hsi
      have hi_eq : |M.c.1 - M.c.2 - 1| / 4 = MVal M.c := by omega
      have hmi_ne : |-M.c.1 - M.c.2 + 1| / 4 ≠ MVal M.c := by omega
      simp only [hsi, ↓reduceIte, h_m1, hi_eq, hmi_ne, hno2i, hnom2i, and_false, or_false, and_true]
    · obtain ⟨hmi1, hmi2⟩ := (hsign_i hr0 hs0).2 hsi
      have hmi_eq : |-M.c.1 - M.c.2 + 1| / 4 = MVal M.c := by omega
      have hi_ne : |M.c.1 - M.c.2 - 1| / 4 ≠ MVal M.c := by omega
      simp only [hsi, ↓reduceIte, h_m1, hi_ne, hmi_eq, hno2i, hnom2i, and_false, false_or, or_false, and_true]
  · -- Regime 5: `|s| ≥ 4 ∧ |r - 1| < |s|`
    intro hs4 hlt_rs
    have h4M : 4 * MVal M.c = 2 * |M.c.2| := by rw [h4M_eq, max_eq_left (by linarith)]
    have h_m1 : |M.c.2| / 2 = MVal M.c := by omega
    have hi_ne : |M.c.1 - M.c.2 - 1| / 4 ≠ MVal M.c := by
      have h1 : |M.c.1 - M.c.2 - 1| ≤ |M.c.1 - 1| + |M.c.2| := by
        have := abs_sub (M.c.1 - 1) M.c.2
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      omega
    have hmi_ne : |-M.c.1 - M.c.2 + 1| / 4 ≠ MVal M.c := by
      have h1 : |-M.c.1 - M.c.2 + 1| ≤ |M.c.1 - 1| + |M.c.2| := by
        have := abs_add_le (-(M.c.1 - 1)) (-M.c.2)
        rw [abs_neg, abs_neg] at this
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      omega
    have hno2i : ¬ (GInvCong M.c M.a (0, 2) ∧ |M.c.1 - 1 - 2 * delta2Twice M.c| / 4 = MVal M.c) := by
      intro ⟨h, heq⟩
      have hlt := (KPlus_pm2i_bound M ha hc (Or.inl h)).2 hs4
      have h4k := (KPlus_norm4_inv_exact M ha hc).2.2.1 h
      have hd_mod : (M.c.1 - 1 - 2 * delta2Twice M.c) % 4 = 0 := by unfold delta2Twice; split_ifs <;> omega
      rw [h4k, abs_ediv_eq _ 4 (by decide) hd_mod] at hlt; omega
    have hnom2i : ¬ (GInvCong M.c M.a (0, -2) ∧ |1 - M.c.1 - 2 * delta2Twice M.c| / 4 = MVal M.c) := by
      intro ⟨h, heq⟩
      have hlt := (KPlus_pm2i_bound M ha hc (Or.inr h)).2 hs4
      have h4k := (KPlus_norm4_inv_exact M ha hc).2.2.2 h
      have hd_mod : (1 - M.c.1 - 2 * delta2Twice M.c) % 4 = 0 := by unfold delta2Twice; split_ifs <;> omega
      rw [h4k, abs_ediv_eq _ 4 (by decide) hd_mod] at hlt; omega
    rw [hiff]
    simp only [h_m1, hi_ne, hmi_ne, hno2i, hnom2i, and_false, or_false, and_true]

/-- **MAIN THEOREM D1 (`second_tier_four_fifths_upper_all`):**
UNCONDITIONAL FOR ALL PRIMARY MODULI `c` WITH `N(c) ≥ 5` (no threshold `4225` needed!):
every coprime residue class `a mod c ∉ S_5` satisfies the exact sharp `4/5` spectral-gap bound
    `|K_+(M)| ≤ (4/5) * M(c) + 2 * N(c)^{1/4} + 2`. -/
theorem second_tier_four_fifths_upper_all (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    |(KPlusMat M : ℝ)| ≤
      (4 / 5 : ℝ) * (MVal M.c : ℝ) + 2 * Real.sqrt (Real.sqrt (gnorm M.c : ℝ)) + 2 := by
  have hc_ne : M.c ≠ (0, 0) := (gnorm_pos_iff M.c).mp (by omega)
  obtain ⟨P, hnz, hshort⟩ := exists_short_gaussian_vector M.a M.c hc_ne
  obtain ⟨hn, hr⟩ := short_vector_both_nonzero M P hN hnz hshort
  set Q := P.inv * M
  have hQc_eq : Q.c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [Q, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  have hQne : Q.c ≠ (0, 0) := by rw [hQc_eq]; exact hr
  have hshortQ : (gnorm P.c + gnorm Q.c) ^ 2 ≤ 2 * gnorm M.c := by rw [hQc_eq]; exact hshort
  have hnn_pos : 1 ≤ gnorm P.c := (gnorm_pos_iff P.c).mpr hn
  have hnr_pos : 1 ≤ gnorm Q.c := (gnorm_pos_iff Q.c).mpr hQne
  have hM_nn : (0 : ℝ) ≤ (MVal M.c : ℝ) := by exact_mod_cast MVal_nonneg M.c
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (Real.sqrt (gnorm M.c : ℝ)) := Real.sqrt_nonneg _
  have hM_s := (MVal_bounds_coords M.c hc).1
  rcases prod_cases_of_gnorms P.c Q.c hn hQne with hp1 | hp2 | hp4 | hp5 | hp8
  · have hn1 : gnorm P.c = 1 := by nlinarith
    have hr1 : gnorm Q.c = 1 := by nlinarith
    set u : GInt := gneg (gmul (gconj P.c) Q.c)
    have hu1 : gnorm u = 1 := by rw [gnorm_neg, gnorm_mul, gnorm_conj, hn1, hr1]; decide
    have hcong_u : GCong M.c M.a u := by
      refine ⟨gmul (gconj P.c) P.a, ?_⟩
      have hpc : gmul (gconj P.c) P.c = (1, 0) := by rw [gmul_comm, gmul_conj_self, hn1]
      have h1 : gmul (gconj P.c) Q.c = gsub (gmul (gmul (gconj P.c) P.a) M.c) M.a := by
        rw [hQc_eq, gmul_sub, ← gmul_assoc, ← gmul_assoc, hpc, one_gmul]
      ext
      · have := congrArg Prod.fst h1; simp only [u, gsub, gneg] at this ⊢; linarith
      · have := congrArg Prod.snd h1; simp only [u, gsub, gneg] at this ⊢; linarith
    rcases gnorm_eq_1_cases u hu1 with hu | hu | hu | hu <;> rw [hu] at hcong_u
    · rw [(KPlus_unit_exact M ha hc).1 hcong_u]; simp only [Int.cast_zero, abs_zero]; linarith
    · exact absurd (Or.inl hcong_u) hnot
    · exact absurd (Or.inr (Or.inl hcong_u)) hnot
    · exact absurd (Or.inr (Or.inr (Or.inl hcong_u))) hnot
  · have hsplit2 : (gnorm P.c = 1 ∧ gnorm Q.c = 2) ∨ (gnorm P.c = 2 ∧ gnorm Q.c = 1) := by
      have hle : gnorm P.c ≤ 2 := by nlinarith
      rcases (by omega : gnorm P.c = 1 ∨ gnorm P.c = 2) with h1 | h2
      · exact Or.inl ⟨h1, by nlinarith⟩
      · exact Or.inr ⟨h2, by nlinarith⟩
    rcases hsplit2 with ⟨hn1, hr2⟩ | ⟨hn2, hr1⟩
    · have hle1 : |(KPlusMat M : ℝ)| ≤ 1 := by
        have := even_rprime_norm1_le_one M P ha hc hn1 (Or.inl hr2)
        have h' : ((|KPlusMat M| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast this
        rwa [Int.cast_abs] at h'
      linarith
    · set n0 : GInt := gneg (gmul (gconj Q.c) P.c)
      have hn0_2 : gnorm n0 = 2 := by rw [gnorm_neg, gnorm_mul, gnorm_conj, hr1, hn2]; decide
      have hinv_n0 : GInvCong M.c M.a n0 := by
        refine ⟨gneg (gmul (gconj Q.c) P.a), ?_⟩
        have hqc : gmul (gconj Q.c) Q.c = (1, 0) := by rw [gmul_comm, gmul_conj_self, hr1]
        have h1 : gmul (gconj Q.c) Q.c = gsub (gmul (gmul (gconj Q.c) P.a) M.c) (gmul (gmul (gconj Q.c) P.c) M.a) := by
          rw [hQc_eq, gmul_sub, gmul_assoc, gmul_assoc]
        rw [hqc] at h1
        ext
        · have := congrArg Prod.fst h1; simp only [n0, gsub, gmul, gneg] at this ⊢; linarith
        · have := congrArg Prod.snd h1; simp only [n0, gsub, gmul, gneg] at this ⊢; linarith
      have hb := KPlus_nonS5_norm24_bound M ha hc (by
        rcases gnorm_eq_2_cases n0 hn0_2 with hn0 | hn0 | hn0 | hn0 <;> rw [hn0] at hinv_n0
        · exact Or.inl hinv_n0
        · exact Or.inr (Or.inl hinv_n0)
        · exact Or.inr (Or.inr (Or.inl hinv_n0))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hinv_n0))))
      have h4k : 4 * |KPlusMat M| ≤ 2 * MVal M.c + 2 := by split_ifs at hb <;> linarith
      have h4kR : 4 * |(KPlusMat M : ℝ)| ≤ 2 * (MVal M.c : ℝ) + 2 := by
        have h' : ((4 * |KPlusMat M| : ℤ) : ℝ) ≤ ((2 * MVal M.c + 2 : ℤ) : ℝ) := by exact_mod_cast h4k
        simpa only [Int.cast_mul, Int.cast_abs, Int.cast_add, Int.cast_ofNat] using h'
      linarith
  · have hsplit4 : (gnorm P.c = 1 ∧ gnorm Q.c = 4) ∨ (gnorm P.c = 2 ∧ gnorm Q.c = 2) ∨
        (gnorm P.c = 4 ∧ gnorm Q.c = 1) := by
      have hle : gnorm P.c ≤ 4 := by nlinarith
      rcases (by omega : gnorm P.c = 1 ∨ gnorm P.c = 2 ∨ gnorm P.c = 3 ∨ gnorm P.c = 4) with h1 | h2 | h3 | h4
      · exact Or.inl ⟨h1, by nlinarith⟩
      · exact Or.inr (Or.inl ⟨h2, by nlinarith⟩)
      · exfalso; exact (gnorm_not_3_6_7 P.c).1 h3
      · exact Or.inr (Or.inr ⟨h4, by nlinarith⟩)
    rcases hsplit4 with ⟨hn1, hr4⟩ | ⟨hn2, hr2⟩ | ⟨hn4, hr1⟩
    · have hle1 : |(KPlusMat M : ℝ)| ≤ 1 := by
        have := even_rprime_norm1_le_one M P ha hc hn1 (Or.inr hr4)
        have h' : ((|KPlusMat M| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast this
        rwa [Int.cast_abs] at h'
      linarith
    · exact absurd (norm2_norm2_impossible M P ha hc hn2 hr2) id
    · set n0 : GInt := gneg (gmul (gconj Q.c) P.c)
      have hn0_4 : gnorm n0 = 4 := by rw [gnorm_neg, gnorm_mul, gnorm_conj, hr1, hn4]; decide
      have hinv_n0 : GInvCong M.c M.a n0 := by
        refine ⟨gneg (gmul (gconj Q.c) P.a), ?_⟩
        have hqc : gmul (gconj Q.c) Q.c = (1, 0) := by rw [gmul_comm, gmul_conj_self, hr1]
        have h1 : gmul (gconj Q.c) Q.c = gsub (gmul (gmul (gconj Q.c) P.a) M.c) (gmul (gmul (gconj Q.c) P.c) M.a) := by
          rw [hQc_eq, gmul_sub, gmul_assoc, gmul_assoc]
        rw [hqc] at h1
        ext
        · have := congrArg Prod.fst h1; simp only [n0, gsub, gmul, gneg] at this ⊢; linarith
        · have := congrArg Prod.snd h1; simp only [n0, gsub, gmul, gneg] at this ⊢; linarith
      rcases gnorm_eq_4_cases n0 hn0_4 with hn0 | hn0 | hn0 | hn0 <;> rw [hn0] at hinv_n0
      · have hb := KPlus_nonS5_norm24_bound M ha hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hinv_n0)))))
        have h4k : 4 * |KPlusMat M| ≤ 2 * MVal M.c + 2 := by split_ifs at hb <;> linarith
        have h4kR : 4 * |(KPlusMat M : ℝ)| ≤ 2 * (MVal M.c : ℝ) + 2 := by
          have h' : ((4 * |KPlusMat M| : ℤ) : ℝ) ≤ ((2 * MVal M.c + 2 : ℤ) : ℝ) := by exact_mod_cast h4k
          simpa only [Int.cast_mul, Int.cast_abs, Int.cast_add, Int.cast_ofNat] using h'
        linarith
      · have hb := KPlus_nonS5_norm24_bound M ha hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hinv_n0)))))
        have h4k : 4 * |KPlusMat M| ≤ 2 * MVal M.c + 2 := by split_ifs at hb <;> linarith
        have h4kR : 4 * |(KPlusMat M : ℝ)| ≤ 2 * (MVal M.c : ℝ) + 2 := by
          have h' : ((4 * |KPlusMat M| : ℤ) : ℝ) ≤ ((2 * MVal M.c + 2 : ℤ) : ℝ) := by exact_mod_cast h4k
          simpa only [Int.cast_mul, Int.cast_abs, Int.cast_add, Int.cast_ofNat] using h'
        linarith
      · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl hinv_n0)))) hnot
      · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr hinv_n0)))) hnot
  · -- Case `prod = 5`: exact sharp `4/5` bound from `L4_norm5_sharp_bound`!
    have hsplit5 : (gnorm P.c = 1 ∧ gnorm Q.c = 5) ∨ (gnorm P.c = 5 ∧ gnorm Q.c = 1) := by
      have hle : gnorm P.c ≤ 5 := by nlinarith
      rcases (by omega : gnorm P.c = 1 ∨ gnorm P.c = 2 ∨ gnorm P.c = 3 ∨ gnorm P.c = 4 ∨ gnorm P.c = 5)
        with h1 | h2 | h3 | h4 | h5
      · exact Or.inl ⟨h1, by nlinarith⟩
      · rw [h2] at hp5; omega
      · rw [h3] at hp5; omega
      · rw [h4] at hp5; omega
      · exact Or.inr ⟨h5, by nlinarith⟩
    have hFsum : |FReal SL2Mod8.one P| + |FReal (mod8 P) Q| ≤ 29 / 20 := by
      rcases hsplit5 with ⟨h1, h5⟩ | ⟨h5, h1⟩
      · linarith [abs_FReal_bound_N1 SL2Mod8.one P h1, abs_FReal_bound_N5 (mod8 P) Q h5]
      · linarith [abs_FReal_bound_N5 SL2Mod8.one P h5, abs_FReal_bound_N1 (mod8 P) Q h1]
    have hid := KPlus_splitting_identity M P ha hc hn hQne
    have hwn5 : gnorm (gmul P.c Q.c) = 5 := by rw [gnorm_mul]; exact hp5
    have hL5 := L4_norm5_sharp_bound (mod8 P) M.c (gmul P.c Q.c) hc hwn5
    have hL5R : |(L4 (mod8 P) (gmul M.c (gconj (gmul P.c Q.c))) : ℝ)| ≤ 16 * (MVal M.c : ℝ) + 4 := by
      have h' : ((|L4 (mod8 P) (gmul M.c (gconj (gmul P.c Q.c)))| : ℤ) : ℝ) ≤ ((16 * MVal M.c + 4 : ℤ) : ℝ) := by
        exact_mod_cast hL5
      simpa only [Int.cast_abs, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h'
    have hden : 4 * (gnorm P.c : ℝ) * (gnorm Q.c : ℝ) = 20 := by
      have h5R : (gnorm P.c : ℝ) * (gnorm Q.c : ℝ) = 5 := by exact_mod_cast hp5
      linarith
    have hLterm : |(L4 (mod8 P) (gmul M.c (gconj (gmul P.c Q.c))) : ℝ) /
        (4 * (gnorm P.c : ℝ) * (gnorm Q.c : ℝ))| ≤ (4 / 5 : ℝ) * (MVal M.c : ℝ) + 1 / 5 := by
      rw [hden, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]; linarith
    have ht1 := abs_add_le (FReal SL2Mod8.one P + FReal (mod8 P) Q)
      ((L4 (mod8 P) (gmul M.c (gconj (gmul P.c Q.c))) : ℝ) / (4 * (gnorm P.c : ℝ) * (gnorm Q.c : ℝ)))
    have ht2 := abs_add_le (FReal SL2Mod8.one P) (FReal (mod8 P) Q)
    rw [hid]
    linarith
  · -- Case `prod ≥ 8`: `x + y ≤ 2 * √C` and `C / (2 * √prod) ≤ C / 5 ≤ (4/5) * M(c) + 1/5`!
    have hsb := KPlus_splitting_bound M P ha hc hn hQne
    have hF1 := FReal_global_bound SL2Mod8.one P hn
    have hF2 := FReal_global_bound (mod8 P) Q hQne
    set x : ℝ := Real.sqrt (gnorm P.c : ℝ)
    set y : ℝ := Real.sqrt (gnorm Q.c : ℝ)
    set C : ℝ := Real.sqrt (gnorm M.c : ℝ)
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
    have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = (gnorm P.c : ℝ) := Real.sq_sqrt (by exact_mod_cast le_of_lt (show 0 < gnorm P.c by omega))
    have hy2 : y ^ 2 = (gnorm Q.c : ℝ) := Real.sq_sqrt (by exact_mod_cast le_of_lt (show 0 < gnorm Q.c by omega))
    have hC2 : C ^ 2 = (gnorm M.c : ℝ) := Real.sq_sqrt (by exact_mod_cast le_of_lt (show 0 < gnorm M.c by omega))
    have hsum_sq : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * C ^ 2 := by
      rw [hx2, hy2, hC2]; exact_mod_cast hshortQ
    have hxy_sum : x ^ 2 + y ^ 2 ≤ (3 / 2 : ℝ) * C := by
      have hsq : (x ^ 2 + y ^ 2) ^ 2 ≤ ((3 / 2 : ℝ) * C) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((3 / 2 : ℝ) * C - (x ^ 2 + y ^ 2))]
    have hxy_le : x + y ≤ 2 * Real.sqrt C := by
      have hsq : (x + y) ^ 2 ≤ (2 * Real.sqrt C) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC_nn]
        nlinarith [sq_nonneg (x - y)]
      nlinarith [sq_nonneg (2 * Real.sqrt C - (x + y)), Real.sqrt_nonneg C]
    have hprod_R : (8 : ℝ) ≤ (gnorm P.c : ℝ) * (gnorm Q.c : ℝ) := by exact_mod_cast hp8
    have hden_ge : (5 : ℝ) ≤ 2 * Real.sqrt ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ)) := by
      have hsq : (5 : ℝ) ^ 2 ≤ (2 * Real.sqrt ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      nlinarith [sq_nonneg (2 * Real.sqrt ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ)) - 5),
                 Real.sqrt_nonneg ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ))]
    have hdiv_le : C / (2 * Real.sqrt ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ))) ≤ C / 5 := by
      exact div_le_div_of_nonneg_left hC_nn (by norm_num) hden_ge
    have hM_lb := MVal_lower_bound M.c hc
    linarith

/-- **MAIN THEOREM D2 (`second_tier_four_fifths_attained`):**
SHARP MATCHING INFINITE FAMILY FOR THE `4/5` SECOND-TIER SPECTRAL GAP:
For EVERY integer `m ≥ 1`, `c_m = 1 + 20*m` is primary with `M(c_m) = 5*m`, and there exists
`M ∈ SL_2(Z[i])` with primary `(a_m, c_m)`, `a_m ≡ (1 + 2i)^{-1} (mod c_m)`, `a_m mod c_m ∉ S_5`,
and EXACTLY `K_+(M) = 4*m = (4/5) * M(c_m)`. -/
theorem second_tier_four_fifths_attained (m : ℤ) (hm : 1 ≤ m) :
    let c : GInt := (1 + 20 * m, 0)
    IsPrimary c ∧ MVal c = 5 * m ∧
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GInvCong c M.a (1, 2) ∧ ¬ InS5 M.a c ∧
      KPlusMat M = 4 * m ∧ 5 * KPlusMat M = 4 * MVal c := by
  set c : GInt := (1 + 20 * m, 0)
  have hc : IsPrimary c := by
    unfold IsPrimary; rw [idx8_eq_mod4]
    have h1 : mod4Fin (1 + 20 * m) = 1 := by
      apply Fin.ext; unfold mod4Fin; dsimp; omega
    have h2 : mod4Fin 0 = 0 := by decide
    dsimp only [c]; rw [h1, h2]; decide
  have hMval : MVal c = 5 * m := by
    unfold MVal; dsimp only [c]
    have h1 : |1 + 20 * m - 0 - 1| = 20 * m := by
      rw [show (1 + 20 * m - 0 - 1 : ℤ) = 20 * m by ring, abs_of_nonneg (by omega)]
    have h2 : |-(1 + 20 * m) - 0 + 1| = 20 * m := by
      rw [show (-(1 + 20 * m) - 0 + 1 : ℤ) = -(20 * m) by ring, abs_neg, abs_of_nonneg (by omega)]
    rw [abs_zero, h1, h2]
    have hd : (20 * m) / 4 = 5 * m := by omega
    rw [hd, max_self, show (0 : ℤ) / 2 = 0 by decide, max_eq_right (by omega)]
  set t : GInt := (4 * m, -8 * m)
  have ht : gadd (gmul (1, 2) t) (1, 0) = c := by
    ext <;> (simp only [t, c, gadd, gmul]; ring)
  have hit0 : idx8 t = 0 := (idx8_of_both_even t (by dsimp [t]; omega) (by dsimp [t]; omega)).1 (by dsimp [t]; omega)
  set W := matInvWitness (rep8G (idx8 (gadd (1, 0) t))) (1, 2) t
  obtain ⟨hWa, hWc, hWinv⟩ := matInvWitness_valid (1, 2) t (by rw [ht]; exact hc)
  rw [ht] at hWc; rw [hWc] at hWinv
  have hev : witnessEval4 (1, 2) 0 = (0, -2, 0) := by decide
  have hW4 : 4 * KPlusMat W = 16 * m := by
    rw [← W4g_one_eq_four_KPlus W hWa (by rw [hWc]; exact hc)]
    rw [W4g_matInvWitness_eq_eval4, hit0, hev]
    simp only [t]; ring
  have hKW : KPlusMat W = 4 * m := by omega
  have hnotS5 : ¬ InS5 W.a c := by
    have hNc : 441 ≤ gnorm c := by unfold gnorm; dsimp only [c]; nlinarith
    have no_div : ∀ z : GInt, z ≠ (0, 0) → gnorm z ≤ 17 → ¬ GDiv c z := by
      intro z hz hle ⟨q, hq⟩
      have hq_ne : q ≠ (0, 0) := by intro h0; apply hz; rw [hq, h0, zero_gmul]
      have hq_pos : 1 ≤ gnorm q := (gnorm_pos_iff q).mpr hq_ne
      have hn : gnorm z = gnorm q * gnorm c := by rw [hq, gnorm_mul]
      nlinarith
    have sub_div : ∀ u v : GInt, GDiv c u → GDiv c v → GDiv c (gsub u v) := by
      intro u v ⟨q1, hq1⟩ ⟨q2, hq2⟩
      exact ⟨gsub q1 q2, by rw [hq1, hq2]; ext <;> (simp only [gsub, gmul]; ring)⟩
    have mul_div : ∀ k u : GInt, GDiv c u → GDiv c (gmul k u) := by
      intro k u ⟨q, hq⟩
      exact ⟨gmul k q, by rw [hq]; ext <;> (simp only [gmul]; ring)⟩
    rintro (h | h | h | h | h)
    · have hd := sub_div _ _ (mul_div (1, 2) _ h) hWinv
      exact no_div (2, 2) (by decide) (by decide) (by
        rwa [show gsub (gmul (1, 2) (gsub W.a (-1, 0))) (gsub (gmul (1, 2) W.a) (1, 0)) = (2, 2) by
          ext <;> (simp only [gsub, gmul]; ring)] at hd)
    · have hd := sub_div _ _ (mul_div (1, 2) _ h) hWinv
      exact no_div (3, -1) (by decide) (by decide) (by
        rwa [show gsub (gmul (1, 2) (gsub W.a (0, 1))) (gsub (gmul (1, 2) W.a) (1, 0)) = (3, -1) by
          ext <;> (simp only [gsub, gmul]; ring)] at hd)
    · have hd := sub_div _ _ (mul_div (1, 2) _ h) hWinv
      exact no_div (-1, 1) (by decide) (by decide) (by
        rwa [show gsub (gmul (1, 2) (gsub W.a (0, -1))) (gsub (gmul (1, 2) W.a) (1, 0)) = (-1, 1) by
          ext <;> (simp only [gsub, gmul]; ring)] at hd)
    · -- `2i*a ≡ 1` and `(1+2i)*a ≡ 1` -> `a ≡ 0`, contradicting `2i*a ≡ 1` (`c ∣ 1`)!
      have ha0 : GDiv c W.a := by
        have hd := sub_div _ _ hWinv h
        rwa [show gsub (gsub (gmul (1, 2) W.a) (1, 0)) (gsub (gmul (0, 2) W.a) (1, 0)) = W.a by
          ext <;> (simp only [gsub, gmul]; ring)] at hd
      have hd1 := sub_div _ _ (mul_div (0, 2) _ ha0) h
      exact no_div (1, 0) (by decide) (by decide) (by
        rwa [show gsub (gmul (0, 2) W.a) (gsub (gmul (0, 2) W.a) (1, 0)) = (1, 0) by
          ext <;> (simp only [gsub, gmul]; ring)] at hd1)
    · -- `-2i*a ≡ 1` and `(1+2i)*a ≡ 1` -> `(1+4i)*a ≡ 0` -> multiply by `-2i`: `(8 - 2i)*a ≡ 0`,
      -- simpler: `(-2i)*((1+2i)*a - 1) - (1+2i)*((-2i)*a - 1) = 1 + 4i`!
      have hd := sub_div _ _ (mul_div (0, -2) _ hWinv) (mul_div (1, 2) _ h)
      exact no_div (1, 4) (by decide) (by decide) (by
        rwa [show gsub (gmul (0, -2) (gsub (gmul (1, 2) W.a) (1, 0)))
                      (gmul (1, 2) (gsub (gmul (0, -2) W.a) (1, 0))) = (1, 4) by
          ext <;> (simp only [gsub, gmul]; ring)] at hd)
  exact ⟨hc, hMval, W, hWa, hWc, hWinv, hnotS5, hKW, by omega⟩

/-- **MAIN THEOREM D3 (`second_tier_strict_gap_large`).**
For EVERY `M ∈ SL_2(Z[i])` with primary first column `(a, c)`, `N(c) ≥ 4225`, and `a mod c ∉ S_5`:
strict gap `|K_+(M)| < M(c)` AND explicit `4/5` upper bound
`|K_+(M)| ≤ (4/5) * M(c) + 2 * N(c)^{1/4} + 2`. -/
theorem second_tier_strict_gap_large (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    |KPlusMat M| < MVal M.c ∧
    |(KPlusMat M : ℝ)| ≤
      (4 / 5 : ℝ) * (MVal M.c : ℝ) + 2 * Real.sqrt (Real.sqrt (gnorm M.c : ℝ)) + 2 :=
  ⟨(sharp_extremality_and_classification_master M ha hc hN).2 hnot,
   second_tier_four_fifths_upper_all M ha hc (by omega) hnot⟩

/-- Nonemptiness of the second-tier set for every primary modulus `c` with `N(c) > 5`:
the invertible class `1 mod c` lies outside `S_5(c)`. -/
theorem one_not_in_S5_of_gnorm_gt_5 (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    ¬ InS5 (1, 0) c := by
  have _ := hc
  have no_div : ∀ z : GInt, z ≠ (0, 0) → gnorm z ≤ 5 → ¬ GDiv c z := by
    intro z hz hle ⟨q, hq⟩
    have hq_ne : q ≠ (0, 0) := by intro h0; apply hz; rw [hq, h0, zero_gmul]
    have hq_pos : 1 ≤ gnorm q := (gnorm_pos_iff q).mpr hq_ne
    have hn : gnorm z = gnorm q * gnorm c := by rw [hq, gnorm_mul]
    nlinarith
  rintro (h | h | h | h | h)
  · unfold GCong at h
    exact no_div (2, 0) (by decide) (by decide) (by
      rwa [show gsub (1, 0) (-1, 0) = (2, 0) by decide] at h)
  · unfold GCong at h
    exact no_div (1, -1) (by decide) (by decide) (by
      rwa [show gsub (1, 0) (0, 1) = (1, -1) by decide] at h)
  · unfold GCong at h
    exact no_div (1, 1) (by decide) (by decide) (by
      rwa [show gsub (1, 0) (0, -1) = (1, 1) by decide] at h)
  · unfold GInvCong at h
    exact no_div (-1, 2) (by decide) (by decide) (by
      rwa [show gsub (gmul (0, 2) (1, 0)) (1, 0) = (-1, 2) by decide] at h)
  · unfold GInvCong at h
    exact no_div (-1, -2) (by decide) (by decide) (by
      rwa [show gsub (gmul (0, -2) (1, 0)) (1, 0) = (-1, -2) by decide] at h)

/-- **MAIN THEOREM D4 (`second_tier_asymptotic_four_fifths`):**
Complete quantified `ε`-`N0` asymptotic characterization of the `4/5` second-tier spectral gap:
1. For every `ε > 0`, there exists `N0 ≥ 5` such that EVERY primary `M ∈ SL_2(Z[i])` with
   `N(M.c) ≥ N0` and `M.a mod M.c ∉ S_5` satisfies `0 < M(c)` and `|K_+(M)| / M(c) < 4/5 + ε`.
2. For every `N0 : ℤ`, there exists a primary `M ∈ SL_2(Z[i])` with `N(M.c) ≥ N0`,
   `M.a mod M.c ∉ S_5`, `0 < M(c)`, and `|K_+(M)| / M(c) = 4/5`. -/
theorem second_tier_asymptotic_four_fifths :
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℤ, 5 ≤ N0 ∧
      ∀ M : SL2Zi, IsPrimary M.a → IsPrimary M.c → N0 ≤ gnorm M.c → ¬ InS5 M.a M.c →
        0 < (MVal M.c : ℝ) ∧ |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) < (4 / 5 : ℝ) + ε) ∧
    (∀ N0 : ℤ, ∃ M : SL2Zi, IsPrimary M.a ∧ IsPrimary M.c ∧ N0 ≤ gnorm M.c ∧
      ¬ InS5 M.a M.c ∧ 0 < (MVal M.c : ℝ) ∧ |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) = (4 / 5 : ℝ)) := by
  constructor
  · intro ε hε
    obtain ⟨R, hR⟩ := exists_nat_gt (20 / ε)
    set B : ℕ := max R 10
    have hB10 : (10 : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_max_right R 10
    have hBR : (20 : ℝ) / ε < (B : ℝ) := lt_of_lt_of_le hR (by exact_mod_cast le_max_left R 10)
    have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
    refine ⟨((B : ℤ)) ^ 4, ?_, ?_⟩
    · have hB10Z : (10 : ℤ) ≤ (B : ℤ) := by exact_mod_cast le_max_right R 10
      have hB2Z : (100 : ℤ) ≤ (B : ℤ) ^ 2 := by nlinarith
      nlinarith
    · intro M ha hc hN hnot
      set C : ℝ := Real.sqrt (gnorm M.c : ℝ)
      set q : ℝ := Real.sqrt C
      have hN_R : ((B : ℝ)) ^ 4 ≤ (gnorm M.c : ℝ) := by exact_mod_cast hN
      have hC_ge : (B : ℝ) ^ 2 ≤ C := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (B : ℝ) ^ 2)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hq_ge : (B : ℝ) ≤ q := by
        rw [← Real.sqrt_sq (le_of_lt hBpos)]
        exact Real.sqrt_le_sqrt hC_ge
      have hq_nn : 0 ≤ q := by linarith
      have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
      have hq2 : q ^ 2 = C := Real.sq_sqrt hC_nn
      have hM_lb := MVal_lower_bound M.c hc
      have hM_q2 : q ^ 2 / 5 ≤ (MVal M.c : ℝ) := by
        have : (100 : ℝ) ≤ q ^ 2 := by nlinarith
        linarith
      have hM_pos : (0 : ℝ) < (MVal M.c : ℝ) := by nlinarith
      have hN5 : 5 ≤ gnorm M.c := by
        have hB10Z : (10 : ℤ) ≤ (B : ℤ) := by exact_mod_cast le_max_right R 10
        have hB2Z : (100 : ℤ) ≤ (B : ℤ) ^ 2 := by nlinarith
        nlinarith
      have hub := second_tier_four_fifths_upper_all M ha hc hN5 hnot
      have hnum : 2 * q + 2 ≤ 3 * q := by linarith
      have hdiv : (2 * q + 2) / (MVal M.c : ℝ) < ε := by
        rw [div_lt_iff₀ hM_pos]
        have h20 : (20 : ℝ) < ε * (B : ℝ) := by
          have := (div_lt_iff₀ hε).mp hBR; linarith
        have h15 : 15 * q < ε * q ^ 2 := by nlinarith
        nlinarith
      refine ⟨hM_pos, ?_⟩
      have hdiv_ub : |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) ≤
          (4 / 5 : ℝ) + (2 * q + 2) / (MVal M.c : ℝ) := by
        rw [div_le_iff₀ hM_pos]
        have hlin : ((4 / 5 : ℝ) + (2 * q + 2) / (MVal M.c : ℝ)) * (MVal M.c : ℝ) =
            (4 / 5 : ℝ) * (MVal M.c : ℝ) + (2 * q + 2) := by
          field_simp [ne_of_gt hM_pos]
        rw [hlin]
        linarith
      linarith
  · intro N0
    set m : ℤ := max 1 N0
    have hm1 : 1 ≤ m := le_max_left 1 N0
    have hmN : N0 ≤ m := le_max_right 1 N0
    obtain ⟨hc, hMval, M, hMa, hMc, _, hnotS5, hKM, _⟩ := second_tier_four_fifths_attained m hm1
    have hgn : N0 ≤ gnorm M.c := by
      rw [hMc]; unfold gnorm; dsimp only; nlinarith
    have hMpos : (0 : ℝ) < (MVal M.c : ℝ) := by
      rw [hMc, hMval]
      push_cast
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hrat : |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) = (4 / 5 : ℝ) := by
      rw [hKM, hMc, hMval]
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < m)
      push_cast
      rw [abs_of_pos (by linarith : (0 : ℝ) < 4 * (m : ℝ))]
      field_simp [ne_of_gt hmR]
    exact ⟨M, hMa, by rw [hMc]; exact hc, hgn, by rw [hMc]; exact hnotS5, hMpos, hrat⟩

/-- Exact tail supremum of the second-tier ratio `|K_+(M)| / M(c)` over all primary `M ∈ SL_2(Z[i])`
with `N(M.c) ≥ max N0 5` and `M.a mod M.c ∉ S_5(M.c)`. -/
noncomputable def secondTierTailSup (N0 : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ IsPrimary M.c ∧
    (max N0 5 : ℤ) ≤ gnorm M.c ∧ ¬ InS5 M.a M.c ∧
    r = |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) }

/-- **MAIN THEOREM D5 (`second_tier_limsup_eq_four_fifths`):**
Exact `limsup` equality inside Lean 4:
`lim_{N0 → ∞} sup_{N(c) ≥ N0, a ∉ S_5(c)} |K_+(M)| / M(c) = 4/5`. -/
theorem second_tier_limsup_eq_four_fifths :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      |secondTierTailSup n - (4 / 5 : ℝ)| < ε := by
  have hM_ge_one : ∀ c : GInt, IsPrimary c → 5 ≤ gnorm c → (1 : ℝ) ≤ (MVal c : ℝ) := by
    intro c hc hN5
    have hlb := MVal_lower_bound c hc
    have hsqrt : (2 : ℝ) < Real.sqrt (gnorm c : ℝ) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 4 < gnorm c))
    have hMpos : (0 : ℝ) < (MVal c : ℝ) := by linarith
    have hMposZ : (0 : ℤ) < MVal c := by exact_mod_cast hMpos
    exact_mod_cast (by omega : 1 ≤ MVal c)
  have hbdd : ∀ n : ℕ, BddAbove { r : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ IsPrimary M.c ∧
      (max n 5 : ℤ) ≤ gnorm M.c ∧ ¬ InS5 M.a M.c ∧
      r = |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) } := by
    intro n
    refine ⟨19, ?_⟩
    rintro r ⟨M, ha, hc, hNn, hnot, rfl⟩
    have hN5 : 5 ≤ gnorm M.c := le_trans (by exact_mod_cast le_max_right n 5) hNn
    have hM1 : (1 : ℝ) ≤ (MVal M.c : ℝ) := hM_ge_one M.c hc hN5
    have hMpos : (0 : ℝ) < (MVal M.c : ℝ) := by linarith
    have hub := second_tier_four_fifths_upper_all M ha hc hN5 hnot
    set C : ℝ := Real.sqrt (gnorm M.c : ℝ)
    set q : ℝ := Real.sqrt C
    have hC2 : (2 : ℝ) ≤ C := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ gnorm M.c))
    have hC_nn : 0 ≤ C := by linarith
    have hq_nn : 0 ≤ q := Real.sqrt_nonneg C
    have hq2 : q ^ 2 = C := Real.sq_sqrt hC_nn
    have hq_le_C : q ≤ C := by nlinarith
    have hM_lb := MVal_lower_bound M.c hc
    have h2q_le : 2 * q ≤ 16 * (MVal M.c : ℝ) := by nlinarith
    rw [div_le_iff₀ hMpos]
    linarith
  have hge : ∀ n : ℕ, (4 / 5 : ℝ) ≤ secondTierTailSup n := by
    intro n
    obtain ⟨M, ha, hc, hNn, hnot, _, hrat⟩ :=
      second_tier_asymptotic_four_fifths.2 (max n 5 : ℤ)
    exact le_csSup (hbdd n) ⟨M, ha, hc, hNn, hnot, hrat.symm⟩
  intro ε hε
  obtain ⟨N0Z, hN05, hup⟩ := second_tier_asymptotic_four_fifths.1 (ε / 2) (by linarith)
  refine ⟨N0Z.toNat, ?_⟩
  intro n hn
  have hnZ : N0Z ≤ (max n 5 : ℤ) := by omega
  have hne : { r : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ IsPrimary M.c ∧
      (max n 5 : ℤ) ≤ gnorm M.c ∧ ¬ InS5 M.a M.c ∧
      r = |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) }.Nonempty := by
    obtain ⟨M, ha, hc, hNn, hnot, _, hrat⟩ :=
      second_tier_asymptotic_four_fifths.2 (max n 5 : ℤ)
    exact ⟨(4 / 5 : ℝ), M, ha, hc, hNn, hnot, hrat.symm⟩
  have hle : secondTierTailSup n ≤ (4 / 5 : ℝ) + ε / 2 := by
    refine csSup_le hne ?_
    rintro r ⟨M, ha, hc, hNn, hnot, rfl⟩
    exact le_of_lt (hup M ha hc (le_trans hnZ hNn) hnot).2
  have hlo := hge n
  rw [abs_of_nonneg (by linarith)]
  linarith

end Paper20
