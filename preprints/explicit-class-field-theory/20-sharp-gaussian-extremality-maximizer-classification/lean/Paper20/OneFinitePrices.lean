import Paper20.NormalizedRemainder

/-! A sharper finite remainder table for the exact formulas at five.
Nearest division gives a child of norm j at most half the norm n.
The S step costs at most 1/4 + (n+j+1)/(2√(nj)) in addition to that child.
All comparisons in the table are squared integer comparisons. -/

namespace Paper20
open Paper7

/-- Each pair (n,A) gives 1000 |F| ≤ A at denominator norm n. -/
def onePrices : List (ℤ × ℤ) := [
  (1,250), (2,750), (4,1500), (5,1200), (8,1000), (9,1750), (10,1750),
  (13,1693), (16,2000), (17,2177), (18,1750), (20,2500), (25,3250), (26,3270),
  (29,3379), (32,3506), (34,3587), (36,3667), (37,3706), (40,3829), (41,3858),
  (45,4004), (49,4143), (50,4575), (52,4595), (53,4598), (58,4702), (61,4711),
  (64,4828), (65,4831), (68,4909), (72,4988), (73,4990), (74,5027), (80,5149),
  (81,5151), (82,5178), (85,5219), (89,5323), (90,5349), (97,5526), (98,5551),
  (100,5893), (101,5895), (104,5913), (106,5916), (109,5921), (113,5928), (116,6019),
  (117,6021), (121,6091), (122,6114), (125,6180), (128,6246), (130,6289), (136,6417),
  (137,6438), (144,6584), (145,6604), (146,6625), (148,6665), (149,6686), (153,6766),
  (157,6845), (160,6904), (162,6943), (164,6982), (169,7077)]

private lemma price_mem (z : GInt) (hl : 1 ≤ gnorm z) (hu : gnorm z ≤ 169) :
    ∃ a : ℤ, (gnorm z,a) ∈ onePrices := by
  have covers : ∀ i j : Fin 14, 1 ≤ (i : ℤ)^2 + (j : ℤ)^2 →
      (i : ℤ)^2 + (j : ℤ)^2 ≤ 169 →
      (onePrices.any fun p => decide (p.1 = (i : ℤ)^2 + (j : ℤ)^2)) = true := by decide +kernel
  have hx : |z.1| ≤ 13 := by unfold gnorm at hu; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hy : |z.2| ≤ 13 := by unfold gnorm at hu; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  let i : Fin 14 := ⟨|z.1|.toNat, by omega⟩
  let j : Fin 14 := ⟨|z.2|.toNat, by omega⟩
  have heq : (i : ℤ)^2 + (j : ℤ)^2 = gnorm z := by
    simp only [i,j,Int.toNat_of_nonneg (abs_nonneg _),sq_abs]
    simp only [gnorm,sq]
  have h := covers i j
  rw [heq] at h
  obtain ⟨⟨n,a⟩,hmem,hna⟩ := List.any_eq_true.mp (h hl hu)
  have he : n = gnorm z := of_decide_eq_true hna
  exact ⟨a,he ▸ hmem⟩

private lemma price_base (g : SL2Mod8) (P : SL2Zi) (hl : 1 ≤ gnorm P.c)
    (hu : gnorm P.c ≤ 20) (a : ℤ) (ha : (gnorm P.c,a) ∈ onePrices) :
    1000*|FReal g P| ≤ (a:ℝ) := by
  have table : (onePrices.all fun p => decide (p.1 ≤ 20 →
      0 ≤ p.2 ∧ 1000000 * baseBoundSq p.1 ≤ (4*p.1*p.2)^2)) = true := by decide
  obtain ⟨hn,hb⟩ := of_decide_eq_true (List.all_eq_true.mp table _ ha) hu
  have h := F4N_base_le_20 g P hl hu
  have hp : (0:ℝ) < gnorm P.c := by exact_mod_cast hl
  have hs : |1000 * F4N g P| ≤ 4 * gnorm P.c * a := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    linarith only [h,hb]
  have hs' : |1000 * (F4N g P : ℝ)| ≤ 4 * (gnorm P.c : ℝ) * a := by exact_mod_cast hs
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1000)] at hs'
  rw [FReal,abs_div,abs_of_pos (by positivity : 0 < 4 * (gnorm P.c:ℝ)),
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

private def valid (u v : ℤ × ℤ) : Bool :=
  let d := u.2 - v.2 - 250
  decide (20 < u.1 → 2*v.1 ≤ u.1 →
    0 < d ∧ (500*(u.1+v.1+1))^2 ≤ d^2 * (u.1*v.1))

set_option maxHeartbeats 2500000 in
private lemma prices_valid : (onePrices.all fun p => onePrices.all (valid p)) = true := by
  decide +kernel

private lemma price_diff (n j a b : ℤ) (ha : (n,a) ∈ onePrices) (hb : (j,b) ∈ onePrices)
    (hn : 20 < n) (hj : 0 < j) (hh : 2*j ≤ n) :
    500*((n:ℝ)+j+1) ≤ ((a:ℝ)-b-250)*Real.sqrt ((n:ℝ)*j) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp prices_valid _ ha) _ hb
  obtain ⟨hp,hs⟩ := of_decide_eq_true h hn hh
  have hd : 0 < (a:ℝ)-b-250 := by exact_mod_cast hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow ((a:ℝ)-b-250), Real.sq_sqrt (by positivity)]
  exact_mod_cast hs

private lemma reduce_one (g : SL2Mod8) (P : SL2Zi) (hge25 : 20 < gnorm P.c) :
    ∃ g' Q, Q.c = P.c ∧ Q.a ≠ (0,0) ∧ 2 * gnorm Q.a ≤ gnorm Q.c ∧ FReal g P = FReal g' Q := by
  have hc : P.c ≠ (0,0) := (gnorm_pos_iff _).mp (by omega)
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
  exact ⟨g1,P1,hP1c,ha1_ne,hred,hF_eq⟩

private lemma combine (n j a b x y z : ℝ) (hn : 0 < n) (hj : 0 < j)
    (hx : |x| ≤ 2*Real.sqrt (n*j)) (hy : |y| ≤ 2*Real.sqrt (n*j))
    (hz : |z| ≤ 2*Real.sqrt (n*j))
    (hp : 500*(n+j+1) ≤ (a-b-250)*Real.sqrt (n*j)) :
    1000*(|x/(4*n)|+|y/(4*j)|+|z/(4*j*n)|) ≤ a-b-250 := by
  simp only [abs_div, abs_of_pos (by positivity : 0 < 4*n),
    abs_of_pos (by positivity : 0 < 4*j),abs_of_pos (by positivity : 0 < 4*j*n)]
  apply le_trans (b := 1000*(2*Real.sqrt (n*j)/(4*n) + 2*Real.sqrt (n*j)/(4*j) +
    2*Real.sqrt (n*j)/(4*j*n)))
  · gcongr
  have hh := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (n*j))
  rw [mul_assoc (a-b-250), ← sq, Real.sq_sqrt (by positivity)] at hh
  field_simp
  linarith

private lemma price_step (g : SL2Mod8) (Q : SL2Zi) (hn : 20 < gnorm Q.c)
    (hj : Q.a ≠ (0,0)) (hr : 2*gnorm Q.a ≤ gnorm Q.c) (a b : ℤ)
    (ha : (gnorm Q.c,a) ∈ onePrices) (hb : (gnorm Q.a,b) ∈ onePrices)
    (hi : 1000*|FReal (g.mul SL2Mod8.S) (SL2Zi.S.inv * Q)| ≤ (b:ℝ)) :
    1000*|FReal g Q| ≤ (a:ℝ) := by
  have hu := (gnorm_pos_iff _).mpr hj
  have hp := price_diff _ _ _ _ ha hb hn hu hr
  have hx := abs_L4_le_two_sqrt g (gmul Q.a (gconj Q.c))
  have hy := abs_L4_le_two_sqrt (g.mul SL2Mod8.S) (gmul Q.c (gconj Q.a))
  have hz := abs_L4_le_two_sqrt (g.mul (mod8 Q)) (gconj (gmul Q.a Q.c))
  rw [gnorm_mul, gnorm_conj, mul_comm (gnorm Q.a), Int.cast_mul] at hx
  rw [gnorm_mul, gnorm_conj, Int.cast_mul] at hy
  rw [gnorm_conj,gnorm_mul,mul_comm (gnorm Q.a),Int.cast_mul] at hz
  have ht := combine _ _ _ _ _ _ _ (by exact_mod_cast (show 0 < gnorm Q.c by omega))
    (by exact_mod_cast hu) hx hy hz hp
  have hs : |(sVal4 g:ℝ)/4| ≤ 1/4 := by
    obtain ⟨hl,hh⟩ := sVal4_bound g
    have hl' : -1 ≤ (sVal4 g:ℝ) := by exact_mod_cast hl
    have hh' : (sVal4 g:ℝ) ≤ 1 := by exact_mod_cast hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [FReal_S_recurrence g Q hj ((gnorm_pos_iff _).mp (by omega))]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ) ≤ 1000))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (abs_sub _ _) _)
    (by norm_num : (0:ℝ) ≤ 1000))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left (abs_sub _ _) _) _)
    (by norm_num : (0:ℝ) ≤ 1000))
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _)
    (by norm_num : (0:ℝ) ≤ 1000))
  linarith only [hs,hi,ht]

private lemma price_bound (k : ℕ) (g : SL2Mod8) (P : SL2Zi)
    (hl : 1 ≤ gnorm P.c) (hu : gnorm P.c ≤ 169) (hk : gnorm P.c ≤ k)
    (a : ℤ) (ha : (gnorm P.c,a) ∈ onePrices) : 1000*|FReal g P| ≤ (a:ℝ) := by
  induction k generalizing g P a with
  | zero => norm_num at hk; omega
  | succ k ih =>
    by_cases h : gnorm P.c ≤ 20
    · exact price_base g P hl h a ha
    obtain ⟨g',Q,hc,hj,hr,he⟩ := reduce_one g P (by omega)
    rw [he]
    rw [hc] at hr
    have hq : 1 ≤ gnorm Q.a := (gnorm_pos_iff _).mpr hj
    obtain ⟨b,hb⟩ := price_mem Q.a hq (by omega)
    apply price_step g' Q (by rw [hc]; omega) hj (by rw [hc]; omega) a b (by rwa [hc]) hb
    have hh : gnorm (SL2Zi.S.inv * Q).c = gnorm Q.a := by
      have hh : (SL2Zi.S.inv * Q).c = gneg Q.a := by
        ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, SL2Zi.S, gadd, gmul, gneg]; ring)
      rw [hh,gnorm_neg]
    exact ih _ _ (by rw [hh]; omega) (by rw [hh]; omega) (by rw [hh]; omega) b (by rwa [hh])

theorem one_price (g : SL2Mod8) (P : SL2Zi) (hl : 1 ≤ gnorm P.c)
    (hu : gnorm P.c ≤ 169) :
    ∃ a : ℤ, (gnorm P.c,a) ∈ onePrices ∧ 1000*|FReal g P| ≤ (a:ℝ) := by
  obtain ⟨a,ha⟩ := price_mem P.c hl hu
  exact ⟨a,ha,price_bound 169 g P hl hu (by simpa) a ha⟩

end Paper20
