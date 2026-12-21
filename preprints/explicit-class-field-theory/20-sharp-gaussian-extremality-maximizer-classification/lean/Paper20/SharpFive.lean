import Paper20.OneDefs

/-!
For norm-five splittings the residue is either a number n of norm five or
its inverse. Write c = d − n t with d a unit. In both cases an explicit
matrix word has just one unbounded shear, T(t). Its contribution is affine
in t on each residue class modulo 2+2i. We check the affine coefficients
in the kernel and keep the two coordinates of c separate throughout.
-/

namespace Paper20
open Paper7

private def unit5 (j : Fin 4) : GInt :=
  match j.1 with
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | _ => (0, -1)

private def bar5 (j : Fin 4) : Fin 4 :=
  match j.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ => 2

private lemma unit5_mul (j : Fin 4) : gmul (unit5 j) (unit5 (bar5 j)) = (1, 0) := by
  revert j; decide

private def small5 (i : Fin 8) : GInt :=
  match i.1 with
  | 0 => (1, 2)
  | 1 => (1, -2)
  | 2 => (-1, 2)
  | 3 => (-1, -2)
  | 4 => (2, 1)
  | 5 => (2, -1)
  | 6 => (-2, 1)
  | _ => (-2, -1)

private lemma norm5_mem (n : GInt) (hn : gnorm n = 5) : ∃ i, n = small5 i := by
  have check : ∀ a b : Fin 5, gnorm ((a.val : ℤ)-2, (b.val : ℤ)-2) = 5 →
      ∃ i, ((a.val : ℤ)-2, (b.val : ℤ)-2) = small5 i := by decide
  unfold gnorm at hn
  have h1 : -2 ≤ n.1 ∧ n.1 ≤ 2 := by constructor <;> nlinarith [sq_nonneg n.2]
  have h2 : -2 ≤ n.2 ∧ n.2 ≤ 2 := by constructor <;> nlinarith [sq_nonneg n.1]
  let a : Fin 5 := ⟨(n.1 + 2).toNat, by omega⟩
  let b : Fin 5 := ⟨(n.2 + 2).toNat, by omega⟩
  have he : ((a.val : ℤ)-2, (b.val : ℤ)-2) = n := by ext <;> simp only [a,b] <;> omega
  rw [← he]; exact check a b (by rw [he]; exact hn)

private lemma unit_mem (d : GInt) (hd : gnorm d = 1) : ∃ j, d = unit5 j := by
  unfold gnorm at hd
  have h1 : -1 ≤ d.1 ∧ d.1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg d.2]
  have h2 : -1 ≤ d.2 ∧ d.2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg d.1]
  rcases d with ⟨x, y⟩
  dsimp only at h1 h2 hd
  obtain ⟨hx1, hx2⟩ := h1
  obtain ⟨hy1, hy2⟩ := h2
  interval_cases x <;> interval_cases y <;> first | decide | norm_num at hd

-- Nearest division by an element of norm five actually leaves a unit
-- whenever the input is coprime. Each scaled error coordinate is at most 2.
private lemma decomp5 (n c : GInt) (hn : gnorm n = 5) (hnd : ¬ GDiv n c) :
    ∃ (j : Fin 4) (t : GInt), c = gsub (unit5 j) (gmul n t) := by
  let z := gmul c (gconj n)
  let t : GInt := (-((z.1+2)/5), -((z.2+2)/5))
  let d := gadd c (gmul n t)
  have he : gmul d (gconj n) = gadd z (gmul t (5,0)) := by
    unfold d
    rw [add_gmul, gmul_comm n t, gmul_assoc, gmul_conj_self, hn]
  have h2 : gnorm (gmul d (gconj n)) ≤ 8 := by
    rw [he]; simp only [t, gnorm, gadd, gmul]
    have h1 : -2 ≤ z.1 - (z.1+2)/5*5 ∧ z.1 - (z.1+2)/5*5 ≤ 2 := by omega
    have h2 : -2 ≤ z.2 - (z.2+2)/5*5 ∧ z.2 - (z.2+2)/5*5 ≤ 2 := by omega
    nlinarith
  rw [gnorm_mul, gnorm_conj, hn] at h2
  have hd : d ≠ (0,0) := by
    intro hd
    apply hnd
    refine ⟨gneg t, ?_⟩
    have hx := congrArg Prod.fst hd
    have hy := congrArg Prod.snd hd
    ext <;> simp only [d,gadd,gmul,gneg] at hx hy ⊢ <;> linarith
  have h1 := (gnorm_pos_iff d).mpr hd
  obtain ⟨j,hj⟩ := unit_mem d (by omega)
  exact ⟨j,t, by rw [← hj]; ext <;> simp [d, gadd, gsub]⟩

private def block5 (n : GInt) (j : Fin 4) : SL2Zi :=
  ⟨unit5 j, (0,0), gneg n, unit5 (bar5 j), by
    rw [unit5_mul, zero_gmul]; decide⟩

-- A constant block is a lower shear followed by a diagonal unit.
private def blockCost (g : SL2Mod8) (n : GInt) (j : Fin 4) : ℤ :=
  let v := gmul n (unit5 (bar5 j))
  let h := (g.mul SL2Mod8.S).mul SL2Mod8.Dm1
  sVal4 g + (v.1 * L1Val4 h + v.2 * LiVal4 h) + sVal4 (h.mul (SL2Mod8.T (idx8 v)))

private def diag5 (j : Fin 4) : SL2Zi :=
  match j.1 with
  | 0 => SL2Zi.Dm1
  | 1 => SL2Zi.one
  | 2 => SL2Zi.Dmi
  | _ => SL2Zi.Di

private lemma blockCost_eq (g : SL2Mod8) (n : GInt) (j : Fin 4) :
    W4g g (block5 n j) = blockCost g n j := by
  let v := gmul n (unit5 (bar5 j))
  have h : block5 n j = matPn v * (diag5 j) := by
    fin_cases j <;> ext <;>
      norm_num [v, diag5, block5, unit5, bar5, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1,
        SL2Zi.Dmi, SL2Zi.Di, SL2Zi.one, matPn, gadd, gmul, gneg]
  have hd : ∀ g' : SL2Mod8, W4g g' (diag5 j) = 0 := by
    intro g'
    fin_cases j
    · exact (W4g_Du_zero g').1
    · exact W4g_one_mat g'
    · exact (W4g_Du_zero g').2.2
    · exact (W4g_Du_zero g').2.1
  have hv : matPn v = SL2Zi.S * SL2Zi.Dm1 * SL2Zi.T v * SL2Zi.S * SL2Zi.Dm1 := by
    ext <;> (simp only [matPn, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, SL2Zi.Dm1, SL2Zi.T, gadd, gmul]; ring)
  rw [h, W4g_mul, hd, add_zero, hv]
  simp only [W4g_mul, W4g_S, W4g_T, (W4g_Du_zero _).1, mod8_mul, mod8_T, mod8_S, mod8_Dm1,
    ← SL2Mod8.mul_assoc, add_zero]
  rfl

-- Direct and inverse lifts differ only by exchanging the two constant factors.
private def lhs5 (b : Bool) (n : GInt) (j : Fin 4) : SL2Zi :=
  if b then block5 n (bar5 j) else SL2Zi.S

private def rhs5 (b : Bool) (n : GInt) (j : Fin 4) : SL2Zi :=
  if b then SL2Zi.S else block5 n j

private def shear5 (b : Bool) (n : GInt) (j : Fin 4) (t : GInt) : GInt :=
  gsub (1, 0) (if b then gmul (unit5 (bar5 j)) t else n)

private def lift5 (b : Bool) (n : GInt) (j : Fin 4) (t : GInt) : SL2Zi :=
  SL2Zi.T (shear5 b n j t) * lhs5 b n j * SL2Zi.T t * rhs5 b n j

private lemma lift5_col (b : Bool) (n : GInt) (j : Fin 4) (t : GInt) :
    let c := gsub (unit5 j) (gmul n t)
    let w := if b then gmul (unit5 (bar5 j)) t else n
    (lift5 b n j t).a = gadd w (gmul (shear5 b n j t) c) ∧
    (lift5 b n j t).c = c := by
  have hb : bar5 (bar5 j) = j := by revert j; decide
  cases b <;> constructor <;> ext <;>
    (simp only [lift5, lhs5, rhs5, block5, hb, SL2Zi.S, SL2Zi.T, SL2Zi.mul_def,
       SL2Zi.mul, Bool.false_eq_true, ite_false, ite_true, gadd, gmul, gneg, gsub]; ring)

private def rel5 (b : Bool) (c a n : GInt) : Prop :=
  if b then GInvCong c a n else GCong c a n

private lemma lift5_spec (b : Bool) (n : GInt) (j : Fin 4) (t c : GInt)
    (ht : c = gsub (unit5 j) (gmul n t)) (hc : IsPrimary c) :
    IsPrimary (lift5 b n j t).a ∧ (lift5 b n j t).c = c ∧
    rel5 b c (lift5 b n j t).a n := by
  obtain ⟨h1,h2⟩ := lift5_col b n j t
  rw [← ht] at h1 h2
  rw [h1]; refine ⟨?_, h2, ?_⟩
  · unfold IsPrimary at hc ⊢
    simp only [shear5, idx8_gadd, idx8_gmul, idx8_gsub, hc]
    generalize idx8 (if b then gmul (unit5 (bar5 j)) t else n) = k
    revert k; decide
  · cases b
    · refine ⟨shear5 false n j t, ?_⟩
      change gsub (gadd n _) n = _
      ext <;> simp [gsub,gadd]
    · refine ⟨gsub (gmul n (shear5 true n j t)) (unit5 (bar5 j)), ?_⟩
      change gsub (gmul n (gadd (gmul (unit5 (bar5 j)) t) _)) (1,0) = _
      rw [← unit5_mul j, ht]
      ext <;> (simp only [gadd, gmul, gsub]; ring)

-- Record coefficients (A, B, C) of 4K = A Re(t) + B Im(t) + C.
private def line5 (b : Bool) (n : GInt) (j : Fin 4) (it : Fin 8) : ℤ × ℤ × ℤ :=
  let g := SL2Mod8.T (idx8 (shear5 b n j (rep8G it)))
  let h := g.mul (mod8 (lhs5 b n j))
  let k := h.mul (SL2Mod8.T it)
  let cst := if b then blockCost g n (bar5 j) + sVal4 k else sVal4 g + blockCost k n j
  (L1Val4 h, LiVal4 h, cst)

private lemma line5_eq (b : Bool) (n : GInt) (j : Fin 4) (t : GInt) :
    let l := line5 b n j (idx8 t)
    W4g SL2Mod8.one (lift5 b n j t) = l.1 * t.1 + l.2.1 * t.2 + l.2.2 := by
  have hs : idx8 (shear5 b n j (rep8G (idx8 t))) = idx8 (shear5 b n j t) := by
    cases b <;> simp only [shear5, Bool.false_eq_true, ite_false, ite_true, idx8_gsub,
      idx8_gmul, idx8_rep8G]
  simp only [line5, lift5, hs, W4g_mul, W4g_T, mod8_mul, mod8_T, SL2Mod8.one_mul,
    LVal4_one_zero]
  cases b <;>
    (simp only [lhs5, rhs5, Bool.false_eq_true, ite_false, ite_true, W4g_S, blockCost_eq]; ring)

private def row5 (b : Bool) (n : GInt) (j : Fin 4) (it : Fin 8) : ℤ × ℤ × ℤ :=
  let l := line5 b n j it
  let z := gneg (gmul n (l.1, l.2.1))
  (z.1, z.2, 5*l.2.2 - z.1 * ((unit5 j).1-1) - z.2 * (unit5 j).2)

private lemma row5_eq (b : Bool) (n : GInt) (j : Fin 4) (t c : GInt)
    (ht : c = gsub (unit5 j) (gmul n t)) (hn : gnorm n = 5) :
    let p := row5 b n j (idx8 t)
    5 * W4g SL2Mod8.one (lift5 b n j t) =
       p.1 * (c.1-1) + p.2.1 * c.2 + p.2.2 := by
  dsimp only [row5]
  rw [line5_eq, ht]
  simp only [gmul, gneg, gsub]
  unfold gnorm at hn
  linear_combination -(t.1 * (line5 b n j (idx8 t)).1 +
    t.2 * (line5 b n j (idx8 t)).2.1) * hn

-- The linear coefficients are bounded by 4 and 3. Only two sign
-- patterns can attain the maximal real coefficient and intercept.
set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 5000000 in
private lemma rows5 (b : Bool) (n : GInt) (j : Fin 4) (t : GInt)
    (hn : gnorm n = 5) (hc : IsPrimary (gsub (unit5 j) (gmul n t))) :
    let l := row5 b n j (idx8 t)
    (l.1 = 0 ∧ l.2.1 = 0 ∧ |l.2.2| ≤ 20) ∨
    (|l.1| ≤ 4 ∧ |l.2.1| ≤ 3 ∧ |l.2.2| ≤ 16 ∧
      (|l.1| = 4 → |l.2.2| = 16 →
        (l = (4, -2, 16) ∧ n = (1, 2)) ∨ (l = (-4, -2, -16) ∧ n = (1, -2)))) := by
  obtain ⟨i,rfl⟩ := norm5_mem n hn
  have hh : IsPrimary (gsub (unit5 j) (gmul (small5 i) (rep8G (idx8 t)))) := by
    unfold IsPrimary at hc ⊢
    rw [idx8_gsub, idx8_gmul, idx8_rep8G, ← idx8_gmul, ← idx8_gsub]
    exact hc
  generalize idx8 t = u at hh ⊢
  clear hn hc
  dsimp only
  cases b <;> revert i j u hh <;> decide

private lemma no_div5 (M : SL2Zi) (b : Bool) (n : GInt) (hn : gnorm n = 5)
    (hu : rel5 b M.c M.a n) : ¬ GDiv n M.c := by
  rintro ⟨q,hq⟩
  have hdiv : GDiv n (1,0) := by
    cases b
    · change GCong M.c M.a n at hu
      obtain ⟨p,hp⟩ := hu
      have ha : M.a = gadd (gmul p M.c) n := by
        rw [← hp]; ext <;> simp [gsub, gadd]
      refine ⟨gsub (gmul (gadd (gmul p q) (1,0)) M.d) (gmul M.b q), ?_⟩
      conv_lhs => rw [← M.det_eq]
      rw [ha, hq]
      ext <;> (simp only [gadd, gmul, gsub]; ring)
    · change GInvCong M.c M.a n at hu
      obtain ⟨p,hp⟩ := hu
      refine ⟨gsub M.a (gmul p q), ?_⟩
      have h : (1,0) = gsub (gmul n M.a) (gmul p M.c) := by
        rw [← hp]; ext <;> simp [gsub]
      rw [h, hq]
      ext <;> (simp only [gsub,gmul]; ring)
  obtain ⟨p,hp⟩ := hdiv
  have h := congrArg gnorm hp
  rw [gnorm_mul, hn, show gnorm (1,0) = 1 from rfl] at h
  omega

private lemma same_class5 (b : Bool) (c a a' n : GInt)
    (h : rel5 b c a n) (h' : rel5 b c a' n) : GCong c a a' := by
  cases b
  · change GCong c a n at h
    change GCong c a' n at h'
    obtain ⟨q,hq⟩ := h
    obtain ⟨q',hq'⟩ := h'
    refine ⟨gsub q q', ?_⟩
    rw [gmul_comm, gmul_sub, gmul_comm c q, gmul_comm c q', ← hq, ← hq']
    ext <;> simp [gsub]
  · change GInvCong c a n at h
    change GInvCong c a' n at h'
    obtain ⟨q,hq⟩ := h
    obtain ⟨q',hq'⟩ := h'
    refine ⟨gsub (gmul a' q) (gmul a q'), ?_⟩
    rw [gmul_comm, gmul_sub, gmul_comm c (gmul a' q), gmul_comm c (gmul a q'),
        gmul_assoc, gmul_assoc, ← hq, ← hq']
    ext <;> (simp only [gsub, gmul]; ring)

private lemma coords5 (c : GInt) (hc : IsPrimary c) :
    |c.1-1| + |c.2| ≤ 4 * MVal c := by
  obtain ⟨h1,h2⟩ := primary_coords c hc
  have h3 : |c.1 - c.2 - 1| / 4 ≤ MVal c :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : |-c.1 - c.2 + 1| / 4 ≤ MVal c :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have ha := le_abs_self (c.1 - c.2 - 1)
  have hb := neg_le_abs (c.1 - c.2 - 1)
  have hd := le_abs_self (-c.1 - c.2 + 1)
  have he := neg_le_abs (-c.1 - c.2 + 1)
  rcases le_or_gt 0 (c.1-1) with hx|hx <;> rcases le_or_gt 0 c.2 with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy]; omega
  · rw [abs_of_nonneg hx,abs_of_neg hy]; omega
  · rw [abs_of_neg hx,abs_of_nonneg hy]; omega
  · rw [abs_of_neg hx,abs_of_neg hy]; omega

private lemma line_bound5 (k r s m x y z : ℤ)
    (hm : |r-1| + |s| ≤ 4*m) (hk : 20*k = x*(r-1) + y*s + z)
    (hx : |x| ≤ 4) (hy : |y| ≤ 3) (hz : |z| ≤ 16) :
    5*|k| ≤ 4*m + 4 ∧
      (5*|k| = 4*m + 4 → s = 0 ∧ |x| = 4 ∧ |z| = 16) := by
  have hab : 20*|k| ≤ |x| * |r-1| + |y| * |s| + |z| := by
    rw [← abs_mul, ← abs_mul, show 20 * |k| = |20*k| by rw [abs_mul, abs_of_pos (by decide : (0 : ℤ)<20)], hk]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h1 := mul_le_mul_of_nonneg_right hx (abs_nonneg (r-1))
  have h2 := mul_le_mul_of_nonneg_right hy (abs_nonneg s)
  have hs := abs_nonneg s
  constructor
  · omega
  · intro eq
    have hs0 : |s| = 0 := by omega
    refine ⟨abs_eq_zero.mp hs0, ?_, by omega⟩
    by_contra hne
    have hlt : |x| ≤ 3 := by omega
    have h3 := mul_le_mul_of_nonneg_right hlt (abs_nonneg (r-1))
    have := abs_nonneg (r-1)
    omega

private lemma sharp5_class (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (b : Bool) (n : GInt) (hn : gnorm n = 5) (hu : rel5 b M.c M.a n) :
    5 * |KPlusMat M| ≤ 4 * MVal M.c + 4 ∧
    (5 * |KPlusMat M| = 4 * MVal M.c + 4 →
      M.c.2 = 0 ∧ M.c.1 % 20 = 17 ∧ 1 < M.c.1 ∧ (n = (1, 2) ∨ n = (1, -2))) := by
  have hm := coords5 M.c hc
  by_cases hc1 : M.c = (1,0)
  · have h0 := (KPlus_unit_exact M ha hc).1
      (show GCong M.c M.a (1,0) from ⟨_, by rw [hc1, gmul_one]⟩)
    rw [h0, hc1]
    refine ⟨by decide, fun h => ?_⟩
    exact absurd h (by decide)
  have hr : 0 < |M.c.1-1| + |M.c.2| := by
    have := abs_nonneg (M.c.1-1)
    have := abs_nonneg M.c.2
    by_contra h
    have h1 := abs_eq_zero.mp (show |M.c.1-1| = 0 by omega)
    have h2 := abs_eq_zero.mp (show |M.c.2| = 0 by omega)
    exact hc1 (Prod.ext (by dsimp; omega) h2)
  obtain ⟨j,t,ht⟩ := decomp5 n M.c hn (no_div5 M b n hn hu)
  obtain ⟨hwa,hwc,hwu⟩ := lift5_spec b n j t M.c ht hc
  have hK := KPlusMat_eq_of_cong M (lift5 b n j t) ha hc hwa hwc.symm (same_class5 b M.c M.a _ n hu hwu)
  have he := row5_eq b n j t M.c ht hn
  dsimp only at he
  rw [W4g_one_eq_four_KPlus _ hwa (by rw [hwc]; exact hc), ← hK,
    ← mul_assoc, show (5:ℤ)*4 = 20 by decide] at he
  have hrow := rows5 b n j t hn (by rw [← ht]; exact hc)
  rcases hrow with ⟨hx,hy,hz⟩ | ⟨hx,hy,hz,hedge⟩
  · rw [hx, hy, zero_mul, zero_mul, zero_add, zero_add] at he
    rw [← he, abs_mul, abs_of_pos (by decide : (0:ℤ)<20)] at hz
    have hlt : 5 * |KPlusMat M| < 4 * MVal M.c + 4 := by omega
    exact ⟨hlt.le, fun eq => (hlt.ne eq).elim⟩
  · obtain ⟨hbound,hcrit⟩ := line_bound5 _ _ _ _ _ _ _ hm he hx hy hz
    refine ⟨hbound, fun eq => ?_⟩
    obtain ⟨hs,hx4,hz16⟩ := hcrit eq
    have hp := (primary_coords M.c hc).1
    have hp' := le_abs_self (M.c.1-1)
    have hn' := neg_le_abs (M.c.1-1)
    have hk : KPlusMat M = |KPlusMat M| ∨ KPlusMat M = -|KPlusMat M| :=
      (abs_eq (abs_nonneg _)).mp rfl
    rw [hs, abs_zero, add_zero] at hm
    rcases hedge hx4 hz16 with ⟨hrow,hpos⟩ | ⟨hrow,hneg⟩
    · rw [hrow, hs] at he; dsimp only at he
      refine ⟨hs, ?_, ?_, Or.inl hpos⟩ <;> rcases hk with hsign | hsign <;> omega
    · rw [hrow, hs] at he; dsimp only at he
      refine ⟨hs, ?_, ?_, Or.inr hneg⟩ <;> rcases hk with hsign | hsign <;> omega

private lemma product5_class (M P : SL2Zi)
    (hp : gnorm P.c * gnorm (P.inv * M).c = 5) :
    ∃ (n : GInt) (b : Bool), gnorm n = 5 ∧ rel5 b M.c M.a n := by
  set Q := P.inv * M
  have hQ : Q.c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [Q, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  have hn := gnorm_nonneg P.c
  have hr := gnorm_nonneg Q.c
  have hor : gnorm P.c = 1 ∨ gnorm Q.c = 1 := by
    by_contra! h
    have hx : 2 ≤ gnorm P.c := by
      by_contra h'; have : gnorm P.c = 0 := by omega
      rw [this] at hp; omega
    have hy : 2 ≤ gnorm Q.c := by
      by_contra h'; have : gnorm Q.c = 0 := by omega
      rw [this] at hp; omega
    have hx' : gnorm P.c = 2 := by nlinarith
    rw [hx'] at hp; omega
  rcases hor with h1 | h1
  · refine ⟨gneg (gmul (gconj P.c) Q.c), false, ?_, gmul (gconj P.c) P.a, ?_⟩
    · rw [gnorm_neg, gnorm_mul, gnorm_conj, hp]
    have hpc : gmul (gconj P.c) P.c = (1, 0) := by rw [gmul_comm, gmul_conj_self, h1]
    rw [hQ, gmul_sub, ← gmul_assoc, ← gmul_assoc, hpc, one_gmul]
    ext <;> simp [gsub, gneg]
  · refine ⟨gneg (gmul (gconj Q.c) P.c), true, ?_, gneg (gmul (gconj Q.c) P.a), ?_⟩
    · rw [gnorm_neg, gnorm_mul, gnorm_conj, mul_comm, hp]
    have hqc : gmul (gconj Q.c) Q.c = (1, 0) := by rw [gmul_comm, gmul_conj_self, h1]
    have he := congrArg (gmul (gconj Q.c)) hQ
    rw [hqc, gmul_sub, ← gmul_assoc, ← gmul_assoc] at he
    rw [he]
    ext <;> (simp only [gneg, gmul, gsub]; ring)

/-- Sharp integer remainder for norm-five splittings. Equality forces a real
modulus 17 + 20t with t nonnegative and one of the four distinguished classes. -/
theorem sharp_five (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : gnorm P.c * gnorm (P.inv * M).c = 5) :
    5 * |KPlusMat M| ≤ 4 * MVal M.c + 4 ∧
    (5 * |KPlusMat M| = 4 * MVal M.c + 4 →
      M.c.2 = 0 ∧ M.c.1 % 20 = 17 ∧ 1 < M.c.1 ∧
        (GCong M.c M.a (1, 2) ∨ GCong M.c M.a (1, -2) ∨
         GInvCong M.c M.a (1, 2) ∨ GInvCong M.c M.a (1, -2))) := by
  obtain ⟨n,b,hn,hu⟩ := product5_class M P hp
  obtain ⟨hbound,heq⟩ := sharp5_class M ha hc b n hn hu
  refine ⟨hbound, fun eq => ?_⟩
  obtain ⟨hs,hmod,hr,hn'⟩ := heq eq
  refine ⟨hs,hmod,hr,?_⟩
  rcases hn' with rfl | rfl <;> cases b
  · exact Or.inl hu
  · exact Or.inr (Or.inr (Or.inl hu))
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr (Or.inr hu))

-- Reading the two principal rows against r ± 2s modulo five determines
-- their constant terms. All remaining slopes have squared norm at most ten.
private def offset5 (c : GInt) (b : Bool) : ℤ :=
  dirValue c b - (4*(c.1-1) - 2*c.2)

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 5000000 in
private lemma slopes5 (b : Bool) (n : GInt) (j : Fin 4) (t : GInt)
    (hn : gnorm n = 5) (hc : IsPrimary (gsub (unit5 j) (gmul n t))) :
    let l := row5 b n j (idx8 t)
    (n = (1, 2) → l = (4, -2, offset5 (unit5 j) b)) ∧
    (n = (1, -2) → l = (-4, -2, -offset5 (gconj (unit5 j)) b)) ∧
    (n ≠ (1, 2) → n ≠ (1, -2) →
      (l.1 = 0 ∧ l.2.1 = 0 ∧ |l.2.2| ≤ 20) ∨
      (((|l.1| = 3 ∧ |l.2.1| = 1) ∨ (|l.1| = 1 ∧ |l.2.1| = 3)) ∧ |l.2.2| ≤ 16)) := by
  obtain ⟨i,rfl⟩ := norm5_mem n hn
  have hh : IsPrimary (gsub (unit5 j) (gmul (small5 i) (rep8G (idx8 t)))) := by
    unfold IsPrimary at hc ⊢
    rw [idx8_gsub, idx8_gmul, idx8_rep8G, ← idx8_gmul, ← idx8_gsub]
    exact hc
  generalize idx8 t = u at hh ⊢
  clear hn hc
  dsimp only
  cases b <;> revert i j u hh <;> decide

private lemma offset5_mod (c d : GInt) (b : Bool)
    (h : (c.1+2*c.2)%5 = (d.1+2*d.2)%5) : offset5 c b = offset5 d b := by
  simp only [offset5, dirValue, add_sub_cancel_left, h]

private lemma formula5 (b : Bool) (j : Fin 4) (t c : GInt)
    (hc : IsPrimary c) (ht : c = gsub (unit5 j) (gmul (1,2) t)) :
    20 * KPlusMat (lift5 b (1,2) j t) = dirValue c b := by
  obtain ⟨ha,hc',_⟩ := lift5_spec b (1,2) j t c ht hc
  have hl := (slopes5 b (1,2) j t rfl (ht ▸ hc)).1 rfl
  have he := row5_eq b (1,2) j t c ht rfl
  have hoff := offset5_mod c (unit5 j) b (by rw [ht]; simp only [gsub, gmul]; omega)
  dsimp only at he
  rw [W4g_one_eq_four_KPlus _ ha (hc'.symm ▸ hc), hl, ← hoff] at he
  dsimp only [offset5] at he
  omega

/-- The two principal classes have signed values given by the residue
r+2s modulo five. Both admit a lift with primary numerator. -/
theorem dir_peak_lift_of_not_dvd (c : GInt) (hc : IsPrimary c)
    (hd : ¬ GDiv (1,2) c) (inv : Bool) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      (if inv then GInvCong c M.a (1,2) else GCong c M.a (1,2)) ∧
      20 * KPlusMat M = dirValue c inv := by
  obtain ⟨j,t,ht⟩ := decomp5 (1,2) c rfl hd
  obtain ⟨ha,hc',hu⟩ := lift5_spec inv (1,2) j t c ht hc
  exact ⟨_,ha,hc',hu,formula5 inv j t c hc ht⟩


/-- In particular, both lifts are available for the coprime directional maximum. -/
theorem dir_peak_lift (c : GInt) (hc : IsPrimary c) (_hN : 32 < gnorm c)
    (h5 : gnorm c % 5 ≠ 0) (inv : Bool) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      (if inv then GInvCong c M.a (1,2) else GCong c M.a (1,2)) ∧
      20 * KPlusMat M = dirValue c inv := by
  have hd : ¬ GDiv (1,2) c := by
    rintro ⟨q,hq⟩
    rw [hq, gnorm_mul, show gnorm (1,2) = 5 from rfl] at h5
    omega
  exact dir_peak_lift_of_not_dvd c hc hd inv

private def minor5 (c : GInt) : ℤ :=
  max 20 (max (3*|c.1-1| + |c.2|) (|c.1-1| + 3*|c.2|) + 16)

-- The lower estimate for dirMax leaves only a small diamond to test.
-- Even coordinates after translation by 1 cut the grid size by four.
set_option maxHeartbeats 8000000 in
private lemma small_minor5 : ∀ i j : Fin 45,
    let c : GInt := (2*((i.val : ℤ)-22)+1, 2*((j.val : ℤ)-22))
    IsPrimary c → 32 < gnorm c → 20 * (minor5 c / 20) ≤ dirMax c := by
  decide

private lemma minor5_exact (c : GInt) (hc : IsPrimary c) (hN : 32 < gnorm c)
    (h5 : gnorm c % 5 ≠ 0) : 20 * (minor5 c / 20) ≤ dirMax c := by
  have hl := dir_lower c hc (by omega) h5
  by_cases h : 45 ≤ |c.1-1| + |c.2|
  · have := abs_nonneg (c.1-1)
    have := abs_nonneg c.2
    unfold minor5
    unfold dirHeight at hl
    omega
  obtain ⟨hr,hs⟩ := primary_coords c hc
  simp only [abs_eq_max_neg] at h
  let i : Fin 45 := ⟨((c.1-1)/2+22).toNat, by omega⟩
  let j : Fin 45 := ⟨(c.2/2+22).toNat, by omega⟩
  have he : (2*((i.val : ℤ)-22)+1, 2*((j.val : ℤ)-22)) = c := by
    ext <;> simp only [i,j] <;> omega
  have ht := small_minor5 i j
  dsimp only at ht
  rw [he] at ht
  exact ht hc hN


private def within5 (c : GInt) (y : ℤ) : Prop :=
  y ≤ dirHeight c + 16 ∧
  (y - 16 < 0 ∨ (y - 16)^2 < 20 * gnorm c) ∧
  (32 < gnorm c → gnorm c % 5 ≠ 0 → y ≤ dirMax c)

private lemma within5_conj (c : GInt) (y : ℤ) : within5 (gconj c) y → within5 c y := by
  have hh : dirHeight (gconj c) = dirHeight c := by simp [dirHeight, gconj]
  have hb : dirBase (gconj c) = dirBase c := by
    unfold dirBase eps4
    simp only [gconj, abs_neg]
    split_ifs <;> omega
  have hm : dirMax (gconj c) = dirMax c := by
    unfold dirMax
    rw [hb, gnorm_conj, show gconj (gconj c) = c by ext <;> simp [gconj],
      max_comm (dirPeak (gconj c)) (dirPeak c)]
  unfold within5; rw [hh, gnorm_conj, hm]; exact id

private lemma peak5_bound (c : GInt) (b : Bool) (k : ℤ)
    (he : 20 * |k| = |dirValue c b|) : within5 c (20 * |k|) := by
  have hz : |offset5 c b| ≤ 16 ∧ |offset5 c b - 4| ≤ 16 := by
    simp only [offset5, dirValue, add_sub_cancel_left]
    split_ifs <;> decide
  have ht : 20 * |k| = |4*(c.1-1) - 2*c.2 + offset5 c b| := by
    rw [he]; simp [offset5]
  refine ⟨?_, ?_, ?_⟩
  · have := hz.1
    unfold dirHeight
    simp only [abs_eq_max_neg] at this ht ⊢
    omega
  · have := hz.2
    have hu : 20 * |k| - 16 ≤ |4*c.1 - 2*c.2| := by
      simp only [abs_eq_max_neg] at this ht ⊢
      omega
    by_cases h : 20 * |k| - 16 < 0
    · exact Or.inl h
    right
    have hsq := pow_le_pow_left₀ (le_of_not_gt h) hu 2
    rw [sq_abs] at hsq
    have hle : (20 * |k| - 16)^2 ≤ 20 * gnorm c := by
      unfold gnorm; nlinarith [sq_nonneg (2*c.1 + 4*c.2)]
    have hi : (20 * |k| - 16)^2 = 20 * (20 * |k|^2 - 32 * |k| + 12) + 16 := by ring
    omega
  · intro hn _
    unfold dirMax
    rw [ite_eq_right (by omega), he]
    apply le_trans _ (le_trans (le_max_left _ _) (le_max_right _ _))
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _

private lemma minor5_bound (c : GInt) (k : ℤ) (hc : IsPrimary c)
    (h0 : c ≠ (1,0)) (hm : 20 * |k| ≤ minor5 c) : within5 c (20 * |k|) := by
  have h := abs_nonneg (c.1-1)
  have h' := abs_nonneg c.2
  refine ⟨?_, ?_, ?_⟩
  · have hh : 4 ≤ dirHeight c := by
      by_contra ht
      unfold dirHeight at ht
      have h1 := abs_eq_zero.mp (show |c.1-1| = 0 by omega)
      have h2 := abs_eq_zero.mp (show |c.2| = 0 by omega)
      exact h0 (Prod.ext (by dsimp; omega) h2)
    unfold minor5 at hm
    unfold dirHeight at hh ⊢
    omega
  · let q := max (3*|c.1| + |c.2|) (|c.1| + 3*|c.2|)
    have hq : q^2 ≤ 10 * gnorm c := by
      have he : |c.1|^2 + |c.2|^2 = gnorm c := by rw [sq_abs, sq_abs]; simp [gnorm, sq]
      unfold q
      rcases le_total (3*|c.1| + |c.2|) (|c.1| + 3*|c.2|) with hl | hl
      · rw [max_eq_right hl]
        nlinarith [sq_nonneg (3*|c.1| - |c.2|)]
      · rw [max_eq_left hl]
        nlinarith [sq_nonneg (|c.1| - 3*|c.2|)]
    have hle : 20 * |k| - 20 ≤ q := by
      have := abs_nonneg c.1
      have hs := abs_sub c.1 1
      rw [abs_one] at hs
      unfold minor5 at hm
      unfold q; omega
    have hpos : 0 < gnorm c := by
      apply (gnorm_pos_iff c).2
      intro he; rw [he] at hc; exact absurd hc (by decide)
    by_cases hh : 20 * |k| - 16 < 0
    · exact Or.inl hh
    right
    by_cases ht : 2 ≤ |k|
    · have hsq := pow_le_pow_left₀ (by omega) hle 2
      nlinarith
    · have he : 20 * |k| - 16 = 4 := by omega
      rw [he]; omega
  · intro hN h5
    have := minor5_exact c hc hN h5
    omega


/-- Directional and strict radial bounds for all splittings of product five.
Above norm 32 and away from five, a principal or base row dominates. -/
theorem dir_five (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : gnorm P.c * gnorm (P.inv * M).c = 5) :
    20 * |KPlusMat M| ≤ dirHeight M.c + 16 ∧
    (20 * |KPlusMat M| - 16 < 0 ∨ (20 * |KPlusMat M| - 16)^2 < 20 * gnorm M.c) ∧
    (32 < gnorm M.c → gnorm M.c % 5 ≠ 0 → 20 * |KPlusMat M| ≤ dirMax M.c) := by
  by_cases h0 : M.c = (1,0)
  · have hK := (KPlus_unit_exact M ha hc).1
      (show GCong M.c M.a (1,0) from ⟨_, by rw [h0, gmul_one]⟩)
    rw [hK, h0]; decide
  obtain ⟨n,b,hn,hu⟩ := product5_class M P hp
  obtain ⟨j,t,ht⟩ := decomp5 n M.c hn (no_div5 M b n hn hu)
  obtain ⟨hwa,hwc,hwu⟩ := lift5_spec b n j t M.c ht hc
  have hK := KPlusMat_eq_of_cong M (lift5 b n j t) ha hc hwa hwc.symm (same_class5 b M.c M.a _ n hu hwu)
  have he := row5_eq b n j t M.c ht hn
  dsimp only at he
  rw [W4g_one_eq_four_KPlus _ hwa (by rw [hwc]; exact hc), ← hK,
    ← mul_assoc, show (5:ℤ)*4 = 20 by decide] at he
  have hk : 20 * |KPlusMat M| = |20 * KPlusMat M| := by
    rw [abs_mul, abs_of_pos (by decide : (0:ℤ)<20)]
  have hs := slopes5 b n j t hn (by rw [← ht]; exact hc)
  by_cases hp : n = (1,2)
  · subst n
    apply peak5_bound M.c b
    rw [hk, hK, formula5 b j t M.c hc ht]
  by_cases hm : n = (1,-2)
  · subst n
    have hoff := offset5_mod (gconj M.c) (gconj (unit5 j)) b
      (by rw [ht]; simp only [gconj, gsub, gmul]; omega)
    rw [hs.2.1 rfl, ← hoff] at he
    have hv : 20 * KPlusMat M = -dirValue (gconj M.c) b := by
      simp only [offset5, gconj] at he ⊢
      omega
    apply within5_conj
    apply peak5_bound _ b
    rw [hk,hv,abs_neg]
  apply minor5_bound _ _ hc h0
  rw [hk, he]
  rcases hs.2.2 hp hm with ⟨hx,hy,hz⟩ | ⟨hxy,hz⟩
  · rw [hx, hy, zero_mul, zero_mul, zero_add, zero_add]
    exact hz.trans (le_max_left _ _)
  · apply (abs_add_le _ _).trans
    apply le_trans _ (le_max_right _ _)
    apply add_le_add _ hz
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [hx,hy,one_mul]; exact le_max_left _ _
    · rw [hx,hy,one_mul]; exact le_max_right _ _

-- If only 1+2i is available, the direct class 2-i and the inverse
-- of -2+i supply the second nonconstant slope. The last four rows
-- are bounded by a constant or a line of smaller height.
private def second5 (b : Bool) : GInt := if b then (-2,1) else (2,-1)

private def secondOffset5 (c : GInt) (b : Bool) : ℤ :=
  oneValue c b - (-3*(c.1-1) - c.2)

private lemma second_mod (c d : GInt) (b : Bool)
    (h : (c.1+2*c.2)%5 = (d.1+2*d.2)%5) :
    secondOffset5 c b = secondOffset5 d b := by
  simp only [secondOffset5, oneValue, add_sub_cancel_left, h]

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 5000000 in
private lemma one_slopes (b : Bool) (n : GInt) (j : Fin 4) (t : GInt)
    (hn : gnorm n = 5) (hc : IsPrimary (gsub (unit5 j) (gmul n t))) :
    let l := row5 b n j (idx8 t)
    (n = second5 b → l = (-3,-1,secondOffset5 (unit5 j) b)) ∧
    ((n.1 + 2 * n.2)%5 = 0 → n ≠ (1,2) → n ≠ second5 b →
      (l.1 = 0 ∧ l.2.1 = 0 ∧ |l.2.2| ≤ 20) ∨
      (l.1 = -1 ∧ l.2.1 = 3 ∧ |l.2.2| ≤ 12)) := by
  obtain ⟨i,rfl⟩ := norm5_mem n hn
  have hh : IsPrimary (gsub (unit5 j) (gmul (small5 i) (rep8G (idx8 t)))) := by
    unfold IsPrimary at hc ⊢
    rw [idx8_gsub, idx8_gmul, idx8_rep8G, ← idx8_gmul, ← idx8_gsub]
    exact hc
  generalize idx8 t = u at hh ⊢
  clear hn hc
  dsimp only
  cases b <;> revert i j u hh <;> decide

private lemma second_formula (b : Bool) (j : Fin 4) (t c : GInt)
    (hc : IsPrimary c) (ht : c = gsub (unit5 j) (gmul (second5 b) t)) :
    20 * KPlusMat (lift5 b (second5 b) j t) = oneValue c b := by
  have hn : gnorm (second5 b) = 5 := by cases b <;> rfl
  obtain ⟨ha,hc',_⟩ := lift5_spec b (second5 b) j t c ht hc
  have hl := (one_slopes b (second5 b) j t hn (ht ▸ hc)).1 rfl
  have he := row5_eq b (second5 b) j t c ht hn
  have hoff := second_mod c (unit5 j) b
    (by rw [ht]; cases b <;> simp only [second5,Bool.false_eq_true,ite_true,ite_false,gsub,gmul] <;> omega)
  dsimp only at he
  rw [W4g_one_eq_four_KPlus _ ha (hc'.symm ▸ hc), hl, ← hoff] at he
  dsimp only [secondOffset5] at he
  omega

/-- The signed rows for 2−i and (−2+i)⁻¹, with explicit lifts. -/
theorem one_second_lift (c : GInt) (hc : IsPrimary c)
    (hp : (c.1+2*c.2)%5 ≠ 0) (inv : Bool) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      (if inv then GInvCong c M.a (-2,1) else GCong c M.a (2,-1)) ∧
      20 * KPlusMat M = oneValue c inv := by
  have hn : gnorm (second5 inv) = 5 := by cases inv <;> rfl
  have hd : ¬ GDiv (second5 inv) c := by
    rintro ⟨q,rfl⟩
    cases inv <;> simp only [second5,Bool.false_eq_true,ite_true,ite_false,gmul] at hp <;> omega
  obtain ⟨j,t,ht⟩ := decomp5 (second5 inv) c hn hd
  obtain ⟨ha,hc',hu⟩ := lift5_spec inv (second5 inv) j t c ht hc
  exact ⟨_,ha,hc',by cases inv <;> exact hu,second_formula inv j t c hc ht⟩

private lemma plus_norm5 (c n : GInt) (hm : (c.1-2*c.2)%5 = 0) (hn : gnorm n = 5)
    (hd : ¬ GDiv n c) : (n.1+2*n.2)%5 = 0 := by
  obtain ⟨i,rfl⟩ := norm5_mem n hn
  by_contra he
  apply hd
  refine ⟨((c.1*(small5 i).1+c.2*(small5 i).2)/5,
    (c.2*(small5 i).1-c.1*(small5 i).2)/5),?_⟩
  fin_cases i <;> first | exact (he (by decide)).elim | (ext <;> norm_num [gmul, small5] <;> omega)

/-- The four dominant rows and a common bound for the remaining rows.
The congruence excludes all conjugate classes. -/
theorem one_rows (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hm : (M.c.1-2*M.c.2)%5 = 0) (h5 : gnorm P.c * gnorm (P.inv*M).c = 5) :
    20 * |KPlusMat M| ≤ oneQ M.c ∨ 20 * |KPlusMat M| ≤ 20 ∨
    20 * |KPlusMat M| ≤ |M.c.1-1| + 3*|M.c.2| + 12 := by
  obtain ⟨n,b,hn,hu⟩ := product5_class M P h5
  have hd := no_div5 M b n hn hu
  obtain ⟨j,t,ht⟩ := decomp5 n M.c hn hd
  obtain ⟨hwa,hwc,hwu⟩ := lift5_spec b n j t M.c ht hc
  have hK := KPlusMat_eq_of_cong M (lift5 b n j t) ha hc hwa hwc.symm (same_class5 b M.c M.a _ n hu hwu)
  rw [show 20 * |KPlusMat M| = |20 * KPlusMat M| by
    rw [abs_mul, abs_of_pos (by decide : (0:ℤ)<20)], hK]
  by_cases h : n = (1,2)
  · subst n
    rw [formula5 b j t M.c hc ht]
    left
    unfold oneQ dirPeak
    cases b <;> omega
  by_cases h' : n = second5 b
  · subst n
    rw [second_formula b j t M.c hc ht]
    left
    unfold oneQ
    cases b <;> omega
  have he := row5_eq b n j t M.c ht hn
  dsimp only at he
  rw [W4g_one_eq_four_KPlus _ hwa (by rw [hwc]; exact hc), ← mul_assoc,
    show (5:ℤ)*4 = 20 by decide] at he
  rw [he]
  have hs := one_slopes b n j t hn (by rw [← ht]; exact hc)
  rcases hs.2 (plus_norm5 _ _ hm hn hd) h h' with ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩
  · rw [hx,hy,zero_mul,zero_mul,zero_add,zero_add]
    exact .inr (.inl hz)
  · right; right
    rw [hx,hy]
    simp only [abs_eq_max_neg] at hz ⊢
    omega

end Paper20
