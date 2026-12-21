import Paper20.ClosedFormsAndClassification
/-! A bounded Euclidean evaluation of 4K. The first-column representative
is reduced by nearest division before lifting back to a primary numerator. -/
namespace Paper20
open Paper7
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
private def walk : ℕ → GInt → GInt → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℤ → Option ℤ
  | 0, _, _, _, _, _, _, _ => some 100000
  | t+1, a, c, u, v, w, z, k =>
    if c == (0,0) then if gnorm a == 1 then some k else none
    else
      let qr := divmodNearest a c
      let q := qr.1
      let x := idx8 q
      let v' := add8 (mul8 u x) v
      let z' := add8 (mul8 w x) z
      let b := L4Col1 u w
      let d := q.1*b.1 + q.2*b.2 + (deltaS (mul8 u v') + deltaS (mul8 w z'))
      walk t c (gneg qr.2) v' (neg8 u) z' (neg8 w) (k + d)

/-- Fast evaluation of four times the symbol on a primary lift of a residue. -/
def gridValue (c k : GInt) : Option ℤ :=
  walk 14 (gadd k (gmul (gsub (1,0) k) c)) c 1 0 0 1 0

private def divides (c k : GInt) : Bool := (divmodNearest k c).2 == (0,0)
private def verify (c k : GInt) : Bool :=
  if 2*gnorm k > gnorm c then true else
  match gridValue c k with
  | none => true
  | some v => 5 * |v| < 16 * MVal c + 16 ||
    divides c (gsub k (-1,0)) || divides c (gsub k (0,1)) || divides c (gsub k (0,-1)) ||
    divides c (gsub (gmul (0,2) k) (1,0)) || divides c (gsub (gmul (0,-2) k) (1,0)) ||
    (5 * |v| == 16 * MVal c + 16 && c.2 == 0 && c.1 % 20 == 17 && decide (1 < c.1) &&
     (divides c (gsub k (1,2)) || divides c (gsub k (1,-2)) ||
     divides c (gsub (gmul (1,2) k) (1,0)) || divides c (gsub (gmul (1,-2) k) (1,0))))

def grid (c : GInt) (n : ℕ) : Bool :=
  let axis := (List.range (2*n+1)).map fun i => (i:ℤ)-(n:ℤ)
  axis.all fun i => axis.all fun j => verify c (i,j)

/-- At the end of the Euclidean descent the matrix is a diagonal unit
followed by a shear. The unit contributes zero in every state. The final
slope vanishes on the target columns and right shears preserve it. -/
private lemma walk_end (M : SL2Zi) (g : SL2Mod8) (hc : M.c = (0, 0))
    (hzero : ∀ z, L4 (g.mul (mod8 M)) z = 0) :
    gnorm M.a = 1 ∧ W4g g M = 0 := by
  obtain ⟨D, hM, hD, hn⟩ : ∃ D : SL2Zi,
      M = D * SL2Zi.T (gmul M.d M.b) ∧ W4g g D = 0 ∧ gnorm M.a = 1 := by
    rcases unit_of_c_zero M hc with ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩
    · refine ⟨1, ?_, W4g_one_mat _, by rw [ha]; decide⟩
      rw [SL2Zi.one_mul']
      ext <;> simp [ha, hc, hd, SL2Zi.T, one_gmul]
    · refine ⟨SL2Zi.Dm1, ?_, (W4g_Du_zero g).1, by rw [ha]; decide⟩
      ext <;> (simp only [ha, hc, hd, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1,
        SL2Zi.T, gadd, gmul]; ring)
    · refine ⟨SL2Zi.Di, ?_, (W4g_Du_zero g).2.1, by rw [ha]; decide⟩
      ext <;> (simp only [ha, hc, hd, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di,
        SL2Zi.T, gadd, gmul]; ring)
    · refine ⟨SL2Zi.Dmi, ?_, (W4g_Du_zero g).2.2, by rw [ha]; decide⟩
      ext <;> (simp only [ha, hc, hd, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi,
        SL2Zi.T, gadd, gmul]; ring)
  refine ⟨hn, ?_⟩
  rw [hM, mod8_mul, mod8_T, ← SL2Mod8.mul_assoc] at hzero
  have hz := hzero (gmul M.d M.b)
  rw [L4_mul_T] at hz
  rw [hM, W4g_mul, hD, zero_add, W4g_T]
  exact hz

/-- The extra unit of fuel handles the terminal diagonal matrix.
Nearest division at least halves the integer norm at each active step. -/
private lemma walk_sound (t : ℕ) (M : SL2Zi) (g : SL2Mod8) (k : ℤ)
    (hsize : gnorm M.c < (2 : ℤ)^t) (hzero : ∀ z, L4 (g.mul (mod8 M)) z = 0) :
    walk (t+1) M.a M.c g.a g.b g.c g.d k = some (k + W4g g M) := by
  induction t generalizing M g k with
  | zero =>
    have hc : M.c = (0, 0) := (gnorm_eq_zero_iff M.c).mp
      (by have := gnorm_nonneg M.c; rw [pow_zero] at hsize; omega)
    obtain ⟨hn, hw⟩ := walk_end M g hc hzero
    simp [walk, hc, hn, hw]
  | succ t ih =>
    by_cases hc : M.c = (0, 0)
    · obtain ⟨hn, hw⟩ := walk_end M g hc hzero
      simp [walk, hc, hn, hw]
    let q := (stepMat M).1
    let N := (stepMat M).2
    let G := g.mul (SL2Mod8.T (idx8 q))
    let H := G.mul SL2Mod8.S
    have hnext : gnorm N.c < (2 : ℤ)^t := by
      change gnorm (gneg (divmodNearest M.a M.c).2) < _
      rw [gnorm_neg]
      rw [pow_succ] at hsize
      have := divmodNearest_norm_le M.a M.c hc
      omega
    have hfinal : H.mul (mod8 N) = g.mul (mod8 M) := by
      conv_rhs => rw [← stepMat_eq M]
      rw [mod8_mul, mod8_mul, mod8_T, mod8_S, ← SL2Mod8.mul_assoc, ← SL2Mod8.mul_assoc]
    have hstep : W4g g M = L4 g q + sVal4 G + W4g H N := by
      conv_lhs => rw [← stepMat_eq M]
      rw [W4g_mul, W4g_mul, W4g_T, W4g_S, mod8_mul, mod8_T, mod8_S, ← SL2Mod8.mul_assoc]
      rfl
    have hrec := ih N H (k + (L4 g q + sVal4 G)) hnext (by rw [hfinal]; exact hzero)
    rw [walk, ite_eq_right (by simpa using hc), hstep, ← add_assoc, ← hrec]
    have h1 : ∀ x y : Fin 8, add8 (mul8 x 0) y = y := by decide
    have h2 : ∀ x y : Fin 8, add8 (mul8 x 3) (mul8 y 0) = neg8 x := by decide
    have h3 : ∀ x y : Fin 8, add8 x (mul8 y 0) = x := by decide
    have h4 : ∀ x : Fin 8, mul8 x 1 = x := by decide
    simp only [N, H, G, q, stepMat, L4, L1Val4, LiVal4, sVal4,
      SL2Mod8.mul, SL2Mod8.T, SL2Mod8.S, h1, h2, h3, h4]


/-- Lift the nearest remainder to a primary numerator. The resulting
matrix differs by a left shear, so the symbol of the class is unchanged. -/
private lemma walk_lift (fuel : ℕ) (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hu : gnorm M.c < (2:ℤ)^fuel) (k : GInt) (hk : GCong M.c M.a k) :
    walk (fuel+1) (gadd k (gmul (gsub (1,0) k) M.c)) M.c 1 0 0 1 0 =
      some (4 * KPlusMat M) := by
  obtain ⟨q, hq⟩ := hk
  let t := gsub (gsub (1, 0) k) q
  let N := SL2Zi.T t * M
  have hn : N.c = M.c := by
    simp [N, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, zero_gmul, one_gmul, zero_gadd]
  have hna : N.a = gadd k (gmul (gsub (1, 0) k) M.c) := by
    have h : gmul q M.c = gsub M.a k := hq.symm
    change gadd (gmul (1,0) M.a) (gmul t M.c) = _
    rw [one_gmul, show t = gsub (gsub (1,0) k) q from rfl, gmul_comm, gmul_sub,
        gmul_comm M.c q, h, gmul_comm]
    ext <;> (simp only [gadd, gsub]; ring)
  have hpa : IsPrimary N.a := by
    unfold IsPrimary at hc ⊢
    rw [hna, idx8_gadd, idx8_gmul, idx8_gsub, hc, show idx8 (1,0) = 1 by decide]
    generalize idx8 k = x
    revert x
    decide
  have hpc : IsPrimary N.c := hn.symm ▸ hc
  have hKN : KPlusMat M = KPlusMat N := by
    refine KPlusMat_eq_of_cong M N ha hc hpa hn.symm ⟨gneg t, ?_⟩
    ext <;> (simp only [N, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gneg, gmul, gsub, gadd]; ring)
  have hz : ∀ z, L4 (SL2Mod8.one.mul (mod8 N)) z = 0 := by
    rw [SL2Mod8.one_mul]
    apply L4_odd_odd_zero
    · change isOdd8 (idx8 N.a) = true; rw [show idx8 N.a = 1 from hpa]; decide
    · change isOdd8 (idx8 N.c) = true; rw [show idx8 N.c = 1 from hpc]; decide
  have h := walk_sound fuel N SL2Mod8.one 0 (by rwa [hn]) hz
  rw [zero_add, W4g_one_eq_four_KPlus _ hpa hpc, ← hKN, hna, hn] at h
  exact h

/-- This evaluator is exact on every coprime class in the finite range. -/
theorem gridValue_eq (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hu : gnorm M.c ≤ 2025) (k : GInt) (hk : GCong M.c M.a k) :
    gridValue M.c k = some (4 * KPlusMat M) :=
  walk_lift 13 M ha hc (by norm_num; omega) k hk

/-- All thirteen halving steps are available in the one-prime census. -/
theorem gridValue_eq_8191 (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hu : gnorm M.c ≤ 8191) (k : GInt) (hk : GCong M.c M.a k) :
    gridValue M.c k = some (4 * KPlusMat M) :=
  walk_lift 13 M ha hc (by norm_num; omega) k hk

/-- The same evaluator with extra fuel for the range below length 1000. -/
def gridLong (c k : GInt) : Option ℤ :=
  walk 22 (gadd k (gmul (gsub (1,0) k) c)) c 1 0 0 1 0

theorem gridLong_eq (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hu : gnorm M.c ≤ 1000000) (k : GInt) (hk : GCong M.c M.a k) :
    gridLong M.c k = some (4 * KPlusMat M) :=
  walk_lift 21 M ha hc (by norm_num; omega) k hk

private lemma grid_axes (c k : GInt) (n : ℕ) (hg : grid c n = true)
    (hs : gnorm c < 2 * ((n:ℤ)+1)^2) (hk : 2 * gnorm k ≤ gnorm c) :
    verify c k = true := by
  have member : ∀ x : ℤ, x*x ≤ gnorm k →
      x ∈ (List.range (2*n+1)).map fun i => (i:ℤ)-(n:ℤ) := by
    intro x hx
    have hlo : -(n:ℤ) ≤ x := by
      by_contra! h
      have hy : x ≤ -(n:ℤ) - 1 := by omega
      nlinarith
    have hhi : x ≤ (n:ℤ) := by
      by_contra! h
      have hy : (n:ℤ) + 1 ≤ x := by omega
      nlinarith
    rw [List.mem_map]
    refine ⟨x + n, ?_, by omega⟩
    simp
    exact ⟨(x + n).toNat, by omega, by omega⟩
  have hx := member k.1 (by unfold gnorm; nlinarith)
  have hy := member k.2 (by unfold gnorm; nlinarith)
  exact List.all_eq_true.mp (List.all_eq_true.mp hg _ hx) _ hy


private lemma grid_div {c x : GInt} (h : divides c x = true) : GDiv c x := by
  have h0 : (divmodNearest x c).2 = (0,0) := beq_iff_eq.mp h
  have he := divmodNearest_spec x c
  rw [h0, gadd_zero] at he
  exact ⟨_, he.symm⟩

private lemma grid_class {a c k : GInt} (hk : GCong c a k) (u : GInt)
    (hu : divides c (gsub k u) = true) : GCong c a u := by
  obtain ⟨q, hq⟩ := hk
  obtain ⟨r, hr⟩ := grid_div hu
  refine ⟨gadd q r, ?_⟩
  rw [add_gmul, ← hq, ← hr]
  ext <;> (simp only [gadd, gsub]; ring)

private lemma grid_inverse {a c k : GInt} (hk : GCong c a k) (u : GInt)
    (hu : divides c (gsub (gmul u k) (1,0)) = true) : GInvCong c a u := by
  obtain ⟨q, hq⟩ := hk
  obtain ⟨r, hr⟩ := grid_div hu
  refine ⟨gadd (gmul u q) r, ?_⟩
  rw [add_gmul, gmul_assoc, ← hq, ← hr]
  ext <;> (simp only [gadd, gsub, gmul]; ring)

/-- A successful grid covers all primary lifts. The norm condition on the
side length makes both coordinates of the nearest remainder lie in the grid. -/
theorem sharp_grid (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) (n : ℕ)
    (hsize : gnorm M.c < 2 * ((n:ℤ)+1)^2) (hupper : gnorm M.c ≤ 2025)
    (h : grid M.c n = true) :
    5 * |KPlusMat M| ≤ 4 * MVal M.c + 4 ∧
    (5 * |KPlusMat M| = 4 * MVal M.c + 4 →
      M.c.2 = 0 ∧ M.c.1 % 20 = 17 ∧ 1 < M.c.1 ∧
      (GCong M.c M.a (1, 2) ∨ GCong M.c M.a (1, -2) ∨
       GInvCong M.c M.a (1, 2) ∨ GInvCong M.c M.a (1, -2))) := by
  let k := (divmodNearest M.a M.c).2
  have hk : 2 * gnorm k ≤ gnorm M.c :=
    divmodNearest_norm_le M.a M.c ((gnorm_pos_iff M.c).mp (by omega))
  have hclass : GCong M.c M.a k := by
    refine ⟨(divmodNearest M.a M.c).1, ?_⟩
    have he := divmodNearest_spec M.a M.c
    change gadd _ k = M.a at he
    conv_lhs => rw [← he]
    ext <;> simp [gsub, gadd]
  have hv := grid_axes _ _ _ h hsize hk
  unfold verify at hv
  rw [ite_eq_right (not_lt.mpr hk)] at hv
  have heval := gridValue_eq M ha hc hupper k hclass
  simp only [heval, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    abs_mul, abs_of_pos (by decide : (0:ℤ) < 4), or_assoc, and_assoc] at hv
  rcases hv with hlt | h1 | h2 | h3 | h4 | h5 | ⟨he, hs, hr, hp, hx⟩
  · exact ⟨by omega, fun _ => by omega⟩
  · exact absurd (Or.inl (grid_class hclass _ h1)) hnot
  · exact absurd (Or.inr (Or.inl (grid_class hclass _ h2))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inl (grid_class hclass _ h3)))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (grid_inverse hclass _ h4))))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (grid_inverse hclass _ h5))))) hnot
  · refine ⟨by omega, fun _ => ⟨hs, hr, hp, ?_⟩⟩
    exact hx.imp (grid_class hclass _) (Or.imp (grid_class hclass _)
      (Or.imp (grid_inverse hclass _) (grid_inverse hclass _)))

end Paper20
