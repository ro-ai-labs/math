import Paper20.ShortestVectorSplitting

/-!
For a split M = PQ put n = P.c, d = Q.c, w = nd. If M has primary
first column then d ≡ P.a − n modulo 2+2i. Thus the residue of w
restricts the coefficient pair of L₄ to at most three possibilities.
Multiplication by w gives the signed numerator vector for any direction.
-/

namespace Paper20
open Paper7

/-- Signed coefficient vectors before division by 4p, where p = N(nd).
This list bounds all splits, without restrictions on primes dividing M.c. -/
def productSlopes : ℤ → List GInt
  | 0 => [(0,0)]
  | 1 => [(-1,-1), (0,0), (0,2), (1,-1)]
  | 2 => [(0,-2), (0,0), (0,2)]
  | 4 => [(-4,0), (0,-4), (0,0), (0,4), (4,0)]
  | 5 => [(-4,-2), (-3,-1), (-1,3), (0,0), (1,3), (3,-1), (4,-2)]
  | 8 => [(0,0)]
  | 9 => [(-3,3), (0,-6), (0,0), (3,3)]
  | 10 => [(-4,-2), (-4,2), (0,0), (4,-2), (4,2)]
  | 13 => [(-5,-1), (-4,6), (-1,-5), (0,0), (1,-5), (4,6), (5,-1)]
  | 16 => [(0,0)]
  | 17 => [(-8,2), (-5,3), (-3,-5), (0,0), (3,-5), (5,3), (8,2)]
  | 18 => [(0,-6), (0,0), (0,6)]
  | 20 => [(-8,-4), (-8,4), (-4,-8), (-4,8), (0,0), (4,-8), (4,8), (8,-4), (8,4)]
  | 25 => [(-8,-6), (-7,-1), (-5,-5), (-1,7), (0,0), (0,10), (1,7), (5,-5), (7,-1), (8,-6)]
  | 26 => [(-4,-6), (-4,6), (0,0), (4,-6), (4,6)]
  | 29 => [(-7,3), (-4,-10), (-3,7), (0,0), (3,7), (4,-10), (7,3)]
  | 32 => [(0,0)]
  | 34 => [(-8,-2), (-8,2), (0,0), (8,-2), (8,2)]
  | 36 => [(-12,0), (0,-12), (0,0), (0,12), (12,0)]
  | 37 => [(-12,-2), (-7,-5), (-5,7), (0,0), (5,7), (7,-5), (12,-2)]
  | _ => []

private def residueSlopes (j : Fin 8) : List GInt :=
  match j.val with
  | 0 => [(0,0)]
  | 1 => [(0,0), (0,2)]
  | 2 => [(0,0), (0,2), (0,-2)]
  | 3 => [(0,0), (0,-2)]
  | 4 => [(-1,1), (-1,-1)]
  | 5 => [(0,0), (-1,-1), (1,1)]
  | 6 => [(1,1), (1,-1)]
  | _ => [(0,0), (-1,1), (1,-1)]

private lemma residue_slopes (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    L4Col1 (idx8 P.a) (idx8 P.c) ∈ residueSlopes (idx8 (gmul P.c (P.inv * M).c)) := by
  have rule : ∀ a n : Fin 8, L4Col1 a n ∈ residueSlopes (mul8 n (add8 a (neg8 n))) := by
    decide
  have hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  have one : ∀ j : Fin 8, mul8 j 1 = j := by decide
  unfold IsPrimary at ha hc
  rw [hQ, idx8_gmul, idx8_gsub, idx8_gmul, idx8_gmul, ha, hc, one, one]
  exact rule _ _

private lemma vector_table (w u : GInt) (hw : gnorm w ≤ 37) (hu : u ∈ residueSlopes (idx8 w)) :
    gmul w u ∈ productSlopes (gnorm w) := by
  have table : ∀ i j : Fin 13,
      let z : GInt := ((i : ℤ)-6, (j : ℤ)-6)
      gnorm z ≤ 37 → (residueSlopes (idx8 z)).all
        (fun v => decide (gmul z v ∈ productSlopes (gnorm z))) = true := by decide +kernel
  obtain ⟨hx, hx'⟩ : -6 ≤ w.1 ∧ w.1 ≤ 6 := by unfold gnorm at hw; constructor <;> nlinarith
  obtain ⟨hy, hy'⟩ : -6 ≤ w.2 ∧ w.2 ≤ 6 := by unfold gnorm at hw; constructor <;> nlinarith
  let i : Fin 13 := ⟨(w.1+6).toNat, by omega⟩
  let j : Fin 13 := ⟨(w.2+6).toNat, by omega⟩
  have he : ((i : ℤ)-6, (j : ℤ)-6) = w := by ext <;> (simp only [i,j]; omega)
  have h := table i j
  dsimp only at h
  rw [he] at h
  exact of_decide_eq_true (List.all_eq_true.mp (h hw) _ hu)

/-- A single signed vector represents the translation numerator for
every argument z, including z = M.c in the splitting identity. -/
theorem product_slopes (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : gnorm P.c * gnorm (P.inv * M).c ≤ 37) :
    ∃ v ∈ productSlopes (gnorm P.c * gnorm (P.inv * M).c), ∀ z : GInt,
      L4 (mod8 P) (gmul z (gconj (gmul P.c (P.inv * M).c))) = v.1*z.1 + v.2*z.2 := by
  rw [← gnorm_mul] at hp ⊢
  refine ⟨_, vector_table _ _ hp (residue_slopes M P ha hc), ?_⟩
  intro z
  simp only [L4, L1Val4, LiVal4, mod8, gmul, gconj]
  ring

/-- Real-axis numerator bounds on the rows retained at multiples of five. -/
def productRealCap : ℤ → ℤ
  | 9 => 3
  | 13 => 5
  | 17 => 8
  | 25 => 8
  | 26 => 4
  | 29 => 7
  | 34 => 8
  | 36 => 12
  | 37 => 12
  | _ => 0

theorem product_real_cap (p : ℤ) (hp : 5 ≤ p) (hu : p ≤ 37) (h5 : p % 5 ≠ 0 ∨ p = 25)
    (v : GInt) (hv : v ∈ productSlopes p) : |v.1| ≤ productRealCap p := by
  have table : ∀ i : Fin 38, 5 ≤ (i : ℤ) → ((i : ℤ) % 5 ≠ 0 ∨ (i : ℤ) = 25) →
      (productSlopes i).all (fun u => decide (|u.1| ≤ productRealCap i)) = true := by decide
  let i : Fin 38 := ⟨p.toNat, by omega⟩
  have hi : (i : ℤ) = p := by simp only [i]; omega
  have h := table i
  rw [hi] at h
  exact of_decide_eq_true (List.all_eq_true.mp (h hp h5) _ hv)

/-- Each split in the short list is bounded by one of the tabulated
linear forms, up to a uniform error from the two remainders. -/
theorem product_bound (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) :
    let p := gnorm P.c * gnorm (P.inv * M).c
    ∃ v ∈ productSlopes p, |(KPlusMat M : ℝ)| ≤
      |((v.1*M.c.1 + v.2*M.c.2 : ℤ) : ℝ)| / (4*(p : ℝ)) + 3/4*(1+Real.sqrt 37) := by
  obtain ⟨v, hv, he⟩ := product_slopes M P ha hc hu
  refine ⟨v, hv, ?_⟩
  set Q := P.inv * M
  have hn : P.c ≠ (0,0) := by
    intro h
    rw [h, show gnorm (0,0) = 0 by decide, zero_mul] at hp
    omega
  have hd : Q.c ≠ (0,0) := by
    intro h
    rw [h, show gnorm (0,0) = 0 by decide, mul_zero] at hp
    omega
  have hn' : (1 : ℝ) ≤ gnorm P.c := by exact_mod_cast (gnorm_pos_iff _).mpr hn
  have hd' : (1 : ℝ) ≤ gnorm Q.c := by exact_mod_cast (gnorm_pos_iff _).mpr hd
  let x := Real.sqrt (gnorm P.c : ℝ)
  let y := Real.sqrt (gnorm Q.c : ℝ)
  have hx : 1 ≤ x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hy : 1 ≤ y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hxy : x*y ≤ Real.sqrt 37 := by
    unfold x y
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hu)
  have hsum : x+y ≤ 1 + Real.sqrt 37 := by nlinarith
  have hf : |FReal SL2Mod8.one P| ≤ 3/4*x := FReal_three_quarters _ _ hn
  have hg : |FReal (mod8 P) Q| ≤ 3/4*y := FReal_three_quarters _ _ hd
  rw [KPlus_splitting_identity M P ha hc hn hd, he, Int.cast_mul, ← mul_assoc]
  refine (abs_add_le _ _).trans ?_
  have hpos : (0 : ℝ) < 4 * (gnorm P.c : ℝ) * gnorm Q.c :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  rw [abs_div, abs_of_pos hpos]
  linarith only [hsum, hf, hg, abs_add_le (FReal SL2Mod8.one P) (FReal (mod8 P) Q)]

end Paper20
