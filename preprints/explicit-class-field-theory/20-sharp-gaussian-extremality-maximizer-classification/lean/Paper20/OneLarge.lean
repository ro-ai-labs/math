import Paper20.OneFive
import Paper20.DirectionalLarge
import Paper20.OneFiniteMedium
import Paper20.DirectionalFilter

/-! On the one-prime branch the integrality gap allows a comparison
with Q/20 + 1. The translation term for products 9 through 13 is
estimated in the polygon defined by the two coordinate bounds on Q. -/
namespace Paper20
open Paper7

private lemma norm_gap (z : GInt) (h : gnorm z < 16) :
    gnorm z ≤ 5 ∨ gnorm z = 8 ∨ 9 ≤ gnorm z ∧ gnorm z ≤ 13 := by
  obtain ⟨x,y⟩ := z
  simp only [gnorm] at *
  have hx : -3 ≤ x ∧ x ≤ 3 := by constructor <;> nlinarith
  have hy : -3 ≤ y ∧ y ≤ 3 := by constructor <;> nlinarith
  obtain ⟨_,_⟩ := hx
  obtain ⟨_,_⟩ := hy
  interval_cases x <;> interval_cases y <;> revert h <;> decide

private lemma medium (p : ℤ) (v c : GInt) (hl : 9 ≤ p) (hu : p ≤ 13)
    (hv : v ∈ productSlopes p) (q : ℤ) (hq : 251 ≤ q)
    (hx : 3*|c.1| + |c.2| ≤ q+19) (hy : 5*|c.2| ≤ q) :
    |((v.1*c.1+v.2*c.2 : ℤ) : ℝ)| / (4*(p:ℝ)) + 2 < (q:ℝ)/20 + 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
  suffices h : 5 * |v.1*c.1 + v.2*c.2| < (q-20)*p by
    have hh : (5:ℝ)*|((v.1*c.1+v.2*c.2 : ℤ) : ℝ)| < ((q:ℝ)-20)*p := by exact_mod_cast h
    linarith
  have hb : (0:ℤ) ≤ |c.2| := abs_nonneg _
  simp only [abs_eq_max_neg] at hx hy hb
  interval_cases p <;> simp only [productSlopes,List.mem_cons,List.not_mem_nil,or_false] at hv
  all_goals
    repeat' cases_type Or
    all_goals subst v
    all_goals dsimp only
    all_goals rw [abs_eq_max_neg]; omega

private lemma high (x y C : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 90 ≤ C)
    (ht : 5 ≤ x*y) (hs : (x^2+y^2)^2 ≤ 2*C^2) :
    3/4*(x+y)+C/(2*(x*y)) ≤ 3*C/20 := by
  have ht' : 0 < 2*(x*y) := by linarith
  by_cases hu : x*y ≤ 12
  · have hh : x+y ≤ x*y+1 := by nlinarith
    suffices 3/4*(x*y+1)+C/(2*(x*y)) ≤ 3*C/20 by linarith
    rw [← le_sub_iff_add_le', div_le_iff₀ ht']
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ht), hc]
  have h : x^2+y^2 ≤ 71/50*C := by nlinarith [sq_nonneg (x^2+y^2-71/50*C)]
  have he : x+y ≤ (71/50*C+2*(x*y)+256)/32 := by nlinarith [sq_nonneg (x+y-16)]
  have hb : x*y ≤ 71/100*C := by nlinarith [sq_nonneg (x-y)]
  have hl := le_of_not_ge hu
  suffices 3/4*((71/50*C+2*(x*y)+256)/32)+C/(2*(x*y)) ≤ 3*C/20 by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ ht']
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hl), hc, hl]

private lemma tail (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0,0)) (hr : (P.inv * M).c ≠ (0,0))
    (hp : 25 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c)
    (hz : 90 ≤ Real.sqrt (gnorm M.c:ℝ)) :
    |(KPlusMat M:ℝ)| ≤ 3 * Real.sqrt (gnorm M.c:ℝ)/20 := by
  set Q := P.inv * M
  have hn' : (1:ℝ) ≤ gnorm P.c := by exact_mod_cast (gnorm_pos_iff _).mpr hn
  have hr' : (1:ℝ) ≤ gnorm Q.c := by exact_mod_cast (gnorm_pos_iff _).mpr hr
  have hh : (25:ℝ) ≤ (gnorm P.c:ℝ)*gnorm Q.c := by exact_mod_cast hp
  have hk := KPlus_splitting_bound M P ha hc hn hr
  rw [Real.sqrt_mul (by linarith)] at hk
  apply hk.trans
  refine (add_le_add_left (add_le_add (FReal_three_quarters _ _ hn)
    (FReal_three_quarters _ _ hr)) _).trans ?_
  rw [← mul_add]
  apply high (Real.sqrt (gnorm P.c:ℝ)) (Real.sqrt (gnorm Q.c:ℝ)) _
    ((Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith))
    ((Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)) hz
  · rw [← Real.sqrt_mul (by linarith),Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  rw [Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by exact_mod_cast gnorm_nonneg M.c)]
  exact_mod_cast hs

private lemma prices (i j a b : ℤ) (hi : (i,a) ∈ normTable) (hj : (j,b) ∈ normTable)
    (hl : 16 ≤ i*j) (hu : i*j < 25) (he : j % 2 = 0 → i % 2 = 1) :
    0 ≤ a+b ∧ a+b < 13500 ∧ 1000000 * 90^2 ≤ (13500-a-b)^2 * 4 * (i*j) := by
  have hh : (normTable.all fun p => normTable.all fun q => decide (
      16 ≤ p.1*q.1 → p.1*q.1 < 25 → (q.1 % 2 = 0 → p.1 % 2 = 1) →
      0 ≤ p.2+q.2 ∧ p.2+q.2 < 13500 ∧
        1000000 * 90^2 ≤ (13500-p.2-q.2)^2 * 4 * (p.1*q.1))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hh _ hi) _ hj) hl hu he

private lemma scaled (k n p a b : ℤ) (hn : 8100 ≤ n) (hp : 16 ≤ p)
    (hq : 3*Real.sqrt (n:ℝ) ≤ (20:ℝ)*k+19)
    (ha : 0 ≤ a+b) (hu : a+b < 13500)
    (ht : 1000000 * 90^2 ≤ (13500-a-b)^2 * 4 * p) :
    let d := 1000*(k+1)-a-b
    0 < d ∧ 1000000*n < d^2 * 4 * p := by
  let C := Real.sqrt (n:ℝ)
  let d := 1000*(k+1)-a-b
  have hC : 90 ≤ C := (Real.le_sqrt (by norm_num)
    (show (0:ℝ) ≤ n by exact_mod_cast (show 0 ≤ n by omega))).mpr (by norm_num; exact_mod_cast hn)
  have he : C^2 = (n:ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0 ≤ n by omega))
  have ha' : (0:ℝ) ≤ (a:ℝ)+b := by exact_mod_cast ha
  have hu' : (a:ℝ)+b < 13500 := by exact_mod_cast hu
  have hd : (13500-(a:ℝ)-b)*C < 90*(d:ℝ) := by
    change 3*C ≤ _ at hq
    unfold d
    push_cast
    nlinarith
  have hh : ((13500-(a:ℝ)-b)*C)^2 < (90*(d:ℝ))^2 := by
    apply pow_lt_pow_left₀ hd _ (by decide)
    exact mul_nonneg (by linarith) (by linarith)
  have hl : 0 < (d:ℝ) := by nlinarith
  have ht' : (1000000:ℝ) * 90^2 ≤ (13500-(a:ℝ)-b)^2 * 4 * p := by exact_mod_cast ht
  have h1 := mul_le_mul_of_nonneg_right ht' (sq_nonneg C)
  have h2 := mul_lt_mul_of_pos_right hh (show 0 < (p:ℝ) by exact_mod_cast (show 0 < p by omega))
  rw [mul_pow,he] at h2
  rw [he] at h1
  refine ⟨by exact_mod_cast hl,?_⟩
  exact_mod_cast (show 1000000*(n:ℝ) < (d:ℝ)^2*4*p by linarith only [h1,h2])

private lemma lower (c : GInt) : 3*Real.sqrt (gnorm c:ℝ) ≤ (oneQ c:ℝ)+19 := by
  obtain ⟨hs,hr⟩ := one_lower c
  have hx : 3*|c.1|+|c.2| ≤ oneQ c+19 := by simp only [abs_eq_max_neg] at *; omega
  have hy : 0 ≤ |c.2| := abs_nonneg _
  have hn : 9*gnorm c ≤ (oneQ c+19)^2 := by
    have hu := mul_self_le_mul_self (show 0 ≤ 3*|c.1| by positivity)
      (show 3*|c.1| ≤ oneQ c+19-|c.2| by omega)
    simp only [gnorm]
    nlinarith only [hu,sq_abs c.1,sq_abs c.2,sq |c.1|,mul_le_mul_of_nonneg_right hs hy,hy,sq |c.2|]
  apply le_of_sq_le_sq
  · rw [mul_pow,Real.sq_sqrt (by exact_mod_cast gnorm_nonneg c)]
    norm_num
    exact_mod_cast hn
  · exact_mod_cast (show 0 ≤ oneQ c+19 by omega)

/-- No shortest split can improve Q in the large one-prime range. -/
theorem one_large (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (ho : ¬ InS5 M.a M.c) (hz : 8100 ≤ gnorm M.c)
    (hp : (M.c.1+2*M.c.2)%5 ≠ 0) (hm : (M.c.1-2*M.c.2)%5 = 0) :
    20 * |KPlusMat M| ≤ oneQ M.c := by
  obtain ⟨A,_,_,_,hA⟩ := one_attained M.c hc (by omega) hp
  let k := |KPlusMat A|
  let C := Real.sqrt (gnorm M.c:ℝ)
  have hC : 90 ≤ C := (Real.le_sqrt (by norm_num)
    (show (0:ℝ) ≤ gnorm M.c by exact_mod_cast gnorm_nonneg M.c)).mpr (by norm_num; exact_mod_cast hz)
  have hq : 3*C ≤ (20:ℝ)*k+19 := by
    have := lower M.c
    rw [← hA,Int.cast_mul] at this
    exact this
  have hk : 251 ≤ oneQ M.c := by
    have hh : (251:ℝ) ≤ oneQ M.c := by linarith [show 3*C ≤ (oneQ M.c:ℝ)+19 from lower M.c]
    exact_mod_cast hh
  have h0 := (gnorm_pos_iff M.c).mp (by omega)
  obtain ⟨P,hnz,hs⟩ := exists_short_gaussian_vector M.a M.c h0
  obtain ⟨hn,hr⟩ := short_vector_both_nonzero M P (by omega) hnz hs
  have hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  rw [← hQ] at hr hs
  by_cases h4 : gnorm P.c * gnorm (P.inv*M).c ≤ 4
  · have hh := (dir_small M P ha hc (by omega) ho hn hr h4).1
    have hb : dirBase M.c ≤ oneQ M.c := (le_max_left _ _).trans (le_max_left _ _)
    omega
  suffices hh : |KPlusMat M| < k+1 by unfold k at hh; omega
  by_cases h16 : gnorm P.c * gnorm (P.inv*M).c < 16
  · have hg := norm_gap (gmul P.c (P.inv*M).c) (by rwa [gnorm_mul])
    rw [gnorm_mul] at hg
    rcases hg with h | h | ⟨hl,hu⟩
    · have := one_five M P ha hc (by omega) hp hm (by omega)
      unfold k; omega
    · have := dir_eight M P ha hc h
      unfold k; omega
    obtain ⟨v,hv,he⟩ := one_medium M P ha hc hl hu
    obtain ⟨hy,hx⟩ := one_lower M.c
    have hx' : 3*|M.c.1|+|M.c.2| ≤ oneQ M.c+19 := by
      simp only [abs_eq_max_neg] at hx ⊢
      omega
    have hh := he.trans_lt (medium _ _ _ hl hu hv _ hk hx' hy)
    rw [← hA,Int.cast_mul,Int.cast_ofNat] at hh
    exact_mod_cast (show |(KPlusMat M:ℝ)| < (k:ℝ)+1 by unfold k; linarith)
  by_cases h25 : 25 ≤ gnorm P.c * gnorm (P.inv*M).c
  · have ht : |(KPlusMat M:ℝ)| ≤ 3*C/20 := tail M P ha hc hn hr h25 hs hC
    exact_mod_cast (show |(KPlusMat M:ℝ)| < (k:ℝ)+1 by linarith)
  have hn' : 1 ≤ gnorm P.c := (gnorm_pos_iff _).mpr hn
  have hr' : 1 ≤ gnorm (P.inv*M).c := (gnorm_pos_iff _).mpr hr
  have hsum : gnorm P.c + gnorm (P.inv*M).c < 128 := by nlinarith
  apply scaled_split M P ha hc hn hr (by omega) hsum
  intro a b hi hj
  obtain ⟨hl,hu,ht⟩ := prices _ _ _ _ hi hj (by omega) (by omega)
    (fun h => (isOdd8_iff_gnorm_odd P.c).mp (even_rprime_odd_col M P ha hc h).2)
  have hh := scaled k _ _ _ _ hz (by omega : 16 ≤ gnorm P.c * gnorm (P.inv*M).c) hq hl hu ht
  exact ⟨hh.1,Or.inr (by rw [mul_assoc _ (gnorm P.c)]; exact hh.2)⟩

end Paper20
