import Paper20.OneFinitePrices
import Paper20.OneFiniteMedium
import Paper20.DiskMax
import Paper20.OneFiniteSigned
import Paper20.OneFiniteDisks

/-! Uniform cutoffs for the part of a shortest split beyond product 13.
Products 9, 10 and 13 are tested separately against their signed vectors. -/
namespace Paper20
open Paper7

private def limit (k : ℤ) := [41,41,41,85,338,584,1225,2017,2916,3844,4900,6084,7396,8100].getD k.toNat (0:ℤ)

private def valid (k : ℤ) (p q : ℤ × ℤ) : Bool :=
  let d := 1000*(k+1)-p.2-q.2
  let z := limit k - 1
  decide ((p.1+q.1)^2 ≤ 2*z → 13 < p.1*q.1 → (q.1 % 2 = 0 → p.1 % 2 = 1) →
    0 < d ∧ 1000000*z < d^2 * 4 * p.1 * q.1)

set_option maxHeartbeats 32000000 in
private lemma valid_all : ∀ i : Fin 14,
    (onePrices.all fun p => onePrices.all (valid i p)) = true := by decide +kernel

private lemma scaled_translation (z i j d : ℤ) (hz : 0 ≤ z)
    (hp : 8 ≤ i*j) (hd : 0 < d) (hb : 1000000*z < d^2 * 4 * i * j) :
    1000 * (Real.sqrt (z : ℝ) / (2 * Real.sqrt ((i : ℝ) * j))) < (d : ℝ) := by
  have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp' : (0 : ℝ) < (i : ℝ) * j := by exact_mod_cast (show 0 < i * j by omega)
  have hb' : (1000000 : ℝ) * z < (d : ℝ)^2 * 4 * i * j := by exact_mod_cast hb
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  refine (abs_lt_of_sq_lt_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt hz', mul_pow, mul_pow, Real.sq_sqrt hp'.le]
  linarith only [hb']


private lemma high (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hu : gnorm M.c < 8100) (hn : P.c ≠ (0,0)) (hr : (P.inv * M).c ≠ (0,0))
    (hp : 13 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c)
    (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ 13) (hz : gnorm M.c < limit k) :
    |KPlusMat M| ≤ k := by
  let i : Fin 14 := ⟨k.toNat,by omega⟩
  have hh := valid_all i
  rw [show (i:ℤ) = k by simp only [i]; omega] at hh
  set Q := P.inv * M
  have parity (h : gnorm Q.c % 2 = 0) : gnorm P.c % 2 = 1 :=
    (isOdd8_iff_gnorm_odd P.c).mp (even_rprime_odd_col M P ha hc h).2
  have hP : 1 ≤ gnorm P.c := (gnorm_pos_iff _).mpr hn
  have hQ : 1 ≤ gnorm Q.c := (gnorm_pos_iff _).mpr hr
  obtain ⟨a,hpa,hp1⟩ := one_price SL2Mod8.one P hP (by nlinarith)
  obtain ⟨b,hqb,hq1⟩ := one_price (mod8 P) Q hQ (by nlinarith)
  have he := List.all_eq_true.mp (List.all_eq_true.mp hh _ hpa) _ hqb
  unfold valid at he
  have hs' : (gnorm P.c + gnorm Q.c)^2 ≤ 2*(limit k - 1) := by omega
  obtain ⟨hd,htr⟩ := of_decide_eq_true he hs' hp parity
  let d := 1000*(k+1) - a - b
  have ht := scaled_translation (gnorm M.c) (gnorm P.c) (gnorm Q.c) d
    (gnorm_nonneg _) (by omega) hd (lt_of_le_of_lt (by omega) htr)
  have hval : (a:ℝ) + b + d = 1000 * ((k:ℝ)+1) := by
    exact_mod_cast (show a + b + d = 1000 * (k+1) by unfold d; omega)
  have hsplit := KPlus_splitting_bound M P ha hc hn hr
  have hklt : |(KPlusMat M:ℝ)| < (k:ℝ)+1 := by linarith only [hsplit,hp1,hq1,hval,ht]
  have hkl : |KPlusMat M| < k+1 := by exact_mod_cast hklt
  omega

private def fits (c : GInt) : Bool :=
  let k := oneTarget c / 20
  decide (32 < gnorm c ∧ 1 ≤ k ∧ gnorm c < limit (min 13 k)) &&
    (List.range 5).all fun i =>
      let p := (i:ℤ)+9
      (productSlopes p).all fun v => decide (|v.1*c.1+v.2*c.2| < 4*p*(k-1))

private def covered (c : GInt) : Bool := fits c || oneDisks.any (fun x => x.1 == c)

-- For a fixed imaginary coordinate s, the primary condition and the
-- congruence r − 2s ≡ 0 modulo 5 imply r ≡ 5 − 3s modulo 20.
private def good (c : GInt) : Prop :=
  5 < gnorm c → gnorm c < 8100 → (c.1+2*c.2)%5 ≠ 0 → covered c = true

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma coverage : ∀ i : Fin 9, ∀ j : Fin 89,
    good ((95-3*(2*(j:ℤ)-88))%20+20*i-90,2*(j:ℤ)-88) := by
  unfold good
  decide +kernel

private lemma finite_cover (c : GInt) (hc : IsPrimary c)
    (hN : 5 < gnorm c) (hu : gnorm c < 8100)
    (hp : (c.1+2*c.2)%5 ≠ 0) (hm : (c.1-2*c.2)%5 = 0) :
    fits c = true ∨ ∃ n, (c,n) ∈ oneDisks := by
  obtain ⟨h4,h2⟩ := primary_coords _ hc
  have hh : -89 ≤ c.1 ∧ c.1 ≤ 89 ∧ -89 ≤ c.2 ∧ c.2 ≤ 89 := by
    unfold gnorm at hu
    exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩
  let i : Fin 9 := ⟨((c.1+90)/20).toNat,by omega⟩
  let j : Fin 89 := ⟨((c.2+88)/2).toNat,by omega⟩
  have he : (((95-3*(2*(j:ℤ)-88))%20+20*i-90,2*(j:ℤ)-88) : GInt) = c := by
    have hj : 2*(j:ℤ)-88 = c.2 := by simp only [j]; omega
    have h20 : (95-3*c.2)%20 = (c.1+90)%20 := by
      obtain ⟨x,hx⟩ := Int.dvd_of_emod_eq_zero h4
      obtain ⟨y,hy⟩ := Int.dvd_of_emod_eq_zero hm
      exact Int.modEq_iff_dvd.mpr ⟨x-y,by omega⟩
    rw [hj,h20]
    exact Prod.ext (by simp only [i]; omega) rfl
  have h := coverage i j
  rw [he] at h
  have ht := h hN hu hp
  simp only [covered,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at ht
  rcases ht with h | ⟨⟨a,n⟩,ha,h⟩
  · exact .inl h
  · change a = c at h
    exact .inr ⟨n,h ▸ ha⟩

private lemma medium (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : 9 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 13) (k : ℤ)
    (ht : (List.range 5).all (fun i =>
      let p := (i:ℤ)+9
      (productSlopes p).all fun v => decide
        (|v.1*M.c.1+v.2*M.c.2| < 4*p*(k-1))) = true) :
    |KPlusMat M| ≤ k := by
  let p := gnorm P.c * gnorm (P.inv * M).c
  obtain ⟨v,hv,he⟩ := one_medium M P ha hc hp hu
  have hi : (p-9).toNat ∈ List.range 5 := List.mem_range.mpr (by unfold p; omega)
  have hc' := List.all_eq_true.mp ht _ hi
  dsimp only at hc'
  rw [show ((p-9).toNat:ℤ)+9 = p by unfold p; omega] at hc'
  have h := of_decide_eq_true (List.all_eq_true.mp hc' v hv)
  have hl : |((v.1*M.c.1+v.2*M.c.2 : ℤ):ℝ)| < 4*(p:ℝ)*((k:ℝ)-1) := by exact_mod_cast h
  have hb : |((v.1*M.c.1+v.2*M.c.2 : ℤ):ℝ)| / (4*(p:ℝ)) < (k:ℝ)-1 := by
    have hh : (0:ℝ) < p := by exact_mod_cast (show 0 < p by unfold p; omega)
    rw [div_lt_iff₀ (by positivity),mul_comm ((k:ℝ)-1)]
    exact hl
  have he' : |(KPlusMat M:ℝ)| < (k:ℝ)+1 := by unfold p at hb; linarith
  have h' : |KPlusMat M| < k+1 := by exact_mod_cast he'
  omega

private lemma filtered (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hu : gnorm M.c < 8100) (hp : (M.c.1+2*M.c.2)%5 ≠ 0) (hm : (M.c.1-2*M.c.2)%5 = 0)
    (ho : ¬ InS5 M.a M.c) (ht : fits M.c = true) : 20*|KPlusMat M| ≤ oneTarget M.c := by
  let k := oneTarget M.c / 20
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hn,hk,hz⟩,ht⟩ := ht
  have hh : oneQ M.c ≤ oneTarget M.c := by unfold oneTarget; split <;> omega
  have h0 : M.c ≠ (0,0) := (gnorm_pos_iff _).mp (by omega)
  obtain ⟨P,hnz,hs⟩ := exists_short_gaussian_vector M.a M.c h0
  obtain ⟨hn',hr⟩ := short_vector_both_nonzero M P (by omega) hnz hs
  have hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  rw [← hQ] at hr hs
  by_cases h4 : gnorm P.c * gnorm (P.inv * M).c ≤ 4
  · have hb := (dir_small M P ha hc (by omega) ho hn' hr h4).1
    unfold oneQ at hh
    omega
  by_cases h5 : gnorm P.c * gnorm (P.inv * M).c = 5
  · exact (one_five M P ha hc hn hp hm h5).trans hh
  by_cases h8 : gnorm P.c * gnorm (P.inv * M).c = 8
  · have he := dir_eight M P ha hc h8
    omega
  have h9 : 9 ≤ gnorm P.c * gnorm (P.inv * M).c := by
    by_contra! h
    obtain ⟨v,hv,_⟩ := product_slopes M P ha hc (by omega)
    rcases (show gnorm P.c * gnorm (P.inv * M).c = 6 ∨
        gnorm P.c * gnorm (P.inv * M).c = 7 by omega) with he|he <;>
      rw [he] at hv <;> simp [productSlopes] at hv
  by_cases h13 : gnorm P.c * gnorm (P.inv * M).c ≤ 13
  · have hh' := medium M P ha hc h9 h13 k ht
    unfold k at hh'
    omega
  have hh' := high M P ha hc hu hn' hr (by omega) hs (min 13 k)
    (by unfold k; omega) (by omega) hz
  unfold k at hh'
  omega

/-- The finite range in the exact formula with one prime above five. -/
theorem one_finite (c : GInt) (hc : IsPrimary c)
    (hN : 5 < gnorm c) (hu : gnorm c < 8100)
    (hp : (c.1+2*c.2)%5 ≠ 0) (hm : (c.1-2*c.2)%5 = 0) :
    20 * diskMax c = (oneTarget c:ℝ) := by
  obtain ⟨A,hA,hcA,hoA,hvA⟩ := one_target_attained c hc hN hp hm
  have hv : (20:ℝ)*|(KPlusMat A:ℝ)| = (oneTarget c:ℝ) := by exact_mod_cast hvA
  apply le_antisymm
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<20),disk_le_iff c hc hN]
    rintro M ha rfl ho
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<20),mul_comm]
    suffices h : 20 * |KPlusMat M| ≤ oneTarget M.c by exact_mod_cast h
    rcases finite_cover M.c hc hN hu hp hm with ht | ⟨n,hn⟩
    · exact filtered M ha hc hu hp hm ho ht
    · exact exact_disk_sound M ha hc ho (by omega) n _ (one_disk_verified _ hn)
  · rw [← hv]
    exact mul_le_mul_of_nonneg_left (disk_lift_le c hc hN A hA hcA hoA) (by norm_num)

end Paper20
