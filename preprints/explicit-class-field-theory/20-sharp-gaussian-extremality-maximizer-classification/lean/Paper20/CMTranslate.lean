import Paper20.CMWeighted
import Paper20.CMPhi

/-! Translating the shifted symbol by the half-periods and the marked
divisor recovers the elliptic ratio sum.  Primary multipliers preserve
each translate on the torus. -/
namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

/-- The three residues and the two translates of the divisor 2(O) − (U) − (−U). -/
def cmTranslated (L : PeriodPair) (u a b c d : ℂ) : ℂ :=
  ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (-8 * cmR L u j / I * cmWeight k * cmWeight l) *
    cmPhi L a b c d (cmU u k - cmT u j) (cmT u j + cmU u l)

private lemma product_shift (L : PeriodPair) (a c w t v : ℂ) (ha : cmEnd L a)
    (hc : cmGood L c) (hat : a*t-t ∈ L.lattice) (hcx : c*(w-t)-(w-t) ∈ L.lattice) :
    cmProd L a c (w-t) (t+v) =
      (∑ p ∈ cmKer L c, cmZStar L (p+w-t) * cmZStar L (a*(p+w)+v))/c := by
  let f (z : ℂ) := cmZStar L z * cmZStar L (a*z+(t+v))
  have hf (x y : ℂ) (h : x-y ∈ L.lattice) : f x = f y := by
    have hh := cm_end_sub L a x y ha h
    exact congrArg₂ (· * ·) (cm_zstar_period L _ _ h)
      (cm_zstar_period L _ _ (by simpa using hh))
  have hs : c*((w-t)/c-(w-t)) ∈ L.lattice := by
    rw [mul_sub,mul_div_cancel₀ _ hc.1]
    simpa using neg_mem hcx
  unfold cmProd
  congr 1
  refine (cm_ker_shift L c hc _ _ hs f hf).trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only [f]
  rw [show w-t+p=p+w-t by ring]
  congr 1
  apply cm_zstar_period
  convert neg_mem hat using 1
  ring

private lemma terminal (L : PeriodPair) (a b c d x y : ℂ) (hdet : a*d-b*c = 1)
    (hb : cmEnd L b) (hd : cmEnd L d) (hax : a*x-x ∈ L.lattice)
    (hcx : c*x-x ∈ L.lattice) (hcy : c*y-y ∈ L.lattice) :
    cmCost L (d/c) (a*x+c*y) (b*x+d*y) = conj (d/c) * cmFStar L (x+y) +
      d/c * (if x+y ∈ L.lattice then ℘[L] (-x) else 0) := by
  have ht : a*x+c*y-(x+y) ∈ L.lattice := by
    convert add_mem hax hcy using 1
    ring
  rw [cmCost,cm_f_period L _ _ ht,cm_delta_period L _ _ ht,cmDelta]
  by_cases he : x+y ∈ L.lattice
  · have hu : a*x+c*y ∈ L.lattice := by simpa using add_mem ht he
    have hv : c*(b*x+d*y) - (b*x+d*y) ∈ L.lattice := by
      convert add_mem (hb _ hcx) (hd _ hcy) using 1
      ring
    have hv' : b*x+d*y - (-x) ∈ L.lattice := by
      convert sub_mem (hd _ hu) hv using 1
      linear_combination -x*hdet
    rw [ite_eq_left he,ite_eq_left he,mul_one,cm_x_period L _ _ hv']
  · simp [he]

private lemma translated_row (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) (j k l : Fin 3) :
    let a := cmEmbed M.a
    let b := cmEmbed M.b
    let c := cmEmbed M.c
    let d := cmEmbed M.d
    let t := cmT u j
    let w := cmU u k
    let v := cmU u l
    cmPhi L a b c d (w-t) (t+v) =
      (∑ p ∈ cmKer L c, cmZStar L (p+w-t) * cmZStar L (a*(p+w)+v))/c -
      conj (a/c) * cmFStar L (w-t) -
      (conj (d/c) * cmFStar L (w+v) +
        d/c * (if w+v ∈ L.lattice then ℘[L] (t-w) else 0)) := by
  intro a b c d t w v
  have hdet : a*d-b*c = 1 := by
    dsimp only [a,b,c,d]
    rw [← cm_embed_mul,← cm_embed_mul,← cm_embed_sub,M.det_eq]
    simp [cmEmbed]
  have hgood := cm_good L h.1 M.c (cm_primary_ne _ hc)
  have hat : a*t-t ∈ L.lattice := cm_primary_fix L u h M.a ha (cmRep (cmRoot j))
  have hax : a*(w-t)-(w-t) ∈ L.lattice := by
    rw [mul_sub,sub_sub_sub_comm]
    exact sub_mem (cm_primary_fix L u h M.a ha (cmRep (cmShift k))) hat
  have hcx : c*(w-t)-(w-t) ∈ L.lattice := by
    rw [mul_sub,sub_sub_sub_comm]
    exact sub_mem (cm_primary_fix L u h M.c hc (cmRep (cmShift k)))
      (cm_primary_fix L u h M.c hc (cmRep (cmRoot j)))
  have hcy : c*(t+v)-(t+v) ∈ L.lattice := by
    rw [mul_add,add_sub_add_comm]
    exact add_mem (cm_primary_fix L u h M.c hc (cmRep (cmRoot j)))
      (cm_primary_fix L u h M.c hc (cmRep (cmShift l)))
  have hn : w-t ∉ L.lattice := cm_start_ne L u h j k
  rw [cmPhi,ite_eq_right hgood.1,product_shift L a c w t v (cm_end_embed L h.1 _) hgood hat hcx,
    terminal L a b c d _ _ hdet (cm_end_embed L h.1 _) (cm_end_embed L h.1 _) hax hcx hcy,
    show w-t+(t+v) = w+v by abel,neg_sub,cmCost,cmDelta,ite_eq_right hn,mul_zero,zero_mul,add_zero]

private lemma combine (r : Fin 3 → ℂ) (P E : Fin 3 → Fin 3 → Fin 3 → ℂ)
    (F G : Fin 3 → Fin 3 → ℂ) (c d x : ℂ) (hr : ∑ j, r j = 0)
    (hp : (∑ j, ∑ k, ∑ l, r j * cmWeight k * cmWeight l * P j k l) = -4*x)
    (he : (∑ j, ∑ k, ∑ l, r j * cmWeight k * cmWeight l * E j k l) = 0) :
    (∑ j, ∑ k, ∑ l, (-8 * r j / I * cmWeight k * cmWeight l) *
      (P j k l / c - F j k - (G k l + d/c * E j k l))) = 32*x/(I*c) := by
  have hw : ∑ l, (cmWeight l : ℂ) = 0 := by norm_num [Fin.sum_univ_three,cmWeight]
  have hf : (∑ j, ∑ k, ∑ l, r j * cmWeight k * cmWeight l * F j k) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul,← Finset.mul_sum,hw,mul_zero,zero_mul]
  have hg : (∑ j, ∑ k, ∑ l, r j * cmWeight k * cmWeight l * G k l) = 0 := by
    simp only [mul_assoc,← Finset.mul_sum]
    rw [← Finset.sum_mul,hr,zero_mul]
  calc
    _ = (-8/I/c) * (∑ j, ∑ k, ∑ l, r j * cmWeight k * cmWeight l * P j k l) +
        (8/I) * (∑ j, ∑ k, ∑ l, r j * cmWeight k * cmWeight l * F j k) +
        (8/I) * (∑ j, ∑ k, ∑ l, r j * cmWeight k * cmWeight l * G k l) +
        (8/I*(d/c)) * (∑ j, ∑ k, ∑ l, r j * cmWeight k * cmWeight l * E j k l) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      ring
    _ = _ := by rw [hp,hf,hg,he]; ring

/-- The weighted translate of the analytic symbol is the elliptic
ratio sum with the Gaussian normalization. -/
theorem cm_translated (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    cmTranslated L u (cmEmbed M.a) (cmEmbed M.b) (cmEmbed M.c) (cmEmbed M.d) =
      32 * cmD L u (cmEmbed M.a) (cmEmbed M.c) / (I * cmEmbed M.c) := by
  have hr : ∑ j, cmR L u j = 0 := by
    have hh (j : Fin 3) : cmR L u j = cmResidue j := by
      have he := (cm_analytic_residue L u h j).symm.trans (cm_residue_table j)
      exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) ((div_left_inj₀ I_ne_zero).mp he)
    simp only [hh,cm_interpolation.1]
  simp only [cmTranslated,translated_row L u h M ha hc]
  exact combine (cmR L u)
    (fun j k l => ∑ p ∈ cmKer L (cmEmbed M.c), cmZStar L (p + cmU u k - cmT u j) *
      cmZStar L (cmEmbed M.a * (p + cmU u k) + cmU u l))
    (fun j k l => if cmU u k + cmU u l ∈ L.lattice then ℘[L] (cmT u j - cmU u k) else 0)
    (fun j k => conj (cmEmbed M.a / cmEmbed M.c) * cmFStar L (cmU u k - cmT u j))
    (fun k l => conj (cmEmbed M.d / cmEmbed M.c) * cmFStar L (cmU u k + cmU u l))
    (cmEmbed M.c) (cmEmbed M.d) _ hr
    (cm_weighted L u h M.a M.c hc ⟨M.b,M.d,M.det_eq⟩) (cm_exceptional L u h)

end
end Paper20
