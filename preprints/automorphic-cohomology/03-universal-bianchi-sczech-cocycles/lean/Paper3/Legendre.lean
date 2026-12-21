import Paper3.Distribution

/-! The Legendre relation on an arbitrary period lattice.

Pair opposite edges of the centered period parallelogram. For each
finite zeta sum the noncentral terms have a common primitive on all
four edges. The central logarithms use opposite branches, so their
corner values leave exactly the change of argument. Local uniform
convergence and the mean value estimate pass the finite computation
to the quasi-periods. Both orientations of the basis are allowed. -/

namespace Paper3
open Paper20 Filter Complex
open scoped PeriodPair Topology
noncomputable section

private def term (l z : ℂ) := 1/(z-l) + 1/l + z/l^2

private def partialZ (L : PeriodPair) (s : Finset L.lattice) (z : ℂ) :=
  ∑ l ∈ s, term l z

/- A primitive of a finite zeta sum. The logarithm for the central
summand uses a separate branch on each edge. -/
open scoped Classical in
private def prim (L : PeriodPair) (s : Finset L.lattice) (k z : ℂ) :=
  ∑ l ∈ s, if l = 0 then log (z/k)
    else log (1-z/l) + z/l + z^2/(2*(l:ℂ)^2)

private lemma dlog_div {k z : ℂ} (h : z/k ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => log (w/k)) (term 0 z) z := by
  have hn := slitPlane_ne_zero h
  have h₀ : k ≠ 0 := by intro he; simp [he] at hn
  have h₁ : z ≠ 0 := by intro he; simp [he] at hn
  convert ((hasDerivAt_id' z).div_const k).clog h using 1
  simp [term]
  field_simp

private lemma dlog_term {l z : ℂ} (hl : l ≠ 0) (h : 1-z/l ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => log (1-w/l) + w/l + w^2/(2*l^2)) (term l z) z := by
  have hn := slitPlane_ne_zero h
  have hz : z-l ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp [hl] at hn)
  have hz' : l-z ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hz).symm
  have he := (hasDerivAt_id' z).div_const l
  convert ((((he.const_sub 1).clog h).fun_add he).fun_add
    ((hasDerivAt_pow 2 z).div_const (2*l^2))) using 1
  norm_num [term]
  field_simp
  ring

private lemma dprim (L : PeriodPair) (s : Finset L.lattice) (k z : ℂ)
    (hk : z/k ∈ slitPlane) (hl : ∀ l ∈ L.lattice, l ≠ 0 → 1-z/l ∈ slitPlane) :
    HasDerivAt (prim L s k) (partialZ L s z) z := by
  unfold prim partialZ
  apply HasDerivAt.fun_sum
  intro l _
  by_cases h : l = 0
  · subst l
    simpa using dlog_div hk
  · have h₀ : (l:ℂ) ≠ 0 := fun h' => h (Subtype.ext h')
    simpa only [h,ite_false] using dlog_term h₀ (hl _ l.2 h₀)

/-- No point of this edge is a real multiple of a lattice vector
by a scalar at least one. This keeps the logarithms off the cut. -/
private def Avoid (L : PeriodPair) (a b : ℂ) : Prop :=
  ∀ (t r : ℝ), 1 ≤ r → ∀ l ∈ L.lattice, a + t*b ≠ r*l

private lemma edge_mem {L : PeriodPair} {a b : ℂ} (ha : Avoid L a b) (t : ℝ)
    (l : ℂ) (hl : l ∈ L.lattice) (hn : l ≠ 0) : 1 - (a+t*b)/l ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h
  let z := (a+t*b)/l
  have he : z = (z.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa [z] using h.2
  have hr : 1 ≤ z.re := by
    simpa [z,sub_nonpos] using h.1
  apply ha t z.re hr l hl
  exact (div_eq_iff hn).mp he

private lemma edge_neg {L : PeriodPair} {a b : ℂ} (ha : Avoid L a b) :
    Avoid L (-a) b := by
  intro t r hr l hl h
  apply ha (-t) r hr (-l) (neg_mem hl)
  push_cast
  linear_combination -h

private lemma avoids {L : PeriodPair} {A B : ℂ}
    (hi : LinearIndependent ℝ ![A,B])
    (hl : ∀ l ∈ L.lattice, ∃ m n : ℤ, (m:ℂ)*A + (n:ℂ)*B = l) :
    Avoid L (A/2) (B/2) := by
  intro t r hr l h h'
  obtain ⟨m,n,rfl⟩ := hl l h
  have he := (LinearIndependent.pair_iff.mp hi ((1:ℝ)/2-r*m) (t/2-r*n) (by
    simp only [real_smul]
    push_cast
    linear_combination h')).1
  by_cases hm : m ≤ 0
  · have hs : (m:ℝ) ≤ 0 := by exact_mod_cast hm
    nlinarith
  · have hs : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith

/-- Uniform convergence of the derivatives to a constant determines
the limiting increment, without choosing constants of integration. -/
private lemma increments {ι : Type} [Preorder ι] (g h : ι → ℝ → ℂ) (c : ℂ)
    (hd : ∀ i t, HasDerivAt (g i) (h i t) t)
    (hu : TendstoUniformlyOn h (fun _ => c) atTop (Set.Icc (-1) 1)) :
    Tendsto (fun i => g i 1 - g i (-1)) atTop (𝓝 (2*c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε/3) (by positivity)] with i hi
  let f (t : ℝ) := g i t - c*t
  have hf (t : ℝ) : HasDerivAt f (h i t - c) t := by
    have hc : HasDerivAt (fun t : ℝ => c*t) c t := by
      simpa using ((hasDerivAt_id' (t:ℂ)).const_mul c).comp_ofReal
    exact (hd i t).fun_sub hc
  have hb (t) (ht : t ∈ Set.Icc (-1:ℝ) 1) : ‖h i t - c‖ ≤ ε/3 := by
    simpa [dist_eq_norm_sub,norm_sub_rev] using (hi t ht).le
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hf t).hasDerivWithinAt) hb (convex_Icc _ _)
      (show (-1:ℝ) ∈ Set.Icc (-1) 1 by simp) (show (1:ℝ) ∈ Set.Icc (-1) 1 by simp)
  have he' : f 1 - f (-1) = g i 1 - g i (-1) - 2*c := by unfold f; push_cast; ring
  rw [dist_eq_norm_sub,← he']
  apply lt_of_le_of_lt he
  norm_num
  linarith

private lemma uniform_edge (L : PeriodPair) (a b : ℂ) :
    TendstoUniformlyOn (fun s (t : ℝ) => partialZ L s (a+t*b))
      (fun t : ℝ => cmZeta L (a+t*b)) atTop (Set.Icc (-1) 1) := by
  let f (t : ℝ) := a + t*b
  have hf : Continuous f := by unfold f; fun_prop
  have hc : IsCompact (f '' Set.Icc (-1) 1) := isCompact_Icc.image hf
  have hu : TendstoUniformlyOn (partialZ L) (cmZeta L) atTop (f '' Set.Icc (-1) 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
      (cmZeta_hasSumLocallyUniformly L).tendstoLocallyUniformlyOn
  exact (hu.comp f).mono (Set.subset_preimage_image _ _)

private def side (L : PeriodPair) (s : Finset L.lattice) (a b k : ℂ) (t : ℝ) :=
  prim L s k (a+t*b) - prim L s (-k) (-a+t*b)

private lemma edge_deriv (L : PeriodPair) (s : Finset L.lattice) (a b k : ℂ)
    (ha : Avoid L a b) (hk : ∀ t : ℝ, (a+t*b)/k ∈ slitPlane) (t : ℝ) :
    HasDerivAt (fun t : ℝ => prim L s k (a+t*b)) (b * partialZ L s (a+t*b)) t := by
  have h := dprim L s k _ (hk t) (edge_mem ha t)
  have hm := (((hasDerivAt_id' (t:ℂ)).mul_const b).const_add a)
  have hd := (h.comp (t:ℂ) hm).comp_ofReal
  simpa only [Function.comp_def,one_mul,mul_comm b] using hd

private lemma side_limit (L : PeriodPair) (a b k : ℂ) (ha : Avoid L a b)
    (hk : ∀ t : ℝ, (a+t*b)/k ∈ slitPlane) (hp : 2*a ∈ L.lattice) :
    Tendsto (fun s => side L s a b k 1 - side L s a b k (-1))
      atTop (𝓝 (2*(b * cmCorrection L (2*a)))) := by
  have hn (t : ℝ) : (-a+t*b)/(-k) ∈ slitPlane := by
    rw [show (-a+t*b)/(-k) = (a+↑(-t)*b)/k by push_cast; ring]
    exact hk (-t)
  refine increments _ (fun s (t : ℝ) => b*(partialZ L s (a+t*b)-partialZ L s (-a+t*b))) _
    (fun s t => ?_) ?_
  · rw [mul_sub]
    exact (edge_deriv L s a b k ha hk t).fun_sub (edge_deriv L s (-a) b (-k) (edge_neg ha) hn t)
  have hc : UniformContinuous (fun x : ℂ => b*x) := uniformContinuous_const_smul b
  refine (hc.comp_tendstoUniformlyOn ((uniform_edge L a b).sub
    (uniform_edge L (-a) b))).congr_right ?_
  intro t _
  have ht : -a+t*b ∉ L.lattice := fun h =>
    edge_neg ha t 1 le_rfl _ h (by simp)
  have he := cmZeta_add L _ ht ⟨2*a,hp⟩
  change cmZeta L (-a+t*b+2*a) = cmZeta L (-a+t*b) + cmCorrection L (2*a) at he
  rw [show -a+t*b+2*a = a+t*b by ring] at he
  simp [he]

private lemma jump (L : PeriodPair) (s : Finset L.lattice) (hs : 0 ∈ s) (k z : ℂ) :
    prim L s k z - prim L s (-k) z = log (z/k) - log (-z/k) := by
  unfold prim
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 0 hs]
  · simp [div_neg,neg_div]
  intro l _ hl
  simp [hl]

/-- Opposite branch choices cancel at two corners. The remaining
two corners contribute the same logarithmic difference. -/
private lemma boundary (L : PeriodPair) (s : Finset L.lattice) (hs : 0 ∈ s) (a b k : ℂ) :
    side L s a b k 1 - side L s a b k (-1) -
      (side L s b a k 1 - side L s b a k (-1)) =
      2*(log ((b-a)/k) -log (-((b-a)/k))) := by
  simp only [side,ofReal_one,ofReal_neg,one_mul,neg_mul]
  rw [add_comm b a,show -a+b=b-a by ring,show a+ -b= -(b-a) by ring,
      show -a+ -b = -b+ -a by ring,show b+ -a=b-a by ring,show -b+a= -(b-a) by ring]
  have h₁ := jump L s hs k (b-a)
  have h₂ := jump L s hs k (-(b-a))
  rw [neg_div] at h₁
  rw [neg_neg,neg_div] at h₂
  linear_combination h₁ - h₂

private lemma first_ne (L : PeriodPair) : L.ω₁ ≠ 0 := by
  intro h
  exact L.ω₁_div_two_notMem_lattice (by simp [h])

private lemma ratio_ne (L : PeriodPair) : (L.ω₂/L.ω₁).im ≠ 0 := by
  intro h
  let τ := L.ω₂/L.ω₁
  have he : τ = (τ.re:ℂ) := Complex.ext rfl (by simpa using h)
  have he' : (τ.re:ℂ)*L.ω₁ = L.ω₂ := ((div_eq_iff (first_ne L)).mp he).symm
  have hd := (LinearIndependent.pair_iff.mp L.indep τ.re (-1) (by
    simp [real_smul,he'])).2
  norm_num at hd

private lemma legendre_log (L : PeriodPair) :
    L.ω₂*cmCorrection L L.ω₁ - L.ω₁*cmCorrection L L.ω₂ =
      2 * (log (L.ω₂/L.ω₁ - 1) - log (-(L.ω₂/L.ω₁ - 1))) := by
  let a := L.ω₁/2
  let b := L.ω₂/2
  have hi : LinearIndependent ℝ ![L.ω₂,L.ω₁] :=
    LinearIndependent.pair_iff.mpr fun s t h =>
      (LinearIndependent.pair_iff.mp L.indep t s (by rwa [add_comm])).symm
  have ha : Avoid L a b := avoids L.indep (fun _ h => PeriodPair.mem_lattice.mp h)
  have hb : Avoid L b a := by
    refine avoids hi ?_
    intro z hz
    obtain ⟨m,n,he⟩ := PeriodPair.mem_lattice.mp hz
    exact ⟨n,m,by rwa [add_comm]⟩
  have h₀ : a ≠ 0 := div_ne_zero (first_ne L) (by norm_num)
  have hm : b/a = L.ω₂/L.ω₁ := by unfold a b; ring
  have h₁ (t : ℝ) : (a+t*b)/a ∈ slitPlane := by
    rw [add_div,div_self h₀,mul_div_assoc,hm,mem_slitPlane_iff]
    by_cases ht : t = 0
    · simp [ht]
    right
    simpa [mul_im] using mul_ne_zero ht (ratio_ne L)
  have h₂ (t : ℝ) : (b+t*a)/a ∈ slitPlane := by
    rw [add_div,mul_div_cancel_right₀ _ h₀,hm,mem_slitPlane_iff]
    right
    simpa using ratio_ne L
  have ha' : 2*a = L.ω₁ := by unfold a; ring
  have hb' : 2*b = L.ω₂ := by unfold b; ring
  have ht := (side_limit L a b a ha h₁ (by rw [ha']; exact L.ω₁_mem_lattice)).sub
    (side_limit L b a a hb h₂ (by rw [hb']; exact L.ω₂_mem_lattice))
  rw [ha',hb',← mul_assoc,← mul_assoc,hb',ha'] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ({0}:Finset L.lattice)] with s hs
  rw [boundary L s (hs (by simp)),sub_div,div_self h₀,hm]

private lemma area_ratio (L : PeriodPair) :
    (star L.ω₁*L.ω₂).im = (L.ω₂/L.ω₁).im * normSq L.ω₁ := by
  have he : star L.ω₁*L.ω₂ = L.ω₂/L.ω₁ * (normSq L.ω₁:ℂ) := by
    rw [← mul_conj,← mul_assoc,div_mul_cancel₀ _ (first_ne L),star_def,mul_comm]
  rw [he]
  simp

/-- Legendre's relation for either orientation of the period basis. -/
theorem legendre (L : PeriodPair) :
    L.ω₂*cmCorrection L L.ω₁ - L.ω₁*cmCorrection L L.ω₂ =
      if 0 < (star L.ω₁*L.ω₂).im then 2*(Real.pi:ℂ)*I else -2*(Real.pi:ℂ)*I := by
  have hw : 0 < normSq L.ω₁ := normSq_pos.mpr (first_ne L)
  rw [legendre_log,area_ratio]
  rcases lt_or_gt_of_ne (ratio_ne L) with h | h
  · have hn := mul_neg_of_neg_of_pos h hw
    rw [ite_eq_right hn.not_gt]
    unfold log
    rw [norm_neg,arg_neg_eq_arg_add_pi_of_im_neg (by simpa using h)]
    push_cast
    ring
  · rw [ite_eq_left (mul_pos h hw)]
    unfold log
    rw [norm_neg,arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using h)]
    push_cast
    ring

/-- The area of the period parallelogram is the absolute determinant
of the two periods in real coordinates. -/
def area (L : PeriodPair) : ℝ := |(star L.ω₁*L.ω₂).im|

theorem area_coordinates (L : PeriodPair) :
    area L = |L.ω₁.re*L.ω₂.im - L.ω₁.im*L.ω₂.re| := by
  simp [area,mul_im,sub_eq_add_neg]

theorem area_pos (L : PeriodPair) : 0 < area L := by
  unfold area
  rw [area_ratio]
  exact abs_pos.mpr (mul_ne_zero (ratio_ne L) (normSq_pos.mpr (first_ne L)).ne')

/-- The conjugate coefficient of the correction is π divided by the area. -/
theorem B_eq (L : PeriodPair) : B L = (Real.pi : ℂ)/(area L:ℂ) := by
  have he : L.ω₂*cmCorrection L L.ω₁ - L.ω₁*cmCorrection L L.ω₂ =
      2*B L*((star L.ω₁*L.ω₂).im:ℂ)*I := by
    have hh := sub_conj (star L.ω₁*L.ω₂)
    simp only [star_def,map_mul,starRingEnd_self_apply] at hh
    push_cast at hh
    rw [correction,correction,star_def]
    linear_combination B L * hh
  have ht := legendre L
  rw [he] at ht
  rw [eq_div_iff (by exact_mod_cast (area_pos L).ne'),area]
  split at ht
  · next h =>
      rw [abs_of_pos h]
      apply mul_right_cancel₀ I_ne_zero
      linear_combination ht/2
  · next h =>
      rw [abs_of_nonpos (not_lt.mp h),ofReal_neg]
      apply mul_right_cancel₀ I_ne_zero
      linear_combination -ht/2

theorem completed (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    cmZStar L z = cmZeta L z + G L*z - (Real.pi:ℂ)/(area L:ℂ) * star z := by
  rw [z_off L z hz,B_eq]

end
end Paper3
