import Paper3.AnalyticKernel

/-! The two degree-two endomorphisms determine both Weierstrass
invariants, including the sign of the completed constant at level −7. -/
namespace Paper3
open Paper20 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

/-- At the origin, the shifted X trace is a sum of ordinary abscissae. -/
theorem sum_kernel_wp (L : PeriodPair) (m : endRing L) (hm : m ≠ 0) :
    (∑ t ∈ fib L m 0, wpStar L t) = ((m:ℂ)*star (m:ℂ) - (m:ℂ)^2) * G L := by
  have h := trace_X L m hm 0
  simp only [torusX,wpStar_zero,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,card_fib L m hm] at h
  linear_combination h

/-- The nonzero kernel point of an endomorphism of degree two is its own
negative. Its abscissa is determined by the multiplier and the lattice. -/
theorem degree_two (L : PeriodPair) (m : endRing L)
    (hn : (m:ℂ)*star (m:ℂ) = 2) :
    ∃ z : ℂ, z ∉ L.lattice ∧ (m:ℂ)*z ∈ L.lattice ∧
      ℘[L] z = (2-(m:ℂ)^2)*G L ∧ ℘'[L] z = 0 := by
  have hm : m ≠ 0 := by intro h; rw [h] at hn; norm_num at hn
  have h0 := (mem_fib L m hm 0 0).mpr (smul_zero _)
  have hc : (fib L m 0).card = 2 := by exact_mod_cast (card_fib L m hm 0).trans hn
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp
    (show ((fib L m 0).erase 0).card = 1 by rw [Finset.card_erase_of_mem h0,hc])
  have he (u : Torus L) : u ≠ 0 ∧ m • u = 0 ↔ u = t := by
    rw [← mem_fib L m hm,← Finset.mem_erase,ht,Finset.mem_singleton]
  obtain ⟨ht0,htm⟩ := (he t).mpr rfl
  have hneg : -t = t := (he _).mp ⟨neg_ne_zero.mpr ht0,by rw [smul_neg,htm,neg_zero]⟩
  have hv := Finset.sum_erase_add _ (wpStar L) h0
  rw [ht,Finset.sum_singleton,wpStar_zero,add_zero,sum_kernel_wp L m hm,hn] at hv
  obtain ⟨z,rfl⟩ := proj_surjective L t
  refine ⟨z,mt (proj_eq_zero L z).mpr ht0,(proj_eq_zero L _).mp htm,
    (wpStar_proj L z).symm.trans hv,?_⟩
  rw [← map_neg,proj_eq] at hneg
  have hy := L.derivWeierstrassP_add_coe z ⟨-z-z,hneg⟩
  change ℘'[L] (z+(-z-z)) = ℘'[L] z at hy
  rw [show z+(-z-z) = -z by ring,L.derivWeierstrassP_neg] at hy
  exact CharZero.eq_neg_self_iff.mp hy.symm

lemma seven_conj (τ : ℂ) (ht : τ^2 = τ-2) : star τ = 1-τ := by
  have hn : conj τ ≠ τ := by
    intro he
    have hr := Complex.conj_eq_iff_re.mp he
    rw [← hr] at ht
    have hh : τ.re^2 = τ.re-2 := by exact_mod_cast ht
    nlinarith [sq_nonneg (2*τ.re-1)]
  have he := congrArg (starRingEnd ℂ) ht
  simp only [map_pow,map_sub,map_ofNat] at he
  rw [star_def]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination he - ht

lemma seven_end (L : PeriodPair) (τ : ℂ) (ht : τ^2 = τ-2)
    (hs : L.ω₂ = τ*L.ω₁) : cmEnd L τ := by
  intro z hz
  obtain ⟨a,b,rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine PeriodPair.mem_lattice.mpr ⟨-2*b,a+b,?_⟩
  rw [hs]
  push_cast
  linear_combination - (b:ℂ)*L.ω₁*ht

theorem seven_invariants (L : PeriodPair) (τ : ℂ) (ht : τ^2 = τ-2)
    (hs : L.ω₂ = τ*L.ω₁) :
    L.g₂ = 140 * G L ^ 2 ∧ L.g₃ = -392 * G L ^ 3 := by
  let m : endRing L := ⟨τ,seven_end L τ ht hs⟩
  have hn : τ*star τ = 2 := by rw [seven_conj τ ht]; linear_combination -ht
  have hn' : (1-τ)*star (1-τ) = 2 := by
    rw [star_sub,star_one,seven_conj τ ht]
    linear_combination -ht
  obtain ⟨x,hx,hxm,hxv,hxd⟩ := degree_two L m hn
  obtain ⟨y,hy,hym,hyv,hyd⟩ := degree_two L (1-m) hn'
  change τ*x ∈ L.lattice at hxm
  change (1-τ)*y ∈ L.lattice at hym
  have he : ℘[L] x ≠ ℘[L] y := by
    intro h
    have hmem := (1-m).property
    change ∀ t ∈ L.lattice, (1-τ)*t ∈ L.lattice at hmem
    apply hx
    rcases (cm_wp_fiber_all L x y hx hy).mp h with h | h
    · convert add_mem hxm (add_mem (hmem _ h) hym) using 1
      ring
    · convert add_mem hxm (sub_mem (hmem _ h) hym) using 1
      ring
  have ex := L.derivWeierstrassP_sq x hx
  have ey := L.derivWeierstrassP_sq y hy
  rw [hxd] at ex
  rw [hyd] at ey
  have g₂ : L.g₂ = 4*((℘[L] x)^2 + ℘[L] x * ℘[L] y + (℘[L] y)^2) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    linear_combination ex - ey
  have g₃ : L.g₃ = -4 * ℘[L] x * ℘[L] y * (℘[L] x + ℘[L] y) := by
    linear_combination ex - ℘[L] x*g₂
  change ℘[L] x = (2-τ^2)*G L at hxv
  change ℘[L] y = (2-(1-τ)^2)*G L at hyv
  rw [ht,show 2-(τ-2) = 4-τ by ring] at hxv
  rw [show 2-(1-τ)^2 = 3+τ by linear_combination -ht] at hyv
  rw [g₂,g₃,hxv,hyv]
  constructor
  · linear_combination 4*(G L)^2*ht
  · linear_combination 28*(G L)^3*ht

/-- Proposition 3.1(i). The two normalized invariants fix the sign. -/
theorem seven_G (L : PeriodPair) (τ : ℂ) (ht : τ^2 = τ-2) (hs : L.ω₂ = τ*L.ω₁)
    (h2 : L.g₂ = 140) (h3 : L.g₃ = -392) : G L = 1 := by
  obtain ⟨a,b⟩ := seven_invariants L τ ht hs
  rw [h2] at a
  rw [h3] at b
  linear_combination G L * a / 140 + b / 392

/-- The two-term isogeny formula, with the assigned values at both poles.
At z = 0 it gives the abscissa of the nonzero kernel point. -/
theorem degree_two_isogeny (L : PeriodPair) (m : endRing L)
    (hn : (m:ℂ)*star (m:ℂ) = 2) (t : ℂ) (ht : t ∉ L.lattice)
    (hk : (m:ℂ)*t ∈ L.lattice) (z : ℂ) :
    ℘[L] z + ℘[L] (z+t) = (m:ℂ)^2 * ℘[L] ((m:ℂ)*z) + (2-(m:ℂ)^2)*G L := by
  have hm : m ≠ 0 := by intro h; rw [h] at hn; norm_num at hn
  have hne : proj L z ≠ proj L (z+t) := by simpa [proj_eq] using ht
  have he : fib L m (m • proj L z) = {proj L z,proj L (z+t)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      rw [mem_fib L m hm]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rfl
      rw [map_add,smul_add,← proj_smul L m t,(proj_eq_zero L _).mpr hk,add_zero]
    · have hcard : (fib L m (m • proj L z)).card = 2 := by
        exact_mod_cast (card_fib L m hm _).trans hn
      rw [hcard,Finset.card_pair hne]
  have h := trace_X L m hm (m • proj L z)
  rw [he,Finset.sum_pair hne,← proj_smul] at h
  simp only [torusX,wpStar_proj] at h
  linear_combination h

/-- Labels in the period basis, without an ordering convention on the roots
of the cubic. -/
theorem seven_labels (L : PeriodPair) (τ : ℂ) (ht : τ^2 = τ-2)
    (hs : L.ω₂ = τ*L.ω₁) :
    ℘[L] (L.ω₁/2) = -7*G L ∧ ℘[L] (L.ω₂/2) = (3+τ)*G L ∧
    ℘[L] ((L.ω₁+L.ω₂)/2) = (4-τ)*G L := by
  let m : endRing L := ⟨τ,seven_end L τ ht hs⟩
  have hn : τ*star τ = 2 := by rw [seven_conj τ ht]; linear_combination -ht
  have hn' : (1-τ)*star (1-τ) = 2 := by
    rw [star_sub,star_one,seven_conj τ ht]
    linear_combination -ht
  have hT : (L.ω₁+L.ω₂)/2 ∉ L.lattice := by
    simpa [inv_mul_eq_div,add_div] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1/2) (β := 1/2)).not.mpr (by simp)
  have hk : τ*((L.ω₁+L.ω₂)/2) ∈ L.lattice := by
    rw [show τ*((L.ω₁+L.ω₂)/2) = L.ω₂-L.ω₁ by
      rw [hs]; linear_combination L.ω₁*ht/2]
    exact sub_mem L.ω₂_mem_lattice L.ω₁_mem_lattice
  have hk' : (1-τ)*(L.ω₂/2) ∈ L.lattice := by
    rw [show (1-τ)*(L.ω₂/2) = L.ω₁ by rw [hs]; linear_combination -L.ω₁*ht/2]
    exact L.ω₁_mem_lattice
  have e := degree_two_isogeny L m hn _ hT hk
  have f := degree_two_isogeny L (1-m) hn' _ L.ω₂_div_two_notMem_lattice hk' 0
  have h₁ : ℘[L] (L.ω₂/2) = (3+τ)*G L := by
    change ℘[L] 0 + ℘[L] (0+L.ω₂/2) = (1-τ)^2 * ℘[L] ((1-τ)*0) + _ at f
    simp only [mul_zero,L.weierstrassP_zero,zero_add] at f
    change ℘[L] (L.ω₂/2) = (2-(1-τ)^2)*G L at f
    rw [f,show 2-(1-τ)^2 = 3+τ by linear_combination -ht]
  have h₂ : ℘[L] ((L.ω₁+L.ω₂)/2) = (4-τ)*G L := by
    have h := e 0
    simp only [mul_zero,L.weierstrassP_zero,zero_add] at h
    change ℘[L] ((L.ω₁+L.ω₂)/2) = (2-τ^2)*G L at h
    rw [h,ht,show 2-(τ-2) = 4-τ by ring]
  refine ⟨?_,h₁,h₂⟩
  have h := e (L.ω₁/2)
  change _ = τ^2*℘[L] (τ*(L.ω₁/2)) + (2-τ^2)*G L at h
  rw [show τ*(L.ω₁/2) = L.ω₂/2 by rw [hs]; ring,
    cm_x_period L (L.ω₁/2+(L.ω₁+L.ω₂)/2) (L.ω₂/2) (by
      ring_nf
      exact L.ω₁_mem_lattice),h₁,ht] at h
  linear_combination h + G L * ht

end
end Paper3
