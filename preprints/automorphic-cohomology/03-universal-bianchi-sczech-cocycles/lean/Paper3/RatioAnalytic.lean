import Paper3.RatioDefs

/-! The Weierstrass coordinates and the completed chord identity
on the torus. The assignments at the origin are kept separate from
the cubic equation and the two-point fibre statement. -/
namespace Paper3
open Paper20 Filter Complex
open scoped PeriodPair Topology Classical
noncomputable section

variable {L : PeriodPair}

theorem wpStar_neg (x : Torus L) : wpStar L (-x) = wpStar L x := by
  obtain ⟨z,rfl⟩ := proj_surjective L x
  rw [← map_neg,wpStar_proj,wpStar_proj,L.weierstrassP_neg]

theorem wpPrime_neg (x : Torus L) : wpPrime L (-x) = -wpPrime L x := by
  obtain ⟨z,rfl⟩ := proj_surjective L x
  rw [← map_neg,wpPrime_proj,wpPrime_proj,L.derivWeierstrassP_neg]

theorem wpPrime_half (x : Torus L) (hx : x+x = 0) : wpPrime L x = 0 := by
  have he := wpPrime_neg x
  rw [neg_eq_iff_add_eq_zero.mpr hx] at he
  exact CharZero.eq_neg_self_iff.mp he

theorem Z_half (x : Torus L) (hx : x+x = 0) : Z L x = 0 := by
  have he := Z_neg L x
  rw [neg_eq_iff_add_eq_zero.mpr hx] at he
  exact CharZero.eq_neg_self_iff.mp he

theorem wp_curve (x : Torus L) (hx : x ≠ 0) :
    wpPrime L x ^ 2 = 4 * wpStar L x ^ 3 - L.g₂ * wpStar L x - L.g₃ := by
  obtain ⟨z,rfl⟩ := proj_surjective L x
  rw [wpPrime_proj,wpStar_proj]
  exact L.derivWeierstrassP_sq z ((proj_eq_zero L z).not.mp hx)

theorem wpStar_fiber (x y : Torus L) (hx : x ≠ 0) (hy : y ≠ 0) :
    wpStar L x = wpStar L y ↔ x = y ∨ x = -y := by
  obtain ⟨u,rfl⟩ := proj_surjective L x
  obtain ⟨v,rfl⟩ := proj_surjective L y
  rw [wpStar_proj,wpStar_proj,← map_neg,proj_eq,proj_eq,sub_neg_eq_add]
  exact cm_wp_fiber_all L u v ((proj_eq_zero L u).not.mp hx) ((proj_eq_zero L v).not.mp hy)

theorem Z_chord (x y : Torus L) (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : wpStar L x ≠ wpStar L y) :
    Z L (x+y) = Z L x + Z L y + (wpPrime L x - wpPrime L y)/(2*(wpStar L x - wpStar L y)) := by
  obtain ⟨u,rfl⟩ := proj_surjective L x
  obtain ⟨v,rfl⟩ := proj_surjective L y
  have hu := (proj_eq_zero L u).not.mp hx
  have hv := (proj_eq_zero L v).not.mp hy
  rw [wpStar_proj,wpStar_proj] at hne
  have huv : u+v ∉ L.lattice :=
    fun h => hne ((cm_wp_fiber_all L u v hu hv).mpr (.inr h))
  rw [← map_add,Z_proj,Z_proj,Z_proj,wpPrime_proj,wpPrime_proj,wpStar_proj,wpStar_proj]
  simp only [cmZStar,cmCompleted,hu,hv,huv,ite_false,map_add]
  rw [← sub_eq_iff_eq_add',eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)),
    ← cm_chord_zeta L u v hu hv huv]
  ring

/-- The nonzero points in the kernel of doubling can be indexed by Fin 3. -/
theorem halfPeriods_exist (L : PeriodPair) : ∃ T : Fin 3 → Torus L, HalfPeriods T := by
  have h2 : (2 : endRing L) ≠ 0 := by norm_num
  have hc : (fib L 2 0).card = 4 := by
    apply Nat.cast_injective (R := ℂ)
    rw [card_fib L 2 h2,show ((2:endRing L):ℂ) = 2 from map_ofNat (endRing L).subtype 2]
    norm_num
  have h0 : (0 : Torus L) ∈ fib L 2 0 := (mem_fib L 2 h2 _ _).mpr (smul_zero _)
  let s := (fib L 2 0).erase 0
  have hs : s.card = 3 := by rw [Finset.card_erase_of_mem h0,hc]
  let e := (Finset.equivFinOfCardEq hs).symm
  refine ⟨fun j => e j,fun _ _ h => e.injective (Subtype.ext h),fun j => ?_⟩
  have h := Finset.mem_erase.mp (e j).2
  exact ⟨h.1,by simpa only [two_smul] using (mem_fib L 2 h2 _ _).mp h.2⟩

end
end Paper3
