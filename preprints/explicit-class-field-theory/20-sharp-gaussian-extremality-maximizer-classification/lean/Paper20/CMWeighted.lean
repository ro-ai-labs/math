import Paper20.CMQuotient
import Paper20.CMPartial
import Paper20.CMWeightedBase

/-! The kernel sum for a primary column.  Coprimality keeps the nonzero
kernel points away from the marked subgroup before and after the
numerator acts.  The two weighted sums then factor at each translate. -/
namespace Paper20
open Paper7 Complex
open scoped PeriodPair Classical
noncomputable section

/-- The elliptic ratio sum over nonzero points of the kernel of c. -/
def cmD (L : PeriodPair) (u a c : ℂ) : ℂ :=
  let R (z : ℂ) := cmLog L u (a*z) / cmLog L u z
  ∑ p ∈ (cmKer L c).filter (fun p => p ∉ L.lattice), (R p - (R (p+u) + R (p-u))/2)

private lemma avoid (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (c : GInt) (hc : IsPrimary c) (p : ℂ) (hp : p ∉ L.lattice)
    (hcp : cmEmbed c * p ∈ L.lattice) (q r : GInt) :
    p + cmEmbed q*u - cmEmbed r*u ∉ L.lattice := by
  intro he
  have ht := cm_end_embed L h.1 c _ he
  have hh := sub_mem (cm_primary_fix L u h c hc q) (cm_primary_fix L u h c hc r)
  apply hp
  convert sub_mem (add_mem he (add_mem hcp hh)) ht using 1
  ring

private lemma coprime (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a c : GInt) (hb : ∃ b d : GInt, gsub (gmul a d) (gmul b c) = (1,0))
    (p : ℂ) (hp : p ∉ L.lattice) (hcp : cmEmbed c * p ∈ L.lattice) :
    cmEmbed a * p ∉ L.lattice ∧ cmEmbed c * (cmEmbed a * p) ∈ L.lattice := by
  obtain ⟨b,d,hd⟩ := hb
  have he : cmEmbed a * cmEmbed d - cmEmbed b * cmEmbed c = 1 := by
    rw [← cm_embed_mul,← cm_embed_mul,← cm_embed_sub,hd]
    simp [cmEmbed]
  constructor
  · intro ha
    apply hp
    have hh := sub_mem (cm_end_embed L hs d _ ha) (cm_end_embed L hs b _ hcp)
    rw [mul_left_comm (cmEmbed d),← mul_assoc,← mul_assoc,← sub_mul,he,one_mul] at hh
    exact hh
  · rw [mul_left_comm]
    exact cm_end_embed L hs a _ hcp

private lemma shifted (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (a c : GInt) (hc : IsPrimary c)
    (hb : ∃ b d : GInt, gsub (gmul a d) (gmul b c) = (1,0))
    (p : ℂ) (hp : p ∉ L.lattice) (hcp : cmEmbed c * p ∈ L.lattice) (k : Fin 3) :
    (∀ r : GInt, p + cmU u k - cmEmbed r*u ∉ L.lattice) ∧
      ∀ r : GInt, cmEmbed a * (p + cmU u k) - cmEmbed r*u ∉ L.lattice := by
  obtain ⟨hap,hcap⟩ := coprime L h.1 a c hb p hp hcp
  refine ⟨avoid L u h c hc p hp hcp (cmRep (cmShift k)),fun r => ?_⟩
  rw [mul_add,cmU,← mul_assoc,← cm_embed_mul]
  exact avoid L u h c hc _ hap hcap _ r

/-- At every translate used in the ratio sum, both logarithmic derivatives
are evaluated off their poles and neither vanishes. -/
theorem cm_d_regular (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (a c : GInt) (hc : IsPrimary c)
    (hb : ∃ b d : GInt, gsub (gmul a d) (gmul b c) = (1,0))
    (p : ℂ) (hp : p ∈ cmKer L (cmEmbed c)) (hn : p ∉ L.lattice) (k : Fin 3) :
    let regular (z : ℂ) := z ∉ L.lattice ∧ ℘[L] z ≠ ℘[L] u ∧ ℘'[L] z ≠ 0 ∧ cmLog L u z ≠ 0
    regular (p + cmU u k) ∧ regular (cmEmbed a * (p + cmU u k)) := by
  have hcp := (cm_ker L h.1 c (cm_primary_ne _ hc)).1.1 p hp
  rw [sub_zero] at hcp
  obtain ⟨h₁,h₂⟩ := shifted L u h a c hc hb p hn hcp k
  exact ⟨cm_log_ne L u h _ h₁,cm_log_ne L u h _ h₂⟩

private lemma interchange (s : Finset ℂ) (f : Fin 3 → Fin 3 → Fin 3 → ℂ → ℂ) :
    (∑ j, ∑ k, ∑ l, ∑ p ∈ s, f j k l p) = ∑ p ∈ s, ∑ k, ∑ j, ∑ l, f j k l p := by
  rw [Finset.sum_comm,Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

private lemma factor (s : Finset ℂ) (r w : Fin 3 → ℂ) (F G : ℂ → Fin 3 → Fin 3 → ℂ) :
    (∑ j, ∑ k, ∑ l, r j * w k * w l * ∑ p ∈ s, F p k j * G p k l) =
    ∑ p ∈ s, ∑ k, w k * (∑ j, r j * F p k j) * (∑ l, w l * G p k l) := by
  simp only [Finset.mul_sum]
  rw [interchange]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun l j => (w k * (r j * F p k j)) * (w l * G p k l))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma summand (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (a c : GInt) (hc : IsPrimary c)
    (hb : ∃ b d : GInt, gsub (gmul a d) (gmul b c) = (1,0))
    (p : ℂ) (hcp : cmEmbed c * p ∈ L.lattice) :
    let R (z : ℂ) := cmLog L u (cmEmbed a*z) / cmLog L u z
    (∑ k : Fin 3, (cmWeight k : ℂ) *
      (∑ j : Fin 3, cmR L u j * cmZStar L (p + cmU u k - cmT u j)) *
      (∑ l : Fin 3, (cmWeight l : ℂ) * cmZStar L (cmEmbed a * (p + cmU u k) + cmU u l))) =
      if p ∉ L.lattice then -4 * (R p - (R (p+u) + R (p-u))/2) else 0 := by
  dsimp only
  by_cases hp : p ∈ L.lattice
  · rw [ite_eq_right (not_not.mpr hp)]
    refine Finset.sum_eq_zero fun k _ => ?_
    have ht (j : Fin 3) : cmZStar L (p + cmU u k - cmT u j) =
        cmZStar L (cmU u k - cmT u j) :=
      cm_zstar_period _ _ _ (by convert hp using 1; ring)
    simp only [ht]
    simp only [cmU,cmT,cm_partial_zero L u h k,mul_zero,zero_mul]
  rw [ite_eq_left hp]
  have hs := shifted L u h a c hc hb p hp hcp
  have hf (k : Fin 3) :
      (∑ j : Fin 3, cmR L u j * cmZStar L (p + cmU u k - cmT u j)) =
        (cmLog L u (p + cmU u k))⁻¹ :=
    (cm_partial L u h _ (hs k).1).1
  have hg (k : Fin 3) :
      (∑ l : Fin 3, (cmWeight l : ℂ) * cmZStar L (cmEmbed a * (p + cmU u k) + cmU u l)) =
        -2 * cmLog L u (cmEmbed a * (p + cmU u k)) :=
    (cm_partial L u h _ (hs k).2).2
  simp only [hf,hg]
  norm_num [Fin.sum_univ_three,cmWeight,cmU,cmRep,cmShift,cmEmbed,sub_eq_add_neg]
  ring

/-- Weighted product of completed zeta values as an elliptic ratio sum. -/
theorem cm_weighted (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (a c : GInt) (hc : IsPrimary c)
    (hb : ∃ b d : GInt, gsub (gmul a d) (gmul b c) = (1,0)) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, cmR L u j * cmWeight k * cmWeight l *
      ∑ p ∈ cmKer L (cmEmbed c), cmZStar L (p + cmU u k - cmT u j) *
        cmZStar L (cmEmbed a * (p + cmU u k) + cmU u l)) =
      -4 * cmD L u (cmEmbed a) (cmEmbed c) := by
  rw [factor _ (cmR L u) (fun k => (cmWeight k : ℂ))
    (fun p k j => cmZStar L (p + cmU u k - cmT u j))
    (fun p k l => cmZStar L (cmEmbed a * (p + cmU u k) + cmU u l))]
  unfold cmD
  rw [Finset.mul_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hcp := (cm_ker L h.1 c (cm_primary_ne _ hc)).1.1 p hp
  rw [sub_zero] at hcp
  exact summand L u h a c hc hb p hcp

end
end Paper20
