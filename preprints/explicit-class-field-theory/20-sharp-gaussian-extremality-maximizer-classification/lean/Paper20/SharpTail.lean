import Paper20.SharpBound
import Paper20.SharpClassification

/-! Exact tail maxima. Integrality makes the optimal modulus jump
from one member of the equality progression to the next. -/
namespace Paper20
open Paper7

private lemma round_bound (t m v : ℤ) (ht : 0 < t) (hm : 5*t ≤ m)
    (hb : 5*v ≤ 4*m+4) :
    v*(5*t+4) ≤ 4*(t+1)*m ∧
    (v*(5*t+4) = 4*(t+1)*m → m = 5*t+4 ∧ 5*v = 4*m+4) := by
  rcases lt_trichotomy m (5*t+4) with h | h | h
  · have hv : v ≤ m-t := by omega
    have hl : v*(5*t+4) < 4*(t+1)*m := by
      nlinarith [mul_pos ht (sub_pos.mpr h)]
    exact ⟨hl.le, fun eq => (hl.ne eq).elim⟩
  · subst m
    have hpos : 0 < 5*t+4 := by omega
    exact ⟨mul_le_mul_of_nonneg_right (by omega) hpos.le, fun he =>
      ⟨rfl, by have := mul_right_cancel₀ hpos.ne' he; omega⟩⟩
  · have hl : v*(5*t+4) < 4*(t+1)*m := by
      nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ 5*t+4 by omega)]
    exact ⟨hl.le, fun eq => (hl.ne eq).elim⟩

/-- Above the previous record, the next record is optimal. Equality
uniquely determines the modulus as well as the four possible classes. -/
theorem sharp_record (t : ℤ) (ht : 0 < t) (M : SL2Zi)
    (ha : IsPrimary M.a) (hc : IsPrimary M.c) (hnot : ¬ InS5 M.a M.c)
    (hN : (20*t-3)^2 < gnorm M.c) :
    |KPlusMat M| * (5*t+4) ≤ 4*(t+1)*MVal M.c ∧
    (|KPlusMat M| * (5*t+4) = 4*(t+1)*MVal M.c ↔
      M.c = (17+20*t,0) ∧ (GCong M.c M.a (1,2) ∨ GCong M.c M.a (1,-2) ∨
      GInvCong M.c M.a (1,2) ∨ GInvCong M.c M.a (1,-2))) := by
  have hn : 5 ≤ gnorm M.c := by nlinarith
  have hl : (20*(t:ℝ)-3)^2 < (gnorm M.c : ℝ) := by exact_mod_cast hN
  have hs : 20*(t:ℝ)-3 < Real.sqrt (gnorm M.c : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ gnorm M.c by exact_mod_cast (show 0 ≤ gnorm M.c by omega)),
      Real.sqrt_nonneg (gnorm M.c : ℝ)]
  have hm : 5*t ≤ MVal M.c := by
    have hz : 5*t-1 < MVal M.c := by
      have h : 5*(t:ℝ)-1 < MVal M.c := by linarith [MVal_lower_bound _ hc]
      exact_mod_cast h
    omega
  obtain ⟨h,hcrit⟩ := round_bound t _ _ ht hm (sharp_bound M ha hc hn hnot)
  refine ⟨h, ?_, ?_⟩
  · intro he
    obtain ⟨hm',hb⟩ := hcrit he
    obtain ⟨hz,hr,hpos,hk⟩ := (sharp_equality_iff M ha hc hn hnot).mp hb
    refine ⟨Prod.ext ?_ hz,hk⟩
    unfold MVal at hm'
    simp only [hz, abs_eq_max_neg] at hm'
    dsimp; omega
  · rintro ⟨he,hk⟩
    have hv : MVal M.c = 4+5*t := by rw [he]; exact (sharp_four_attained t ht.le).2.1
    have hb := (sharp_equality_iff M ha hc hn hnot).mpr
      ⟨by rw [he], by rw [he]; dsimp; omega, by rw [he]; dsimp; omega, hk⟩
    rw [hv, show |KPlusMat M| = 4*(t+1) by omega, add_comm 4]

/-- Every norm cutoff through 289 gives 1. Subsequently the exact tail
supremum is constant until the next square (17+20t)^2, inclusive. -/
theorem sharp_tail (n : ℕ) (t : ℤ) (ht : 0 ≤ t)
    (hl : t = 0 ∨ (20*t-3)^2 < (n : ℤ)) (hu : (n : ℤ) ≤ (17+20*t)^2) :
    secondTierTailSup n = 4*((t:ℝ)+1)/(5*t+4) := by
  let A := { r : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ IsPrimary M.c ∧
    (max n 5 : ℤ) ≤ gnorm M.c ∧ ¬ InS5 M.a M.c ∧
    r = |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) }
  let R : ℝ := 4*((t:ℝ)+1)/(5*t+4)
  have attained : R ∈ A := by
    obtain ⟨hc,hm,h⟩ := sharp_four_attained t ht
    obtain ⟨M,ha,he,_,hnot,hv,_⟩ := h (1,2) (Or.inl rfl) false
    refine ⟨M,ha,by rw [he]; exact hc,?_,by rw [he]; exact hnot,?_⟩
    · rw [he]; unfold gnorm; dsimp; apply max_le <;> nlinarith
    · rw [hv,he,hm]
      dsimp [R]; push_cast
      rw [abs_of_nonneg (by positivity)]
      congr 1 <;> ring
  have upper : ∀ r ∈ A, r ≤ R := by
    rintro r ⟨M,ha,hc,hN,hnot,rfl⟩
    have h5 : 5 ≤ gnorm M.c := by omega
    have hp : (0:ℝ) < MVal M.c := by
      have h : (1:ℝ) < Real.sqrt (gnorm M.c : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (show 1 < gnorm M.c by omega))
      linarith [MVal_lower_bound _ hc]
    apply (div_le_div_iff₀ hp (show (0:ℝ) < 5*t+4 by positivity)).mpr
    have hi : |KPlusMat M| * (5*t+4) ≤ 4*(t+1)*MVal M.c := by
      by_cases h : t = 0
      · subst t; have := sharp_maximum M ha hc h5; omega
      exact (sharp_record t (by omega) M ha hc hnot (by omega)).1
    exact_mod_cast hi
  exact le_antisymm (csSup_le ⟨R,attained⟩ upper) (le_csSup ⟨R,upper⟩ attained)

end Paper20
