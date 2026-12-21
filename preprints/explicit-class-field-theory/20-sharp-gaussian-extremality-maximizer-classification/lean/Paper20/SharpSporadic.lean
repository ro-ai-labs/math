import Paper20.SharpBound
import Paper20.SharpExhaustion
import Paper20.SharpWitnesses

/-! The exact signed catalogue outside the five usual classes. -/
namespace Paper20
open Paper7

/-- A tie with M = 4 forces equality in the sharp bound. On its real
progression, M = 4 singles out the first term. -/
private lemma tie_range (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) (hmax : |KPlusMat M| = MVal M.c) :
    MVal M.c ≤ 3 ∨ M.c = (17,0) := by
  have hb := sharp_bound M ha hc hN hnot
  by_cases h : MVal M.c ≤ 3
  · exact Or.inl h
  have hm : MVal M.c = 4 := by omega
  obtain ⟨hs,hr,hpos,_⟩ := (sharp_equality_iff M ha hc hN hnot).mp (by omega)
  unfold MVal at hm
  simp only [hs, abs_eq_max_neg] at hm
  exact Or.inr (Prod.ext (by dsimp; omega) hs)

/-- For each signed value, table membership modulo c is equivalent to
attaining the maximum with that value. Every row has a lift by sharp_witnesses. -/
theorem sharp_sporadic_iff (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) (v : ℤ) :
    (|KPlusMat M| = MVal M.c ∧ KPlusMat M = v) ↔
      ∃ k, (M.c,k,v) ∈ sporadicRows ∧ GCong M.c M.a k := by
  constructor
  · rintro ⟨hmax,rfl⟩
    exact sharp_exhaustion M ha hc hN hnot hmax (tie_range M ha hc hN hnot hmax)
  · rintro ⟨k,hk,hcong⟩
    obtain ⟨_,_,hu,hm,N,hna,he,hnk,_,hv⟩ := sharp_witnesses M.c k v hk
    have h₁ := gridValue_eq M ha hc (by omega) k hcong
    have h₂ := gridValue_eq N hna (he.symm ▸ hc) (by rw [he]; omega) k (by rw [he]; exact hnk)
    rw [he,hv,h₁] at h₂
    have h := Option.some.inj h₂
    have eq : KPlusMat M = v := by omega
    exact ⟨eq.symm ▸ hm, eq⟩

end Paper20
