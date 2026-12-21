import Paper3.Lifts

/-! The distribution of changes under a unit shear, sampling once for
each value of the marked point under the multiplier ring. -/
namespace Paper3
open scoped Classical
noncomputable section

variable {L : PeriodPair}

/-- The marked orbit is finite as soon as one nonzero multiplier kills U. -/
theorem finite_mark_orbit (U : Torus L) (n : endRing L) (hn : n ≠ 0) (h : n • U = 0) :
    ∃ S : Finset (Torus L), ∀ z, z ∈ S ↔ ∃ a : endRing L, a • U = z := by
  refine ⟨(fib L n 0).filter fun z => ∃ a : endRing L, a • U = z, fun z => ?_⟩
  rw [Finset.mem_filter,mem_fib L n hn]
  exact and_iff_right_of_imp fun ⟨a,ha⟩ => by rw [← ha,smul_comm,h,smul_zero]

def shearChange (P : SL L) (T : Fin 3 → Torus L) (U : Torus L) : ℂ :=
  weighted (P 0 0) (P 1 0) T U (residue T U) (P * shear 1) -
    weighted (P 0 0) (P 1 0) T U (residue T U) P

variable {T : Fin 3 → Torus L} {U : Torus L} {c : endRing L}
    {S : Finset (Torus L)} {P : Torus L → SL L}

/-- Representatives for sampling the changes at one fixed denominator. -/
theorem orbit_lifts (hc : GoodDenominator c U)
    (hs : ∀ z, z ∈ S ↔ ∃ a : endRing L, a • U = z) :
    ∃ Q : Torus L → SL L, ∀ z ∈ S, Q z 1 0 = c ∧ Q z 0 0 • U = z := by
  have he (z : Torus L) : ∃ M : SL L, z ∈ S → M 1 0 = c ∧ M 0 0 • U = z := by
    by_cases hz : z ∈ S
    · obtain ⟨a,ha⟩ := (hs z).mp hz
      obtain ⟨M,hm,_,hm'⟩ := column_lift c U hc a
      exact ⟨M,fun _ => ⟨hm,hm'.trans ha⟩⟩
    exact ⟨1,fun h => (hz h).elim⟩
  exact ⟨fun z => (he z).choose,fun z => (he z).choose_spec⟩

/-- A test function records all multiplicities, including the case
where the orbit has size three and the slope one is absent. -/
theorem shear_distribution (ht : HalfPeriods T) (hu : U+U ≠ 0)
    (hc : GoodDenominator c U) (hs : ∀ z, z ∈ S ↔ ∃ a : endRing L, a • U = z)
    (hp : ∀ z ∈ S, P z 1 0 = c ∧ P z 0 0 • U = z) (F : ℂ → ℂ) :
    ∑ z ∈ S, F (shearChange (P z) T U) =
      2 * F 0 + ((S.card:ℂ)-3) * F 1 + F 3 := by
  have hn : U ≠ 0 := by rintro rfl; simp at hu
  have he : U ≠ -U := mt eq_neg_iff_add_eq_zero.mp hu
  have h₀ := (hs 0).mpr ⟨0,zero_smul _ _⟩
  have h₁ := (hs U).mpr ⟨1,one_smul _ _⟩
  have h₂ := (hs (-U)).mpr ⟨-1,by simp⟩
  have hv (z : Torus L) (hz : z ∈ S) : F (shearChange (P z) T U) =
      F 1 + (if z = U then F 0-F 1 else 0) + (if z = -U then F 0-F 1 else 0) +
        (if z = 0 then F 3-F 1 else 0) := by
    obtain ⟨hc',ha⟩ := hp z hz
    rw [shearChange,weighted_shear (P z) T U ht hu (by rwa [hc']) 1,
      columnSlope,ha,add_sub_cancel_left]
    by_cases h : z = U
    · subst z; simp [he,hn]
    by_cases h' : z = -U
    · subst z; simp [he.symm,hn]
    by_cases h'' : z = 0 <;> simp [h,h',h'',hn,hn.symm]
  rw [Finset.sum_congr rfl hv]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',h₀,h₁,h₂,ite_true,Finset.sum_const,
    nsmul_eq_mul]
  ring

/-- The mean is one and the unnormalized second central moment is six. -/
theorem shear_moments (ht : HalfPeriods T) (hu : U+U ≠ 0)
    (hc : GoodDenominator c U) (hs : ∀ z, z ∈ S ↔ ∃ a : endRing L, a • U = z)
    (hp : ∀ z ∈ S, P z 1 0 = c ∧ P z 0 0 • U = z) :
    (∑ z ∈ S, shearChange (P z) T U) = (S.card:ℂ) ∧
    (∑ z ∈ S, (shearChange (P z) T U - 1)^2) = 6 := by
  constructor
  · rw [shear_distribution ht hu hc hs hp (fun x => x)]
    ring
  · rw [shear_distribution ht hu hc hs hp (fun x => (x-1)^2)]
    ring

end
end Paper3
