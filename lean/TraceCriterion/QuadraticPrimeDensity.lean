import TraceCriterion.DensityReductions

/-! # Prime densities for the quadratic-extension cubic criterion -/

namespace TraceCriterion.QuadraticPrimeDensity

open DensityReductions MarkedDensity Filter Finset
open scoped Topology

/-- The good primes where five fourths has a cube root. -/
def CubicCriterion (p : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime), 7 < p ∧ ∃ x : ZMod p, x ^ 3 = 5/4

/-- At good primes the cubic criterion is the union of the inert primes and
the primes of complete splitting for the cubic. -/
theorem cubic_iff {p : ℕ} [h : Fact p.Prime] (hp : 7 < p) :
    CubicCriterion p ↔ p ≡ 2 [MOD 3] ∨ Model.six.splitsAt p := by
  rw [six_splits_iff hp]
  have hn : ¬ 3 ∣ p := by
    intro he
    rcases (Nat.dvd_prime h.out).1 he with he | he <;> omega
  change _ ↔ p%3=2 ∨ _
  constructor
  · rintro ⟨_,_,root⟩
    rcases (show p % 3 = 2 ∨ p % 3 = 1 by omega) with hi | hs
    · exact Or.inl hi
    · exact Or.inr ⟨hs,root⟩
  · rintro (hi | ⟨_,root⟩)
    · exact ⟨h,hp,(SexticTwist.cube_bijective hi).surjective _⟩
    · exact ⟨h,hp,root⟩

/-- Discarding primes up to a fixed cutoff preserves relative natural density. -/
private theorem density_above {A B : ℕ → Prop} {d : ℝ} (k : ℕ) (hA : HasDensity A d)
    (hB : ∀ p, p.Prime → (B p ↔ k < p ∧ A p)) : HasDensity B d := by
  classical
  have eq (n : ℕ) (hn : k ≤ n) : count B n + count A k = count A n := by
    let s := (Nat.primesLE n).filter A
    have h₁ : s.filter (k < ·) = (Nat.primesLE n).filter B := by
      ext p
      simp only [s,mem_filter,Nat.mem_primesLE]
      by_cases hp : p.Prime
      · rw [hB p hp]
        tauto
      · simp [hp]
    have h₂ : (s.filter fun p => ¬ k < p) = (Nat.primesLE k).filter A := by
      ext p
      simp only [s,mem_filter,Nat.mem_primesLE,not_lt]
      exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,
        fun h => ⟨⟨⟨h.1.1.trans hn,h.1.2⟩,h.2⟩,h.1.1⟩⟩
    simpa only [count,← h₁,← h₂] using s.card_filter_add_card_filter_not (k < ·)
  have pnt := (tendsto_natCast_atTop_atTop (R := ℝ)).comp Nat.tendsto_primeCounting
  have hz : Tendsto (fun n : ℕ => (count A k : ℝ)/(Nat.primeCounting n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop pnt
  have h := hA.sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  have he := congrArg (fun m : ℕ => (m : ℝ)) (eq n hn)
  push_cast at he
  change _ / _ - _ / _ = _ / _
  rw [← sub_div, ← he, add_sub_cancel_right]

/-- The complete-splitting density for the degree-six field gives density two
thirds for the cubic criterion. -/
theorem cubic_density (h₆ : PrimeDensities.HasDensity Model.six.splitsAt (1/6)) :
    HasDensity CubicCriterion (2/3) := by
  have hd (p : ℕ) (hp : p.Prime) (hi : p ≡ 2 [MOD 3]) (hs : Model.six.splitsAt p) : False := by
    let _ : Fact p.Prime := ⟨hp⟩
    have hg : 7 < p := hs.choose_spec.1
    have h := ((six_splits_iff hg).mp hs).1
    change p % 3 = 2 at hi
    omega
  have hh := nat_density (PrimeDensities.density_or PrimeDensities.inert_density h₆ hd)
  rw [show (1/2 + 1/6 : ℝ) = 2/3 by norm_num] at hh
  apply density_above 7 hh
  intro p hpr
  let _ : Fact p.Prime := ⟨hpr⟩
  exact ⟨fun h => ⟨h.choose_spec.1,(cubic_iff h.choose_spec.1).mp h⟩,
    fun ⟨hp,h⟩ => (cubic_iff hp).mpr h⟩

/-- Ground-field point-count agreement implies the cubic criterion. -/
theorem cubic_of_points_agree {p : ℕ} (h : PointsAgree p) : CubicCriterion p := by
  obtain ⟨hpr,hp,he⟩ := h
  rcases (ScalePointComparison.collision_points_seven_iff hp).mp he with hi | ⟨_,hc,_⟩
  · exact ⟨hpr,hp,(SexticTwist.cube_bijective hi).surjective _⟩
  · exact ⟨hpr,hp,hc⟩

/-- The primes satisfying the cubic criterion while the ground-field point
counts differ have relative natural density one twelfth. -/
theorem quadratic_only_density (h₆ : PrimeDensities.HasDensity Model.six.splitsAt (1/6))
    (h₁₂ : PrimeDensities.HasDensity Model.twelve.splitsAt (1/12)) :
    HasDensity (fun p => CubicCriterion p ∧ ¬ PointsAgree p) (1/12) := by
  have hS : Split = Model.twelve.splitsAt := funext fun p => propext (prime_predicates p).1
  have h := density_diff (cubic_density h₆) (point_density_of_splitting (hS ▸ h₁₂))
    (fun _ => cubic_of_points_agree)
  norm_num at h ⊢
  exact h

end TraceCriterion.QuadraticPrimeDensity
