import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-! Natural densities relative to the primes. The inert contribution follows
directly from the prime number theorem in arithmetic progressions. -/

namespace TraceCriterion.PrimeDensities

open Filter Finset Asymptotics
open scoped Topology

noncomputable def count (S : ℕ → Prop) (x : ℝ) : ℕ := by
  classical
  exact ((Ioc 0 ⌊x⌋₊).filter (fun n => n.Prime ∧ S n)).card

def HasDensity (S : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (fun x : ℝ => (count S x : ℝ) / Nat.primeCounting ⌊x⌋₊) atTop (𝓝 d)

/-- Density is additive on disjoint classes of rational primes. -/
theorem density_or {S T : ℕ → Prop} {a b : ℝ} (hS : HasDensity S a) (hT : HasDensity T b)
    (hd : ∀ n, n.Prime → S n → T n → False) : HasDensity (fun n => S n ∨ T n) (a+b) := by
  classical
  have eq (x : ℝ) : count (fun n => S n ∨ T n) x = count S x + count T x := by
    let B (P : ℕ → Prop) := (Ioc 0 ⌊x⌋₊).filter (fun n => n.Prime ∧ P n)
    have hu : B (fun n => S n ∨ T n) = B S ∪ B T := by
      ext n; simp only [B, mem_filter, mem_union]; tauto
    change (B (fun n => S n ∨ T n)).card = (B S).card + (B T).card
    rw [hu]
    apply card_union_of_disjoint
    refine disjoint_left.mpr fun {n} hs ht => ?_
    exact hd n (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2 (mem_filter.mp ht).2.2
  exact (hS.add hT).congr (by intro x; simp [eq, add_div])

/-- The primes p ≡ 2 (mod 3) already account for one half of all primes. -/
theorem inert_density : HasDensity (fun n => n ≡ 2 [MOD 3]) (1/2) := by
  classical
  have h₁ := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q:=3) (a:=2) (by decide)
  have he : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have h₂ := (isEquivalent_iff_tendsto_one he).mp Nat.isEquivalent_primeCounting
  have h := h₁.div h₂ one_ne_zero
  have hφ : Nat.totient 3 = 2 := by decide
  rw [hφ] at h
  norm_num only [Nat.cast_ofNat, div_one] at h
  unfold HasDensity
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hl := (Real.log_pos hx).ne'
  have hz : x ≠ 0 := by linarith
  dsimp [count]
  field_simp
  congr 3
  ext n; simp

end TraceCriterion.PrimeDensities
