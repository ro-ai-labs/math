module

import Mathlib.Tactic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

public section
namespace Paper20
open Filter Topology

/-- Euler's operator z d/dz preserves the factor zⁿ, including at z = 0. -/
private lemma euler_pow (g : ℂ → ℂ) (z : ℂ) (n : ℕ) (hg : DifferentiableAt ℂ g z) :
    z * deriv (fun w => w^n * g w) z = z^n * (n * g z + z * deriv g z) := by
  rw [((hasDerivAt_pow n z).fun_mul hg.hasDerivAt).deriv]
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

/-- Uniqueness of the germ after regularizing a double pole. A first
nonzero term of order n would force −4(n−2) = 12. -/
theorem cm_germ_general (k : ℂ) (A B : ℂ → ℂ) (ha : AnalyticAt ℂ A 0) (hb : AnalyticAt ℂ B 0)
    (h0 : A 0 = 1) (h1 : B 0 = 1)
    (hA : ∀ᶠ z in 𝓝[≠] (0:ℂ), (z * deriv A z - 2*A z)^2 = 4*A z^3 + k*z^4*A z)
    (hB : ∀ᶠ z in 𝓝[≠] (0:ℂ), (z * deriv B z - 2*B z)^2 = 4*B z^3 + k*z^4*B z) :
    A =ᶠ[𝓝 (0:ℂ)] B := by
  by_contra hn
  obtain ⟨n,g,hg,hg0,he⟩ := (ha.sub hb).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    (by simpa only [EventuallyEq,Pi.sub_apply,sub_eq_zero] using hn)
  have he' : (A - B) =ᶠ[𝓝 (0:ℂ)] (fun z => z^n * g z) := by
    simpa only [EventuallyEq,sub_zero,smul_eq_mul] using he
  let L := fun z => ((n:ℂ)*g z + z*deriv g z - 2*g z) *
    (z*deriv A z - 2*A z + (z*deriv B z - 2*B z))
  let R := fun z => g z * (4*(A z^2 + A z*B z + B z^2) + k*z^4)
  have heq : L =ᶠ[𝓝[≠] (0:ℂ)] R := by
    filter_upwards [hA,hB,he'.filter_mono nhdsWithin_le_nhds,
      he'.deriv.filter_mono nhdsWithin_le_nhds,
      ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hb.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hA' hB' hz hd hza hzb hzg hz0
    have hu : z * (deriv A z - deriv B z) =
        z^n * ((n:ℂ)*g z + z*deriv g z) := by
      rw [← deriv_sub hza.differentiableAt hzb.differentiableAt,hd,euler_pow g z n hzg.differentiableAt]
    have hz' : A z - B z = z^n * g z := hz
    apply mul_left_cancel₀ (pow_ne_zero n (show z ≠ 0 from hz0))
    dsimp only [L,R]
    rw [← mul_assoc, mul_sub, ← hu, mul_left_comm (z^n) 2, ← hz', ← mul_assoc, ← hz']
    linear_combination hA' - hB'
  have hL : AnalyticAt ℂ L 0 := by unfold L; fun_prop
  have hR : AnalyticAt ℂ R 0 := by unfold R; fun_prop
  have h : L 0 = R 0 := EventuallyEq.eq_of_nhds
    ((hL.frequently_eq_iff_eventually_eq hR).mp heq.frequently)
  dsimp only [L,R] at h
  rw [h0,h1] at h
  apply hg0
  have hn' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hzero : ((n:ℂ)+1)*g 0 = 0 := by linear_combination -h / 4
  exact (mul_eq_zero.mp hzero).resolve_left hn'

/-- The specialization for doubling by 2. -/
theorem cm_germ (A B : ℂ → ℂ) (ha : AnalyticAt ℂ A 0) (hb : AnalyticAt ℂ B 0)
    (h0 : A 0 = 1) (h1 : B 0 = 1)
    (hA : ∀ᶠ z in 𝓝[≠] (0:ℂ), (z * deriv A z - 2*A z)^2 = 4*A z^3 - 64*z^4*A z)
    (hB : ∀ᶠ z in 𝓝[≠] (0:ℂ), (z * deriv B z - 2*B z)^2 = 4*B z^3 - 64*z^4*B z) :
    A =ᶠ[𝓝 (0:ℂ)] B := by
  apply cm_germ_general (-64) A B ha hb h0 h1
  · simpa only [neg_mul, ← sub_eq_add_neg] using hA
  · simpa only [neg_mul, ← sub_eq_add_neg] using hB

end Paper20
