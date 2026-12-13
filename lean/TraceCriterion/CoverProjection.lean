import TraceCriterion.ScaleCovers
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.Separable

/-! Quadratic abscissa projections of the actual function fields. -/
namespace TraceCriterion.CoverProjection

open Polynomial

variable {K : Type*} [Field K]

noncomputable def radicand (b c : K) : RatFunc K :=
  ScaleCovers.sextic (RatFunc.C c) (RatFunc.C b) RatFunc.X

noncomputable abbrev Source (b c : K) := QuadraticAlgebra (RatFunc K) (radicand b c) 0

/-- A nonconstant squarefree polynomial remains a nonsquare in the rational function field. -/
theorem squarefree_nonsquare {f : K[X]} (hf : Squarefree f) (hn : f.natDegree ≠ 0) (r : RatFunc K) :
    r^2 ≠ algebraMap K[X] (RatFunc K) f := by
  intro eq
  have hi : IsIntegral K[X] (r^2) := eq ▸ isIntegral_algebraMap
  obtain ⟨g,hg⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0<2) hi
  rw [← hg, ← map_pow] at eq
  have he := (IsFractionRing.injective K[X] (RatFunc K)) eq
  have unit : IsUnit g := hf g (by rw [← he,sq])
  exact hn (he ▸ natDegree_eq_zero_of_isUnit (unit.pow 2))

private noncomputable def cubic (b : K) : K[X] := X^3+C b

private theorem cubic_degree (b : K) : (cubic b).natDegree=3 := by simp [cubic]

theorem source_polynomial_separable {b c : K} (hb : b≠0) (hc : c≠0) (hc1 : c≠1)
    (h3 : (3:K)≠0) : ((cubic b*cubic (b/c))*C c).Separable := by
  have sep (d : K) (hd : d≠0) : (cubic d).Separable := by
    simpa [cubic] using (separable_X_pow_sub_C (-d) (n:=3) h3 (neg_ne_zero.mpr hd))
  have hd : b-b/c ≠ 0 := by
    intro he
    have hh := (eq_div_iff hc).mp (sub_eq_zero.mp he)
    exact hc1 (mul_left_cancel₀ hb (by simpa using hh : b*c=b*1))
  have cp : IsCoprime (cubic b) (cubic (b/c)) := by
    refine ⟨C (b-b/c)⁻¹,-C (b-b/c)⁻¹,?_⟩
    calc
      _ = C (b-b/c)⁻¹ * C (b-b/c) := by simp only [cubic,map_sub]; ring
      _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hd,map_one]
  exact ((sep b hb).mul (sep (b/c) (div_ne_zero hb hc)) cp).mul_unit (hc.isUnit.map C)

theorem radicand_nonsquare {b c : K} (hb : b≠0) (hc : c≠0) (hc1 : c≠1)
    (h3 : (3:K)≠0) (r : RatFunc K) : r^2 ≠ radicand b c := by
  let f := (cubic b*cubic (b/c))*C c
  have nz (d : K) : cubic d ≠ 0 := by
    intro h; have hd := cubic_degree d; rw [h] at hd; simp at hd
  have deg : f.natDegree ≠ 0 := by
    simp [f,natDegree_mul_C hc,natDegree_mul (nz _) (nz _),cubic_degree]
  have e : algebraMap K[X] (RatFunc K) f = radicand b c := by
    have hc' : (RatFunc.C c:RatFunc K) ≠ 0 := (_root_.map_ne_zero RatFunc.C).mpr hc
    simp only [f,cubic,map_mul,map_add,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,
      map_div₀,radicand,ScaleCovers.sextic]
    field_simp [hc']
    ring
  exact e ▸ squarefree_nonsquare (source_polynomial_separable hb hc hc1 h3).squarefree deg r

/-- This witness gives the quadratic algebra its field structure. -/
theorem field_condition {b c : K} (hb : b≠0) (hc : c≠0) (hc1 : c≠1) (h3 : (3:K)≠0) :
    Fact (∀ r : RatFunc K, r^2 ≠ radicand b c + 0*r) :=
  ⟨fun r => by simpa only [zero_mul,add_zero] using radicand_nonsquare hb hc hc1 h3 r⟩

theorem projection_degree (b c : K) : Module.finrank (RatFunc K) (Source b c) = 2 :=
  QuadraticAlgebra.finrank_eq_two _ _

theorem y_square (b c : K) : (QuadraticAlgebra.omega : Source b c)^2 =
    algebraMap (RatFunc K) (Source b c) (radicand b c) := by
  ext <;> simp [pow_succ,QuadraticAlgebra.omega]

theorem base_ne_y (b c : K) (a : RatFunc K) :
    algebraMap (RatFunc K) (Source b c) a ≠ QuadraticAlgebra.omega := by
  intro h; exact (zero_ne_one : (0:RatFunc K) ≠ 1) (congrArg QuadraticAlgebra.im h)

end TraceCriterion.CoverProjection
