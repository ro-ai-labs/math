import TraceCriterion.Descent
import TraceCriterion.RootFree

open Polynomial

namespace TraceCriterion.Results

/-- The five roots of a quintic that passes the trace test, together with a supplied rational
sixth point, give distinct rational incidences. Any normalized conic through these
incidences over a field extension has coefficients in the prime field. -/
theorem quintic_conic_coefficients_descend
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (f H : (ZMod p)[X]) (hm : f.Monic) (hdeg : f.natDegree = 5) (hdvd : f ∣ H)
    (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0)
    (htrace : Algebra.trace (ZMod p) (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p))
    (x₀ y₀ : ZMod p) (hanchor : y₀ ^ 2 = x₀ ^ 3 + 7)
    (hy₀ : y₀ ≠ 0) (hx₀ : ¬ f.IsRoot x₀) :
    let ι := algebraMap (ZMod p) K
    ∃ x : Fin 5 → ZMod p,
      let x₆ : Fin 6 → K := ι ∘ Fin.cons x₀ x
      f = Targets.splitPoly x ∧ Function.Injective x₆ ∧
      (∃ v : Fin 5 → ZMod p, ∀ i, v i ^ 2 = x i ^ 3 + 7) ∧
      ∀ y : Fin 5 → K, (∀ i, y i ^ 2 = (ι (x i)) ^ 3 + 7) →
        let y₆ : Fin 6 → K := Fin.cons (ι y₀) y
        (∀ i, y₆ i ≠ 0 ∧ y₆ i ∈ Set.range ι) ∧
        ∀ c : Fin 5 → K,
          (∀ i, (Targets.conicA c).eval (x₆ i) +
            (Targets.conicB c).eval (x₆ i) * y₆ i = 0) →
          ∃ d : Fin 5 → ZMod p, ∀ j, ι (d j) = c j := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let ι := algebraMap (ZMod p) K
  have hι : Function.Injective ι := ι.injective
  have hs : f.Splits := hHs.of_dvd hHsq.ne_zero hdvd
  have hsq : Squarefree f := hHsq.squarefree_of_dvd hdvd
  obtain ⟨x, hx, hfactor, hroot⟩ :=
    monic_split_squarefree_root_enumeration hm hs hsq hdeg
  have hroots (i : Fin 5) : f.IsRoot (x i) := (hroot (x i)).mpr ⟨i, rfl⟩
  have hlift := (quintic_cubic_quotient_character_criterion
    p hp hp5 f H hm hdeg hdvd hHs hHsq hHnz).mp htrace
  choose v hv using fun i => hlift (x i) (hroots i)
  let x₆ : Fin 6 → K := ι ∘ Fin.cons x₀ x
  have hxAnchor : x₀ ∉ Set.range x := fun h => hx₀ ((hroot x₀).mpr h)
  have hx₆ : Function.Injective x₆ :=
    hι.comp (Fin.cons_injective_of_injective hxAnchor hx)
  refine ⟨x, hfactor, hx₆, ⟨v, hv⟩, ?_⟩
  intro y hy
  let y₆ : Fin 6 → K := Fin.cons (ι y₀) y
  have hmap (z : ZMod p) : ι (z ^ 3 + 7) = (ι z) ^ 3 + 7 := by
    simp only [map_add, map_pow, map_ofNat]
  have hyRat (i : Fin 5) : y i ∈ Set.range ι := by
    apply sqrt_mem_primeField (v i)
    rw [← map_pow, hv i, hmap]
    exact hy i
  have hyNe (i : Fin 5) : y i ≠ 0 := by
    intro hi
    have hHi : H.IsRoot (x i) :=
      dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (hroots i)).trans hdvd)
    have hz : ι (x i ^ 3 + 7) = 0 := by
      rw [hmap, ← hy i, hi, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact hHnz _ hHi (hι (hz.trans (map_zero ι).symm))
  have hy₆ (i : Fin 6) : y₆ i ≠ 0 ∧ y₆ i ∈ Set.range ι := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change ι y₀ ≠ 0 ∧ ι y₀ ∈ Set.range ι
      refine ⟨fun h => hy₀ (hι (h.trans (map_zero ι).symm)), ⟨y₀, rfl⟩⟩
    · simpa only [y₆, Fin.cons_succ] using And.intro (hyNe j) (hyRat j)
  have hcurve (i : Fin 6) : y₆ i ^ 2 = x₆ i ^ 3 + 7 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (ι y₀) ^ 2 = (ι x₀) ^ 3 + 7
      rw [← map_pow, hanchor, hmap]
    · simpa only [x₆, y₆, Function.comp_apply, Fin.cons_succ] using hy j
  have hxRat (i : Fin 6) : x₆ i ∈ Set.range ι := by
    change ι ((Fin.cons x₀ x : Fin 6 → ZMod p) i) ∈ Set.range ι
    exact Set.mem_range_self _
  refine ⟨hy₆, ?_⟩
  intro c hc
  exact six_point_frobenius_descent x₆ y₆ hx₆ hxRat (fun i => (hy₆ i).2) hcurve c hc

end TraceCriterion.Results
