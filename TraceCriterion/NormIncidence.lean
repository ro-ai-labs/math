import TraceCriterion.RootFree

open Polynomial

namespace TraceCriterion.Results

/-- The norm polynomial of the normalized expression `a(X) + b(X)Y`. -/
noncomputable def conicNorm {K : Type*} [Field K] (c : Fin 5 → K) : K[X] :=
  Targets.conicA c ^ 2 - (X ^ 3 + C (7 : K)) * Targets.conicB c ^ 2

/-- The ordinate prescribed by a signed incidence. Its denominator is proved
nonzero at every root in the distinct-root chart. -/
noncomputable def signedOrdinate {K : Type*} [Field K] (a b : K[X]) (z : K) : K :=
  -a.eval z / b.eval z

/-- Adjoining a linear factor away from the roots preserves squarefreeness. -/
theorem squarefree_mul_X_sub_C_of_eval_ne_zero {K : Type*} [Field K] {f : K[X]}
    (hsq : Squarefree f) {r : K} (hr : f.eval r ≠ 0) :
    Squarefree ((X - C r) * f) := by
  have hl := irreducible_X_sub_C r
  exact squarefree_mul_iff.mpr
    ⟨hl.isRelPrime_iff_not_dvd.mpr (fun hd => hr (dvd_iff_isRoot.mp hd)), hl.squarefree, hsq⟩

/-- If both summands of the conic vanish at a norm root, the squared linear
factor divides the norm, which violates squarefreeness. -/
theorem squarefree_norm_root_b_ne_zero {K : Type*} [Field K] {a b g : K[X]}
    (hsq : Squarefree (a ^ 2 - g * b ^ 2)) {z : K} (hz : (a ^ 2 - g * b ^ 2).IsRoot z) :
    b.eval z ≠ 0 := by
  intro hb
  have ha : a.IsRoot z := by
    apply sq_eq_zero_iff.mp
    simpa only [IsRoot.def, eval_sub, eval_mul, eval_pow, hb, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero] using hz
  have hda : X - C z ∣ a := dvd_iff_isRoot.mpr ha
  have hdb : X - C z ∣ b := dvd_iff_isRoot.mpr hb
  have hd : (X - C z) * (X - C z) ∣ a ^ 2 - g * b ^ 2 := by
    apply dvd_sub
    · simpa only [pow_two] using mul_dvd_mul hda hda
    · exact dvd_mul_of_dvd_right (by simpa only [pow_two] using mul_dvd_mul hdb hdb) _
  exact (prime_X_sub_C z).not_isUnit (hsq (X - C z) hd)

/-- A root of the squarefree norm has the ordinate fixed by the signed
incidence, and that ordinate satisfies the curve equation. -/
theorem norm_root_signed_incidence {K : Type*} [Field K] {a b g : K[X]}
    (hsq : Squarefree (a ^ 2 - g * b ^ 2)) {z : K} (hz : (a ^ 2 - g * b ^ 2).IsRoot z) :
    b.eval z ≠ 0 ∧
      signedOrdinate a b z ^ 2 = g.eval z ∧
      a.eval z + b.eval z * signedOrdinate a b z = 0 := by
  have hb := squarefree_norm_root_b_ne_zero hsq hz
  have heval : a.eval z ^ 2 = g.eval z * b.eval z ^ 2 := by
    apply sub_eq_zero.mp
    simpa only [IsRoot.def, eval_sub, eval_mul, eval_pow] using hz
  refine ⟨hb, ?_, ?_⟩
  · rw [signedOrdinate, div_pow, neg_sq, div_eq_iff (pow_ne_zero _ hb)]
    exact heval
  · rw [signedOrdinate, ← mul_div_assoc, mul_comm (b.eval z), mul_div_cancel_right₀ _ hb, add_neg_cancel]

/-- Construct all six signed incidences using a prescribed enumeration of the
quintic roots. The denominator and distinctness conditions are conclusions. -/
theorem norm_incidences_of_roots {K : Type*} [Field K] (c : Fin 5 → K) (f : K[X])
    (x : Fin 5 → K) (hx : Function.Injective x) (hfactor : f = Targets.splitPoly x)
    (hsq : Squarefree f) (r y₀ : K) (hr : f.eval r ≠ 0) (hy₀ : y₀ ^ 2 = r ^ 3 + 7)
    (hanchor : (Targets.conicA c).eval r + (Targets.conicB c).eval r * y₀ = 0)
    (hnorm : conicNorm c = (X - C r) * f) :
    let xs : Fin 6 → K := Fin.cons r x
    let ys : Fin 6 → K :=
      Fin.cons y₀ (signedOrdinate (Targets.conicA c) (Targets.conicB c) ∘ x)
    Squarefree (conicNorm c) ∧ (∀ i, (Targets.conicB c).eval (xs i) ≠ 0) ∧
      Targets.conicB c ≠ 0 ∧ Function.Injective xs ∧ (∀ i, ys i ^ 2 = xs i ^ 3 + 7) ∧
      (∀ i, (Targets.conicA c).eval (xs i) + (Targets.conicB c).eval (xs i) * ys i = 0) := by
  have hN : Squarefree (conicNorm c) := hnorm ▸ squarefree_mul_X_sub_C_of_eval_ne_zero hsq hr
  have hxroot (i : Fin 5) : f.IsRoot (x i) := by
    apply dvd_iff_isRoot.mp
    rw [hfactor, Targets.splitPoly]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hNroot₀ : (conicNorm c).IsRoot r := by
    rw [hnorm]
    simp only [IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hNroot (i : Fin 5) : (conicNorm c).IsRoot (x i) := by
    rw [hnorm]
    simp only [IsRoot.def, eval_mul, (show f.eval (x i) = 0 from hxroot i), mul_zero]
  have hb₀ : (Targets.conicB c).eval r ≠ 0 := squarefree_norm_root_b_ne_zero hN hNroot₀
  have hsign (i : Fin 5) := norm_root_signed_incidence hN (hNroot i)
  have hrange : r ∉ Set.range x := by
    rintro ⟨i, hi⟩
    exact hr (hi ▸ hxroot i)
  refine ⟨hN, ?_, fun hb => hb₀ (by simp [hb]), Fin.cons_injective_of_injective hrange hx, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hb₀
    · exact (hsign j).1
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hy₀
    · simpa only [Fin.cons_succ, Function.comp_apply, eval_add, eval_pow, eval_X, eval_C] using
        (hsign j).2.1
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hanchor
    · exact (hsign j).2.2

/-- A monic split squarefree quintic and the signed anchor produce the six
distinct incidences of the normalized expression. -/
theorem norm_residual_incidences {K : Type*} [Field K] (c : Fin 5 → K) (f : K[X])
    (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f) (hdeg : f.natDegree = 5)
    (r y₀ : K) (hr : f.eval r ≠ 0) (hy₀ : y₀ ^ 2 = r ^ 3 + 7)
    (hanchor : (Targets.conicA c).eval r + (Targets.conicB c).eval r * y₀ = 0)
    (hnorm : conicNorm c = (X - C r) * f) :
    ∃ x : Fin 5 → K, f = Targets.splitPoly x ∧
      let xs : Fin 6 → K := Fin.cons r x
      let ys : Fin 6 → K :=
        Fin.cons y₀ (signedOrdinate (Targets.conicA c) (Targets.conicB c) ∘ x)
      Squarefree (conicNorm c) ∧ (∀ i, (Targets.conicB c).eval (xs i) ≠ 0) ∧
        Targets.conicB c ≠ 0 ∧ Function.Injective xs ∧ (∀ i, ys i ^ 2 = xs i ^ 3 + 7) ∧
        (∀ i, (Targets.conicA c).eval (xs i) + (Targets.conicB c).eval (xs i) * ys i = 0) := by
  obtain ⟨x, hx, hfactor, _⟩ := monic_split_squarefree_root_enumeration hm hs hsq hdeg
  exact ⟨x, hfactor, norm_incidences_of_roots c f x hx hfactor hsq r y₀ hr hy₀ hanchor hnorm⟩

end TraceCriterion.Results
