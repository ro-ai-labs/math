import TraceCriterion.RootFree

open Polynomial

namespace TraceCriterion.Results

/-- In the split quotient algebra, the maximal character sum characterizes
the unit value of the character power. -/
theorem quotient_character_trace_eq_card_iff_pow_eq_one
    (p r : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hr : 0 < r) (hrp : r < p)
    (f g : (ZMod p)[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f)
    (hdeg : f.natDegree = r) (hg : ∀ a : ZMod p, f.IsRoot a → g.eval a ≠ 0) :
    Algebra.trace (ZMod p) (AdjoinRoot f) (AdjoinRoot.mk f g ^ ((p - 1) / 2)) =
      (r : ZMod p) ↔ AdjoinRoot.mk f g ^ ((p - 1) / 2) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx, hfactor, hroot⟩ := monic_split_squarefree_root_enumeration hm hs hsq hdeg
  subst f
  have hvalues (i : Fin r) : g.eval (x i) ≠ 0 := hg _ ((hroot (x i)).mpr ⟨i, rfl⟩)
  let e := splitEvalEquiv x hx
  constructor
  · intro ht
    have hsquares := (quotient_character_criterion_half p r hp hodd hr hrp x hx g hvalues).mp ht
    apply e.injective
    rw [map_pow, map_one]
    funext i
    change e (AdjoinRoot.mk (Targets.splitPoly x) g) i ^ ((p - 1) / 2) = 1
    rw [show e (AdjoinRoot.mk (Targets.splitPoly x) g) i = g.eval (x i) from
      splitEvalEquiv_mk x hx g i, ← odd_half p hodd]
    obtain ⟨y, hy⟩ := hsquares i
    exact (ZMod.euler_criterion p (hvalues i)).mp ((isSquare_iff_exists_sq _).mpr ⟨y, hy.symm⟩)
  · intro h
    rw [h, ← map_one (AdjoinRoot.mk (Targets.splitPoly x)),
      split_quotient_trace (ZMod p) r hr x hx]
    simp

/-- For a positive-degree monic modulus, the unit class has remainder `1`. -/
theorem adjoinRoot_mk_eq_one_iff_remainder_eq_one {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : 0 < f.natDegree) (g : F[X]) :
    AdjoinRoot.mk f g = 1 ↔ g %ₘ f = 1 := by
  have hone : (1 : F[X]) %ₘ f = 1 := by
    apply (modByMonic_eq_self_iff hm).mpr
    rw [degree_one, degree_eq_natDegree hm.ne_zero]
    exact_mod_cast hdeg
  rw [← map_one (AdjoinRoot.mk f)]
  constructor
  · intro h
    simpa only [AdjoinRoot.modByMonicHom_mk, hone] using congrArg (AdjoinRoot.modByMonicHom hm) h
  · intro h
    have hleft := AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk f g)
    rw [AdjoinRoot.modByMonicHom_mk, h] at hleft
    exact hleft.symm

/-- A remainder modulo a monic quintic is one exactly when its five
coefficients have the values exhibited below. -/
theorem quintic_remainder_eq_one_iff_coeffs {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : f.natDegree = 5) (g : F[X]) :
    let v := g %ₘ f
    v = 1 ↔ v.coeff 0 = 1 ∧ v.coeff 1 = 0 ∧ v.coeff 2 = 0 ∧ v.coeff 3 = 0 ∧ v.coeff 4 = 0 := by
  dsimp only
  constructor
  · intro h
    simp [h, coeff_one]
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have hf : f ≠ 1 := by
      intro h
      rw [h, natDegree_one] at hdeg
      omega
    have hv := natDegree_modByMonic_lt g hm hf
    rw [hdeg] at hv
    ext n
    rcases Nat.lt_or_ge n 5 with hn | hn
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3, h4, coeff_one]
    · rw [coeff_eq_zero_of_natDegree_lt (hv.trans_le hn), coeff_one, ite_eq_right (by omega)]

/-- The degree-five specialization for the cubic `X³ + 7`. -/
theorem quintic_cubic_trace_eq_five_iff_pow_eq_one
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    (f : (ZMod p)[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f)
    (hdeg : f.natDegree = 5) (hnz : ∀ a : ZMod p, f.IsRoot a → a ^ 3 + 7 ≠ 0) :
    let V := AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)
    Algebra.trace (ZMod p) (AdjoinRoot f) V = (5 : ZMod p) ↔ V = 1 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  simpa only [Nat.cast_ofNat, eval_add, eval_pow, eval_X, eval_C] using
    quotient_character_trace_eq_card_iff_pow_eq_one p 5 hp hodd (by omega) hp5
      f (X ^ 3 + C (7 : ZMod p)) hm hs hsq hdeg
      (fun a ha => by simpa only [eval_add, eval_pow, eval_X, eval_C] using hnz a ha)

theorem quintic_cubic_trace_eq_five_iff_remainder_eq_one
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    (f : (ZMod p)[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f)
    (hdeg : f.natDegree = 5) (hnz : ∀ a : ZMod p, f.IsRoot a → a ^ 3 + 7 ≠ 0) :
    Algebra.trace (ZMod p) (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p) ↔
      ((X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) %ₘ f = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  refine (quintic_cubic_trace_eq_five_iff_pow_eq_one p hp hp5 f hm hs hsq hdeg hnz).trans ?_
  rw [← map_pow (AdjoinRoot.mk f)]
  exact adjoinRoot_mk_eq_one_iff_remainder_eq_one hm (by omega) _

theorem quintic_cubic_trace_eq_five_iff_remainder_coeffs
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    (f : (ZMod p)[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f)
    (hdeg : f.natDegree = 5) (hnz : ∀ a : ZMod p, f.IsRoot a → a ^ 3 + 7 ≠ 0) :
    let v := ((X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) %ₘ f
    Algebra.trace (ZMod p) (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p) ↔
      v.coeff 0 = 1 ∧ v.coeff 1 = 0 ∧ v.coeff 2 = 0 ∧ v.coeff 3 = 0 ∧ v.coeff 4 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  exact (quintic_cubic_trace_eq_five_iff_remainder_eq_one p hp hp5 f hm hs hsq hdeg hnz).trans
    (quintic_remainder_eq_one_iff_coeffs hm hdeg _)

end TraceCriterion.Results
