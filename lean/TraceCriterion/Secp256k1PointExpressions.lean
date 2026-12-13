import TraceCriterion.Secp256k1PointDivision

/-! Fixed formulas in one point, without branching or coordinate-dependent scalars. -/
namespace TraceCriterion.Secp256k1

/-- Closure of the variable and all constant points under addition and fixed
additive endomorphisms. Negation and multiplication by a fixed scalar
are examples of such endomorphisms. -/
inductive FixedPointFormula : (curve.Point → curve.Point) → Prop
  | input : FixedPointFormula id
  | const (B : curve.Point) : FixedPointFormula (fun _ => B)
  | add {f g} : FixedPointFormula f → FixedPointFormula g →
      FixedPointFormula (fun P => f P + g P)
  | map (L : curve.Point →+ curve.Point) {f} : FixedPointFormula f →
      FixedPointFormula (fun P => L (f P))

private theorem fixed_formula_linear_part {f} (hf : FixedPointFormula f) :
    ∃ L : curve.Point →+ curve.Point, ∀ P, f P = L P + f 0 := by
  induction hf with
  | input => exact ⟨AddMonoidHom.id _, by simp⟩
  | const B => exact ⟨0, by simp⟩
  | @add f g _ _ ihf ihg =>
    obtain ⟨L,hL⟩ := ihf
    obtain ⟨M,hM⟩ := ihg
    refine ⟨L+M, fun P => ?_⟩
    change f P + g P = (L P + M P) + (f 0 + g 0)
    calc
      _ = (L P + f 0) + (M P + g 0) := congrArg₂ (·+·) (hL P) (hM P)
      _ = _ := by abel
  | map L _ ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨L.comp M, fun P => ?_⟩
    simpa only [map_add, AddMonoidHom.comp_apply] using congrArg L (hM P)

/-- The fixed formulas are exactly the affine scalar maps on rational points. -/
theorem fixed_point_formula_iff (f : curve.Point → curve.Point) :
    FixedPointFormula f ↔ ∃ a : Fin n, ∀ P, f P = a.val • P + f 0 := by
  constructor
  · intro hf
    obtain ⟨L,hL⟩ := fixed_formula_linear_part hf
    obtain ⟨a,ha⟩ := generator_coefficients_bijective.surjective (L generator)
    change a.val • generator = L generator at ha
    refine ⟨a, fun P => ?_⟩
    obtain ⟨k,rfl⟩ := generator_coefficients_bijective.surjective P
    change f (k.val • generator) = a.val • (k.val • generator) + f 0
    exact (hL _).trans (by rw [map_nsmul, ← ha, smul_comm k.val a.val])
  · rintro ⟨a,h⟩
    have form := (FixedPointFormula.map (nsmulAddMonoidHom a.val) FixedPointFormula.input).add
      (FixedPointFormula.const (f 0))
    exact (funext h) ▸ form

private theorem quadratic_agreement_bound {K : Type*} [Field K] (a b : K) (s : Finset K)
    (agrees : ∀ t ∈ s, t^2 = a*t+b) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp h
  have pair_sum {u v : K} (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) : u+v = a := by
    have zero : (u-v)*(u+v-a) = 0 := by linear_combination agrees u hu - agrees v hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hne))
  exact hyz (add_left_cancel ((pair_sum hx hy hxy).trans (pair_sum hx hz hxz).symm))

/-- A fixed point formula agrees with squaring the coefficient on at most
two scalar residues. -/
theorem fixed_formula_square_agreement {f} (hf : FixedPointFormula f) (s : Finset (ZMod n))
    (agrees : ∀ k ∈ s, f (k.val • generator) = (k.val^2) • generator) : s.card ≤ 2 := by
  let : Fact n.Prime := ⟨order_prime⟩
  obtain ⟨a,ha⟩ := (fixed_point_formula_iff f).mp hf
  obtain ⟨b,hb⟩ := generator_coefficients_bijective.surjective (f 0)
  change b.val • generator = f 0 at hb
  apply quadratic_agreement_bound (a.val : ZMod n) (b.val : ZMod n) s
  intro k hk
  have pts : (k.val^2) • generator = (a.val*k.val+b.val) • generator := by
    calc
      _ = f (k.val • generator) := (agrees k hk).symm
      _ = _ := by rw [ha (k.val • generator), ← hb, smul_smul, add_nsmul]
  have modEq := nsmul_eq_nsmul_iff_modEq.mp pts
  rw [generator_order] at modEq
  have eq := (ZMod.natCast_eq_natCast_iff _ _ n).mpr modEq
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using eq

/-- The identity formula attains the upper bound at scalar residues zero and one. -/
theorem fixed_formula_square_agreement_sharp :
    ∃ (f : curve.Point → curve.Point) (s : Finset (ZMod n)), FixedPointFormula f ∧
      s.card = 2 ∧ ∀ k ∈ s, f (k.val • generator) = (k.val^2) • generator := by
  refine ⟨id, {0,1}, .input, by simp [show (0 : ZMod n) ≠ 1 by decide], ?_⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · simp
  · obtain rfl := Finset.mem_singleton.mp hk
    change (1 : ZMod n).val • generator = ((1 : ZMod n).val^2) • generator
    exact congrArg (fun m : ℕ => m • generator) (by decide)

/-- Even when a point may use any one of a fixed family of r formulas,
their combined agreement with scalar squaring contains at most 2r residues. -/
theorem finite_formula_square_agreement {ι : Type*} (choices : Finset ι)
    (f : ι → curve.Point → curve.Point) (built : ∀ i ∈ choices, FixedPointFormula (f i))
    (s : Finset (ZMod n)) (covered : ∀ k ∈ s, ∃ i ∈ choices,
      f i (k.val • generator) = (k.val^2) • generator) : s.card ≤ choices.card * 2 := by
  classical
  let hits (i : ι) := s.filter (fun k => f i (k.val • generator) = (k.val^2) • generator)
  have subset : s ⊆ choices.biUnion hits := by
    intro k hk
    obtain ⟨i,hi,he⟩ := covered k hk
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hk,he⟩⟩
  have bound (i : ι) (hi : i ∈ choices) : (hits i).card ≤ 2 :=
    fixed_formula_square_agreement (built i hi) _ (fun _ hk => (Finset.mem_filter.mp hk).2)
  calc
    s.card ≤ (choices.biUnion hits).card := Finset.card_le_card subset
    _ ≤ ∑ i ∈ choices, (hits i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ choices, 2 := Finset.sum_le_sum bound
    _ = _ := by simp

end TraceCriterion.Secp256k1
