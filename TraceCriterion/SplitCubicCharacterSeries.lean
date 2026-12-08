import TraceCriterion.ExplicitFiberExtensions
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Extension

/-! Quadratic character sums over monic polynomials for a split cubic. -/
namespace TraceCriterion.SplitCubicCharacterSeries

open Finset Polynomial
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

abbrev Monics (K : Type*) [Field K] (n : ℕ) :=
  {g : K[X] // g.Monic ∧ g.natDegree = n}

private noncomputable def coefficients (K : Type*) [Field K] (n : ℕ) :
    Monics K n ≃ (Fin n → K) :=
  (monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv

noncomputable instance (n : ℕ) : Fintype (Monics K n) :=
  Fintype.ofEquiv _ (coefficients K n).symm

omit [DecidableEq K] in
private theorem card_monics (n : ℕ) : Fintype.card (Monics K n) = (Fintype.card K)^n := by
  rw [Fintype.card_congr (coefficients K n)]
  simp

/-- The factor (-1)^n orients the product as the resultant of g with
(X-a)(X-b)(X-c), with the monic polynomial g in the first slot. -/
noncomputable def weight (a b c : K) (n : ℕ) (g : K[X]) : ℤ :=
  quadraticChar K ((-1:K)^n * g.eval a * g.eval b * g.eval c)

/-- The signed evaluation weight is multiplicative when degrees are added. -/
theorem weight_mul (a b c : K) (m n : ℕ) (g h : K[X]) :
    weight a b c (m+n) (g*h) = weight a b c m g * weight a b c n h := by
  unfold weight
  rw [←map_mul]
  congr 1
  simp only [pow_add,eval_mul]
  ring

noncomputable def coefficient (a b c : K) (n : ℕ) : ℤ :=
  ∑ g : Monics K n, weight a b c n g.val

omit [Fintype K] [DecidableEq K] in
private noncomputable def step {n : ℕ} (a : K) (u : K × Monics K n) : Monics K (n+1) := by
  let h := (X-C a)*u.2.val
  have hm : h.Monic := (monic_X_sub_C a).mul u.2.property.1
  have hd : h.natDegree = n+1 := by
    rw [natDegree_mul (X_sub_C_ne_zero a) u.2.property.1.ne_zero,natDegree_X_sub_C,u.2.property.2,add_comm]
  have lt : (C u.1).degree < h.degree := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact degree_C_le.trans_lt (by exact_mod_cast Nat.zero_lt_succ n)
  exact ⟨h+C u.1, hm.add_of_left lt, natDegree_add_C.trans hd⟩

omit [DecidableEq K] in
private theorem sum_step (n : ℕ) (a : K) (f : K[X] → ℤ) :
    (∑ g : Monics K (n+1), f g.val) = ∑ u : K, ∑ h : Monics K n, f ((X-C a)*h.val+C u) := by
  have inj : Function.Injective (step (n:=n) a) := by
    rintro ⟨u,h⟩ ⟨v,k⟩ e
    have eq : (X-C a)*h.val+C u = (X-C a)*k.val+C v := congrArg Subtype.val e
    have uv := congrArg (Polynomial.eval a) eq
    simp at uv
    subst v
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (X_sub_C_ne_zero a) (add_right_cancel eq)))
  have size : Fintype.card (K × Monics K n) = Fintype.card (Monics K (n+1)) := by
    rw [Fintype.card_prod,card_monics,card_monics,pow_succ']
  let e := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,size⟩)
  rw [←Equiv.sum_comp e (fun g : Monics K (n+1) => f g.val),Fintype.sum_prod_type]
  rfl

omit [DecidableEq K] in
private theorem sum_zero_degree (f : K[X] → ℤ) :
    (∑ g : Monics K 0, f g.val) = f 1 := by
  have one (g : Monics K 0) : g.val = 1 := g.property.1.natDegree_eq_zero.mp g.property.2
  simp_rw [one]
  simp [card_monics]

theorem constant_coefficient (a b c : K) : coefficient a b c 0 = 1 := by
  rw [coefficient,sum_zero_degree]
  simp [weight]

theorem linear_coefficient (a b c : K) :
    coefficient a b c 1 = ∑ x : K, quadraticChar K ((x-a)*(x-b)*(x-c)) := by
  rw [coefficient,sum_step 0 0]
  have inner (u : K) := sum_zero_degree (fun h => weight a b c 1 ((X-C 0)*h+C u))
  simp_rw [inner]
  rw [←Equiv.sum_comp (Equiv.neg K) (fun x : K => quadraticChar K ((x-a)*(x-b)*(x-c)))]
  apply sum_congr rfl
  intro u _
  simp only [weight,pow_one,map_zero,sub_zero,mul_one,eval_add,eval_X,eval_C,Equiv.neg_apply]
  congr 1
  ring

/-- For degree at least three, the evaluation at c has a free coordinate
after fixing the evaluations at a and b. Its character sum vanishes. -/
theorem higher_coefficient (hchar : ringChar K ≠ 2) {a b c : K} (hca : c ≠ a) (hcb : c ≠ b)
    (n : ℕ) : coefficient a b c (n+3) = 0 := by
  rw [coefficient,sum_step (n+2) a]
  apply sum_eq_zero
  intro u _
  rw [sum_step (n+1) b (fun h => weight a b c (n+3) ((X-C a)*h+C u))]
  apply sum_eq_zero
  intro v _
  rw [sum_step n c (fun h => weight a b c (n+3) ((X-C a)*((X-C b)*h+C v)+C u)),sum_comm]
  apply sum_eq_zero
  intro g _
  let M := (c-a)*(c-b)
  let N := (c-a)*v+u
  have hn : M ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hcb)
  let e := (Equiv.mulLeft₀ M hn).trans (Equiv.addRight N)
  have chars := e.sum_comp (quadraticChar K)
  change (∑ w : K, quadraticChar K (M*w+N)) = _ at chars
  rw [quadraticChar_sum_zero hchar] at chars
  have term (w : K) : weight a b c (n+3)
      ((X-C a)*((X-C b)*((X-C c)*g.val+C w)+C v)+C u) =
      quadraticChar K ((-1:K)^(n+3)*u*((b-a)*v+u)) * quadraticChar K (M*w+N) := by
    rw [←map_mul]
    unfold weight
    congr 1
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,zero_add]
    dsimp [M,N]; ring
  simp_rw [term,←mul_sum,chars,mul_zero]

private theorem two_linear (hchar : ringChar K ≠ 2) (d : K) :
    (∑ v : K, quadraticChar K (v*(v+d))) = (if d=0 then (Fintype.card K:ℤ)-1 else -1) := by
  by_cases hd : d=0
  · subst d
    have term (v : K) : quadraticChar K (v*(v+0)) = 1-(if v=0 then 1 else 0) := by
      by_cases hv : v=0
      · simp [hv]
      · simp only [add_zero,←sq,quadraticChar_sq_one' hv,ite_eq_right hv,sub_zero]
    simp_rw [term]
    simp [sum_sub_distrib]
  · let e := ((Equiv.inv K).trans (Equiv.mulLeft₀ d hd)).trans (Equiv.addRight 1)
    have term (v : K) : quadraticChar K (v*(v+d)) =
        quadraticChar K (e v) - (if v=0 then 1 else 0) := by
      change _ = quadraticChar K (d*v⁻¹+1) - _
      by_cases hv : v=0
      · simp [hv]
      · rw [ite_eq_right hv,sub_zero,show v*(v+d) = v^2*(d*v⁻¹+1) by field_simp; ring,
          map_mul,quadraticChar_sq_one' hv,one_mul]
    simp_rw [term]
    rw [sum_sub_distrib,Equiv.sum_comp e,quadraticChar_sum_zero hchar]
    simp [hd]

private theorem triple_sum (hchar : ringChar K ≠ 2) :
    (∑ u : K, ∑ v : K, quadraticChar K (-(u*v*(1+u+v)))) = Fintype.card K := by
  have term (u v : K) : quadraticChar K (-(u*v*(1+u+v))) =
      quadraticChar K (-u) * quadraticChar K (v*(v+(1+u))) := by
    rw [←map_mul]; congr 1; ring
  simp_rw [term,←mul_sum,two_linear hchar]
  have row (u : K) : quadraticChar K (-u) * (if 1+u=0 then (Fintype.card K:ℤ)-1 else -1) =
      (if u= -1 then (Fintype.card K:ℤ) else 0) - quadraticChar K (-u) := by
    by_cases h : u= -1
    · simp [h]
    · have h' : (1:K)+u ≠ 0 := by intro e; exact h (by linear_combination e)
      simp [h,h']
  simp_rw [row]
  have perm : (∑ x : K, quadraticChar K (-x)) = ∑ x : K, quadraticChar K x :=
    Equiv.sum_comp (Equiv.neg K) (quadraticChar K)
  rw [sum_sub_distrib,perm,quadraticChar_sum_zero hchar]
  simp

/-- After an invertible affine change of the two lower coefficients, the
quadratic coefficient is the three-character sum with value q. -/
theorem quadratic_coefficient (hchar : ringChar K ≠ 2) {a b c : K}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : coefficient a b c 2 = Fintype.card K := by
  let m := (a-b)*(c-a)
  have hm : m ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hca)
  have hb : c-b ≠ 0 := sub_ne_zero.mpr hcb
  let G (u v : K) : K[X] := (X-C a)*((X-C b)+C v)+C u
  have inner (u : K) :
      (∑ g : Monics K 1, weight a b c 2 ((X-C a)*g.val+C u)) =
        ∑ v : K, weight a b c 2 (G u v) := by
    rw [sum_step 0 b (fun h => weight a b c 2 ((X-C a)*h+C u))]
    apply sum_congr rfl
    intro v _
    rw [sum_zero_degree (fun h => weight a b c 2 ((X-C a)*((X-C b)*h+C v)+C u))]
    simp [G]
  rw [coefficient,sum_step 1 a]
  simp_rw [inner]
  rw [←Equiv.sum_comp (Equiv.mulLeft₀ m hm) (fun u : K => ∑ v : K, weight a b c 2 (G u v))]
  change (∑ u : K, ∑ v : K, weight a b c 2 (G (m*u) v)) = _
  rw [←triple_sum (K:=K) hchar]
  apply sum_congr rfl
  intro u _
  let e := (Equiv.mulLeft₀ (c-b) hb).trans (Equiv.addRight ((c-a)*u))
  rw [←e.sum_comp (fun v => weight a b c 2 (G (m*u) v))]
  apply sum_congr rfl
  intro v _
  let S := (a-b)*(c-a)*(c-b)
  have hs : S ≠ 0 := mul_ne_zero hm hb
  have poly : (-1:K)^2 * (G (m*u) (e v)).eval a * (G (m*u) (e v)).eval b *
      (G (m*u) (e v)).eval c = S^2 * (-(u*v*(1+u+v))) := by
    change (-1:K)^2 * (G (m*u) ((c-b)*v+(c-a)*u)).eval a *
      (G (m*u) ((c-b)*v+(c-a)*u)).eval b * (G (m*u) ((c-b)*v+(c-a)*u)).eval c = _
    simp only [G,eval_add,eval_mul,eval_sub,eval_X,eval_C,m,S]
    ring
  rw [weight,poly,map_mul,quadraticChar_sq_one' hs,one_mul]

/-- The generating series of the quadratic character over all monic polynomials. -/
noncomputable def characterSeries (a b c : K) : PowerSeries ℤ :=
  PowerSeries.mk (coefficient a b c)

theorem characterSeries_eq (hchar : ringChar K ≠ 2) {a b c : K}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    characterSeries a b c = WeilTraceReconstruction.ellipticNumerator (Fintype.card K)
      (-(∑ x : K, quadraticChar K ((x-a)*(x-b)*(x-c)))) := by
  ext n
  simp only [characterSeries, PowerSeries.coeff_mk,WeilTraceReconstruction.ellipticNumerator,
    map_add,map_sub,PowerSeries.coeff_C_mul]
  rcases n with _ | _ | _ | n
  · simp [constant_coefficient, PowerSeries.coeff_one,PowerSeries.coeff_X,PowerSeries.coeff_X_pow]
  · simp [linear_coefficient, PowerSeries.coeff_one,PowerSeries.coeff_X,PowerSeries.coeff_X_pow]
  · simp [quadratic_coefficient hchar hab hca hcb,PowerSeries.coeff_one,PowerSeries.coeff_X,PowerSeries.coeff_X_pow]
  · simp [higher_coefficient hchar hca hcb n,PowerSeries.coeff_one,PowerSeries.coeff_X,PowerSeries.coeff_X_pow]

section Norm
variable (L : Type*) [Field L] [Fintype L] [DecidableEq L] [Algebra K L]

/-- Pulling the quadratic character back by the norm gives the quadratic
character of the extension, including at the zero element. -/
theorem character_norm (hchar : ringChar K ≠ 2) (z : L) :
    quadraticChar K (Algebra.norm K z) = quadraticChar L z := by
  by_cases hz : z=0
  · simp [hz]
  let N := Algebra.norm K (S:=L)
  have squares {v : L} (hv : v ≠ 0) (hs : IsSquare v) : quadraticChar K (N v) = 1 :=
    (quadraticChar_one_iff_isSquare (Algebra.norm_ne_zero_iff.mpr hv)).mpr (hs.map N)
  by_cases hs : IsSquare z
  · exact (squares hz hs).trans ((quadraticChar_one_iff_isSquare hz).mpr hs).symm
  obtain ⟨b,hb⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨y,hy⟩ := FiniteField.norm_surjective K L b
  have ny : ¬IsSquare y := fun h => hb (hy ▸ h.map N)
  have hy0 : y ≠ 0 := by rintro rfl; exact ny (by simp)
  have chz := quadraticChar_neg_one_iff_not_isSquare.mpr hs
  have chy := quadraticChar_neg_one_iff_not_isSquare.mpr ny
  have sq : IsSquare (z*y) := (quadraticChar_one_iff_isSquare (mul_ne_zero hz hy0)).mp (by
    rw [map_mul,chz,chy]; decide)
  have H := squares (mul_ne_zero hz hy0) sq
  have chb : quadraticChar K (N y) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr (hy ▸ hb)
  rw [map_mul,map_mul,chb,mul_neg_one] at H
  change quadraticChar K (N z) = _
  omega

/-- At a generator of a finite field extension the weight of the minimal
polynomial is the character of the cubic evaluated at that generator. -/
theorem generator_weight (hchar : ringChar K ≠ 2) (pb : PowerBasis K L) (a b c : K) :
    weight a b c pb.dim (minpoly K pb.gen) = quadraticChar L
      ((pb.gen-algebraMap K L a)*(pb.gen-algebraMap K L b)*(pb.gen-algebraMap K L c)) := by
  let ι := algebraMap K L
  have atRoot (u : K) : Algebra.norm K (ι u-pb.gen) = (minpoly K pb.gen).eval u := by
    rw [Algebra.norm_eq_matrix_det pb.basis,←charpoly_leftMulMatrix pb,
      Matrix.eval_charpoly,map_sub,AlgHom.commutes]
    rfl
  have neg : Algebra.norm K (-1:L) = (-1:K)^pb.dim := by
    simpa only [map_neg,map_one,pb.finrank] using
      (Algebra.norm_algebraMap (S:=L) (R:=K) (-1:K))
  rw [←character_norm L hchar]
  unfold weight
  congr 1
  change _ = Algebra.norm K ((pb.gen-ι a)*(pb.gen-ι b)*(pb.gen-ι c))
  rw [show (pb.gen-ι a)*(pb.gen-ι b)*(pb.gen-ι c) =
    (-1)*(ι a-pb.gen)*(ι b-pb.gen)*(ι c-pb.gen) by ring]
  simp only [map_mul,neg,atRoot]

/-- The contribution of any element of a finite extension is the weight
of its minimal polynomial raised to the index of its field of definition. -/
theorem element_weight (hchar : ringChar K ≠ 2) (z : L) (a b c : K) :
    quadraticChar L ((z-algebraMap K L a)*(z-algebraMap K L b)*(z-algebraMap K L c)) =
      (weight a b c (minpoly K z).natDegree (minpoly K z)) ^
        Module.finrank (IntermediateField.adjoin K {z}) L := by
  classical
  let S := IntermediateField.adjoin K ({z} : Set L)
  let : Fintype S := Fintype.ofFinite S
  let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R:=K) z)
  let gen := IntermediateField.AdjoinSimple.gen K z
  let V : S := (gen-algebraMap K S a)*(gen-algebraMap K S b)*(gen-algebraMap K S c)
  have gen_weight : weight a b c (minpoly K z).natDegree (minpoly K z) = quadraticChar S V := by
    simpa only [pb,V,gen,S,IntermediateField.adjoin.powerBasis_dim,IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen] using generator_weight S hchar pb a b c
  have lift : algebraMap S L V = (z-algebraMap K L a)*(z-algebraMap K L b)*(z-algebraMap K L c) := by
    simp only [V,map_mul,map_sub,gen,S,IntermediateField.AdjoinSimple.algebraMap_gen,
      ←IsScalarTower.algebraMap_apply]
  have hs : ringChar S ≠ 2 := by rw [←Algebra.ringChar_eq K S]; exact hchar
  rw [←lift, ←character_norm L hs, Algebra.norm_algebraMap,map_pow,gen_weight]

omit [DecidableEq L] in
/-- A monic irreducible of degree d contributes exactly d elements in
extensions whose degree is divisible by d, and no elements in the others. -/
theorem minpoly_fiber_card {h : K[X]} (hm : h.Monic) (hi : Irreducible h) :
    Nat.card {z : L // minpoly K z = h} =
      if h.natDegree ∣ Module.finrank K L then h.natDegree else 0 := by
  classical
  let n := Module.finrank K L
  let Frob : K[X] := X^(Nat.card K)^n-X
  have card : (Nat.card K)^n = Fintype.card L := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K:=K) (V:=L)]
  have split : (Frob.map (algebraMap K L)).Splits := by
    simpa only [Frob,card] using (FiniteField.isSplittingField_sub L K).splits
  have nz : Frob.map (algebraMap K L) ≠ 0 := by
    simp only [Frob,card,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X]
    exact X_pow_sub_X_ne_zero Fintype.one_lt_card
  have roots : {z : L | minpoly K z = h} = h.rootSet L := by
    ext z
    rw [Set.mem_ofPred_eq, hm.mem_rootSet]
    constructor
    · rintro rfl; exact minpoly.aeval K z
    · intro hz; exact (minpoly.eq_of_irreducible_of_monic hi hz hm).symm
  by_cases hd : h.natDegree ∣ n
  · have div := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
    have sp := split.of_dvd nz (Polynomial.map_dvd (algebraMap K L) div)
    rw [ite_eq_left hd]
    change Nat.card {z : L // z ∈ {v : L | minpoly K v = h}} = _
    rw [roots,Nat.card_eq_fintype_card]
    exact Polynomial.card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) sp
  · rw [ite_eq_right hd]
    have : IsEmpty {z : L // minpoly K z = h} := by
      refine ⟨fun ⟨z,hz⟩ => hd ?_⟩
      rw [←hz,←IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R:=K) z)]
      exact ⟨_,(Module.finrank_mul_finrank K (IntermediateField.adjoin K {z}) L).symm⟩
    simp

/-- The complete contribution of one irreducible polynomial to the
extension-field character sum, with both its multiplicity and power. -/
theorem orbit_contribution (hchar : ringChar K ≠ 2) (a b c : K) {h : K[X]}
    (hm : h.Monic) (hi : Irreducible h) :
    (∑ z : {v : L // minpoly K v = h}, quadraticChar L
      ((z.val-algebraMap K L a)*(z.val-algebraMap K L b)*(z.val-algebraMap K L c))) =
    if h.natDegree ∣ Module.finrank K L then
      (h.natDegree:ℤ)*(weight a b c h.natDegree h)^(Module.finrank K L/h.natDegree) else 0 := by
  classical
  have each (z : {v : L // minpoly K v = h}) :
      quadraticChar L ((z.val-algebraMap K L a)*(z.val-algebraMap K L b)*(z.val-algebraMap K L c)) =
      (weight a b c h.natDegree h)^(Module.finrank K L/h.natDegree) := by
    rw [element_weight L hchar,z.property]
    congr 1
    have d : Module.finrank K (IntermediateField.adjoin K {z.val}) = h.natDegree := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R:=K) z.val),z.property]
    have prod := Module.finrank_mul_finrank K (IntermediateField.adjoin K {z.val}) L
    rw [d] at prod
    rw [←prod,Nat.mul_div_cancel_left _ hi.natDegree_pos]
  simp_rw [each]
  rw [sum_const,card_univ,←Nat.card_eq_fintype_card,minpoly_fiber_card L hm hi]
  split <;> simp_all

end Norm

open WeilTraceReconstruction in
/-- Once a point-count sequence satisfies the logarithmic-derivative identity,
the quadratic character series gives its traces by the elliptic recurrence. -/
theorem dickson_of_log_derivative {q A : ℤ} {t : ℕ → ℤ}
    (h : HasWeilNumerator t (ellipticNumerator q A)) (n : ℕ) :
    t (n+1) = (Polynomial.dickson 1 q (n+1)).eval A := by
  let S := traceSeries t
  let Y := (PowerSeries.X : PowerSeries ℤ)
  let C := PowerSeries.C (R:=ℤ)
  have deriv : S - C A * (S*Y^1) + C q * (S*Y^2) = C A - C (q*2)*Y := by
    change (1-C A*Y+C q*Y^2)*S = -PowerSeries.derivative (1-C A*Y+C q*Y^2) at h
    rw [map_add,map_sub,Derivation.map_one_eq_zero,PowerSeries.derivative_C_mul_X,
      PowerSeries.derivative_C_mul_X_sq] at h
    linear_combination h
  have coeff (j : ℕ) := congrArg (PowerSeries.coeff (R:=ℤ) j) deriv
  simp only [map_add,map_sub,C,Y,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',
    S,traceSeries,PowerSeries.coeff_mk,PowerSeries.coeff_C,PowerSeries.coeff_X] at coeff
  have first := coeff 0
  have second := coeff 1
  norm_num at first second
  have stepTrace (j : ℕ) :
      t (j+3) = A*t (j+2)-q*t (j+1) := by
    have H := coeff (j+2)
    simp at H
    linarith
  have adjacent (j : ℕ) :
      t (j+1) = (Polynomial.dickson 1 q (j+1)).eval A ∧
      t (j+2) = (Polynomial.dickson 1 q (j+2)).eval A := by
    induction j with
    | zero =>
      constructor
      · simpa using first
      · simp
        linear_combination second + A*first
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      change t (j+3) = (Polynomial.dickson 1 q ((j+1)+2)).eval A
      rw [stepTrace,Polynomial.dickson_add_two,eval_sub,eval_mul,eval_mul,eval_X,eval_C,ih.1,ih.2]
  exact (adjacent n).1

section Certificates

open Secp256k1 ExplicitTraceFiber OrdinaryTraceMultiplicity

private def signedRoot : Fin 8 → F := ![sixthRoot 0, sixthRoot 1, sixthRoot 2, sixthRoot 3,
  -sixthRoot 0, -sixthRoot 1, -sixthRoot 2, -sixthRoot 3]

/-- Three rational branch abscissae, obtained from the sixth root and cube roots of unity. -/
def branchRoot (i : Fin 8) (j : Fin 3) : F :=
  let v := omega^(j:ℕ)*signedRoot i
  (orientedParameter i-2)/(2-v-v⁻¹)

theorem branch_certificate : ∀ i : Fin 8,
    let a := branchRoot i 0
    let b := branchRoot i 1
    let c := branchRoot i 2
    a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ a+b+c = -9 ∧
      a*b+b*c+c*a = -6*(orientedParameter i-2) ∧
      a*b*c = -(orientedParameter i-2)^2 := by decide +kernel

theorem quotient_factors (i : Fin 8) (x : F) :
    (x-branchRoot i 0)*(x-branchRoot i 1)*(x-branchRoot i 2) = quotientRhs (orientedParameter i) x := by
  obtain ⟨_,_,_,s,t,u⟩ := branch_certificate i
  unfold quotientRhs
  linear_combination -x^2*s + x*t - u

/-- All eight certified elliptic quotients have the same polynomial character series. -/
theorem certified_series (i : Fin 8) :
    characterSeries (branchRoot i 0) (branchRoot i 1) (branchRoot i 2) =
      WeilTraceReconstruction.ellipticNumerator p (2*(cmX:ℤ)) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := branch_certificate i
  rw [characterSeries_eq (by rw [ZMod.ringChar_zmod_n]; decide) h₁ h₂ h₃]
  simp_rw [quotient_factors, quotient_character_sum, ZMod.card]
  congr 1

private noncomputable instance (n : ℕ) : Fintype (GaloisField p n) := Fintype.ofFinite _
private noncomputable instance (n : ℕ) : DecidableEq (GaloisField p n) := Classical.decEq _

noncomputable def ellipticTowerTrace (i : Fin 8) (n : ℕ) : ℤ :=
  SquareScaleQuotients.quotientTrace (algebraMap F (GaloisField p n) (orientedParameter i))

open WeilTraceReconstruction DegreeFiveWeilBridge in
/-- The Euler-product comparison on the actual character series and elliptic point
counts suffices for the genus-two formula. SplitCubicEuler supplies the comparison. -/
theorem trace_of_euler_comparison
    (hE : ∀ i : Fin 8, HasWeilNumerator (ellipticTowerTrace i)
      (characterSeries (branchRoot i 0) (branchRoot i 1) (branchRoot i 2)))
    {n : ℕ} (hn : 0 < n) {c : F} (hc : c ∈ listed) :
    chartTrace (7:F) c n = (if 3 ∣ n then 2 else -1) *
      (Polynomial.dickson 1 (p:ℤ) n).eval (2*(cmX:ℤ)) := by
  let L := GaloisField p n
  have card : Fintype.card L = p^n :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p n hn.ne')
  apply ExplicitFiberExtensions.trace_from_elliptic L n card hc
  intro i
  have h := hE i
  rw [certified_series i] at h
  have ground : SquareScaleQuotients.quotientTrace (orientedParameter i) = 2*(cmX:ℤ) := by
    exact (congrArg Neg.neg (quotient_character_sum i)).trans (by ring)
  rw [ground]
  change ellipticTowerTrace i n = _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact dickson_of_log_derivative h j

end Certificates

end TraceCriterion.SplitCubicCharacterSeries
