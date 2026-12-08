import TraceCriterion.Secp256k1GeometricScales

/-! The elliptic quotient at a sixth-power parameter: rational two-torsion,
the reciprocal scale invariant, and the normalization of a marked flex. -/
namespace TraceCriterion.OrdinaryTraceMultiplicity

variable {K : Type*} [Field K]

/-- Weierstrass coordinates with the marked point at the origin and its
tangent horizontal. The remaining quadratic coefficient tests inflection. -/
def horizontalModel (a₁ a₂ a₃ : K) : WeierstrassCurve K := ⟨a₁, a₂, a₃, 0, 0⟩

theorem origin_nonsingular (a₁ a₂ : K) {a₃ : K} (h : a₃ ≠ 0) :
    (horizontalModel a₁ a₂ a₃).toAffine.Nonsingular 0 0 :=
  WeierstrassCurve.Affine.nonsingular_zero.mpr ⟨rfl, Or.inl h⟩

/-- An equivalence on mathlib's group of nonsingular points, using its
doubling formula. The marked affine point is always distinct from infinity. -/
theorem origin_three_torsion_iff [DecidableEq K] (a₁ a₂ : K) {a₃ : K} (h : a₃ ≠ 0) :
    3 • WeierstrassCurve.Affine.Point.some 0 0 (origin_nonsingular a₁ a₂ h) = 0 ↔ a₂ = 0 := by
  let W := (horizontalModel a₁ a₂ a₃).toAffine
  have hy : (0:K) ≠ W.negY 0 0 := by simpa [W, horizontalModel, WeierstrassCurve.Affine.negY] using h
  have slope : W.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    simp [W, horizontalModel]
  let P := WeierstrassCurve.Affine.Point.some 0 0 (origin_nonsingular a₁ a₂ h)
  change 3 • P = 0 ↔ _
  rw [show 3 • P = (P+P)+P by abel, ← eq_neg_iff_add_eq_zero]
  dsimp only [P]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hy, neg_inj,
    WeierstrassCurve.Affine.Point.some.injEq]
  rw [slope]
  simp [W, horizontalModel, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negAddY]

/-- Any admissible change fixing the marked origin has no shear between
horizontal flex models. Its only remaining coordinate is the unit u. -/
theorem marked_change_iff (u : Kˣ) (m a₁ a₃ b₁ b₃ : K) (hn : a₃ ≠ 0) :
    (WeierstrassCurve.VariableChange.mk u 0 m 0) • horizontalModel a₁ 0 a₃ =
      horizontalModel b₁ 0 b₃ ↔
      m = 0 ∧ (↑u⁻¹:K)*a₁ = b₁ ∧ (↑u⁻¹:K)^3*a₃ = b₃ := by
  constructor
  · intro eq
    have h₄ := congrArg WeierstrassCurve.a₄ eq
    have hm : m = 0 := by
      simpa [WeierstrassCurve.variableChange_def, horizontalModel, hn, mul_eq_zero] using h₄
    subst m
    refine ⟨rfl, ?_, ?_⟩
    · simpa [WeierstrassCurve.variableChange_def, horizontalModel] using congrArg WeierstrassCurve.a₁ eq
    · simpa [WeierstrassCurve.variableChange_def, horizontalModel] using congrArg WeierstrassCurve.a₃ eq
  · rintro ⟨rfl, rfl, rfl⟩
    ext <;> simp [WeierstrassCurve.variableChange_def, horizontalModel]

/-- Every flex model with a₁a₃ nonzero has precisely one normalized
parameter A, as an equality of Weierstrass models under marked changes. -/
theorem unique_normalized_parameter (a₁ a₃ : K) (h₁ : a₁ ≠ 0) (h₃ : a₃ ≠ 0)
    (h₆ : (6:K) ≠ 0) (h₂ : (2:K) ≠ 0) :
    ∃! a : K, ∃ (u : Kˣ) (m : K),
      WeierstrassCurve.VariableChange.mk u 0 m 0 • horizontalModel a₁ 0 a₃ =
        horizontalModel (-6) 0 (2*(a-2)) := by
  let v : K := -6/a₁
  have v0 : v ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₆) h₁
  refine ⟨v^3*a₃/2+2, ⟨(Units.mk0 v v0)⁻¹, 0, ?_⟩, ?_⟩
  · apply (marked_change_iff _ _ _ _ _ _ h₃).mpr
    simp [v, h₁, h₂, mul_div_cancel₀]
  · rintro a ⟨u, m, eq⟩
    obtain ⟨_, hu, ha⟩ := (marked_change_iff _ _ _ _ _ _ h₃).mp eq
    have uv : (↑u⁻¹:K) = v := (eq_div_iff h₁).mpr hu
    rw [uv] at ha
    field_simp
    linear_combination -ha

/-- The excluded flexes are precisely the ones fixed by a nontrivial
cube-root scaling. -/
theorem cube_scaling_fixes_iff (u : Kˣ) (hu : (↑u⁻¹:K) ≠ 1)
    (hu₃ : (↑u⁻¹:K)^3 = 1) (a₁ a₃ : K) (hn : a₃ ≠ 0) :
    WeierstrassCurve.VariableChange.mk u 0 0 0 • horizontalModel a₁ 0 a₃ =
      horizontalModel a₁ 0 a₃ ↔ a₁ = 0 := by
  rw [marked_change_iff _ _ _ _ _ _ hn]
  simp only [hu₃, one_mul, true_and, and_true]
  constructor
  · intro eq
    have e : ((↑u⁻¹:K)-1)*a₁ = 0 := by linear_combination eq
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hu)
  · rintro rfl
    simp

theorem normalized_discriminant (a : K) :
    (horizontalModel (-6) 0 (2*(a-2))).Δ = -432*(a-2)^3*(a+2) := by
  simp only [horizontalModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

def quotientRhs (a x : K) : K := x^3 + (3*x-(a-2))^2

/-- Translating the ordinate at the marked flex gives a₁ = -6, a₃ = 2(A-2). -/
theorem flex_normal_form (a x y : K) :
    y^2 = quotientRhs a x ↔
      (y-(a-2-3*x))^2 - 6*x*(y-(a-2-3*x)) + 2*(a-2)*(y-(a-2-3*x)) = x^3 := by
  unfold quotientRhs
  constructor <;> intro h <;> linear_combination h

/-- The nonidentity two-torsion abscissae are the roots of the quotient
cubic. The substitution is invertible away from A=2. -/
theorem quotient_branch (a u : K) (ha : a≠2) (hu : u+2≠0) :
    quotientRhs a ((a-2)/(u+2))=0 ↔ u^3-3*u+a=0 := by
  have identity : (u+2)^3 * quotientRhs a ((a-2)/(u+2)) =
      (a-2)^2*(u^3-3*u+a) := by
    unfold quotientRhs
    field_simp
    ring
  simpa only [mul_eq_zero,pow_ne_zero 3 hu,pow_ne_zero 2 (sub_ne_zero.mpr ha),false_or]
    using (congrArg (· = 0) identity).to_iff

/-- Vieta's conditions for the three roots of U³-3U+A. -/
def splitBranch (a : K) : Prop :=
  ∃ x y z : K, x+y+z=0 ∧ x*y+y*z+z*x = -3 ∧ x*y*z = -a

/-- Cardano's parametrization with its converse over the ground field. -/
theorem splitBranch_iff {w : K} (hw : w^2+w+1=0) (h3 : (3:K)≠0) (a : K) :
    splitBranch a ↔ ∃ r : K, r≠0 ∧ a=r^3+(r⁻¹)^3 := by
  let v := -1-w
  have wv : w*v=1 := by dsimp [v]; linear_combination -hw
  have den : (v-w)^2 = -3 := by dsimp [v]; linear_combination 4*hw
  have hn : v-w≠0 := by intro h; rw [h] at den; exact h3 (by simpa using den.symm)
  constructor
  · rintro ⟨x,y,z,hs,hp,hq⟩
    have mag : x^2+x*y+y^2=3 := by linear_combination (x+y)*hs-hp
    have hx : x^3-3*x+a=0 := by linear_combination x^2*hs-x*hp+hq
    let r := (y-v*x)/(v-w)
    let s := (w*x-y)/(v-w)
    have rs : r*s=1 := by
      dsimp [r,s]
      rw [div_mul_div_comm,←sq,div_eq_one_iff_eq (pow_ne_zero 2 hn),den]
      dsimp [v]
      linear_combination x^2*hw-mag
    have plus : r+s = -x := by
      dsimp [r,s]
      rw [←add_div,div_eq_iff hn]
      ring
    have r0 : r≠0 := by intro h; simp [h] at rs
    have sinv : s=r⁻¹ := by apply mul_left_cancel₀ r0; rw [rs,mul_inv_cancel₀ r0]
    refine ⟨r,r0,?_⟩
    rw [←sinv,show r^3+s^3=(r+s)^3-3*(r*s)*(r+s) by ring,plus,rs]
    linear_combination hx
  · rintro ⟨r,hr,rfl⟩
    refine ⟨-(r+r⁻¹),-(w*r+v*r⁻¹),-(v*r+w*r⁻¹),?_,?_,?_⟩ <;> dsimp [v]
    · ring
    · field_simp
      linear_combination (-r^4+2*r^2-1)*hw
    · field_simp
      linear_combination (r^6-r^4-r^2+1)*hw

/-- Squaring A records the unordered reciprocal pair of scales. -/
theorem square_parameter (r : K) (hr : r≠0) :
    (r^3+(r⁻¹)^3)^2 = r^6 + (r^6)⁻¹ + 2 := by
  field_simp
  ring

theorem reciprocal_fiber {c d : K} (hc : c≠0) (hd : d≠0) :
    c+c⁻¹=d+d⁻¹ ↔ c=d ∨ c*d=1 := by
  have identity : c*d*((c+c⁻¹)-(d+d⁻¹))=(c-d)*(c*d-1) := by field_simp; ring
  constructor
  · intro eq
    rw [eq,sub_self,mul_zero] at identity
    exact (mul_eq_zero.mp identity.symm).imp sub_eq_zero.mp sub_eq_zero.mp
  · intro eq
    have h : (c-d)*(c*d-1)=0 := mul_eq_zero.mpr (eq.imp sub_eq_zero.mpr sub_eq_zero.mpr)
    rw [←identity] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hc hd))

/-- Exactly the two signs of the elliptic parameter lie over a reciprocal
pair of sixth powers. The next lemma distinguishes the signs in odd
characteristic when -1 is a nonsquare. -/
theorem parameter_fiber {r : K} (hr : r ≠ 0) (a : K) :
    (∃ t : K, t ≠ 0 ∧ (t^6 = r^6 ∨ t^6*r^6 = 1) ∧ a = t^3+(t⁻¹)^3) ↔
      a = r^3+(r⁻¹)^3 ∨ a = -(r^3+(r⁻¹)^3) := by
  constructor
  · rintro ⟨t, ht, h, rfl⟩
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [square_parameter t ht, square_parameter r hr]
    exact congrArg (· + 2) ((reciprocal_fiber (pow_ne_zero _ ht) (pow_ne_zero _ hr)).mpr h)
  · rintro (rfl | rfl)
    · exact ⟨r, hr, Or.inl rfl, rfl⟩
    · refine ⟨-r, neg_ne_zero.mpr hr, Or.inl (by ring), ?_⟩
      rw [inv_neg]
      ring

theorem parameter_ne_zero {r : K} (hr : r ≠ 0) (hn : ¬ IsSquare (-1:K)) :
    r^3+(r⁻¹)^3 ≠ 0 := by
  intro h
  apply hn
  refine ⟨r^3, ?_⟩
  field_simp at h
  linear_combination -h

/-- If β=(π-1)/2=u+fω has trace divisible by three, 3 divides both
coordinates exactly when it divides f. This tests β/3 in the same order. -/
theorem full_three_index {u f tr : ℤ} (h : 3 ∣ 2*u+f*tr) :
    (3 ∣ u ∧ 3 ∣ f) ↔ 3 ∣ f := by
  refine ⟨And.right,fun hf => ⟨?_,hf⟩⟩
  have two : 3 ∣ 2*u := by
    simpa using dvd_sub h (dvd_mul_of_dvd_left hf tr)
  omega

/-- We index discriminants by their absolute value. A positive integer f is
admissible when f² divides n. On the trace progression n ≡ 3 mod 4, every
such quotient is the absolute value of an order discriminant. -/
def indices (n : ℕ) := (Finset.Icc 1 n).filter (fun f => f^2 ∣ n)

def markWeight (discr index : ℕ) : ℕ :=
  if discr = 3 then (if 3 ∣ index then 1 else 0)
  else (if 3 ∣ index then 4 else 1)

def markedSum (h : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ f ∈ indices n, h (n/f^2) * markWeight (n/f^2) f

/-- The order containing β at index one suffices for positivity.
At discriminant -3 the only possible term has zero admissible marks. -/
theorem sum_positive_iff (h : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (hh : 0 < h n) :
    0 < markedSum h n ↔ n ≠ 3 := by
  by_cases h3 : n = 3
  · subst n
    have I : indices 3 = {1} := by decide +kernel
    simp [markedSum, I, markWeight]
  · have one : 1 ∈ indices n := by simp [indices]; omega
    have lower := Finset.single_le_sum (f := fun f => h (n/f^2) * markWeight (n/f^2) f)
      (fun f (_ : f ∈ indices n) => Nat.zero_le _) one
    simpa [markedSum, markWeight, h3] using
      (show 0 < markedSum h n from lt_of_lt_of_le (by simpa [markWeight,h3] using hh) lower)

/-- Three times a primitive Hurwitz weight on odd order discriminants, indexed
by absolute value. The exceptional order has six units. -/
private def tripleWeight (h : ℕ → ℕ) (d : ℕ) : ℕ := if d = 3 then h d else 3 * h d

/-- For n ≡ 3 mod 4 and proper order class numbers h, this is 3 H(-n)
in the Kaplan–Petrow normalization. -/
def tripleHurwitz (h : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ f ∈ indices n, tripleWeight h (n / f^2)

private theorem index_iff {n f : ℕ} (hn : 0 < n) :
    f ∈ indices n ↔ 0 < f ∧ f^2 ∣ n := by
  simp only [indices, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hf,_⟩,hd⟩; exact ⟨hf,hd⟩
  · rintro ⟨hf,hd⟩
    exact ⟨⟨hf, Nat.le_of_dvd hn ((dvd_pow_self f (by decide : 2 ≠ 0)).trans hd)⟩,hd⟩

private theorem multiples_of_three_sum (weight : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ f ∈ (indices n).filter (fun f => 3 ∣ f), weight (n/f^2)) =
      if 9 ∣ n then (∑ g ∈ indices (n/9), weight ((n/9)/g^2)) else 0 := by
  by_cases h9 : 9 ∣ n
  · obtain ⟨m,rfl⟩ := h9
    have hm : 0 < m := by omega
    simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]
    symm
    apply Finset.sum_bij (fun g _ => 3*g)
    · intro g hg
      obtain ⟨hg,hd⟩ := (index_iff hm).mp hg
      exact Finset.mem_filter.mpr ⟨(index_iff hn).mpr ⟨by omega,by
        rw [mul_pow]; exact Nat.mul_dvd_mul_left 9 hd⟩,dvd_mul_right ..⟩
    · intros; omega
    · intro f hf
      obtain ⟨hf,⟨g,rfl⟩⟩ := Finset.mem_filter.mp hf
      obtain ⟨hg,hd⟩ := (index_iff hn).mp hf
      rw [mul_pow] at hd
      exact ⟨g,(index_iff hm).mpr ⟨by omega,(Nat.mul_dvd_mul_iff_left (by decide : 0 < 9)).mp hd⟩,rfl⟩
    · intro g _
      rw [mul_pow,show (3:ℕ)^2 = 9 by decide,Nat.mul_div_mul_left _ _ (by decide : 0 < 9)]
  · rw [ite_eq_right h9]
    apply Finset.sum_eq_zero
    intro f hf
    obtain ⟨hf,⟨g,rfl⟩⟩ := Finset.mem_filter.mp hf
    have hd := ((index_iff hn).mp hf).2
    rw [mul_pow] at hd
    exact (h9 ((dvd_mul_right 9 (g^2)).trans hd)).elim

open scoped Classical in
private theorem exceptional_index_sum {n : ℕ} (hn : 0 < n) :
    (∑ f ∈ indices n, if n/f^2 = 3 then 1 else 0) =
      (if ∃ a : ℕ, n = 3*a^2 then 1 else 0 : ℕ) := by
  classical
  have eqn {f : ℕ} (hf : f ∈ indices n) : n/f^2 = 3 ↔ n = 3*f^2 := by
    obtain ⟨hf,hd⟩ := (index_iff hn).mp hf
    constructor
    · intro he; simpa only [←he] using (Nat.div_mul_cancel hd).symm
    · intro he; rw [he,Nat.mul_div_cancel _ (pow_pos hf _)]
  by_cases he : ∃ a : ℕ, n = 3*a^2
  · obtain ⟨a,ha⟩ := he
    have ha0 : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ha; omega
    have haI := (index_iff hn).mpr ⟨ha0, ha ▸ dvd_mul_left (a^2) 3⟩
    rw [ite_eq_left (show ∃ a : ℕ, n=3*a^2 from ⟨a,ha⟩),Finset.sum_eq_single a,
      ite_eq_left ((eqn haI).mpr ha)]
    · intro f hf hfa
      apply ite_eq_right
      intro hd
      have h := (eqn hf).mp hd
      apply hfa
      have hs : f^2 = a^2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (h.symm.trans ha)
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hs
    · exact fun h => (h haI).elim
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro f hf
    exact ite_eq_right (fun hd => he ⟨f,(eqn hf).mp hd⟩)

open scoped Classical in
/-- The marked order sum reduces to the two classical full-torsion masses
and one correction for the order of discriminant -3. Multiplication by
three clears the Hurwitz denominators. -/
theorem markedSum_hurwitz (h : ℕ → ℕ) (h3 : h 3 = 1) {n : ℕ} (hn : 0 < n) :
    3 * markedSum h n + (if ∃ a : ℕ, n = 3*a^2 then 1 else 0) =
      tripleHurwitz h n + 3 * (if 9 ∣ n then tripleHurwitz h (n/9) else 0) := by
  classical
  unfold tripleHurwitz
  rw [←multiples_of_three_sum (tripleWeight h) hn,←exceptional_index_sum hn,markedSum,
    Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hd : n/f^2 = 3 <;> by_cases hf : 3 ∣ f <;>
    simp [hd,hf,h3,markWeight,tripleWeight]
  omega

/-- Six times the Hurwitz weight works for odd and even discriminants.
For order class numbers, h is extended by zero off order discriminants. -/
def sixWeight (h : ℕ → ℕ) (d : ℕ) : ℕ :=
  (if d = 3 then 2 else if d = 4 then 3 else 6) * h d

def sixHurwitz (h : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ f ∈ indices n, sixWeight h (n/f^2)

/-- The four units at discriminant -4 group its eight marks in two orbits. -/
def splitMarkedSum (h : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ f ∈ indices n, h (n/f^2) * (if n/f^2 = 4 then 2 else markWeight (n/f^2) f)

open scoped Classical in
/-- Uniform reduction of the integral mark count to both full-torsion masses. -/
theorem splitMarkedSum_hurwitz (h : ℕ → ℕ) (h3 : h 3 = 1) {n : ℕ}
    (hn : 0 < n) (hn3 : 3 ∣ n) :
    6 * splitMarkedSum h n + 2 * (if ∃ a : ℕ, n = 3*a^2 then 1 else 0) =
      sixHurwitz h n + 3 * (if 9 ∣ n then sixHurwitz h (n/9) else 0) := by
  classical
  unfold sixHurwitz
  rw [← multiples_of_three_sum (sixWeight h) hn, ← exceptional_index_sum hn, splitMarkedSum,
    Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f hf
  by_cases h4 : n/f^2 = 4
  · have eq := Nat.div_mul_cancel ((index_iff hn).mp hf).2
    rw [h4] at eq
    have div : 3 ∣ f := by
      have prod : 3 ∣ 4*f^2 := eq.symm ▸ hn3
      exact Nat.prime_three.dvd_of_dvd_pow
        ((Nat.prime_three.dvd_mul.mp prod).resolve_left (by decide))
    simp [h4, div, sixWeight]
    omega
  · by_cases hd : n/f^2 = 3 <;> by_cases div : 3 ∣ f <;>
      simp [hd, h4, div, h3, sixWeight, markWeight]
    omega

/-- The only possible missing trace would require a square congruent to
12 modulo 16. -/
theorem secp_no_boundary (u : ℤ) : u^2 ≠ (Secp256k1.p:ℤ)-3 := by
  intro eq
  have residue := congrArg (fun z : ℤ => z % 16) eq
  change u^2 % 16 = 12 at residue
  rw [pow_two, Int.mul_emod] at residue
  have lo := Int.emod_nonneg u (by decide : (16:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 16)
  generalize u % 16 = v at residue lo hi
  interval_cases v <;> norm_num at residue

def indexBound : ℤ := (2^128-4)/6

/-- Exact endpoints for s=12j+4 in the open elliptic Hasse interval. -/
theorem secp_hasse_indices (j : ℤ) :
    (12*j+4)^2 < 4*(Secp256k1.p:ℤ) ↔ j ∈ Finset.Icc (-indexBound) indexBound := by
  have hi : 4*(Secp256k1.p:ℤ) ≤ (2^129:ℤ)^2 := by decide +kernel
  have lo : ((2^129:ℤ)-1)^2 < 4*(Secp256k1.p:ℤ) := by decide +kernel
  rw [Finset.mem_Icc]
  change _ ↔ -56713727820156410577229101238628035242 ≤ j ∧ j ≤ 56713727820156410577229101238628035242
  constructor
  · intro h
    have bounds := abs_lt.mp (abs_lt_of_sq_lt_sq (h.trans_le hi) (by positivity))
    norm_num at bounds
    omega
  · intro h
    apply lt_of_le_of_lt _ lo
    apply sq_le_sq' <;> norm_num <;> omega

/-- Cardinality of the resulting progression, with no enumeration. -/
theorem secp_index_count :
    (Finset.Icc (-indexBound) indexBound).card = (2^128-1)/3 := by
  rw [Int.card_Icc]
  decide +kernel

/-- Prime divisors of the squarefree conductor in p = x²+3y². -/
def cmPrimes : Finset ℕ := {7, 17, 4525399, 579670033, 103315397945806828043}

abbrev cmX : ℕ := 335665926241849821909543298348372613710
abbrev cmY : ℕ := 32251486774603278314292522680766854539
abbrev cmPairs : ℕ := 6007629889386885176308041313913781249

theorem cm_prime_divisors {q : ℕ} (hq : q ∈ cmPrimes) : Nat.Prime q := by
  simp only [cmPrimes, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 3, 71, 3541] },
      .lucas { root := 7, primeFactors := [2, 3, 5, 59] }])
  · primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 3, 139, 283, 307] }])
  · primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 17, 23, 521, 253583257521211] },
      .lucas { root := 12, primeFactors := [2, 3, 5, 17, 241, 21031, 98101] },
      .lucas { root := 12, primeFactors := [2, 3, 5, 701] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 109] }])


/-- The factor ℓ−χ₋₃(ℓ) in the ring class formula for squarefree conductors. -/
def cmLocal (q : ℕ) := if q % 3 = 1 then q-1 else q+1

/-- All 31 nonmaximal ring-class terms give the same answer as the Euler
product. The ring class number formula itself is used in the paper. -/
theorem secp_cm_evaluation :
    Secp256k1.p = cmX^2 + 3*cmY^2 ∧ cmY = ∏ q ∈ cmPrimes, q ∧
    (-2*(cmX:ℤ)) % 12 = 4 ∧ cmY % 3 = 1 ∧
    (∏ q ∈ cmPrimes, (1+cmLocal q)) = 6*cmPairs + 1 ∧
    (∑ S ∈ cmPrimes.powerset.erase ∅, ((∏ q ∈ S, cmLocal q)/3)) = 2*cmPairs := by
  decide +kernel

end TraceCriterion.OrdinaryTraceMultiplicity
