import TraceCriterion.ExtensionTwistOrder

/-!
Finite sums in the first moment of the genus-two traces. The field-specific
point count, the choice of coset representatives and the geometric orbit description
are inputs to the last two calculations. No limiting law is assumed or proved here.
-/
namespace TraceCriterion.TraceMean

open Finset

variable {G : Type*} [Group G] [Fintype G]

/-- Summing the multiplicative autocorrelation over the whole group. -/
theorem sum_correlation (f : G → ℤ) :
    (∑ c : G, ∑ u : G, f u * f (c * u)) = (∑ u : G, f u) ^ 2 := by
  rw [sum_comm]
  have perm (u : G) : (∑ c : G, f (c * u)) = ∑ c : G, f c :=
    Equiv.sum_comp (Equiv.mulRight u) f
  simp_rw [← mul_sum, perm]
  rw [← sum_mul, sq]

/-- Project to the kernel of a sign character by averaging the ordinary
and twisted autocorrelations. In the application G is the group of cubes. -/
theorem even_correlation (f e : G → ℤ)
    (emul : ∀ c u, e (c * u) = e c * e u) (esign : ∀ u, e u = 1 ∨ e u = -1) :
    2 * (∑ c : G with e c = 1, ∑ u : G, f u * f (c * u)) =
      (∑ u : G, f u) ^ 2 + (∑ u : G, e u * f u) ^ 2 := by
  rw [← sum_correlation f, ← sum_correlation (fun u => e u * f u),
      ← sum_add_distrib, sum_filter, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib, ite_sum_zero, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [emul]
  rcases esign c with hc|hc <;> rcases esign u with hu|hu <;> simp [hc, hu] <;> ring

/-- Finite-scale first moment. The identity scale is singular. Its
autocorrelation contributes the full cardinality because f has values ±1. -/
theorem scale_sum [DecidableEq G] (f e : G → ℤ)
    (emul : ∀ c u, e (c * u) = e c * e u) (esign : ∀ u, e u = 1 ∨ e u = -1)
    (fsgn : ∀ u, f u ^ 2 = 1) (eone : e 1 = 1)
    (m : ℤ) (size : (Fintype.card G : ℤ) = 2 * m)
    (half : ((univ.filter (fun c => e c = 1)).card : ℤ) = m) :
    2 * (∑ c ∈ (univ.filter (fun c => e c = 1)).erase 1,
      (-2 - 3 * ∑ u : G, f u * f (c * u))) =
      8 * m + 4 - 3 * ((∑ u : G, f u) ^ 2 + (∑ u : G, e u * f u) ^ 2) := by
  have one : (1 : G) ∈ univ.filter (fun c => e c = 1) := by simp [eone]
  have diag : (∑ u : G, f u * f (1 * u)) = 2 * m := by
    simp_rw [one_mul, ← sq, fsgn]
    simp [size]
  rw [sum_erase_eq_sub one, sum_sub_distrib, sum_const, nsmul_eq_mul, half,
      ← mul_sum, diag, ← even_correlation f e emul esign]
  ring

section Twists

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The trace of the cubic twist for t nonzero, extended by -#K at zero. -/
noncomputable def twist (t : K) : ℤ := -∑ x : K, quadraticChar K (1 + t * x^3)

private theorem linear_sum (h₂ : ringChar K ≠ 2) {a : K} (ha : a ≠ 0) :
    (∑ t : K, quadraticChar K (1 + t * a)) = 0 := by
  let e := (Equiv.mulRight₀ a ha).trans (Equiv.addLeft 1)
  exact (e.sum_comp (quadraticChar K)).trans (quadraticChar_sum_zero h₂)

theorem twist_sum (h₂ : ringChar K ≠ 2) :
    (∑ t : Kˣ, twist (t : K)) = 0 := by
  have H : (∑ t : K, twist t) = -(Fintype.card K : ℤ) := by
    unfold twist
    rw [sum_neg_distrib, sum_comm, MarkedScales.sum_zero_units]
    have row (x : Kˣ) := linear_sum h₂ (pow_ne_zero 3 x.ne_zero)
    simp_rw [row]
    simp
  rw [MarkedScales.sum_zero_units] at H
  simpa [show twist (0:K) = -(Fintype.card K : ℤ) by simp [twist]] using H

/-- Pair correlation over all parameters. The diagonal includes (0,0). -/
theorem twist_pair (h₂ : ringChar K ≠ 2) (x y : K) :
    (∑ t : K, quadraticChar K (1 + t * x^3) * quadraticChar K (1 + t * y^3)) =
      (if x^3 = y^3 then (Fintype.card K : ℤ) else 0) -
        quadraticChar K x * quadraticChar K y := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · simp [hx,hy]
    · simpa [hx, Ne.symm (pow_ne_zero 3 hy)] using linear_sum h₂ (pow_ne_zero 3 hy)
  by_cases hy : y = 0
  · simpa [hy,hx] using linear_sum h₂ (pow_ne_zero 3 hx)
  have hx3 := pow_ne_zero 3 hx
  have hy3 := pow_ne_zero 3 hy
  by_cases h : x^3 = y^3
  · have he : quadraticChar K x = quadraticChar K y := by
      have hh := congrArg (quadraticChar K) h
      rw [map_pow, map_pow] at hh
      simpa only [pow_succ _ 2, quadraticChar_sq_one hx,
        quadraticChar_sq_one hy, one_mul] using hh
    have term (t : K) :
        quadraticChar K (1 + t * y^3) * quadraticChar K (1 + t * y^3) =
          1 - if t = -1 / y^3 then 1 else 0 := by
      have heq : t = -1 / y^3 ↔ 1 + t * y^3 = 0 := by
        rw [eq_div_iff hy3, add_comm, add_eq_zero_iff_eq_neg]
      by_cases ht : 1 + t * y^3 = 0
      · rw [ht, ite_eq_left (heq.mpr ht), quadraticChar_zero]
        norm_num
      · rw [ite_eq_right (mt heq.mp ht), ← sq, quadraticChar_sq_one ht, sub_zero]
    simp_rw [h, term]
    rw [he, ← sq, quadraticChar_sq_one hy]
    simp [sum_sub_distrib]
  · let c := y^3 / x^3
    have hc : c ≠ 0 := div_ne_zero hy3 hx3
    have hc1 : c ≠ 1 := fun H => h ((div_eq_one_iff_eq hx3).mp H).symm
    have eq (t : K) : t * y^3 = c * (t * x^3) := by
      dsimp [c]
      field_simp
    have he : quadraticChar K c = quadraticChar K x * quadraticChar K y := by
      have hh := congrArg (quadraticChar K) (div_mul_cancel₀ (y^3) hx3)
      change quadraticChar K (c * x^3) = _ at hh
      simp only [map_mul, map_pow, pow_succ _ 2, quadraticChar_sq_one hx,
        quadraticChar_sq_one hy, one_mul] at hh
      linear_combination quadraticChar K x * hh - quadraticChar K c * quadraticChar_sq_one hx
    rw [ite_eq_right h, zero_sub, ← he]
    simp_rw [eq, ← map_mul]
    exact (Equiv.sum_comp (Equiv.mulRight₀ (x^3) hx3)
      (fun z => quadraticChar K ((1+z)*(1+c*z)))).trans
        (ExtensionTwistOrder.two_factor_sum h₂ one_ne_zero hc hc1)

/-- The nonzero cubic map has fibers of size three. -/
private theorem cube_row (h₃ : 3 ∣ Fintype.card K - 1) (x : Kˣ) (z : ℤ) :
    (∑ y : K, if (x : K)^3 = y^3 then z else 0) = 3 * z := by
  let g := (powMonoidHom 3 : Kˣ →* Kˣ).rangeRestrict
  have H := MarkedScales.sum_cubes h₃ (fun u => if g x = u then z else 0)
  rw [MarkedScales.sum_zero_units]
  simp only [zero_pow (by decide : 3 ≠ 0), ite_eq_right (pow_ne_zero 3 x.ne_zero), zero_add]
  have eq (y : Kˣ) : g x = g y ↔ (x : K)^3 = (y : K)^3 := by
    change g x = g y ↔ ((x^3 : Kˣ) : K) = ((y^3 : Kˣ) : K)
    exact Subtype.ext_iff.trans Units.ext_iff
  change (∑ y : Kˣ, if g x = g y then z else 0) = _ at H
  simp only [eq, sum_ite_eq, mem_univ, ite_true] at H
  exact H

/-- Total second moment before dividing out the common cube-coset size. -/
theorem twist_square_sum (h₂ : ringChar K ≠ 2) (h₃ : 3 ∣ Fintype.card K - 1) :
    (∑ t : Kˣ, twist (t : K) ^ 2) =
      2 * (Fintype.card K : ℤ) * (Fintype.card K - 1) := by
  let q : ℤ := Fintype.card K
  have collapse (x : K) :
      (∑ t : K, ∑ y : K, quadraticChar K (1 + t * x^3) * quadraticChar K (1 + t * y^3)) =
        ∑ y : K, if x^3 = y^3 then q else 0 := by
    rw [sum_comm]
    simp_rw [twist_pair h₂]
    rw [sum_sub_distrib, ← mul_sum, quadraticChar_sum_zero h₂, mul_zero, sub_zero]
  have all : (∑ t : K, twist t ^ 2) = q + (q - 1) * (3 * q) := by
    simp_rw [twist, neg_sq, sq, sum_mul, mul_sum]
    rw [sum_comm]
    simp_rw [collapse]
    rw [MarkedScales.sum_zero_units]
    simp_rw [cube_row h₃]
    have hz : (∑ y : K, if (0 : K)^3 = y^3 then q else 0) = q := by
      simp [@eq_comm K 0]
    rw [hz, sum_const, card_univ, nsmul_eq_mul, Fintype.card_units]
    simp [q, Nat.cast_sub (Fintype.card_pos (α := K))]
  rw [MarkedScales.sum_zero_units, show twist (0:K) = -q by simp [twist,q]] at all
  dsimp [q] at all
  linarith

/-- If 1,g,g² represent the cube cosets, their three twist values
occur with equal multiplicity in sums indexed by the units. -/
private theorem coset_sum (g : Kˣ)
    (hg : ∀ t : Kˣ, ∃ d : Kˣ, t = d^3 ∨ t = d^3*g ∨ t = d^3*g^2)
    (F : ℤ → ℤ) :
    (Fintype.card Kˣ : ℤ) * (F (twist (1:K)) + F (twist (g:K)) +
      F (twist ((g^2 : Kˣ) : K))) = 3 * ∑ t : Kˣ, F (twist (t : K)) := by
  let f (t : Kˣ) := F (twist (t:K))
  have inv (d t : Kˣ) : f (d^3*t) = f t := by
    have H := Equiv.sum_comp (Equiv.mulLeft₀ (d:K) d.ne_zero)
      (fun x => quadraticChar K (1 + (t:K)*x^3))
    have step (x : K) : (t:K) * ((Equiv.mulLeft₀ (d:K) d.ne_zero) x)^3 =
        ((d^3*t : Kˣ) : K) * x^3 := by
      change (t:K) * ((d:K)*x)^3 = _
      rw [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow]
      ring
    simp_rw [step] at H
    unfold f twist
    rw [H]
  have cycle (t : Kˣ) : f t + f (g*t) + f (g^2*t) = f 1 + f g + f (g^2) := by
    obtain ⟨d,hd|hd|hd⟩ := hg t
    · have h := inv d 1
      rw [mul_one] at h
      rw [hd, h, mul_comm g, mul_comm (g^2), inv, inv]
    · rw [hd, show g*(d^3*g) = d^3*g^2 by simp only [pow_succ, pow_zero, one_mul]; ac_rfl,
        show g^2*(d^3*g) = g^3*(d^3*1) by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl, inv, inv, inv, inv]
      ring
    · rw [hd, show g*(d^3*g^2) = g^3*(d^3*1) by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl,
        show g^2*(d^3*g^2) = g^3*(d^3*g) by simp only [pow_succ, pow_zero, one_mul]; ac_rfl, inv, inv, inv, inv, inv]
      ring
  have shift (r : Kˣ) : (∑ t, f (r*t)) = ∑ t, f t := Equiv.sum_comp (Equiv.mulLeft r) f
  have H := sum_congr (s₁ := univ) rfl (fun t _ => cycle t)
  rw [sum_add_distrib, sum_add_distrib, shift, shift, sum_const, card_univ, nsmul_eq_mul] at H
  change _ * (f 1 + f g + f (g^2)) = 3 * ∑ t, f t
  linarith

theorem twist_moments (h₂ : ringChar K ≠ 2) (h₃ : 3 ∣ Fintype.card K - 1)
    (g : Kˣ) (hg : ∀ t : Kˣ, ∃ d : Kˣ, t = d^3 ∨ t = d^3*g ∨ t = d^3*g^2) :
    twist (1:K) + twist (g:K) + twist ((g^2 : Kˣ) : K) = 0 ∧
    twist (1:K)^2 + twist (g:K)^2 + twist ((g^2 : Kˣ) : K)^2 = 6 * (Fintype.card K : ℤ) := by
  have hcard : (Fintype.card Kˣ : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have H := coset_sum g hg (fun x => x)
  rw [twist_sum h₂, mul_zero] at H
  refine ⟨(mul_eq_zero.mp H).resolve_left hcard, mul_left_cancel₀ hcard ?_⟩
  rw [coset_sum g hg (fun x => x^2), twist_square_sum h₂ h₃, Fintype.card_units,
      Nat.cast_sub (Fintype.card_pos (α := K)), Nat.cast_one]
  ring

end Twists

/-- t is the sum over all nonsingular scales and r is the sum over
reciprocal orbits. The singleton, when present, has trace -a. -/
theorem class_sum (p m a u v S D η t r : ℤ)
    (size : 6 * m = p - 1) (twists : a + u + v = 0)
    (second : a ^ 2 + u ^ 2 + v ^ 2 = 6 * p)
    (hS : 9 * S ^ 2 = (1 + u) ^ 2) (hD : 9 * D ^ 2 = (1 + v) ^ 2)
    (scales : 2 * t = 8 * m + 4 - 3 * (S ^ 2 + D ^ 2))
    (orbits : 2 * r = t - η * a) :
    12 * r = a ^ 2 + (2 - 6 * η) * a + 6 - 2 * p := by
  linarith

/-- n is the orbit count. The mean mixed fraction is at least one half
iff r + 2 n is nonnegative. Divisibility by 12 of the elliptic group
order rules out the interval between the two roots in the second case. -/
theorem bias (p a η n r : ℤ)
    (residue : (η = 1 ∧ a % 12 = 2) ∨ (η = 0 ∧ a % 12 = 8))
    (count : 12 * n = p - 7 + 6 * η)
    (total : 12 * r = a ^ 2 + (2 - 6 * η) * a + 6 - 2 * p) :
    0 ≤ r + 2 * n ∧ (r + 2 * n = 0 ↔ a = 6 * η - 4) := by
  rcases residue with ⟨rfl, _⟩ | ⟨rfl, ha⟩
  · have eq : 12 * (r + 2 * n) = (a - 2) ^ 2 := by linarith
    constructor
    · nlinarith [sq_nonneg (a - 2)]
    · rw [show (6:ℤ) * 1 - 4 = 2 by norm_num]
      constructor
      · intro h
        have : (a - 2)^2 = 0 := by linarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
      · intro h
        subst a
        norm_num at eq
        omega
  · have eq : 12 * (r + 2 * n) = (a - 2) * (a + 4) := by linarith
    have pos : 0 ≤ (a - 2) * (a + 4) := by
      rcases (show a ≤ -4 ∨ 8 ≤ a by omega) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    constructor
    · linarith
    · have hzero : (a - 2) * (a + 4) = 0 ↔ a = 2 ∨ a = -4 := by
        rw [mul_eq_zero]
        omega
      omega

end TraceCriterion.TraceMean
