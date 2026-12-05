import TraceCriterion.SexticTwistTrace
import TraceCriterion.MarkedScales
import Mathlib.Data.Nat.Choose.Lucas

/-! Sextic twist classes and point counts of the varying elliptic factors over finite extensions. -/

namespace TraceCriterion.ExtensionTwistOrder

open Finset

variable {p k n : ℕ} [Fact p.Prime]

/-- The order of the sextic character of the ratio of the two elliptic coefficients. -/
noncomputable def twistOrder (p k : ℕ) [Fact p.Prime] : ℕ :=
  orderOf ((-(4/5) : ZMod p)^k)

private theorem ratio_ne_zero (hp : 7 < p) : (-(4/5) : ZMod p) ≠ 0 := by
  have small (a : ℕ) (ha : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt ha hap ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact neg_ne_zero.mpr (div_ne_zero (small 4 (by decide) (by omega)) (small 5 (by decide) (by omega)))

theorem twistOrder_dvd_six (hp : 7 < p) (hk : p = 6*k+1) : twistOrder p k ∣ 6 := by
  rw [twistOrder, orderOf_dvd_iff_pow_eq_one, ← pow_mul, show k*6 = p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one (ratio_ne_zero hp)

variable {K : Type*} [Field K] [Fintype K]

/-- In a cyclic field unit group of order e times s, the e-th powers are
exactly the nonzero elements killed by s. -/
theorem power_iff {e s : ℕ} (he0 : 0 < e) (hK : Fintype.card K = e*s+1) {a : K} (ha : a ≠ 0) :
    (∃ t : K, t^e = a) ↔ a^s = 1 := by
  have hs : 0 < s := by
    by_contra! h
    have := Fintype.one_lt_card (α := K)
    simp [show s=0 by omega] at hK
    omega
  constructor
  · rintro ⟨t, rfl⟩
    rw [← pow_mul, show e*s = Fintype.card K-1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one t (by rintro rfl; simp [he0.ne'] at ha)
  · intro h
    let u := Units.mk0 a ha
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    obtain ⟨j, hj⟩ : u ∈ Submonoid.powers g := by rw [mem_powers_iff_mem_zpowers]; exact hg u
    change g ^ j = u at hj
    have he : (g ^ j) ^ s = 1 := by rw [hj]; exact Units.ext h
    have hd := orderOf_dvd_of_pow_eq_one (by rwa [← pow_mul] at he : g ^ (j*s) = 1)
    have ho : orderOf g = e*s := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hK]
      omega
    rw [ho] at hd
    obtain ⟨l, hl⟩ := Nat.dvd_of_mul_dvd_mul_right hs hd
    refine ⟨(g^l : Kˣ), ?_⟩
    change (((g^l)^e : Kˣ) : K) = (u : K)
    rw [← pow_mul, mul_comm l, ← hl, hj]

private abbrev geom (p n : ℕ) : ℕ := ∑ i ∈ range n, p^i

omit [Fact p.Prime] in
private theorem split_card {e : ℕ} (hk : p = e*k+1) (n : ℕ) : p^n = e*(k*geom p n)+1 := by
  have he := geom_sum_mul_add (e*k) n
  rw [← hk] at he
  simpa only [geom, mul_left_comm, mul_assoc, mul_comm] using he.symm

private theorem geom_power (a : ZMod p) (n : ℕ) : a^(geom p n) = a^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, geom_sum_succ, pow_add, pow_one, pow_mul, ZMod.pow_card, pow_succ]
    exact congrArg (· * a) ih

variable (K) [Algebra (ZMod p) K]

/-- The order of the e-th power residue symbol controls precisely when a
base-field element acquires an e-th root in an extension. -/
theorem power_in_extension_iff {e : ℕ} (he : 0 < e) (hk : p = e*k+1)
    (hK : Fintype.card K = p^n) {a : ZMod p} (ha : a ≠ 0) :
    (∃ t : K, t^e = algebraMap (ZMod p) K a) ↔ orderOf (a^k) ∣ n := by
  let ι := algebraMap (ZMod p) K
  change (∃ t : K, t^e = ι a) ↔ _
  rw [power_iff he (hK.trans (split_card hk n)) ((map_ne_zero ι).mpr ha),
    ← map_pow, ← map_one ι, ι.injective.eq_iff, pow_mul, geom_power,
    orderOf_dvd_iff_pow_eq_one]

omit [Fintype K] in
private theorem map_ratio : algebraMap (ZMod p) K (-(4/5)) = -(4/5) := by
  rw [map_neg, map_div₀, map_ofNat, map_ofNat]

/-- The ratio of the two coefficients becomes a sixth power exactly in
extension degrees divisible by its sextic character order. -/
theorem sixth_power_iff_order_dvd (hp : 7 < p) (hk : p = 6*k+1) (hK : Fintype.card K = p^n) :
    (∃ t : K, t^6 = -(4/5)) ↔ twistOrder p k ∣ n := by
  rw [← map_ratio (p := p) K]
  exact power_in_extension_iff K (by decide : 0<6) hk hK (ratio_ne_zero hp)

variable {K} [DecidableEq K]

/-- The affine square-root fibers of the short model, with the point at infinity. -/
noncomputable def points (d : K) : ℤ := 1 + ∑ x : K, MarkedScales.fiberSize (x^3+d)

/-- Scaling abscissae by t² and ordinates by t³ preserves the point count. -/
theorem points_mul_sixth (d t : K) (ht : t ≠ 0) : points (t^6*d) = points d := by
  unfold points
  congr 1
  let e := Equiv.mulLeft₀ (t^2) (pow_ne_zero _ ht)
  rw [← Equiv.sum_comp e (fun x => MarkedScales.fiberSize (x^3+t^6*d))]
  apply sum_congr rfl
  intro x _
  change MarkedScales.fiberSize ((t^2*x)^3+t^6*d) = _
  rw [show (t^2*x)^3+t^6*d = (t^3)^2*(x^3+d) by ring]
  unfold MarkedScales.fiberSize
  congr 1
  apply Finset.card_bij' (fun y _ => (t^3)⁻¹*y) (fun y _ => t^3*y)
  · intro y _
    field_simp
  · intro y _
    field_simp
  · intro y hy
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hy ⊢
    rw [mul_pow,hy]
    field_simp
  · intro y hy
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hy ⊢
    rw [mul_pow,hy]

private theorem points_eq_of_root {b : K} (hp : 7 < p) (h : ∃ t : K, t^6 = -(4/5)) :
    points (4*b^4/5) = points (-b^4) := by
  obtain ⟨t,ht⟩ := h
  have hr : (-(4/5) : K) ≠ 0 := by
    rw [← map_ratio (p := p) K]
    exact (map_ne_zero _).mpr (ratio_ne_zero hp)
  have ht0 : t ≠ 0 := by rintro rfl; exact hr (by simpa using ht.symm)
  rw [show 4*b^4/5 = t^6*(-b^4) by rw [ht]; ring, points_mul_sixth _ _ ht0]

/-- At every degree divisible by the twist order, the two integer elliptic
point counts agree. The parameter may belong to the extension itself. -/
theorem split_points_eq (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hp : 7 < p) (hk : p = 6*k+1) (hK : Fintype.card K = p^n)
    (b : K) (hd : twistOrder p k ∣ n) : points (4*b^4/5) = points (-b^4) :=
  points_eq_of_root hp ((sixth_power_iff_order_dvd K hp hk hK).mpr hd)

/-- Cubing permutes the field whenever its cardinality is two modulo three. -/
theorem cube_bijective_of_card_mod_three (hi : Fintype.card K % 3 = 2) :
    Function.Bijective (fun x : K => x^3) := by
  have hc : (Nat.card Kˣ).Coprime 3 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  apply Finite.surjective_iff_bijective.mp
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨u, hu⟩ := hc.pow_left_bijective.surjective (Units.mk0 x hx)
  exact ⟨u, congrArg Units.val hu⟩

private theorem points_eq_sum (hchar : ringChar K ≠ 2) (d : K) :
    points d = 1 + (Fintype.card K : ℤ) + ∑ x : K, quadraticChar K (x^3+d) := by
  simp only [points, MarkedScales.fiberSize, quadraticChar_card_sqrts hchar, sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

/-- At odd inert degrees, cubing permutes the field and the trace vanishes. -/
theorem points_of_card_mod_three (hchar : ringChar K ≠ 2) (hi : Fintype.card K % 3 = 2)
    (d : K) : points d = Fintype.card K + 1 := by
  let e := Equiv.ofBijective (fun x : K => x^3) (cube_bijective_of_card_mod_three hi)
  have he := Equiv.sum_comp e (fun x => quadraticChar K (x+d))
  have hshift : (∑ i : K, quadraticChar K (i+d)) = ∑ i : K, quadraticChar K i :=
    Equiv.sum_comp (Equiv.addRight d) _
  rw [points_eq_sum hchar, show (∑ x : K, quadraticChar K (x^3+d)) = _ from he,
    hshift, quadraticChar_sum_zero hchar]
  ring

omit [Fact p.Prime] in
theorem odd_inert_power (hi : p % 3 = 2) (hn : Odd n) : p^n % 3 = 2 := by
  obtain ⟨l,rfl⟩ := hn
  have hp : p ≡ 2 [MOD 3] := hi
  have h2 : p^2 ≡ 1 [MOD 3] := (hp.pow 2).trans (by decide)
  have h := (h2.pow l).mul hp
  change p^(2*l+1) ≡ 2 [MOD 3]
  rw [pow_succ, pow_mul]
  simpa only [one_pow,one_mul] using h

/-- A translated inverse converts the two-factor quadratic character sum
into the sum of the character on the field. Its pole contributes the sole correction. -/
theorem two_factor_sum (hchar : ringChar K ≠ 2) {b c : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (hc1 : c ≠ 1) : (∑ u : K, quadraticChar K ((b+u)*(b+c*u))) = -quadraticChar K c := by
  let r := b/c-b
  have hr : r ≠ 0 := by
    change b/c-b ≠ 0
    intro he
    have H := (div_eq_iff hc).mp (sub_eq_zero.mp he)
    exact hc1 (mul_left_cancel₀ hb (by simpa using H.symm : b*c=b*1))
  let e := (((Equiv.addRight b).trans (Equiv.inv K)).trans (Equiv.mulLeft₀ r hr)).trans
    (Equiv.addRight 1)
  have summand (u : K) : quadraticChar K ((b+u)*(b+c*u)) =
      quadraticChar K c * quadraticChar K (e u) - (if u = -b then quadraticChar K c else 0) := by
    change _ = _ * quadraticChar K (r*(u+b)⁻¹+1) - _
    by_cases hu : u = -b
    · simp [hu]
    · have hden : u+b ≠ 0 := fun h => hu (eq_neg_of_add_eq_zero_left h)
      have he : (b+u)*(b+c*u) = c*(u+b)^2*(r*(u+b)⁻¹+1) := by
        dsimp [r]
        field_simp [hc, hden]
        ring
      rw [he, map_mul, map_mul, quadraticChar_sq_one' hden, mul_one,
        ite_eq_right_iff.mpr (fun he => (hu he).elim), sub_zero]
  simp_rw [summand]
  rw [sum_sub_distrib, ← mul_sum, Equiv.sum_comp e, quadraticChar_sum_zero hchar]
  simp

/-- At odd inert degrees every nonsingular member of the marked sextic
family has q+1 chart points, including the infinity fiber. -/
theorem sextic_points_of_card_mod_three (hchar : ringChar K ≠ 2) (hi : Fintype.card K % 3 = 2)
    {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1) :
    MarkedScales.sexticPoints b c = Fintype.card K + 1 := by
  let e := Equiv.ofBijective (fun x : K => x^3) (cube_bijective_of_card_mod_three hi)
  have he := Equiv.sum_comp e (fun u : K => quadraticChar K ((b+u)*(b+c*u)))
  simp only [MarkedScales.sexticPoints, MarkedScales.fiberSize, quadraticChar_card_sqrts hchar,
    sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [show (∑ x : K, quadraticChar K ((b+x^3)*(b+c*x^3))) = _ from he,
    two_factor_sum hchar hb hc hc1]
  ring

/-- The two genus-two integer counts are q+1 at every odd inert degree. -/
theorem odd_inert_sextic_counts (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod p) K] (hp : 7 < p) (hi : p % 3 = 2) (hn : Odd n)
    (hK : Fintype.card K = p^n) {b : K} (hb : b ≠ 0) :
    MarkedScales.sexticPoints b (-1) = Fintype.card K + 1 ∧
    MarkedScales.sexticPoints b (5/4) = Fintype.card K + 1 := by
  let : CharP K p := charP_of_injective_algebraMap' (ZMod p) p
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K p]; omega
  have hq : Fintype.card K % 3 = 2 := hK ▸ odd_inert_power hi hn
  have small (a : ℕ) (ha : 0 < a) (hap : a < p) : (a : K) ≠ 0 := by
    intro he
    exact Nat.not_dvd_of_pos_of_lt ha hap ((CharP.cast_eq_zero_iff K p _).mp he)
  have h2 : (2 : K) ≠ 0 := small 2 (by decide) (by omega)
  have h4 : (4 : K) ≠ 0 := small 4 (by decide) (by omega)
  have h5 : (5 : K) ≠ 0 := small 5 (by decide) (by omega)
  have hm : (-1 : K) ≠ 1 := by intro h; apply h2; linear_combination -h
  have hf : (5/4 : K) ≠ 1 := by
    intro h
    have hh := (div_eq_iff h4).mp h
    exact one_ne_zero (by linear_combination hh : (1 : K) = 0)
  exact ⟨sextic_points_of_card_mod_three hchar hq hb (neg_ne_zero.mpr one_ne_zero) hm,
    sextic_points_of_card_mod_three hchar hq hb (div_ne_zero h5 h4) hf⟩

/-- Over even-degree extensions at an inert prime every nonzero base-field
element acquires a sixth root: six divides p+1. -/
theorem even_inert_sixth_power (K : Type*) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hp : 7 < p) (hi : p % 3 = 2) (hn : Even n) (hK : Fintype.card K = p^n)
    {a : ZMod p} (ha : a ≠ 0) : ∃ t : K, t^6 = algebraMap (ZMod p) K a := by
  obtain ⟨l,hl⟩ := hn
  obtain ⟨v,hv⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  let j := p/6+1
  have hj : p+1 = 6*j := by dsimp [j]; omega
  have hp2 : p^2 = 6*((p-1)*j)+1 := by
    have H := Nat.sub_add_cancel (by omega : 1 ≤ p)
    calc
      p^2 = (p-1)*(p+1)+1 := by nlinarith
      _ = 6*((p-1)*j)+1 := by rw [hj]; ring
  have hcard : Fintype.card K = 6*(((p-1)*j)*geom (p^2) l)+1 := by
    rw [hK, show n = 2*l by omega, pow_mul, split_card hp2]
  apply (power_iff (by decide : 0<6) hcard ((map_ne_zero _).mpr ha)).mpr
  rw [← map_pow, mul_assoc, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, map_one]

/-- At inert primes the two elliptic factors have equal integer counts over every extension. -/
theorem inert_points_eq (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hp : 7 < p) (hi : p % 3 = 2) (hK : Fintype.card K = p^n) (b : K) :
    points (4*b^4/5) = points (-b^4) := by
  rcases Nat.even_or_odd n with he | ho
  · apply points_eq_of_root hp
    rw [← map_ratio (p := p) K]
    exact even_inert_sixth_power K hp hi he hK (ratio_ne_zero hp)
  · let : CharP K p := charP_of_injective_algebraMap' (ZMod p) p
    have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K p]; omega
    have hmod := hK ▸ odd_inert_power hi ho
    rw [points_of_card_mod_three hchar hmod, points_of_card_mod_three hchar hmod]

/-- The extension binomial coefficient has the same pair of digits at each
place. Lucas's theorem identifies its residue with a power of the ground
field coefficient. -/
private theorem repeated_choose (hk : p = 6*k+1) (n : ℕ) :
    (((3*(k*geom p n)).choose (2*(k*geom p n)) : ℕ) : ZMod p) =
      ((3*k).choose (2*k) : ZMod p)^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    let s := geom p n
    have hstep (c : ℕ) : c*(k*geom p (n+1)) = c*k + p*(c*(k*s)) := by
      rw [geom,geom_sum_succ]
      change c*(k*(p*s+1)) = _
      ring
    let A := 3*(k*s)
    let B := 2*(k*s)
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 3*k+p*A) (k := 2*k+p*B))
    have mod_digit (a b : ℕ) (ha : a<p) : (a+p*b)%p = a := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt ha]
    have div_digit (a b : ℕ) (ha : a<p) : (a+p*b)/p = b := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0<p),Nat.div_eq_of_lt ha,zero_add]
    rw [hstep 3, hstep 2]
    change (((3*k+p*A).choose (2*k+p*B) : ℕ) : ZMod p) = _
    rw [h,mod_digit _ _ (by omega),mod_digit _ _ (by omega),
      div_digit _ _ (by omega),div_digit _ _ (by omega),Nat.cast_mul]
    change _ * (((3*(k*geom p n)).choose (2*(k*geom p n)) : ℕ) : ZMod p) = _
    rw [ih,pow_succ']

private theorem sum_pow_pos {j : ℕ} (hj : 0 < j) :
    ∑ x : K, x^j = if Fintype.card K-1 ∣ j then -1 else 0 := by
  let : Fintype (WithZero Kˣ) := inferInstanceAs (Fintype (Option Kˣ))
  have h := (WithZero.withZeroUnitsEquiv (G := K)).toEquiv.sum_comp (fun x => x^j)
  change (∑ x : Option Kˣ, _) = _ at h
  rw [← h,Fintype.sum_option]
  change (0 : K)^j + ∑ x : Kˣ, (x : K)^j = _
  rw [zero_pow hj.ne',zero_add,FiniteField.sum_pow_units]

private theorem cube_moment {s i : ℕ} (hK : Fintype.card K = 6*s+1) (hs : 0<s) (hi : i ≤ 3*s) :
    (∑ x : K, x^(3*i)) = if i=2*s then -1 else 0 := by
  by_cases hi0 : i=0
  · simp [hi0, Nat.ne_of_gt hs]
  rw [sum_pow_pos (by omega : 0<3*i)]
  congr 1
  apply propext
  constructor
  · rintro ⟨j,hj⟩
    rw [show Fintype.card K-1=6*s by omega] at hj
    by_cases hj0 : j=0
    · simp [hj0] at hj; omega
    by_cases hj1 : j=1
    · simp [hj1] at hj; omega
    have bound := Nat.mul_le_mul_left (6*s) (show 2≤j by omega)
    omega
  · rintro rfl
    exact ⟨1,by omega⟩

private theorem char_sum_residue {s : ℕ} (hchar : ringChar K ≠ 2) (hK : Fintype.card K = 6*s+1)
    (d : K) : ((∑ x : K, quadraticChar K (x^3+d) : ℤ) : K) =
      -((3*s).choose (2*s) : K)*d^s := by
  have hs : 0<s := by have := Fintype.one_lt_card (α := K); omega
  have hh : Fintype.card K / 2 = 3*s := by omega
  rw [Int.cast_sum]
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hchar, hh, add_pow, ← pow_mul]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single (2*s)]
  · rw [cube_moment hK hs (by omega), ite_eq_left rfl, show 3*s-2*s = s by omega]
    ring
  · intro j hj hjk
    rw [mem_range] at hj
    simp [cube_moment hK hs (by omega : j ≤ 3*s), hjk]
  · intro h
    simp only [mem_range] at h
    omega

/-- At split primes greater than seven the integer projective counts of the
two elliptic factors agree exactly in degrees divisible by the twist order. -/
theorem split_points_iff (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hp : 7 < p) (hk : p=6*k+1) (hK : Fintype.card K=p^n) {b : K} (hb : b≠0) :
    points (4*b^4/5) = points (-b^4) ↔ twistOrder p k ∣ n := by
  refine ⟨?_, split_points_eq K hp hk hK b⟩
  let : CharP K p := charP_of_injective_algebraMap' (ZMod p) p
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K p]; omega
  let s := k*geom p n
  have hq : Fintype.card K = 6*s+1 := hK.trans (split_card hk n)
  have hc : ((3*s).choose (2*s) : K) ≠ 0 := by
    have H := pow_ne_zero n (SexticTwist.choose_ne_zero hk)
    rw [← repeated_choose hk n] at H
    simpa only [map_natCast] using (map_ne_zero (algebraMap (ZMod p) K)).mpr H
  have hd : (-b^4 : K) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hb)
  intro h
  rw [points_eq_sum hchar,points_eq_sum hchar,add_right_inj] at h
  have h' := congrArg (Int.cast (R := K)) h
  rw [char_sum_residue hchar hq,char_sum_residue hchar hq] at h'
  have he := mul_left_cancel₀ (neg_ne_zero.mpr hc) h'
  apply (sixth_power_iff_order_dvd K hp hk hK).mp
  have hr : (-(4/5) : K) ≠ 0 := by
    rw [← map_ratio (p := p) K]
    exact (map_ne_zero _).mpr (ratio_ne_zero hp)
  apply (power_iff (by decide : 0<6) hq hr).mpr
  rw [show (-(4/5) : K) = (4*b^4/5)/(-b^4) by field_simp, div_pow,he,
    div_self (pow_ne_zero _ hd)]

end TraceCriterion.ExtensionTwistOrder
