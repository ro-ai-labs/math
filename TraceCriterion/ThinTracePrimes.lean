import TraceCriterion.StandardCollision
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The quadratic norm equation at the exceptional traces ±1 defines a prime set of
natural density zero among the primes. -/

namespace TraceCriterion.ThinTracePrimes

open Filter Finset Asymptotics
open scoped Topology

/-- The primes through `N` satisfying the norm equation in the exceptional case. -/
noncomputable def exceptional (N : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE N).filter (fun p => ∃ m : ℕ, 4*p = 1+3*m^2)

/-- Counting admissible integer witnesses gives a uniform square-root bound. -/
theorem card_exceptional_le (N : ℕ) : (exceptional N).card ≤ (4*N).sqrt + 1 := by
  classical
  have sub : exceptional N ⊆ (Finset.range ((4*N).sqrt+1)).image (fun m => (1+3*m^2)/4) := by
    intro p hp
    obtain ⟨hp', m, hm⟩ := Finset.mem_filter.mp (show p ∈ (Nat.primesLE N).filter _ from hp)
    have hpN := Nat.le_of_mem_primesLE hp'
    have hmN : m*m ≤ 4*N := by nlinarith [Nat.zero_le (m*m)]
    refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by have := Nat.le_sqrt.mpr hmN; omega), ?_⟩
    omega
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

private theorem card_real_le {n : ℕ} (hn : 1 ≤ n) :
    ((exceptional n).card : ℝ) ≤ 3 * Real.sqrt n := by
  have h := (Nat.cast_le (α := ℝ)).mpr (card_exceptional_le n)
  have hs := Real.nat_sqrt_le_real_sqrt (a := 4*n)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h hs
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hs
  have h₁ : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast hn
  linarith

private theorem sqrt_div_primeCounting :
    Tendsto (fun n : ℕ => Real.sqrt n / (Nat.primeCounting n : ℝ)) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1/(2:ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have hratio := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
  have hrat := (hsmall.div hratio one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [zero_div] at hrat
  apply hrat.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast]
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hs := Real.sq_sqrt hpos.le
  have hl := Real.log_pos hn'
  have hp : (Nat.primeCounting n : ℝ) ≠ 0 := by
    exact_mod_cast (show Nat.primeCounting n ≠ 0 by rwa [ne_eq, Nat.primeCounting_eq_zero_iff, not_le])
  have hs₀ := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  nlinarith

/-- The ratio to all primes through `N` tends to zero as `N` tends to infinity. -/
theorem natural_density_zero :
    Tendsto (fun n : ℕ => ((exceptional n).card : ℝ) / Nat.primeCounting n) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity))
    (g := fun n : ℕ => 3 * (Real.sqrt n / Nat.primeCounting n))
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (card_real_le hn) (by positivity)
  · simpa only [mul_zero] using sqrt_div_primeCounting.const_mul 3

open TraceCriterion.SexticTwist

variable {p : ℕ} [Fact p.Prime]

private theorem correlation (hp : 7 < p) (a b : ZMod p) :
    ∑ d : ZMod p, quadraticChar (ZMod p) (d+a) * quadraticChar (ZMod p) (d+b) =
      if a=b then (p : ℤ)-1 else -1 := by
  let ch := quadraticChar (ZMod p)
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  by_cases hab : a=b
  · subst b
    simp only [↓reduceIte]
    have he (x : ZMod p) : ch x * ch x = if x=0 then 0 else 1 := by
      by_cases hx : x=0
      · simp [hx, ch]
      · simpa only [← sq, ite_eq_right hx] using quadraticChar_sq_one hx
    change (∑ d : ZMod p, ch (d+a) * ch (d+a)) = _
    refine (Equiv.sum_comp (Equiv.addRight a) (fun x => ch x * ch x)).trans ?_
    simp_rw [he]
    simp [Finset.sum_ite, Finset.filter_ne', Nat.cast_sub (Fact.out : p.Prime).one_le]
  · rw [ite_eq_right hab]
    have h₀ : a-b ≠ 0 := sub_ne_zero.mpr hab
    have ht (x : ZMod p) : ch (x+(a-b)) * ch x = ch (1+(a-b)/x) - (if x=0 then 1 else 0) := by
      by_cases hx : x=0
      · simp [hx, ch]
      · rw [ite_eq_right hx, sub_zero]
        rw [show x+(a-b) = (1+(a-b)/x)*x by field_simp, map_mul, mul_assoc, ← sq,
          quadraticChar_sq_one hx, mul_one]
    have htrans := Equiv.sum_comp (Equiv.addRight b) (fun x => ch (x+(a-b)) * ch x)
    have hsum : ∑ x : ZMod p, ch (1+(a-b)/x) = 0 := by
      let e := (Equiv.inv (ZMod p)).trans ((Equiv.mulLeft₀ (a-b) h₀).trans (Equiv.addLeft 1))
      exact (Equiv.sum_comp e ch).trans (quadraticChar_sum_zero hchar)
    change (∑ d : ZMod p, ch (d+a) * ch (d+b)) = -1
    convert htrans.trans (show (∑ x : ZMod p, ch (x+(a-b)) * ch x) = -1 from by
      simp_rw [ht]; rw [sum_sub_distrib, hsum]; simp) using 1
    apply sum_congr rfl
    intro d _
    change ch (d+a) * ch (d+b) = ch (d+b+(a-b)) * ch (d+b)
    congr 2
    ring

/-- Cardinality of a nonempty cubic fiber at a split prime, including the zero fiber. -/
theorem cube_fiber_card (h₃ : 3 ∣ p-1) (x : ZMod p) :
    (Finset.univ.filter (fun y : ZMod p => y^3=x^3)).card = if x=0 then 1 else 3 := by
  classical
  by_cases hx : x=0
  · subst x
    simp [Finset.filter_eq']
  · rw [ite_eq_right hx]
    let g : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 3
    let e : {y : ZMod p // y^3=x^3} ≃ g ⁻¹' ({g (Units.mk0 x hx)} : Set (ZMod p)ˣ) := {
      toFun := fun y => ⟨Units.mk0 y (by
        intro h
        have he := y.property
        rw [h, zero_pow (by decide : 3 ≠ 0)] at he
        exact (pow_ne_zero _ hx) he.symm), Units.ext y.property⟩
      invFun := fun z => ⟨z.val, congrArg Units.val z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
      Nat.card_congr (MonoidHom.fiberEquivKer g (Units.mk0 x hx)),
      IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card,
      Nat.gcd_eq_right h₃]

/-- The nonzero cubic coefficient twists have total squared trace `2p(p-1)`. -/
theorem trace_second_moment (hp : 7 < p) (h₃ : 3 ∣ p-1) :
    (∑ d : ZMod p, (trace d)^2) = 2*(p : ℤ)*(p-1) := by
  let ch := quadraticChar (ZMod p)
  have ht (d : ZMod p) : (trace d)^2 = ∑ x : ZMod p, ∑ y : ZMod p,
      ch (d+x^3) * ch (d+y^3) := by
    rw [trace_eq_char_sum hp, neg_sq, sq, sum_mul]
    simp_rw [mul_sum]
    simp [ch, add_comm]
  simp_rw [ht]
  rw [sum_comm]
  have inner (x : ZMod p) : (∑ d : ZMod p, ∑ y : ZMod p, ch (d+x^3)*ch (d+y^3)) =
      (if x=0 then 1 else 3 : ℤ)*(p : ℤ) - p := by
    rw [sum_comm]
    simp_rw [show ∀ y : ZMod p, (∑ d : ZMod p, ch (d+x^3)*ch (d+y^3)) =
      (if y^3=x^3 then (p : ℤ) else 0)-1 from by
        intro y; rw [correlation hp]; by_cases h : x^3=y^3 <;> simp [h, eq_comm]]
    rw [sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const,
      card_univ, ZMod.card, cube_fiber_card h₃]
    split_ifs <;> simp
  simp_rw [inner]
  rw [sum_sub_distrib, ← sum_mul, sum_ite, sum_const, sum_const, sum_const]
  simp [Finset.filter_eq', Finset.filter_ne', Nat.cast_sub (Fact.out : p.Prime).one_le]
  ring

private theorem sum_zero_units (f : ZMod p → ℤ) :
    ∑ d, f d = f 0 + ∑ d : (ZMod p)ˣ, f (d : ZMod p) := by
  let : Fintype (WithZero (ZMod p)ˣ) := inferInstanceAs (Fintype (Option (ZMod p)ˣ))
  have he := (WithZero.withZeroUnitsEquiv (G := ZMod p)).toEquiv.sum_comp f
  change (∑ x : Option (ZMod p)ˣ, _) = _ at he
  rw [Fintype.sum_option] at he
  exact he.symm

private noncomputable def signedTrace (d : (ZMod p)ˣ) : ℤ :=
  quadraticChar (ZMod p) (d : ZMod p) * trace (d : ZMod p)

private theorem signed_moments (hp : 7 < p) (h₃ : 3 ∣ p-1) :
    (∑ d : (ZMod p)ˣ, signedTrace d) = 0 ∧
    (∑ d : (ZMod p)ˣ, signedTrace d ^ 2) = 2 * (p : ℤ) * (p-1) := by
  let ch := quadraticChar (ZMod p)
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hzero : trace (0 : ZMod p) = 0 := by
    rw [trace_eq_char_sum hp, neg_eq_zero]
    suffices ∀ x : ZMod p, ch (x^3) = ch x by
      simp only [add_zero]
      change (∑ x : ZMod p, ch (x^3)) = 0
      simp_rw [this]; exact quadraticChar_sum_zero hc
    intro x
    by_cases h : x=0
    · simp [h]
    · rw [show x^3=x^2*x by ring, map_mul, quadraticChar_sq_one' h, one_mul]
  constructor
  · have hh (x : ZMod p) : (∑ d : ZMod p, ch d * ch (d+x^3)) =
        (if x=0 then (p : ℤ) else 0)-1 := by
      have he := correlation hp (0 : ZMod p) (x^3)
      simp only [add_zero] at he
      by_cases hx : x=0 <;> simp [hx, ch, eq_comm] at * <;> assumption
    have he : (∑ d : ZMod p, ch d * trace d) = 0 := by
      simp_rw [trace_eq_char_sum hp, mul_neg, Finset.mul_sum, add_comm (_^3)]
      rw [sum_neg_distrib, sum_comm]
      change -(∑ x : ZMod p, ∑ d : ZMod p, ch d * ch (d+x^3)) = 0
      simp_rw [hh]
      simp [sum_sub_distrib]
    rw [sum_zero_units] at he
    simpa [ch, signedTrace, hzero] using he
  · have ht := trace_second_moment hp h₃
    rw [sum_zero_units] at ht
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at ht
    have hh (u : (ZMod p)ˣ) := quadraticChar_sq_one u.ne_zero
    simpa only [signedTrace, mul_pow, hh, one_mul] using ht

private abbrev Cubes (p : ℕ) [Fact p.Prime] := (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range
private abbrev Classes (p : ℕ) [Fact p.Prime] := (ZMod p)ˣ ⧸ Cubes p

private noncomputable def classTrace (c : Classes p) : ℤ := signedTrace (Quotient.out c)

private theorem classTrace_mk (hp : 7 < p) (d : (ZMod p)ˣ) : classTrace (d : Classes p) = signedTrace d := by
  let e := Quotient.out (d : Classes p)
  have he : (e : Classes p) = d := Quotient.out_eq _
  obtain ⟨t, ht⟩ := QuotientGroup.eq_iff_div_mem.mp he
  change t^3 = e / d at ht
  have hval := congrArg Units.val (show e = t^3*d by rw [ht, div_mul_cancel])
  change (e : ZMod p) = (t : ZMod p)^3 * (d : ZMod p) at hval
  change signedTrace e = signedTrace d
  simp only [signedTrace, hval, trace_mul_cube hp _ _ t.ne_zero, map_mul, map_pow]
  have hch := quadraticChar_sq_one t.ne_zero
  linear_combination (quadraticChar (ZMod p) (d : ZMod p) * trace (d : ZMod p)) *
    (quadraticChar (ZMod p) (t : ZMod p) ^ 2 + 1) * hch

private theorem sum_over_classes (f : Classes p → ℤ) :
    (∑ d : (ZMod p)ˣ, f (d : Classes p)) = (Nat.card (Cubes p) : ℤ) * ∑ c, f c := by
  classical
  let g := QuotientGroup.mk' (Cubes p)
  have hc (c : Classes p) : Fintype.card {u : (ZMod p)ˣ // g u = c} = Nat.card (Cubes p) := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (g ⁻¹' ({c} : Set (Classes p))) = _
    rw [Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective (QuotientGroup.mk'_surjective _) c),
      QuotientGroup.ker_mk']
  change ∑ d, f (g d) = _
  rw [← Fintype.sum_fiberwise' g f, Finset.mul_sum]
  apply sum_congr rfl
  intro c _
  simp [hc c]

private theorem class_moments (hp : 7 < p) (h₃ : 3 ∣ p-1) :
    (∑ c : Classes p, classTrace c) = 0 ∧
    (∑ c : Classes p, classTrace c ^ 2) = 6 * (p : ℤ) := by
  obtain ⟨hs, hq⟩ := signed_moments hp h₃
  simp_rw [← classTrace_mk hp] at hs hq
  rw [sum_over_classes] at hs
  rw [sum_over_classes (fun c => classTrace c^2)] at hq
  have hcard : Nat.card (Cubes p) = (p-1)/3 := by
    rw [Cubes, IsCyclic.card_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card,
      Nat.gcd_eq_right h₃]
  have hpos : 0 < (Nat.card (Cubes p) : ℤ) := by rw [hcard]; exact_mod_cast (show 0 < (p-1)/3 by omega)
  have hp' : (p : ℤ)-1 = 3 * (Nat.card (Cubes p) : ℤ) := by
    rw [hcard]
    have he := congrArg (fun t : ℕ => (t : ℤ)) (show p-1 = 3*((p-1)/3) by omega)
    simpa only [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using he
  rw [hp'] at hq
  exact ⟨(mul_eq_zero.mp hs).resolve_left hpos.ne', (mul_left_cancel₀ hpos.ne' (hq.trans (by ring)))⟩

/-- The Eisenstein norm identity for short-curve traces, from the first two character moments
over the three cubic twist classes. -/
theorem trace_norm_form (hp : 7 < p) (h₃ : 3 ∣ p-1) {d : ZMod p} (hd : d ≠ 0) :
    ∃ r : ℤ, 4*(p:ℤ) = trace d ^ 2 + 3*r^2 := by
  classical
  have hcard : Fintype.card (Classes p) = 3 := by
    rw [← Nat.card_eq_fintype_card]
    change (Cubes p).index = 3
    rw [Cubes, IsCyclic.index_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card,
      ZMod.card, Nat.gcd_eq_right h₃]
  let c : Classes p := (Units.mk0 d hd : (ZMod p)ˣ)
  let e₀ := Fintype.equivFinOfCardEq hcard
  let e := e₀.trans (Equiv.swap (e₀ c) 0)
  have he : e.symm 0 = c := by apply e.injective; simp [e]
  let A := classTrace c
  let B := classTrace (e.symm 1)
  let C := classTrace (e.symm 2)
  obtain ⟨hl, hq⟩ := class_moments hp h₃
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three] at hl
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three] at hq
  rw [he] at hl hq
  change A + B + C = 0 at hl
  change A ^ 2 + B ^ 2 + C ^ 2 = 6 * (p : ℤ) at hq
  have hb : A ^ 2 = trace d ^ 2 := by
    dsimp only [A, c]
    rw [classTrace_mk hp]
    change (quadraticChar (ZMod p) d * trace d)^2=trace d^2
    rw [mul_pow, quadraticChar_sq_one hd, one_mul]
  have H : (B-C)^2 = 3*(4*(p:ℤ)-trace d ^ 2) := by nlinarith [congrArg (fun z : ℤ => z^2) (show A = -(B+C) by omega)]
  have hthree : Prime (3 : ℤ) := by norm_num
  have hdiv : (3:ℤ) ∣ B-C := hthree.dvd_of_dvd_pow (n := 2) ⟨_, H⟩
  obtain ⟨r, hr⟩ := hdiv
  rw [hr] at H
  exact ⟨r, by nlinarith⟩

/-- At trace one or minus one, the prime lies in the sparse norm-equation family. -/
theorem norm_of_trace_sq_one (hp : 7 < p) (h₃ : 3 ∣ p-1) {d : ZMod p} (hd : d ≠ 0)
    (ha : trace d ^ 2 = 1) : ∃ m : ℕ, 4*p = 1 + 3*m^2 := by
  obtain ⟨r,hr⟩ := trace_norm_form hp h₃ hd
  rw [ha] at hr
  refine ⟨r.natAbs, ?_⟩
  exact_mod_cast (show 4*(p:ℤ) = 1+3*(r.natAbs : ℤ)^2 by rwa [Int.natCast_natAbs, sq_abs])

open MarkedScales

/-- At admissible primes where `-5` is a nonsquare, equal marked counts force the
varying elliptic factor to have integer trace `-χ(-1)`. -/
theorem exceptional_marked_trace {k : ℕ} (hp : 7 < p) (hpk : p=6*k+1)
    {b : ZMod p} (hb : b ≠ 0) (hn : ∀ u : CubeOrbit (ZMod p), b + (u.val : ZMod p) ≠ 0)
    (u v : CubeOrbit (ZMod p)) (hu : (u.val : ZMod p) = -1) (hv : (v.val : ZMod p) = 5/4)
    (hns : ¬ IsSquare (-5 : ZMod p)) (hm : marked b u = marked b v) :
    trace (-(b^4)) = -quadraticChar (ZMod p) (-1) := by
  let ch := quadraticChar (ZMod p)
  have hsmall (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hn hnp) ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have h₂ : (2 : ZMod p) ≠ 0 := hsmall 2 (by decide) (by omega)
  have h₄ : (4 : ZMod p) ≠ 0 := hsmall 4 (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := hsmall 5 (by decide) (by omega)
  have h₃ : 3 ∣ p-1 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hratio : ch (-(4/5)) = -1 := by
    have he : -(4/5 : ZMod p) = (-5) * (2/5)^2 := by field_simp; ring
    rw [he, map_mul, quadraticChar_sq_one' (div_ne_zero h₂ h₅), mul_one, quadraticChar_neg_one_iff_not_isSquare]
    exact hns
  have hc : ch (5/4) = -ch (-1) := by
    have he : (-1 : ZMod p) = -(4/5)*(5/4) := by field_simp
    calc
      _ = -(ch (-(4/5)) * ch (5/4)) := by rw [hratio]; ring
      _ = -ch (-1) := by rw [he, map_mul]
  obtain ⟨z, hz⟩ := v.property
  change z^3 = v.val at hz
  let t : ZMod p := -(z : ZMod p)⁻¹
  have ht0 : t ≠ 0 := neg_ne_zero.mpr (inv_ne_zero z.ne_zero)
  have ht : t^3 = -(4/5) := by
    have hvz : (z : ZMod p)^3 = 5/4 := (congrArg Units.val hz).trans hv
    simp only [t, Odd.neg_pow (by decide : Odd 3), inv_pow, hvz, inv_div]
  have hct : ch t = -1 := by
    have he : ch (t^3) = ch t := by rw [show t^3=t^2*t by ring,map_mul,quadraticChar_sq_one' ht0,one_mul]
    rw [← he, ht, hratio]
  have htr : trace (4*b^4/5) = -trace (-b^4) := by
    rw [show 4*b^4/5=t^3*(-b^4) by rw [ht]; ring, trace_mul_cube hp _ _ ht0, hct, neg_one_mul]
  have hq₃ : 3 ∣ Fintype.card (ZMod p)-1 := by simpa using h₃
  have h₁ := six_mul_marked b u hchar hq₃ hb hn
  have h₂' := six_mul_marked b v hchar hq₃ hb hn
  rw [hm, hu, h₂', hv] at h₁
  change _ + ch (5/4) + _ = _ + ch (-1) + _ at h₁
  rw [hc] at h₁
  have hred := congrArg (Int.cast (R := ZMod p)) h₁
  simp only [Int.cast_add, Int.cast_neg] at hred
  obtain ⟨hc₁,hc₂⟩ := StandardCollision.reduced_trace_formulas hp hpk hb
  rw [hc₁,hc₂] at hred
  have htw := congrArg (Int.cast (R := ZMod p)) htr
  simp only [Int.cast_neg, trace_mod_six_mul_add_one hp hpk] at htw
  have H : ((trace (-b^4) + ch (-1) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_add, trace_mod_six_mul_add_one hp hpk]
    apply mul_left_cancel₀ h₂
    rw [mul_zero]
    linear_combination htw - hred
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H
  obtain ⟨s,hs⟩ := trace_norm_form hp h₃ (neg_ne_zero.mpr (pow_ne_zero 4 hb))
  have hap : |trace (-b^4)| < (p : ℤ)-1 := by
    by_contra! h
    have hh := mul_self_le_mul_self (show (0:ℤ) ≤ p-1 by omega) h
    nlinarith [sq_abs (trace (-b^4)),sq_nonneg s,show (8:ℤ) ≤ p by exact_mod_cast hp]
  have hch : |ch (-1)| = 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p)≠0)) with h | h <;> simp [ch,h]
  have hh := abs_add_le (trace (-b^4)) (ch (-1))
  rw [hch] at hh
  have hbound : (trace (-b^4) + ch (-1)).natAbs < (p : ℤ).natAbs := by
    exact_mod_cast (show ((trace (-b^4) + ch (-1)).natAbs : ℤ) < ((p : ℤ).natAbs : ℤ) by
      rw [Int.natCast_natAbs, Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg _)]; omega)
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hbound
  change trace (-b^4) = -ch (-1)
  omega

open scoped Classical in
/-- Prime density zero for the actual short-curve trace exceptions, uniformly in the
nonzero coefficient, for primes congruent to `1 mod 3`. -/
theorem trace_exceptions_density_zero (S : Set ℕ)
    (hS : ∀ p ∈ S, ∃ (_ : Fact p.Prime), 7 < p ∧ 3 ∣ p-1 ∧ ∃ d : ZMod p, d ≠ 0 ∧ trace d ^ 2 = 1) :
    Tendsto (fun n : ℕ => (((Nat.primesLE n).filter (fun p => p ∈ S)).card : ℝ) / Nat.primeCounting n)
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity))
    (g := fun n : ℕ => ((exceptional n).card : ℝ) / Nat.primeCounting n) _ natural_density_zero
  apply Eventually.of_forall
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hpn,hps⟩ := mem_filter.mp hp
  obtain ⟨hprime,hp,h₃,d,hd,ht⟩ := hS p hps
  exact mem_filter.mpr ⟨hpn, norm_of_trace_sq_one hp h₃ hd ht⟩

/-- Exceptional primes for the two marked counts in the paper. The scale witnesses are
elements of the subgroup of cubes, hence include admissibility of `5/4`. -/
def MarkedException (p : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime), 7 < p ∧ p % 3 = 1 ∧ (∀ x : ZMod p, x^3 ≠ 7) ∧
    ¬ IsSquare (-5 : ZMod p) ∧ ∃ u v : CubeOrbit (ZMod p),
      (u.val : ZMod p) = -1 ∧ (v.val : ZMod p) = 5/4 ∧ marked 7 u = marked 7 v

open scoped Classical in
/-- The extra equalities of marked counts at nonsquare `-5` contribute zero natural
density among all primes. -/
theorem marked_exceptions_density_zero :
    Tendsto (fun n : ℕ => (((Nat.primesLE n).filter MarkedException).card : ℝ) / Nat.primeCounting n)
      atTop (𝓝 0) := by
  apply trace_exceptions_density_zero {p | MarkedException p}
  rintro p ⟨hprime,hp,hmod,hcube,hns,u,v,hu,hv,hm⟩
  have h₃ : 3 ∣ p-1 := by omega
  have hodd := hprime.out.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hodd
  have hk : p = 6*((p-1)/6)+1 := by omega
  have hb : (7 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 7 p).1 h
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 7) hp) this
  have hn (w : CubeOrbit (ZMod p)) : 7 + (w.val : ZMod p) ≠ 0 := by
    obtain ⟨z,hz⟩ := w.property
    change z^3 = w.val at hz
    rw [← hz, Units.val_pow_eq_pow_val]
    intro h
    apply hcube (-(z : ZMod p))
    linear_combination -h
  have he := exceptional_marked_trace hp hk hb hn u v hu hv hns hm
  refine ⟨hprime,hp,h₃,-(7:ZMod p)^4,neg_ne_zero.mpr (pow_ne_zero _ hb), ?_⟩
  rw [he, neg_sq, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]

end TraceCriterion.ThinTracePrimes
