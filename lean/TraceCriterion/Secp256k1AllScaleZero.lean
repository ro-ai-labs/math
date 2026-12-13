import TraceCriterion.Secp256k1MarkedNumerator
import TraceCriterion.Secp256k1ExtensionCounts

/-! # Exact trace vanishing at every nonidentity cubed secp256k1 scale

The two diagonal Cartier entries have ratio a signed primitive cube root.
The even marked count and the elementary fiber bounds show that both entries
are nonzero. Their power sums detect the extension degree modulo six.
-/

namespace TraceCriterion.Secp256k1AllScaleZero

open Secp256k1 MarkedScales Secp256k1MarkedNumerator

/-- The measured ground trace is nonzero even after reduction modulo the characteristic. -/
theorem ground_residue_ne_zero {l : F} (hl : l ≠ 0) (hc1 : l^3 ≠ 1) : (ground l : F) ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have H := ground_eq_marked l hl
  obtain ⟨m,hm⟩ := marked_even (7:F) (StandardCollision.cubeScale l hl)
  rw [hm, Nat.cast_add] at H
  have hbound := ((ArbitraryScaleReconstruction.ground_candidate_iff (by decide : 7 < p)
    (by decide : (7:F) ≠ 0) (pow_ne_zero 3 hl) hc1 _).mpr rfl).1
  change |ground l| ≤ (p:ℤ)+1 at hbound
  rw [abs_le] at hbound
  have hp : (p:ℤ) = 115792089237316195423570985008687907853269984665640564039457584007908834671663 := by decide
  rw [hp] at H hbound hk
  have lower : -1 ≤ k := by omega
  have upper : k ≤ 1 := by omega
  interval_cases k <;> rcases quadraticChar_dichotomy hl with h|h <;> rw [h] at H <;> omega

private theorem coeffPair_entries {q : ℕ} [Fact q.Prime] (b c : ZMod q) {u v : ZMod q}
    (hu : (SexticTraceCoefficients.sextic b c ^ (q/2)).coeff (q-1) = u)
    (hv : (SexticTraceCoefficients.sextic b c ^ (q/2)).coeff (2*(q-1)) = v) :
    (StandardCartierPair.coeffPair b c).1 = u ∧ (StandardCartierPair.coeffPair b c).2 = v :=
  ⟨hu,hv⟩

private theorem cartier_ratio {c : F} (hc : c ≠ 0) (hcu : ∃ l : F, l^3=c) :
    (StandardCartierPair.coeffPair 7 c).2 =
      (quadraticChar F c : F)*omega^2*(StandardCartierPair.coeffPair 7 c).1 := by
  have hw₇ : (7:F)^(p/3) = omega := seven_cubic_character
  obtain ⟨a,b⟩ := SingleCartierCoefficient.entries (h:=p/2) (j:=p/3)
    (by decide : (7:F) ≠ 0) hc (by decide)
  rw [show 3*(p/3) = p-1 by decide, show 2*(p/2)-p/3 = (p/3)*2 by decide,
    pow_mul, hw₇] at a
  rw [show 3*(2*(p/2)-p/3) = 2*(p-1) by decide, show p/2-p/3=p/6 by decide,
    hw₇, Secp256k1MarkedReconstruction.sign_eq_character hc hcu] at b
  obtain ⟨ha,hb⟩ := coeffPair_entries (7:F) c a b
  rw [ha,hb]
  have hw : omega^2*omega^2=omega := by decide
  linear_combination -(quadraticChar F c : F)*SingleCartierCoefficient.H c (p/2) (p/3)*hw

private theorem ground_sum {q : ℕ} [Fact q.Prime] (hq : 2<q) (b c : ZMod q) :
    (sexticTrace b c : ZMod q) =
      (StandardCartierPair.coeffPair b c).1 + (StandardCartierPair.coeffPair b c).2 :=
  SexticTraceCoefficients.sexticTrace_eq_coefficients hq b c

private theorem sign_powers (n : ℕ) :
    ((omega^2)^n ≠ -1) ∧ ((-(omega^2))^n = -1 ↔ n%6=3) := by
  have reduce (x : F) (hx : x^6=1) : x^n = x^(n%6) := by
    conv_lhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul, hx, one_pow, mul_one]
  rw [reduce (omega^2) (by decide), reduce (-(omega^2)) (by decide)]
  have bound := Nat.mod_lt n (by decide : 0<6)
  generalize n%6 = r at *
  interval_cases r <;> decide +kernel

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K] {n : ℕ}

local notation "ι" => algebraMap F K

/-- The extension trace reduced modulo the characteristic vanishes precisely at
nonsquare base scales and degrees congruent to three modulo six. -/
theorem trace_residue_zero_iff (hn : 0<n) (hK : Fintype.card K=p^n) {c : F}
    (hc : c ≠ 0) (hc1 : c ≠ 1) (hcu : ∃ l : F, l^3=c) :
    (sexticTrace (7:K) (ι c) : K) = 0 ↔ quadraticChar F c = -1 ∧ n%6=3 := by
  let a := (StandardCartierPair.coeffPair 7 c).1
  let r := (quadraticChar F c : F)*omega^2
  have hr : (StandardCartierPair.coeffPair 7 c).2 = r*a := cartier_ratio hc hcu
  have ha : a ≠ 0 := by
    intro hz
    obtain ⟨l,hl⟩ := hcu
    have hl0 : l ≠ 0 := by intro hl0; apply hc; rw [← hl,hl0]; norm_num
    have h := ground_sum (by decide : 2<p) (7:F) c
    change _ = a + _ at h
    rw [hr,hz,mul_zero,add_zero,← hl] at h
    exact ground_residue_ne_zero hl0 (hl ▸ hc1) h
  have H := ExtensionTraceResidue.sexticTrace_eq_sum_powers K (by decide : p=6*((p-1)/6)+1)
    (by decide) hn hK (7:F) c
  rw [map_ofNat, hr] at H
  change (sexticTrace (7:K) (ι c) : K) = ι (a^n + (r*a)^n) at H
  rw [H,map_eq_zero,mul_pow,← one_add_mul,mul_eq_zero,or_iff_left (pow_ne_zero n ha),
    add_eq_zero_iff_neg_eq, (eq_comm : (-1 : F) = r^n ↔ r^n = -1)]
  rcases quadraticChar_dichotomy hc with h|h
  · simp [r,h, (sign_powers n).1]
  · simp [r,h, (sign_powers n).2]

/-- The exact zero set for the integer-valued projective trace, uniformly over
all nonidentity base cubed scales and all positive extension degrees. -/
theorem trace_zero_iff (hn : 0<n) (hK : Fintype.card K=p^n) {c : F}
    (hc : c ≠ 0) (hc1 : c ≠ 1) (hcu : ∃ l : F, l^3=c) :
    sexticTrace (7:K) (ι c) = 0 ↔ quadraticChar F c = -1 ∧ n%6=3 := by
  constructor
  · intro h
    exact (trace_residue_zero_iff K hn hK hc hc1 hcu).mp (by rw [h,Int.cast_zero])
  · rintro ⟨hχ,hd⟩
    have hχK : quadraticChar K (ι c) = -1 := by
      apply quadraticChar_neg_one_iff_not_isSquare.mpr
      rintro ⟨t,ht⟩
      have hp := (ExtensionTwistOrder.power_in_extension_iff K (by decide : 0<2)
        (by decide : p=2*(p/2)+1) hK hc).mp ⟨t, by simpa only [sq] using ht.symm⟩
      have hs : c^(p/2) = -1 := by
        have he : c^(p/6) = -1 := by rw [Secp256k1MarkedReconstruction.sign_eq_character hc hcu, hχ]; norm_num
        rw [show p/2 = (p/6)*3 by decide, pow_mul, he]
        norm_num
      rw [hs,orderOf_neg_one,ite_eq_right (by rw [ZMod.ringChar_zmod_n]; decide)] at hp
      omega
    obtain ⟨l,hl⟩ := hcu
    have hl0 : l ≠ 0 := by intro hl0; apply hc; rw [← hl,hl0]; norm_num
    let d := StandardCollision.cubeScale (ι l) ((map_ne_zero ι).mpr hl0)
    have he : (d.val:K) = ι c := by change (ι l)^3 = ι c; rw [← map_pow, hl]
    rw [← he] at hχK ⊢
    exact (Secp256k1ExtensionCounts.all_nonsquare_scales_balanced K hK (by omega) d hχK).1

end TraceCriterion.Secp256k1AllScaleZero
