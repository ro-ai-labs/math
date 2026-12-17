import TraceCriterion.ArbitraryScaleReconstruction

/-! Quadratic traces at cubed secp256k1 scales from the measured ground trace
and the sign of the scale. -/

namespace TraceCriterion.Secp256k1MarkedReconstruction

open Secp256k1 MarkedScales ArbitraryScaleReconstruction

/-- At a cubed scale, its sixth-power residue symbol is the quadratic character
of its cube root. -/
theorem sign_of_cube (a : F) : (a^3)^(p/6) = a^(p/2) := by
  rw [← pow_mul, show 3*(p/6) = p/2 by decide]

theorem sign_cases {c : F} (hc : c ≠ 0) (hcube : ∃ a : F, a^3=c) :
    c^(p/6)=1 ∨ c^(p/6) = -1 := by
  obtain ⟨a,rfl⟩ := hcube
  rw [sign_of_cube]
  exact ZMod.pow_div_two_eq_neg_one_or_one p (fun h => hc (by simp [h]))

private theorem sign_cubed {a : F} {n : ℕ} (h : a^n=1 ∨ a^n = -1) :
    a^n=a^(n*3) := by
  rw [pow_mul]
  rcases h with he | he <;> rw [he] <;> norm_num

private theorem prime_character {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (z : ZMod q) :
    (quadraticChar (ZMod q) z : ZMod q) = z^(q/2) := by
  rw [quadraticChar_eq_pow_of_char_ne_two' (by rwa [ZMod.ringChar_zmod_n]), ZMod.card]

/-- The same sign can be read directly from the quadratic character of the scale. -/
theorem sign_eq_character {c : F} (hc : c ≠ 0) (hcube : ∃ a : F, a^3=c) :
    c^(p/6) = (quadraticChar F c : F) :=
  (sign_cubed (sign_cases hc hcube)).trans
    ((congrArg (fun n : ℕ => c^n) (show (p/6)*3 = p/2 by decide)).trans
      (prime_character (q := p) (by decide) c).symm)

private theorem values (c : F) :
    let v := SingleCartierCoefficient.H c (p/2) (p/3)
    cartierValues 7 c = (omega^2*v, omega*c^(p/6)*v) := by
  have hw : (7:F)^(p/3) = omega := seven_cubic_character
  simp only [cartierValues, show 2*(p/2)-p/3 = (p/3)*2 by decide,
    show p/2-p/3 = p/6 by decide, pow_mul, hw]

private theorem ground_sum {q : ℕ} [Fact q.Prime] (hp : 7 < q) (hs : q%3=1)
    {b c : ZMod q} (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1) :
    (sexticTrace b c : ZMod q) = (cartierValues b c).1 + (cartierValues b c).2 := by
  have gr := ((ground_candidate_iff hp hb hc hc1 _).mpr rfl).2
  rw [ite_eq_left hs] at gr
  exact gr.2

private theorem field_identities {R : Type*} [Field R] (w e v s t : R)
    (gs : s = w^2*v + w*e*v) (qt : t = (w^2*v)^2+(w*e*v)^2)
    (pl : (w^2)^2+w^2 = -(w^2+w)^2) (mn : 3*((w^2)^2+w^2) = (w^2+ -w)^2) :
    (e=1 → t = -s^2) ∧ (e = -1 → 3*t = s^2) := by
  rw [← add_mul] at gs
  rw [mul_pow, mul_pow (w*e), ← add_mul] at qt
  constructor
  · intro h
    rw [gs, qt, h, mul_one, mul_pow, neg_mul_eq_neg_mul, pl]
  · intro h
    rw [gs, qt, h, mul_neg_one, neg_sq, ← mul_assoc, mul_pow, mn]

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
local notation "ι" => algebraMap F K

/-- The two sign classes give characteristic residues for the actual second trace
in terms of the measured ground trace, and share the same residue modulo twelve. -/
theorem residues (hK : Fintype.card K = p^2) {c : F} (hc : c ≠ 0) (hc1 : c ≠ 1)
    (hcube : ∃ a : F, a^3=c) :
    let s := sexticTrace (7:F) c
    let t := sexticTrace (ι 7) (ι c)
    t ≡ 10 [ZMOD 12] ∧ (c^(p/6)=1 → (t : F) = -(s : F)^2) ∧
      (c^(p/6) = -1 → 3*(t : F) = (s : F)^2) := by
  dsimp only
  have hs : p%3=1 := by decide
  have hp : 7 < p := by decide
  have hn : (7:F) ≠ 0 := by decide
  have hm := QuadraticOrbitCount.points_mod_twelve_of_noncube K hK hp hn
    (fun ⟨x,hx⟩ => seven_noncube x hx) hc hcube
  have g := ground_sum hp hs hn hc hc1
  have q := second_mod_p K hp hK hn hc
  rw [ite_eq_left hs] at q
  let v := SingleCartierCoefficient.H c (p/2) (p/3)
  have he := values c
  change cartierValues 7 c = (omega^2*v, omega*c^(p/6)*v) at he
  rw [he] at g q
  constructor
  · change ((Fintype.card K : ℤ)+1-sexticPoints (ι 7) (ι c))%12 = 10%12
    rw [hK, Int.sub_emod, hm, Int.add_emod, show ((p^2 : ℕ) : ℤ)%12=1 by decide]
    decide
  · exact field_identities omega (c^(p/6)) v _ _ g q (by decide +kernel) (by decide +kernel)

/-- A candidate quadratic trace uses only the measured ground trace, the scale
sign, the shared residue modulo twelve, and the genus-two Weil interval. -/
def Candidate (c : F) (s t : ℤ) : Prop :=
  |t| ≤ 4*(p:ℤ) ∧ t ≡ 10 [ZMOD 12] ∧
    (c^(p/6)=1 → (t:F) = -(s:F)^2) ∧ (c^(p/6) = -1 → 3*(t:F) = (s:F)^2)

/-- The class and the ground trace select a unique second trace in the Weil interval. -/
theorem candidate_iff (hK : Fintype.card K = p^2) {c : F} (hc : c ≠ 0) (hc1 : c ≠ 1)
    (hcube : ∃ a : F, a^3=c) (hw : |sexticTrace (ι 7) (ι c)| ≤ 4*(p:ℤ)) (t : ℤ) :
    Candidate c (sexticTrace (7:F) c) t ↔ t = sexticTrace (ι 7) (ι c) := by
  have hr := residues K hK hc hc1 hcube
  have ha : Candidate c (sexticTrace (7:F) c) (sexticTrace (ι 7) (ι c)) := ⟨hw,hr⟩
  refine ⟨fun h => ?_, fun he => (congrArg (Candidate c (sexticTrace (7:F) c)) he).mpr ha⟩
  apply QuadraticTraceLift.unique_in_weil_interval (by decide : 0 < p) (by decide +kernel)
    (h.2.1.trans hr.1.symm) _ h.1 hw
  rcases sign_cases hc hcube with he | he
  · exact (h.2.2.1 he).trans (hr.2.1 he).symm
  · exact mul_left_cancel₀ (by decide : (3:F) ≠ 0) ((h.2.2.2 he).trans (hr.2.2 he).symm)

end TraceCriterion.Secp256k1MarkedReconstruction
