/-
  Paper19.CharactersAndBernoulli

  Exact arithmetic of the odd quadratic character `χ_{-11}` (`N = 11`) and odd quartic
  character `χ_4` (`N = 13`, `χ_4(2) = i`), generalized Bernoulli numbers `B_{3, χ}`,
  Gaussian primality of `ϖ_{13} = 2 - 3i`, congruence explanation of the simple pole
  `χ_4(a) a^3 ≡ 1 (mod 2 - 3i)`, conjugate vanishing, and topological `c = 2` smoothing
  factorization `8 + i = (2 - 3i)(1 + 2i)`.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

namespace Paper19

local notation "ℤ[i]" => GaussianInt

/-- Odd quadratic character `χ_{-11} : (ℤ/11ℤ) → ℤ` with `χ_{-11}(3) = +1`. -/
def chi11 (a : ZMod 11) : ℤ :=
  match a.val with
  | 1 | 3 | 4 | 5 | 9 => 1
  | 2 | 6 | 7 | 8 | 10 => -1
  | _ => 0

/-- Odd quartic character `χ_4 : (ℤ/13ℤ) → ℤ[i]` with `χ_4(2) = i` and `χ_4(3) = +1`. -/
def chi13 (a : ZMod 13) : ℤ[i] :=
  match a.val with
  | 1 | 3 | 9 => ⟨1, 0⟩
  | 2 | 5 | 6 => ⟨0, 1⟩
  | 4 | 10 | 12 => ⟨-1, 0⟩
  | 7 | 8 | 11 => ⟨0, -1⟩
  | _ => 0

/-- Distinguished Gaussian prime `ϖ_{13} = 2 - 3i` dividing `13`. -/
def varpi13 : ℤ[i] := ⟨2, -3⟩

/-- Conjugate Gaussian prime `2 + 3i` dividing `13`. -/
def varpi13Conj : ℤ[i] := ⟨2, 3⟩

theorem chi11_three : chi11 3 = 1 := by decide

theorem chi11_odd (a : ZMod 11) : chi11 (-a) = -chi11 a := by
  fin_cases a <;> decide

theorem chi11_mul (a b : ZMod 11) : chi11 (a * b) = chi11 a * chi11 b := by
  fin_cases a <;> fin_cases b <;> decide

theorem chi13_two : chi13 2 = ⟨0, 1⟩ := by decide

theorem chi13_three : chi13 3 = 1 := by decide

theorem chi13_odd (a : ZMod 13) : chi13 (-a) = -chi13 a := by
  fin_cases a <;> decide

theorem chi13_mul (a b : ZMod 13) : chi13 (a * b) = chi13 a * chi13 b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Explicit generalized Bernoulli sum evaluation `11 * B_{3, χ_{-11}} = 198`, giving `B_{3, χ_{-11}} = 18`.
    From `B_{3, χ} = (1/N) ∑ a^3 χ(a) - (3/2) ∑ a^2 χ(a) + (N/2) ∑ a χ(a)`, multiplying by `2 N = 22`
    yields integer identity `2 ∑ a^3 χ(a) - 33 ∑ a^2 χ(a) + 121 ∑ a χ(a) = 2 * 11 * 18 = 396`. -/
theorem bernoulli3_chi11_exact :
    (∑ a : Fin 11,
      (2 * (a.val : ℤ) ^ 3 * chi11 a.val
      - 33 * (a.val : ℤ) ^ 2 * chi11 a.val
      + 121 * (a.val : ℤ) * chi11 a.val)) = 396 := by
  decide

/-- Generalized Bernoulli sum at `N = 13` multiplied by `2 * 13 = 26`:
    `26 * B_{3, χ_4} = 2 * (162 + 360 i) = 324 + 720 i`, i.e., `B_{3, χ_4} = (162 + 360 i) / 13`. -/
theorem bernoulli3_chi13_exact :
    (∑ a : Fin 13,
      ((2 * (a.val : ℤ) ^ 3 - 39 * (a.val : ℤ) ^ 2 + 169 * (a.val : ℤ) : ℤ) : ℤ[i]) *
        chi13 a.val) = ⟨324, 720⟩ := by
  decide

/-- Rational-to-Gaussian pole identity: `(162 + 360i)(2 - 3i) = 13 * 18 * (6 + i)`,
    hence `B_{3, χ_4} = 18(6 + i)/(2 - 3i)`. -/
theorem bernoulli3_chi13_pole_identity :
    (⟨162, 360⟩ : ℤ[i]) * varpi13 = ((13 * 18 : ℤ) : ℤ[i]) * ⟨6, 1⟩ := by
  decide

private lemma isUnit_of_norm_eq_one (c : ℤ[i]) (hc : c.norm = 1) : IsUnit c := by
  refine ⟨⟨c, star c, ?_, ?_⟩, rfl⟩
  · ext <;> dsimp [Zsqrtd.norm] at hc ⊢ <;> linarith
  · ext <;> dsimp [Zsqrtd.norm] at hc ⊢ <;> linarith

/-- Helper: any `x : ℤ[i]` whose norm `.natAbs` is prime in `ℕ` is `Prime` in `ℤ[i]`. -/
theorem gaussian_prime_of_norm_prime (x : ℤ[i]) (hp : x.norm.natAbs.Prime) : Prime x := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hmul : (u : ℤ[i]).norm * ((u⁻¹ : ℤ[i]ˣ) : ℤ[i]).norm = 1 := by
      rw [← Zsqrtd.norm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Zsqrtd.norm_one]
    have hnu : (u : ℤ[i]).norm = 1 ∨ (u : ℤ[i]).norm = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul |>.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    rw [hu] at hnu
    have hp1 : x.norm.natAbs = 1 := by rcases hnu with h | h <;> omega
    exact hp.ne_one hp1
  · intro a b hab
    have hmul : x.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
      rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul⟩ with ha | ha
    · left
      have ha_nonneg : 0 ≤ a.norm := GaussianInt.norm_nonneg a
      exact isUnit_of_norm_eq_one a (by omega)
    · right
      have hb : b.norm.natAbs = 1 := by
        have hpos : 0 < x.norm.natAbs := hp.pos
        nlinarith
      have hb_nonneg : 0 ≤ b.norm := GaussianInt.norm_nonneg b
      exact isUnit_of_norm_eq_one b (by omega)

theorem varpi13_norm : varpi13.norm = 13 := by decide

theorem varpi13_prime : Prime varpi13 :=
  gaussian_prime_of_norm_prime varpi13 (by decide)

theorem varpi13Conj_prime : Prime varpi13Conj :=
  gaussian_prime_of_norm_prime varpi13Conj (by decide)

theorem varpi13_mul_conj : varpi13 * varpi13Conj = (13 : ℤ[i]) := by decide

/-- Cubic residue mechanism for the simple pole at `ϖ_{13} = 2 - 3i`:
    since `χ_4(2) = i ≡ 5 = 2^9 (mod ϖ_{13})`, every `a ∈ (ℤ/13ℤ)^×` satisfies
    `χ_4(a) * a^3 ≡ 1 (mod ϖ_{13})`. -/
theorem chi13_cube_equiv_one_mod_varpi13 :
    ∀ a : Fin 13, a.val ≠ 0 →
      varpi13 ∣ (chi13 a.val * ((a.val : ℤ) : ℤ[i]) ^ 3 - 1) := by
  intro a ha
  fin_cases a
  · exact absurd rfl ha
  · exact ⟨⟨0, 0⟩, by decide⟩
  · exact ⟨⟨-2, 1⟩, by decide⟩
  · exact ⟨⟨4, 6⟩, by decide⟩
  · exact ⟨⟨-10, -15⟩, by decide⟩
  · exact ⟨⟨-29, 19⟩, by decide⟩
  · exact ⟨⟨-50, 33⟩, by decide⟩
  · exact ⟨⟨79, -53⟩, by decide⟩
  · exact ⟨⟨118, -79⟩, by decide⟩
  · exact ⟨⟨112, 168⟩, by decide⟩
  · exact ⟨⟨-154, -231⟩, by decide⟩
  · exact ⟨⟨307, -205⟩, by decide⟩
  · exact ⟨⟨-266, -399⟩, by decide⟩

/-- At the conjugate prime `2 + 3i`, the cubic character sum vanishes:
    `∑_{a=1}^{12} χ_4(a) a^3` is divisible by `2 + 3i`. -/
theorem chi13_cube_sum_div_conj :
    varpi13Conj ∣ (∑ a : Fin 13, chi13 a.val * ((a.val : ℤ) : ℤ[i]) ^ 3) := by
  refine ⟨⟨-737, 187⟩, by decide⟩

/-- At `c = 2`, the smoothing factor `2^3 - χ_4(2)⁻¹ = 8 + i` factors cleanly as `(2 - 3i)(1 + 2i)`. -/
theorem c2_smoothing_factorization :
    ((8 : ℤ[i]) - ⟨0, -1⟩) = varpi13 * ⟨1, 2⟩ := by
  decide

end Paper19
