import TraceCriterion.Secp256k1ScaleRigidity
import TraceCriterion.Secp256k1MarkedNumerator
import Mathlib.Combinatorics.Pigeonhole

/-! Multiplicity of the zeta function as the marked scale varies over the secp256k1 base field. -/
namespace TraceCriterion.Secp256k1ScaleMultiplicity

open Finset Secp256k1 MarkedScales DegreeFiveWeilBridge WeilTraceReconstruction

/-- Cubed scale parameters that are also squares, parametrized without repetitions. -/
abbrev Scale := ↥(powMonoidHom 6 : Fˣ →* Fˣ).range

private abbrev value (c : Scale) : F := c.val

private theorem scale_root (c : Scale) : ∃ a : F, a ≠ 0 ∧ a^6 = value c := by
  obtain ⟨u,hu⟩ := c.property
  exact ⟨(u:F),u.ne_zero,congrArg Units.val hu⟩

private theorem scale_ne_one {c : Scale} (hc : c ≠ 1) : value c ≠ 1 :=
  fun h => hc (Subtype.ext (Units.ext h))

private noncomputable abbrev trace (c : Scale) := sexticTrace (7:F) (value c)

private theorem trace_mod_twelve (c : Scale) : trace c % 12 = 4 := by
  obtain ⟨a,ha,ha₆⟩ := scale_root c
  have he : (a^2)^3 = value c := by rw [← pow_mul]; exact ha₆
  have H := Secp256k1MarkedNumerator.ground_eq_marked (a^2) (pow_ne_zero _ ha)
  change sexticTrace (7:F) ((a^2)^3) = _ at H
  rw [he, quadraticChar_sq_one' ha] at H
  obtain ⟨k,hk⟩ := marked_even (7:F) (StandardCollision.cubeScale (a^2) (pow_ne_zero _ ha))
  rw [hk,Nat.cast_add] at H
  change sexticTrace (7:F) (value c) % 12 = 4
  have hp : (p:ℤ)%12 = 7 := by decide
  omega

private abbrev radius : ℤ := (2^128-1)/6

private theorem large_trace_fiber {A : Type*} [Finite A] (identity : A) (f : A → ℤ)
    (number : Nat.card A = (p-1)/6)
    (residue : ∀ c, f c % 12 = 4) (bound : ∀ c, c ≠ identity → (f c)^2 ≤ 4*(p:ℤ)) :
    ∃ S : Finset A, 2^127 < S.card ∧ (∀ c ∈ S, c ≠ identity) ∧
      ∀ c ∈ S, ∀ d ∈ S, f c = f d := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let scales := (univ : Finset A).erase identity
  let indices := Finset.Icc (-radius) radius
  let index (c : A) := (f c - 4)/12
  have encode (c : A) : f c = 12 * index c + 4 := by
    have := residue c
    dsimp only [index]
    omega
  have admissible (c : A) (hc : c ∈ scales) : c ≠ identity := by
    simpa only [scales, mem_erase, mem_univ, and_true] using hc
  have covers (c : A) (hc : c ∈ scales) : index c ∈ indices := by
    have hb : (f c)^2 ≤ 4*(p:ℤ) := bound c (admissible c hc)
    have hh : 4*(p:ℤ) < (2^129:ℤ)^2 := by decide
    have lower : -(2^129:ℤ) < f c := by
      by_contra! h
      nlinarith only [hb,hh,mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2^129) (show (2^129:ℤ) ≤ -f c by linarith)]
    have upper : f c < (2^129:ℤ) := by
      by_contra! h
      nlinarith only [hb,hh,mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2^129) h]
    have := encode c
    apply mem_Icc.mpr
    dsimp only [radius]
    omega
  have size : scales.card = (p-1)/6-1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card, number]
  have slots : indices.card = (2^128-1)/3 := by
    rw [Int.card_Icc]
    decide
  have small : indices.card * 2^127 < scales.card := by rw [slots,size]; decide
  obtain ⟨j,_,hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to covers small
  refine ⟨scales.filter (fun c => index c = j),hj,?_,?_⟩
  · intro c hc
    exact admissible c (mem_of_mem_filter c hc)
  · intro c hc d hd
    have h₁ : index c = j := (Finset.mem_filter.mp hc).2
    have h₂ : index d = j := (Finset.mem_filter.mp hd).2
    exact (encode c).trans (by rw [h₁, ← h₂, ← encode d])

private theorem sixths_card (q : ℕ) [Fact q.Prime] (hq : 6 ∣ q-1) :
    Nat.card (powMonoidHom 6 : (ZMod q)ˣ →* (ZMod q)ˣ).range = (q-1)/6 := by
  rw [IsCyclic.card_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card,
    Nat.gcd_eq_right hq]

/-- The square-scale elliptic quotient bound forces more than 2^127 distinct
nonidentity parameters to share one ground trace. -/
theorem many_equal_traces
    (bound : ∀ c : Scale, c ≠ 1 → (sexticTrace (7:F) (c.val:F))^2 ≤ 4*(p:ℤ)) :
    ∃ S : Finset Scale, 2^127 < S.card ∧ (∀ c ∈ S, c ≠ 1) ∧
      ∀ c ∈ S, ∀ d ∈ S, sexticTrace (7:F) (c.val:F) = sexticTrace (7:F) (d.val:F) := by
  exact large_trace_fiber (1:Scale) trace (sixths_card p (by decide)) trace_mod_twelve bound

/-- Every parameter in the same large family gives the same zeta series.
The geometric inputs are the ordinary genus-two Weil data and the square-scale trace bound. -/
theorem many_equal_zeta_series
    (bound : ∀ c : Scale, c ≠ 1 → (sexticTrace (7:F) (c.val:F))^2 ≤ 4*(p:ℤ))
    (weil : ∀ c : Scale, c ≠ 1 → GenusTwoWeilRoots p (chartTrace (7:F) (c.val:F))) :
    ∃ S : Finset Scale, 2^127 < S.card ∧ (∀ c ∈ S, c ≠ 1) ∧
      ∀ c ∈ S, ∀ d ∈ S, ExtensionAgreement.zetaSeries p 1 7 (c.val:F) =
        ExtensionAgreement.zetaSeries p 1 7 (d.val:F) := by
  obtain ⟨S,hS,hn,hs⟩ := many_equal_traces bound
  refine ⟨S,hS,hn,?_⟩
  intro c hc d hd
  have cube (v : Scale) : ∃ t : F, t^3=value v := by
    obtain ⟨a,_,H⟩ := scale_root v
    exact ⟨a^2, by rw [← pow_mul]; exact H⟩
  apply (Secp256k1ScaleRigidity.zeta_iff_ground c.val.ne_zero d.val.ne_zero
    (scale_ne_one (hn c hc)) (scale_ne_one (hn d hd)) (cube c) (cube d)
    (weil c (hn c hc)) (weil d (hn d hd))).mpr
  simpa only [sexticTrace, sub_right_inj] using hs c hc d hd

end TraceCriterion.Secp256k1ScaleMultiplicity
