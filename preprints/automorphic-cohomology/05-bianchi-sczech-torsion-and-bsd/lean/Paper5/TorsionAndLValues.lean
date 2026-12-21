import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

import Paper4.BianchiCupProducts

/-!
# Paper 05 — Algebra for integral cup products and reduction

The connecting homomorphism in this module measures how elements of the
cup lattice with divisible free component can contribute to torsion after
reduction. Its construction and exactness use only abelian group theory.

The remaining lemmas check supporting character, parity, discriminant and
point identities. The ten statements compared with the standalone challenge
are in `Paper5/Solution.lean`. The presentation, matrix calculations, group
actions and applications to elliptic curves are treated in the manuscript.
-/

namespace Paper5.TorsionAndLValues

section ConnectingMap

/-!
Let p : H → L be the projection to the free lattice, I the integral cup
image and T the kernel of p. With J = I ∩ T, the connecting homomorphism
on q-torsion in L/pI takes values in T/(J + qT). The argument below
works for every surjective homomorphism of abelian groups.
-/

variable {H L : Type*} [AddCommGroup H] [AddCommGroup L]
variable (p : H →+ L) (I : AddSubgroup H) (q : ℕ)

/-- Elements killed by q in the quotient of L by the projected cup lattice. -/
abbrev freeCupDefect : AddSubgroup (L ⧸ I.map p) := (nsmulAddMonoidHom q).ker

/-- The denominator J + qT in T. -/
def torsionCupDenominator : AddSubgroup p.ker :=
  I.comap p.ker.subtype ⊔ (nsmulAddMonoidHom q).range

/-- The lift h represents x in L/pI, and t + qh belongs to I. -/
def representsDefect (x : freeCupDefect p I q) (t : p.ker) : Prop :=
  ∃ h : H, QuotientAddGroup.mk' (I.map p) (p h) = x.val ∧ t.val + q • h ∈ I

variable {p I q}

/-- Any two lifts of a class yield the same residue modulo J + qT. -/
theorem defect_independent {x : freeCupDefect p I q} {t u : p.ker}
    (ht : representsDefect p I q x t) (hu : representsDefect p I q x u) :
    t - u ∈ torsionCupDenominator p I q := by
  obtain ⟨h, hx, hi⟩ := ht
  obtain ⟨k, kx, ki⟩ := hu
  obtain ⟨m, hm, pm⟩ := AddSubgroup.mem_map.mp
    (QuotientAddGroup.eq_iff_sub_mem.mp (hx.trans kx.symm))
  let v : p.ker := ⟨m - (h - k), by simp [AddMonoidHom.mem_ker, pm]⟩
  apply AddSubgroup.mem_sup.mpr
  refine ⟨t - u - q • v, ?_, q • v, ⟨v, rfl⟩, sub_add_cancel _ _⟩
  change t.val - u.val - q • (m - (h - k)) ∈ I
  rw [show t.val - u.val - q • (m - (h - k)) =
    (t.val + q • h) - (u.val + q • k) - q • m by simp only [nsmul_sub]; abel]
  exact I.sub_mem (I.sub_mem hi ki) (I.nsmul_mem hm q)

/-- Replacing a representative by a congruent one only changes the lift. -/
theorem defect_change_lift {x : freeCupDefect p I q} {t u : p.ker}
    (ht : representsDefect p I q x t) (hu : u - t ∈ torsionCupDenominator p I q) :
    representsDefect p I q x u := by
  obtain ⟨h, hx, hi⟩ := ht
  obtain ⟨j, hj, z, hz, he⟩ := AddSubgroup.mem_sup.mp hu
  obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp hz
  have hv : p v.val = 0 := v.property
  refine ⟨h - v.val, by simpa [hv] using hx, ?_⟩
  have hu' : u.val = j.val + q • v.val + t.val := by
    exact congrArg Subtype.val (sub_eq_iff_eq_add.mp he.symm)
  rw [hu', nsmul_sub, show j.val + q • v.val + t.val + (q • h - q • v.val) =
    j.val + (t.val + q • h) by abel]
  exact I.add_mem hj hi

variable (p I q)

/-- Existence of a lift for every class killed by q. -/
theorem defect_lift_exists (hp : Function.Surjective p) (x : freeCupDefect p I q) :
    ∃ t : p.ker, representsDefect p I q x t := by
  obtain ⟨l, hl⟩ := QuotientAddGroup.mk'_surjective (I.map p) x.val
  obtain ⟨h, rfl⟩ := hp l
  have hq : QuotientAddGroup.mk' (I.map p) (q • p h) = 0 := by
    rw [map_nsmul, hl]
    exact x.property
  obtain ⟨i, hi, pi⟩ := AddSubgroup.mem_map.mp (QuotientAddGroup.eq_zero_iff _ |>.mp hq)
  refine ⟨⟨i - q • h, by simp [AddMonoidHom.mem_ker, pi]⟩, h, hl, ?_⟩
  simpa using hi

/-- Connecting homomorphism (L/pI)[q] → T/(J + qT). -/
noncomputable def cupConnecting (hp : Function.Surjective p) :
    freeCupDefect p I q →+ (p.ker ⧸ torsionCupDenominator p I q) := by
  let t (x : freeCupDefect p I q) := (defect_lift_exists p I q hp x).choose
  have ht (x : freeCupDefect p I q) : representsDefect p I q x (t x) :=
    (defect_lift_exists p I q hp x).choose_spec
  refine AddMonoidHom.mk' (fun x => QuotientAddGroup.mk' _ (t x)) ?_
  intro x y
  rw [← map_add]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply defect_independent (ht (x+y))
  obtain ⟨h, hx, hi⟩ := ht x
  obtain ⟨k, ky, ki⟩ := ht y
  refine ⟨h+k, by rw [map_add, map_add, hx, ky]; rfl, ?_⟩
  change (t x).val + (t y).val + q • (h + k) ∈ I
  rw [nsmul_add, add_add_add_comm]
  exact I.add_mem hi ki

/-- The connecting homomorphism takes exactly the classes represented by t. -/
theorem cupConnecting_eq_iff (hp : Function.Surjective p)
    (x : freeCupDefect p I q) (t : p.ker) :
    cupConnecting p I q hp x = QuotientAddGroup.mk' _ t ↔ representsDefect p I q x t := by
  have h := (defect_lift_exists p I q hp x).choose_spec
  change QuotientAddGroup.mk' _ _ = _ ↔ _
  constructor
  · intro he
    exact defect_change_lift h (QuotientAddGroup.eq_iff_sub_mem.mp he.symm)
  · intro ht
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (defect_independent h ht)

/-- Exactness on the left. The kernel consists of classes lifted from (H/I)[q]. -/
theorem cupConnecting_kernel (hp : Function.Surjective p) (x : freeCupDefect p I q) :
    x ∈ (cupConnecting p I q hp).ker ↔
      ∃ h : H, QuotientAddGroup.mk' (I.map p) (p h) = x.val ∧ q • h ∈ I := by
  simpa [AddMonoidHom.mem_ker, representsDefect] using cupConnecting_eq_iff p I q hp x 0

/-- Exactness on the right. A class in T/(J + qT) occurs precisely when its
representative lies in I + qH. -/
theorem cupConnecting_image (hp : Function.Surjective p) (t : p.ker) :
    QuotientAddGroup.mk' _ t ∈ (cupConnecting p I q hp).range ↔
      t.val ∈ I ⊔ (nsmulAddMonoidHom q).range := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h, _, hi⟩ := (cupConnecting_eq_iff p I q hp x t).mp hx
    exact AddSubgroup.mem_sup.mpr ⟨_, hi, _, ⟨-h, rfl⟩, by simp⟩
  · intro ht
    obtain ⟨i, hi, z, hz, he⟩ := AddSubgroup.mem_sup.mp ht
    obtain ⟨k, rfl⟩ := AddMonoidHom.mem_range.mp hz
    have htk : t.val + q • (-k) ∈ I := by simp [← he, hi]
    have hq : q • p (-k) ∈ I.map p :=
      ⟨_, htk, by simp [show p t.val = 0 from t.property]⟩
    let x : freeCupDefect p I q := ⟨QuotientAddGroup.mk' _ (p (-k)), by
      change q • QuotientAddGroup.mk' (I.map p) (p (-k)) = 0
      rw [← map_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hq⟩
    exact ⟨x, (cupConnecting_eq_iff p I q hp x t).mpr ⟨-k, rfl, htk⟩⟩

end ConnectingMap

section Paper5TorsionAndLValues

/-- **No group is a union of two proper subgroups.**
If `H₁, H₂ ≤ G` satisfy `∀ g : G, g ∈ H₁ ∨ g ∈ H₂`, then `H₁ = G` or `H₂ = G`. -/
theorem paper5_no_group_union_two_proper_subgroups {G : Type*} [Group G]
    (H₁ H₂ : Subgroup G) (hcov : ∀ g : G, g ∈ H₁ ∨ g ∈ H₂) :
    (∀ g : G, g ∈ H₁) ∨ (∀ g : G, g ∈ H₂) := by
  by_contra h
  have h1 : ∃ g₁ : G, g₁ ∉ H₁ := by
    by_contra hn; exact h (Or.inl fun g => by by_contra hg; exact hn ⟨g, hg⟩)
  have h2 : ∃ g₂ : G, g₂ ∉ H₂ := by
    by_contra hn; exact h (Or.inr fun g => by by_contra hg; exact hn ⟨g, hg⟩)
  rcases h1 with ⟨g₁, hg₁⟩
  rcases h2 with ⟨g₂, hg₂⟩
  have hg₁_in₂ : g₁ ∈ H₂ := (hcov g₁).resolve_left hg₁
  have hg₂_in₁ : g₂ ∈ H₁ := (hcov g₂).resolve_right hg₂
  rcases hcov (g₁ * g₂) with h12 | h12
  · have : g₁ ∈ H₁ := by
      have := H₁.mul_mem h12 (H₁.inv_mem hg₂_in₁)
      simpa [mul_assoc] using this
    exact hg₁ this
  · have : g₂ ∈ H₂ := by
      have := H₂.mul_mem (H₂.inv_mem hg₁_in₂) h12
      simpa [mul_assoc] using this
    exact hg₂ this

/-- **Cross-term parity under the exchange of two factors.**
Under the swap `(u, v) ↔ (u', v')`, the symmetric cross-cup `ω(u, v') + ω(v, u')` transforms with
eigenvalue `-1` (`Sym² V₀`), while the alternating cross-cup `ω(u, v') - ω(v, u')` transforms with
eigenvalue `+1` (`⋀² V₀`). -/
theorem paper5_cross_term_atkin_lehner_parity_splitting {R : Type*} [CommRing R]
    (u₁ u₂ v₁ v₂ u₁' u₂' v₁' v₂' : R) :
    let ω : R → R → R → R → R := fun a₁ a₂ b₁ b₂ => a₁ * b₂ - a₂ * b₁
    (ω u₁' u₂' v₁ v₂ + ω v₁' v₂' u₁ u₂ = -(ω u₁ u₂ v₁' v₂' + ω v₁ v₂ u₁' u₂')) ∧
    (ω u₁' u₂' v₁ v₂ - ω v₁' v₂' u₁ u₂ = (ω u₁ u₂ v₁' v₂' - ω v₁ v₂ u₁' u₂')) := by
  intro ω
  constructor <;> (dsimp only [ω]; ring)

/-- **Character inner products for `A₅`, `S₄` and `S₃ × S₃`.**
Exact integer character inner products certifying `mult(1, ⋀² V₀) = 0` in all three rings,
`mult(sgn⊗sgn, ⋀² V₉) = 0` on `𝒪_{-7}`, and `mult(V₃ε, Sym² V₆) = 1`, `mult(V₃ε, ⋀² V₆) = 3`
on `ℤ[i]`, given the character values in the paper. -/
theorem paper5_three_rings_character_sym2_wedge2_tables :
    (1 * (5 * 5) + 15 * (1 * 1) + 20 * ((-1) * (-1)) : ℤ) = 60 ∧
    (1 * ((25 - 5) / 2) + 15 * ((1 - 5) / 2) + 20 * ((1 - (-1)) / 2) : ℤ) = 0 ∧
    (1 * ((25 - 5) / 2) * 5 + 15 * ((1 - 5) / 2) * 1 + 20 * ((1 - (-1)) / 2) * (-1) : ℤ) = 0 ∧
    (1 * ((36 - 6) / 2) + 6 * ((0 - 6) / 2) + 3 * ((4 - 6) / 2) + 8 * ((0 - 0) / 2) + 6 * ((0 - (-2)) / 2) : ℤ) = 0 ∧
    (1 * ((36 + 6) / 2) * 3 + 6 * ((0 + 6) / 2) * (-1) + 3 * ((4 + 6) / 2) * (-1) + 8 * 0 + 6 * ((0 + (-2)) / 2) * 1 : ℤ) = 24 ∧
    (1 * ((36 - 6) / 2) * 3 + 6 * ((0 - 6) / 2) * (-1) + 3 * ((4 - 6) / 2) * (-1) + 8 * 0 + 6 * ((0 - (-2)) / 2) * 1 : ℤ) = 72 ∧
    (1 * ((81 - 9) / 2) + 6 * ((9 - 9) / 2) + 9 * ((1 - 9) / 2) : ℤ) = 0 ∧
    (1 * ((81 - 9) / 2) * 1 + 6 * ((9 - 9) / 2) * (-1) + 9 * ((1 - 9) / 2) * 1 : ℤ) = 0 ∧
    (1 * ((81 + 9) / 2) * 1 + 6 * ((9 + 9) / 2) * (-1) + 9 * ((1 + 9) / 2) * 1 : ℤ) = 36 := by
  norm_num

/-- **Exact Two-Prime Discriminant Non-Square / Square Arithmetic over `ℤ` for `q = 3` and `q = 5`**:
Certifies the exact mod-3 and mod-5 quadratic character witnesses behind the Two-Prime Absolute
Irreducibility proofs for acuspidal `ℤ[i]` level `5+2i` (`q = 3`, `π = -1 ± 2i`) and acuspidal
`ℤ[i]` level `6+i` (`q = 5`, `5 ∤ 37 ± 1`, `π = 3 ± 2i`). -/
theorem paper5_two_prime_discriminant_witnesses :
    -- q = 3 (Z[i] 5+2i): tr=1, det=5 -> disc ≡ 2 (non-square); tr=0, det=5 -> disc ≡ 1 = 1^2
    ((1 : ℤ) ^ 2 - 4 * 5) % 3 = 2 ∧
    ((0 : ℤ) ^ 2 - 4 * 5) % 3 = 1 ∧
    (∀ s : ℤ, (s ^ 2) % 3 ≠ 2) ∧
    -- q = 5 (Z[i] 6+i): tr=3, det=13 -> disc ≡ 2 (non-square); tr=4, det=13 -> disc ≡ 4 = 2^2
    ((3 : ℤ) ^ 2 - 4 * 13) % 5 = 2 ∧
    ((4 : ℤ) ^ 2 - 4 * 13) % 5 = 4 ∧
    (∀ s : ℤ, (s ^ 2) % 5 ≠ 2) := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · intro s
    have h0 : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    have hsq : s ^ 2 % 3 = (s % 3 * (s % 3)) % 3 := by rw [sq, Int.mul_emod]
    rcases h0 with h | h | h <;> (rw [hsq, h]; norm_num)
  · intro s
    have h0 : s % 5 = 0 ∨ s % 5 = 1 ∨ s % 5 = 2 ∨ s % 5 = 3 ∨ s % 5 = 4 := by omega
    have hsq : s ^ 2 % 5 = (s % 5 * (s % 5)) % 5 := by rw [sq, Int.mul_emod]
    rcases h0 with h | h | h | h | h <;> (rw [hsq, h]; norm_num)

/-- **Discriminants and odd-prime denominator tests.**
Certifies over any field `K` of characteristic zero with `i² = -1` the discriminants
of the three curves (`E_{5+4i}^{MISSED}`,
`E_{7+2i}^{MISSED}`, `56b1`), plus exact coprimality of their odd-prime Lutz denominators
(`13² = 169`, `29² = 841`, `17² = 289`) to their numerators. -/
theorem paper5_missed_curves_discriminants_and_lutz_coprimality
    {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1) :
    let disc (a1 a2 a3 a4 a6 : K) : K :=
      let b2 := a1 ^ 2 + 4 * a2;
      let b4 := 2 * a4 + a1 * a3;
      let b6 := a3 ^ 2 + 4 * a6;
      let b8 := a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2;
      -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
    disc (1 + i) (-3 - 2 * i) 0 (2 + 4 * i) (-2 * i) = 32 * i * (5 + 4 * i) ∧
    disc (1 + i) (2 * i) (1 + i) (-1) 0 = -32 * i * (1 - i) * (7 + 2 * i) ∧
    disc (0 : K) (-1) 0 0 (-4) = -7168 ∧
    (Nat.gcd 333 13 = 1 ∧ 13 ^ 2 = 169) ∧
    (Nat.gcd 188 29 = 1 ∧ 29 ^ 2 = 841) ∧
    (Nat.gcd 528 17 = 1 ∧ 17 ^ 2 = 289) := by
  intro disc
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  have hi5 : i ^ 5 = i := by linear_combination (i ^ 3 - i) * hi
  have hi6 : i ^ 6 = -1 := by linear_combination (i ^ 4 - i ^ 2 + 1) * hi
  have hi7 : i ^ 7 = -i := by linear_combination (i ^ 5 - i ^ 3 + i) * hi
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · dsimp only [disc]; ring_nf; rw [hi7, hi6, hi5, hi4, hi3, hi]; ring
  · dsimp only [disc]; ring_nf; rw [hi7, hi6, hi5, hi4, hi3, hi]; ring
  · dsimp only [disc]; norm_num

/-- **Discriminants and membership of the points on the two Gaussian curves.**
The point orders are checked separately in Python. -/
theorem paper5_hit_curves_discriminants_and_torsion
    {R : Type*} [CommRing R] {i : R} (hi : i ^ 2 = -1) :
    let disc (a1 a2 a3 a4 a6 : R) : R :=
      let b2 := a1 ^ 2 + 4 * a2;
      let b4 := 2 * a4 + a1 * a3;
      let b6 := a3 ^ 2 + 4 * a6;
      let b8 := a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2;
      -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
    disc 0 (-6 + 4 * i) 0 (5 + 4 * i) 0 = -1024 * i * (5 + 4 * i) ^ 2 ∧
    (2 + 2 * i) ^ 2 = (1 : R) ^ 3 + (-6 + 4 * i) * 1 ^ 2 + (5 + 4 * i) * 1 ∧
    disc 1 (-1 + 2 * i) 1 (-2 - i) (-i) = 16 * (1 - i) * (7 + 2 * i) ∧
    (0 : R) ^ 2 + 1 * (-i) * 0 + 1 * 0 = (-i) ^ 3 + (-1 + 2 * i) * (-i) ^ 2 + (-2 - i) * (-i) + (-i) := by
  intro disc
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [disc]; ring_nf; rw [hi4, hi3, hi]; ring
  · ring_nf; rw [hi]; ring
  · dsimp only [disc]; ring_nf; rw [hi4, hi3, hi]; ring
  · ring_nf; rw [hi3]; ring

end Paper5TorsionAndLValues

end Paper5.TorsionAndLValues
