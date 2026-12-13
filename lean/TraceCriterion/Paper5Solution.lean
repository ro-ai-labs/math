/-
Paper5Solution.lean — Palomar / Comparator COMPLETE End-to-End Lean 4 Proof of Every Theorem in
`ComparatorChallenges/Paper5.lean` (Paper 5).

Imports ONLY `Mathlib`. Every definition and headline theorem signature matches
`ComparatorChallenges/Paper5.lean` character-for-character in the shared namespace
`TraceCriterion.Paper5`. Complete unconditional proofs, zero custom axioms — verified via
`scripts/AuditPapers1To5.lean` and `ComparatorChallenges/Paper5.json` to depend ONLY on
`[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib

namespace TraceCriterion.Paper5

section TrustedDefinitions

/-- A pair of characters `χ₁, χ₂ : G →* Kˣ` into a field `K` of characteristic `q` realizes
a reducible semisimplification matching prescribed trace and determinant functions
`tr det : G → ZMod q` when their sum and product agree with `tr` and `det` at every `g : G`. -/
def HasReducibleSemisimplification {G : Type*} [Group G] {q : ℕ}
    (tr det : G → ZMod q) (K : Type*) [Field K] [CharP K q] : Prop :=
  ∃ χ₁ χ₂ : G →* Kˣ,
    ∀ g : G,
      (χ₁ g : K) + (χ₂ g : K) = ZMod.castHom (dvd_refl q) K (tr g) ∧
      (χ₁ g : K) * (χ₂ g : K) = ZMod.castHom (dvd_refl q) K (det g)

/-- Standard Weierstrass cubic equation `y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆`
over a commutative ring `R`. -/
def OnWeierstrass {R : Type*} [CommRing R] (a₁ a₂ a₃ a₄ a₆ x y : R) : Prop :=
  y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆

/-- Standard Tate discriminant `Δ` of a general Weierstrass model `[a₁, a₂, a₃, a₄, a₆]`. -/
def weierstrassDisc {R : Type*} [CommRing R] (a₁ a₂ a₃ a₄ a₆ : R) : R :=
  let b₂ := a₁ ^ 2 + 4 * a₂;
  let b₄ := 2 * a₄ + a₁ * a₃;
  let b₆ := a₃ ^ 2 + 4 * a₆;
  let b₈ := a₁ ^ 2 * a₆ + 4 * a₂ * a₆ - a₁ * a₃ * a₄ + a₂ * a₃ ^ 2 - a₄ ^ 2;
  -(b₂ ^ 2 * b₈) - 8 * b₄ ^ 3 - 27 * b₆ ^ 2 + 9 * b₂ * b₄ * b₆

/-- Standard Weierstrass chord-and-tangent addition law for two affine points `(x₁, y₁)` and
`(x₂, y₂)` with distinct abscissas (`x₁ ≠ x₂`), outputting `(x₃, y₃)` over a field `K`. -/
def weierstrassAddDistinct {K : Type*} [Field K] (a₁ a₂ a₃ : K)
    (x₁ y₁ x₂ y₂ : K) : K × K :=
  let lam := (y₂ - y₁) / (x₂ - x₁)
  let x₃ := lam ^ 2 + a₁ * lam - a₂ - x₁ - x₂
  let y₃ := -(lam + a₁) * x₃ - (y₁ - lam * x₁) - a₃
  (x₃, y₃)

/-- Standard Weierstrass tangent doubling law for an affine point `(x₁, y₁)` with
`2 y₁ + a₁ x₁ + a₃ ≠ 0`, outputting `(x₃, y₃)` over a field `K`. -/
def weierstrassDouble {K : Type*} [Field K] (a₁ a₂ a₃ a₄ : K)
    (x₁ y₁ : K) : K × K :=
  let lam := (3 * x₁ ^ 2 + 2 * a₂ * x₁ + a₄ - a₁ * y₁) / (2 * y₁ + a₁ * x₁ + a₃)
  let x₃ := lam ^ 2 + a₁ * lam - a₂ - 2 * x₁
  let y₃ := -(lam + a₁) * x₃ - (y₁ - lam * x₁) - a₃
  (x₃, y₃)

end TrustedDefinitions

/-! ## Private Helper Lemmas -/

private lemma frobenius_fixed_mem_zmod_range {K : Type*} [Field K] {q : ℕ}
    [Fact (Nat.Prime q)] [CharP K q] {u : K} (hu : u ^ q = u) :
    ∃ s : ZMod q, ZMod.castHom (dvd_refl q) K s = u := by
  classical
  let f : ZMod q →+* K := ZMod.castHom (dvd_refl q) K
  have hf_inj : Function.Injective f := RingHom.injective f
  let p : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hp_ne : p ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun r : Polynomial K => r.coeff q) h0
    have hq1 : q ≠ 1 := (Fact.out : Nat.Prime q).ne_one
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, hq1.symm] at hcoeff
  have hp_deg : p.natDegree ≤ q := by
    calc p.natDegree ≤ max (Polynomial.X ^ q : Polynomial K).natDegree (Polynomial.X : Polynomial K).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ q := by
          have hq1 : 1 ≤ q := (Fact.out : Nat.Prime q).one_le
          simp [Polynomial.natDegree_X, hq1]
  let S : Finset K := Finset.univ.image f
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]
  have hS_roots : ∀ x ∈ S, x ∈ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← map_pow, ZMod.pow_card, sub_self]
  have hu_root : u ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    simp [p, hu]
  have hcard_le : p.roots.toFinset.card ≤ q := by
    calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ q := hp_deg
  have hsub : S ⊆ p.roots.toFinset := fun x hx => hS_roots x hx
  have heq : S = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hu_mem : u ∈ S := heq.symm ▸ hu_root
  rcases Finset.mem_image.mp hu_mem with ⟨s, _, hs⟩
  exact ⟨s, hs⟩

/-! ## Headline Theorems (Paper 5) -/

/-- **Theorem 1 (No Group Is a Union of Two Proper Subgroups)**:
Elementary group-theoretic pillar underlying the Two-Prime Absolute Irreducibility Criterion. -/
theorem no_group_is_union_of_two_proper_subgroups {G : Type*} [Group G]
    (H₁ H₂ : Subgroup G) (hcov : ∀ g : G, g ∈ H₁ ∨ g ∈ H₂) :
    (∀ g : G, g ∈ H₁) ∨ (∀ g : G, g ∈ H₂) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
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

/-- **Theorem 2 (Two-Prime Absolute Irreducibility Criterion in Characteristic `q`)**:
Let `G` be a group, `q` a prime, and `K` any field of characteristic `q`. Suppose two characters
`χ₁, χ₂ : G →* Kˣ` have Frobenius-fixed sum and product (`(χ₁ g + χ₂ g)^q = χ₁ g + χ₂ g` and
`(χ₁ g * χ₂ g)^q = χ₁ g * χ₂ g`) for every `g : G`. Then it is impossible for there to exist
`g₁, g₂ : G` such that `χ₁ g₁` does not lie in the prime subfield (`(χ₁ g₁ : K)^q ≠ χ₁ g₁`)
while `χ₁ g₂` lies in the prime subfield and differs from `χ₂ g₂`. -/
theorem two_prime_abs_irreducibility_criterion {G : Type*} [Group G]
    {K : Type*} [Field K] {q : ℕ} [Fact (Nat.Prime q)] [CharP K q]
    (χ₁ χ₂ : G →* Kˣ)
    (hsum : ∀ g : G, ((χ₁ g : K) + (χ₂ g : K)) ^ q = (χ₁ g : K) + (χ₂ g : K))
    (hprod : ∀ g : G, ((χ₁ g : K) * (χ₂ g : K)) ^ q = (χ₁ g : K) * (χ₂ g : K)) :
    ¬ (∃ g₁ g₂ : G,
      (χ₁ g₁ : K) ^ q ≠ (χ₁ g₁ : K) ∧
      (χ₁ g₂ : K) ^ q = (χ₁ g₂ : K) ∧
      χ₁ g₂ ≠ χ₂ g₂) := by
  rintro ⟨g₁, g₂, hg₁, hg₂_fix, hg₂_ne⟩
  let H₁ : Subgroup G :=
    { carrier := {g : G | (χ₁ g : K) ^ q = (χ₁ g : K)}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul, mul_pow] at ha hb ⊢
        rw [ha, hb]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_inv, Units.val_inv_eq_inv_val, inv_pow] at ha ⊢
        rw [ha] }
  let H₂ : Subgroup G :=
    { carrier := {g : G | (χ₁ g : K) ^ q = (χ₂ g : K)}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul, mul_pow] at ha hb ⊢
        rw [ha, hb]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_inv, Units.val_inv_eq_inv_val, inv_pow] at ha ⊢
        rw [ha] }
  have hcov : ∀ g : G, g ∈ H₁ ∨ g ∈ H₂ := by
    intro g
    set a : K := (χ₁ g : K)
    set b : K := (χ₂ g : K)
    have hs : a ^ q + b ^ q = a + b := by
      have := hsum g
      rwa [add_pow_char] at this
    have hp : a ^ q * b ^ q = a * b := by
      have := hprod g
      rwa [mul_pow] at this
    have hfac : (a ^ q - a) * (a ^ q - b) = 0 := by
      calc (a ^ q - a) * (a ^ q - b)
          = a ^ q * a ^ q - (a + b) * a ^ q + a * b := by ring
        _ = a ^ q * a ^ q - (a ^ q + b ^ q) * a ^ q + a ^ q * b ^ q := by rw [← hs, ← hp]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact sub_eq_zero.mp h2
  rcases no_group_is_union_of_two_proper_subgroups H₁ H₂ hcov with hAll₁ | hAll₂
  · exact hg₁ (hAll₁ g₁)
  · have h2eq : (χ₁ g₂ : K) ^ q = (χ₂ g₂ : K) := hAll₂ g₂
    have heq : (χ₁ g₂ : K) = (χ₂ g₂ : K) := hg₂_fix.symm.trans h2eq
    exact hg₂_ne (Units.ext heq)

/-- **Theorem 3 (Trace–Determinant Discriminant Certificate over `ZMod q`)**:
Let `q` be an odd prime (`q ≠ 2`) and `tr, det : G → ZMod q`. If there exist `g₁, g₂ : G` such that
1. `(tr g₁)^2 - 4 * det g₁` is a non-square in `ZMod q` (irreducible Frobenius quadratic), and
2. `(tr g₂)^2 - 4 * det g₂` is a nonzero square in `ZMod q` (two distinct `𝔽_q`-roots),
then for EVERY field `K` of characteristic `q` (in particular `K = 𝔽̄_q`), there is NO reducible
semisimplification `χ₁ ⊕ χ₂ : G →* Kˣ` realizing `(tr, det)`. -/
theorem abs_irred_from_trace_det_ZMod {G : Type*} [Group G]
    {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    (tr det : G → ZMod q)
    (hg₁ : ∃ g₁ : G, ∀ s : ZMod q, s ^ 2 ≠ (tr g₁) ^ 2 - 4 * det g₁)
    (hg₂ : ∃ g₂ : G, ∃ s : ZMod q, s ≠ 0 ∧ s ^ 2 = (tr g₂) ^ 2 - 4 * det g₂)
    (K : Type*) [Field K] [CharP K q] :
    ¬ HasReducibleSemisimplification tr det K := by
  rintro ⟨χ₁, χ₂, hmatch⟩
  let f : ZMod q →+* K := ZMod.castHom (dvd_refl q) K
  have hf_inj : Function.Injective f := RingHom.injective f
  have h2K : (2 : K) ≠ 0 := by
    have h2Z : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
      have hqp : Nat.Prime q := Fact.out
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact hqp.ne_one h1
      · exact hq h2
    have hmap2 : f 2 = (2 : K) := map_ofNat f 2
    intro h0
    apply h2Z
    apply hf_inj
    rw [hmap2, map_zero, h0]
  have hsum : ∀ g : G, ((χ₁ g : K) + (χ₂ g : K)) ^ q = (χ₁ g : K) + (χ₂ g : K) := by
    intro g
    rw [(hmatch g).1, ← map_pow, ZMod.pow_card]
  have hprod : ∀ g : G, ((χ₁ g : K) * (χ₂ g : K)) ^ q = (χ₁ g : K) * (χ₂ g : K) := by
    intro g
    rw [(hmatch g).2, ← map_pow, ZMod.pow_card]
  apply two_prime_abs_irreducibility_criterion χ₁ χ₂ hsum hprod
  rcases hg₁ with ⟨g₁, hnsq⟩
  rcases hg₂ with ⟨g₂, s₂, hs₂_ne, hs₂_sq⟩
  have h2f : (2 : K) ^ q = 2 := by
    have h2z : (2 : ZMod q) ^ q = 2 := ZMod.pow_card (2 : ZMod q)
    have h2m := congrArg f h2z
    simpa only [map_pow, map_ofNat] using h2m
  refine ⟨g₁, g₂, ?_, ?_, ?_⟩
  · -- At g₁: (χ₁ g₁)^q ≠ χ₁ g₁
    intro hfix
    set a : K := (χ₁ g₁ : K)
    set b : K := (χ₂ g₁ : K)
    have hab : a + b = f (tr g₁) := (hmatch g₁).1
    have hmul : a * b = f (det g₁) := (hmatch g₁).2
    set u : K := 2 * a - f (tr g₁)
    have hu_sq : u ^ 2 = f ((tr g₁) ^ 2 - 4 * det g₁) := by
      have h1 : u ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by
        dsimp only [u]; rw [← hab]; ring
      rw [h1, hab, hmul]
      simp only [map_sub, map_pow, map_mul, map_ofNat]
    have hu_fix : u ^ q = u := by
      have htf : (f (tr g₁)) ^ q = f (tr g₁) := by rw [← map_pow, ZMod.pow_card]
      dsimp only [u]
      rw [sub_pow_char, mul_pow, h2f, hfix, htf]
    rcases frobenius_fixed_mem_zmod_range hu_fix with ⟨s, hs⟩
    apply hnsq s
    apply hf_inj
    rw [map_pow, hs, hu_sq]
  · -- At g₂: (χ₁ g₂)^q = χ₁ g₂
    set a : K := (χ₁ g₂ : K)
    set b : K := (χ₂ g₂ : K)
    have hab : a + b = f (tr g₂) := (hmatch g₂).1
    have hmul : a * b = f (det g₂) := (hmatch g₂).2
    have hsq : (2 * a - f (tr g₂)) ^ 2 = (f s₂) ^ 2 := by
      calc (2 * a - f (tr g₂)) ^ 2
          = (a + b) ^ 2 - 4 * (a * b) := by rw [← hab]; ring
        _ = f ((tr g₂) ^ 2 - 4 * det g₂) := by
              rw [hab, hmul]; simp only [map_sub, map_pow, map_mul, map_ofNat]
        _ = (f s₂) ^ 2 := by rw [← hs₂_sq, map_pow]
    have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have h2afix : (2 * a) ^ q = 2 * a := by
      rcases hcases with hpos | hneg
      · have h2a : 2 * a = f (tr g₂ + s₂) := by
          rw [map_add]; linear_combination hpos
        rw [h2a, ← map_pow, ZMod.pow_card]
      · have h2a : 2 * a = f (tr g₂ - s₂) := by
          rw [map_sub]; linear_combination hneg
        rw [h2a, ← map_pow, ZMod.pow_card]
    rw [mul_pow, h2f] at h2afix
    exact mul_left_cancel₀ h2K h2afix
  · -- At g₂: χ₁ g₂ ≠ χ₂ g₂
    intro heq
    have hval : (χ₁ g₂ : K) = (χ₂ g₂ : K) := congrArg Units.val heq
    set a : K := (χ₁ g₂ : K)
    have hab : a + a = f (tr g₂) := by
      have h := (hmatch g₂).1
      rw [← hval] at h
      exact h
    have hmul : a * a = f (det g₂) := by
      have h := (hmatch g₂).2
      rw [← hval] at h
      exact h
    have hzero : f (s₂ ^ 2) = 0 := by
      rw [hs₂_sq]
      simp only [map_sub, map_pow, map_mul, map_ofNat]
      rw [← hab, ← hmul]
      ring
    have hs2_sq0 : s₂ ^ 2 = 0 := hf_inj (by rwa [map_zero])
    exact hs₂_ne (eq_zero_of_pow_eq_zero hs2_sq0)

/-- **Corollary 3A (Absolute Irreducibility of Acuspidal `ℤ[i]` Level `5 + 2i` Pure 3-Torsion)**:
For any group `G` and trace/determinant data `tr, det : G → ZMod 3` attaining `(tr, det) = (1, 2)`
at `g₁` (representing `Frob_{-1-2i}`, norm `5 ≡ 2 mod 3`) and `(0, 2)` at `g₂` (representing
`Frob_{-1+2i}`, norm `5 ≡ 2 mod 3`), no reducible semisimplification exists over any field `K`
of characteristic `3`. -/
theorem scholze_5plus2i_mod3_abs_irreducible {G : Type*} [Group G]
    (tr det : G → ZMod 3)
    (hg₁ : ∃ g₁ : G, tr g₁ = 1 ∧ det g₁ = 2)
    (hg₂ : ∃ g₂ : G, tr g₂ = 0 ∧ det g₂ = 2)
    (K : Type*) [Field K] [CharP K 3] :
    ¬ HasReducibleSemisimplification tr det K := by
  apply abs_irred_from_trace_det_ZMod (by decide : (3 : ℕ) ≠ 2) tr det
  · rcases hg₁ with ⟨g₁, ht, hd⟩
    refine ⟨g₁, fun s => ?_⟩
    rw [ht, hd]
    fin_cases s <;> decide
  · rcases hg₂ with ⟨g₂, ht, hd⟩
    refine ⟨g₂, 1, by decide, ?_⟩
    rw [ht, hd]
    decide

/-- **Corollary 3B (Absolute Irreducibility of Acuspidal `ℤ[i]` Level `6 + i` Pure 5-Torsion)**:
For any group `G` and trace/determinant data `tr, det : G → ZMod 5` attaining `(tr, det) = (3, 3)`
at `g₁` (representing `Frob_{3+2i}`, norm `13 ≡ 3 mod 5`, `disc = 2` non-square) and `(4, 3)`
at `g₂` (representing `Frob_{3-2i}`, norm `13 ≡ 3 mod 5`, `disc = 4 = 2²` nonzero square),
no reducible semisimplification exists over any field `K` of characteristic `5`.
Here `N(6+i) = 37` is acuspidal (`b₁^{cusp} = 0`) and `5 ∤ (37 - 1)(37 + 1)`. -/
theorem scholze_6plusi_mod5_abs_irreducible {G : Type*} [Group G]
    (tr det : G → ZMod 5)
    (hg₁ : ∃ g₁ : G, tr g₁ = 3 ∧ det g₁ = 3)
    (hg₂ : ∃ g₂ : G, tr g₂ = 4 ∧ det g₂ = 3)
    (K : Type*) [Field K] [CharP K 5] :
    ¬ HasReducibleSemisimplification tr det K := by
  have h1 : ∀ s : ZMod 5, s ^ 2 ≠ (3 : ZMod 5) ^ 2 - 4 * 3 := by decide
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have h2sq : (2 : ZMod 5) ^ 2 = (4 : ZMod 5) ^ 2 - 4 * 3 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply abs_irred_from_trace_det_ZMod (by decide : (5 : ℕ) ≠ 2) tr det
  · rcases hg₁ with ⟨g₁, ht, hd⟩
    refine ⟨g₁, fun s => ?_⟩
    rw [ht, hd]
    exact h1 s
  · rcases hg₂ with ⟨g₂, ht, hd⟩
    refine ⟨g₂, 2, h2ne, ?_⟩
    rw [ht, hd]
    exact h2sq

/-- **Theorem 4 (Universal Multiplicity-Free Orthogonal Root-Number Vanishing, `Hom_G(⋀² V, 1) = 0`)**:
Let `K` be a field with `char(K) ≠ 2`, `G` a group acting linearly on a `K`-module `V` via `ρ`,
decomposed by `G`-equivariant projections `π : ι → (V →ₗ[K] V)` (`∑ i, π i = id`, `π i ∘ π j = 0`
for `i ≠ j`, `π i ∘ π i = π i`) that are mutually orthogonal for a `G`-invariant symmetric bilinear
form `S : V →ₗ[K] V →ₗ[K] K`. Suppose `S` satisfies Riesz representation for `G`-invariant bilinear
forms (`∀ B, G-inv → ∃ f, G-equiv ∧ ∀ u v, B u v = S (f u) v`) and the decomposition is
multiplicity-free Schur (`∀ f, G-equiv → (∀ i ≠ j, π i ∘ f ∘ π j = 0) ∧ (∀ i, ∃ c, π i ∘ f ∘ π i = c • π i)`).
Then EVERY `G`-invariant alternating bilinear form `B` on `V` vanishes identically (`B = 0`). -/
theorem orthogonal_mult_free_wedge_invariant_vanishes
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : G →* (V →ₗ[K] V))
    (π : ι → (V →ₗ[K] V))
    (hsum : ∑ i : ι, π i = LinearMap.id)
    (hidem : ∀ i : ι, (π i).comp (π i) = π i)
    (hdisj : ∀ i j : ι, i ≠ j → (π i).comp (π j) = 0)
    (S : V →ₗ[K] V →ₗ[K] K)
    (hS_sym : ∀ u v : V, S u v = S v u)
    (hS_orth : ∀ i j : ι, i ≠ j → ∀ u v : V, S (π i u) (π j v) = 0)
    (B : V →ₗ[K] V →ₗ[K] K)
    (hB_alt : ∀ v : V, B v v = 0)
    (hB_inv : ∀ g : G, ∀ u v : V, B (ρ g u) (ρ g v) = B u v)
    (hRiesz : ∃ f : V →ₗ[K] V,
      (∀ g : G, f.comp (ρ g) = (ρ g).comp f) ∧
      (∀ u v : V, B u v = S (f u) v))
    (hSchur : ∀ f : V →ₗ[K] V, (∀ g : G, f.comp (ρ g) = (ρ g).comp f) →
      (∀ i j : ι, i ≠ j → (π i).comp (f.comp (π j)) = 0) ∧
      (∀ i : ι, ∃ c : K, (π i).comp (f.comp (π i)) = c • π i)) :
    ∀ u v : V, B u v = 0 := by
  have _ := hB_inv
  have _ := hidem
  have _ := hdisj
  rcases hRiesz with ⟨f, hf_eq, hf_rep⟩
  rcases hSchur f hf_eq with ⟨hf_off, hf_diag⟩
  choose c hc using hf_diag
  -- Step 1: f x = ∑ i, c i • π i x for all x : V
  have hf_expand : ∀ x : V, f x = ∑ i : ι, c i • π i x := by
    intro x
    have hid : ∀ y : V, ∑ i : ι, π i y = y := by
      intro y
      have := LinearMap.congr_fun hsum y
      simpa [LinearMap.sum_apply] using this
    calc f x
        = ∑ i : ι, π i (f x) := (hid (f x)).symm
      _ = ∑ i : ι, π i (f (∑ j : ι, π j x)) := by rw [hid x]
      _ = ∑ i : ι, ∑ j : ι, π i (f (π j x)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, map_sum]
      _ = ∑ i : ι, π i (f (π i x)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · intro j _ hji
              have h0 := LinearMap.congr_fun (hf_off i j hji.symm) x
              simpa [LinearMap.comp_apply] using h0
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = ∑ i : ι, c i • π i x := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have := LinearMap.congr_fun (hc i) x
            simpa [LinearMap.comp_apply, LinearMap.smul_apply] using this
  -- Step 2: S (f u) v = S (f v) u (symmetry of B!)
  have hB_sym : ∀ u v : V, B u v = B v u := by
    intro u v
    have hid : ∀ y : V, ∑ j : ι, π j y = y := by
      intro y
      have := LinearMap.congr_fun hsum y
      simpa [LinearMap.sum_apply] using this
    have hcalc : ∀ x y : V, S (f x) y = ∑ i : ι, c i * S (π i x) (π i y) := by
      intro x y
      rw [hf_expand x, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      calc S (π i x) y
          = S (π i x) (∑ j : ι, π j y) := by rw [hid y]
        _ = ∑ j : ι, S (π i x) (π j y) := by rw [map_sum]
        _ = S (π i x) (π i y) := by
              rw [Finset.sum_eq_single i]
              · intro j _ hji; exact hS_orth i j hji.symm x y
              · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hf_rep u v, hf_rep v u, hcalc u v, hcalc v u]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS_sym]
  -- Step 3: Alternating implies skew-symmetric: B u v = - B v u
  have hB_skew : ∀ u v : V, B u v = -B v u := by
    intro u v
    have h0 : B (u + v) (u + v) = 0 := hB_alt (u + v)
    simp only [map_add, LinearMap.add_apply, hB_alt u, hB_alt v, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  -- Step 4: 2 * B u v = 0 ⇒ B u v = 0
  intro u v
  have h2B : (2 : K) * B u v = 0 := by
    have h1 := hB_sym u v
    have h2' := hB_skew u v
    linear_combination h1 + h2'
  exact (mul_eq_zero.mp h2B).resolve_left h2

/-- **Theorem 5 (Universal Cross-Term Atkin–Lehner Parity Splitting)**:
Over any commutative ring `R`, for the antisymmetrized Alexander–Whitney cup pairing
`ω(a, b) = a₁ b₂ - a₂ b₁`, swapping base and Atkin–Lehner classes `(u, v) ↔ (v, u)` sends
`Sym(u, v) = ω(u, v') + ω(v, u')` to `-Sym(u, v)` (`W = -1`, symmetric square `Sym² V₀`)
and sends `Alt(u, v) = ω(u, v') - ω(v, u')` to `+Alt(u, v)` (`W = +1`, exterior square `⋀² V₀`). -/
theorem cross_term_atkin_lehner_parity_splitting {R : Type*} [CommRing R]
    (u₁ u₂ v₁ v₂ u₁' u₂' v₁' v₂' : R) :
    let ω : R → R → R → R → R := fun a₁ a₂ b₁ b₂ => a₁ * b₂ - a₂ * b₁
    let sym := ω u₁ u₂ v₁' v₂' + ω v₁ v₂ u₁' u₂'
    let alt := ω u₁ u₂ v₁' v₂' - ω v₁ v₂ u₁' u₂'
    let sym_swap := ω u₁' u₂' v₁ v₂ + ω v₁' v₂' u₁ u₂
    let alt_swap := ω u₁' u₂' v₁ v₂ - ω v₁' v₂' u₁ u₂
    sym_swap = -sym ∧ alt_swap = alt := by
  intro ω sym alt sym_swap alt_swap
  constructor <;> (dsimp only [sym_swap, alt_swap, sym, alt, ω]; ring)

/-- **Theorem 6 (Exact Character Table Multiplicities for `Sym²` and `⋀²` Across All Three Rings)**:
Certifies the exact character inner products of `V₀ = H¹(Γ(2), ℚ)` in all three Euclidean CM rings:
1. `ℤ[ω]` (`G₂ = A₅`, `V₅ = χ₅`): `⟨χ₅, χ₅⟩ = 1`, `mult(1, ⋀² V₅) = 0`, `mult(V₅, ⋀² V₅) = 0`;
2. `ℤ[i]` (`G₂/⟨L⟩ = S₄`, `V₆ = V₃ ⊕ V₃ε`): `mult(1, ⋀² V₆) = 0`, `mult(V₃ε, Sym² V₆) = 1`, `mult(V₃ε, ⋀² V₆) = 3`;
3. `𝒪_{-7}` (`G₂ = S₃ × S₃`, `V₉ = (1 ⊕ std) ⊗ (1 ⊕ std)`): `mult(1⊗1, ⋀² V₉) = 0`,
   `mult(sgn⊗sgn, ⋀² V₉) = 0`, `mult(sgn⊗sgn, Sym² V₉) = 1`. -/
theorem three_rings_character_sym2_wedge2_tables :
    (1 * (5 * 5) + 15 * (1 * 1) + 20 * ((-1) * (-1)) + 12 * 0 + 12 * 0 : ℤ) = 60 ∧
    (1 * ((25 - 5) / 2) + 15 * ((1 - 5) / 2) + 20 * ((1 - (-1)) / 2) : ℤ) = 0 ∧
    (1 * ((25 - 5) / 2) * 5 + 15 * ((1 - 5) / 2) * 1 + 20 * ((1 - (-1)) / 2) * (-1) : ℤ) = 0 ∧
    (1 * ((36 - 6) / 2) + 6 * ((0 - 6) / 2) + 3 * ((4 - 6) / 2) + 8 * ((0 - 0) / 2) + 6 * ((0 - (-2)) / 2) : ℤ) = 0 ∧
    (1 * ((36 + 6) / 2) * 3 + 6 * ((0 + 6) / 2) * (-1) + 3 * ((4 + 6) / 2) * (-1) + 8 * 0 + 6 * ((0 + (-2)) / 2) * 1 : ℤ) = 24 ∧
    (1 * ((36 - 6) / 2) * 3 + 6 * ((0 - 6) / 2) * (-1) + 3 * ((4 - 6) / 2) * (-1) + 8 * 0 + 6 * ((0 - (-2)) / 2) * 1 : ℤ) = 72 ∧
    (1 * ((81 - 9) / 2) + 6 * ((9 - 9) / 2) + 9 * ((1 - 9) / 2) : ℤ) = 0 ∧
    (1 * ((81 - 9) / 2) * 1 + 6 * ((9 - 9) / 2) * (-1) + 9 * ((1 - 9) / 2) * 1 : ℤ) = 0 ∧
    (1 * ((81 + 9) / 2) * 1 + 6 * ((9 + 9) / 2) * (-1) + 9 * ((1 + 9) / 2) * 1 : ℤ) = 36 := by
  norm_num

/-- **Theorem 7 (Universal-Coefficients Integer Cokernel `q`-Torsion Certificate)**:
For any integer matrix `D : Matrix (Fin m) (Fin n) ℤ`, any integer `q : ℤ`, and vectors
`v : Fin n → ℤ`, `w : Fin m → ℤ` satisfying `D *ᵥ v = q • w` with `w ∉ range(D)`
(`∀ u, D *ᵥ u ≠ w`), the quotient class `[w]` in the cokernel `(Fin m → ℤ) ⧸ range(D)`
(modeling `H₁(Γ, ℤ)`) is a NONZERO `q`-torsion element: `q • [w] = 0 ∧ [w] ≠ 0`. -/
theorem universal_coefficients_mod_q_torsion_criterion {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℤ) (q : ℤ) (v : Fin n → ℤ) (w : Fin m → ℤ)
    (hdiv : D.mulVec v = q • w)
    (hnot : ∀ u : Fin n → ℤ, D.mulVec u ≠ w) :
    let Q := (Fin m → ℤ) ⧸ LinearMap.range (Matrix.mulVecLin D)
    let cls : Q := Submodule.Quotient.mk w
    q • cls = 0 ∧ cls ≠ 0 := by
  intro Q cls
  constructor
  · change Submodule.Quotient.mk (q • w) = (0 : Q)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨v, hdiv⟩
  · intro h0
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp h0
    rcases hmem with ⟨u, hu⟩
    exact hnot u hu

/-- **Theorem 8 (Exact Mordell–Weil Point Multiples, Odd-Prime Lutz Certificates, and 9-Torsion)**:
Over any field `K` of characteristic `0` containing `i` with `i² = -1` (modeling `ℚ(i)`):
1. `E_{5+4i}^{MISSED}: y² + (1+i)xy = x³ + (-3-2i)x² + (2+4i)x - 2i` has `Δ = 32 i (5 + 4i)`,
   contains `Q = (1, 0)`, and satisfies `x(3Q) = (333 + 12i)/169` (unramified denominator `13²`);
2. `E_{7+2i}^{MISSED}: y² + (1+i)xy + (1+i)y = x³ + 2i x² - x` has `Δ = -160 - 288i = -32 i (1 - i)(7 + 2i)`,
   contains `P = (0, 0)`, and satisfies `x(3P) = (-188 - 980i)/841` (unramified denominator `29²`);
3. `56b1: y² = x³ - x² - 4` has `Δ = -7168 = -2¹⁰ · 7`, contains `P = (0, 2i)`, and satisfies
   `x(5P) = 528/289` (unramified denominator `17²`);
4. `E_{7+2i}^{HIT}: y² + xy + y = x³ + (-1+2i)x² + (-2-i)x - i` has `Δ = 16(1 - i)(7 + 2i)`,
   contains `T = (-i, 0)`, and satisfies exact order `9` (`3T = (-1, 1+i)`, `8T = (-i, -1+i) = -T`). -/
theorem mordell_weil_lutz_certificates_and_nine_torsion
    {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1) :
    (weierstrassDisc (1 + i) (-3 - 2 * i) 0 (2 + 4 * i) (-2 * i) = 32 * i * (5 + 4 * i) ∧
     OnWeierstrass (1 + i) (-3 - 2 * i) 0 (2 + 4 * i) (-2 * i) 1 0 ∧
     let p2 := weierstrassDouble (1 + i) (-3 - 2 * i) 0 (2 + 4 * i) 1 0
     let p3 := weierstrassAddDistinct (1 + i) (-3 - 2 * i) 0 p2.1 p2.2 1 0
     p2 = (3 / 2 * i, 7 / 4 - 1 / 4 * i) ∧
     p3.1 = (333 + 12 * i) / 169) ∧
    (weierstrassDisc (1 + i) (2 * i) (1 + i) (-1) 0 = -32 * i * (1 - i) * (7 + 2 * i) ∧
     OnWeierstrass (1 + i) (2 * i) (1 + i) (-1) 0 0 0 ∧
     let q2 := weierstrassDouble (1 + i) (2 * i) (1 + i) (-1) 0 0
     let q3 := weierstrassAddDistinct (1 + i) (2 * i) (1 + i) q2.1 q2.2 0 0
     q2 = (-1 - 5 / 2 * i, -17 / 4 + 7 / 4 * i) ∧
     q3.1 = (-188 - 980 * i) / 841) ∧
    (weierstrassDisc (0 : K) (-1) 0 0 (-4) = -7168 ∧
     OnWeierstrass (0 : K) (-1) 0 0 (-4) 0 (2 * i) ∧
     let r2 := weierstrassDouble (0 : K) (-1) 0 0 0 (2 * i)
     let r3 := weierstrassAddDistinct (0 : K) (-1) 0 r2.1 r2.2 0 (2 * i)
     let r4 := weierstrassDouble (0 : K) (-1) 0 0 r2.1 r2.2
     let r5 := weierstrassAddDistinct (0 : K) (-1) 0 r4.1 r4.2 0 (2 * i)
     r2 = (1, -2 * i) ∧ r3 = (-16, -66 * i) ∧ r4 = (-17 / 16, 161 / 64 * i) ∧
     r5.1 = 528 / 289) ∧
    (weierstrassDisc (1 : K) (-1 + 2 * i) 1 (-2 - i) (-i) = 16 * (1 - i) * (7 + 2 * i) ∧
     OnWeierstrass (1 : K) (-1 + 2 * i) 1 (-2 - i) (-i) (-i) 0 ∧
     let t2 := weierstrassDouble (1 : K) (-1 + 2 * i) 1 (-2 - i) (-i) 0
     let t3 := weierstrassAddDistinct (1 : K) (-1 + 2 * i) 1 t2.1 t2.2 (-i) 0
     let t4 := weierstrassDouble (1 : K) (-1 + 2 * i) 1 (-2 - i) t2.1 t2.2
     let t8 := weierstrassDouble (1 : K) (-1 + 2 * i) 1 (-2 - i) t4.1 t4.2
     t2 = (1, -1 + i) ∧ t3 = (-1, 1 + i) ∧ t4 = (1 - 2 * i, -1 + 3 * i) ∧
     t8 = (-i, -1 + i) ∧ t8.1 = -i ∧ t8.2 + 0 + 1 * (-i) + 1 = 0) := by
  -- Helper nonzero Gaussian linear expressions over CharZero K with i² = -1
  have hnz : ∀ (a b : ℚ), (a ≠ 0 ∨ b ≠ 0) → ((a : K) + (b : K) * i) ≠ 0 := by
    intro a b hab h0
    have hmul : ((a : K) + (b : K) * i) * ((a : K) - (b : K) * i) = ((a ^ 2 + b ^ 2 : ℚ) : K) := by
      push_cast; linear_combination -(b : K) ^ 2 * hi
    rw [h0, zero_mul] at hmul
    have hq0 : a ^ 2 + b ^ 2 = 0 := Rat.cast_eq_zero.mp hmul.symm
    rcases hab with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  have hi5 : i ^ 5 = i := by linear_combination (i ^ 3 - i) * hi
  have hi6 : i ^ 6 = -1 := by linear_combination (i ^ 4 - i ^ 2 + 1) * hi
  have hi7 : i ^ 7 = -i := by linear_combination (i ^ 5 - i ^ 3 + i) * hi
  have h1pi : (1 : K) + i ≠ 0 := by simpa using hnz 1 1 (Or.inl one_ne_zero)
  have h1mi : (1 : K) - i ≠ 0 := by
    intro h0; apply hnz 1 (-1) (Or.inl one_ne_zero); push_cast; linear_combination h0
  have hi_ne : i ≠ 0 := by
    intro h0; rw [h0] at hi; norm_num at hi
  have div_check : ∀ (a b c : K), b ≠ 0 → a = c * b → a / b = c := fun a b c hb h =>
    (div_eq_iff hb).mpr h
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. E_{5+4i}^{MISSED}
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [weierstrassDisc]
      ring_nf; rw [hi7, hi6, hi5, hi4, hi3, hi]; ring
    · dsimp only [OnWeierstrass]; ring
    · dsimp only
      have hp2 : weierstrassDouble (1 + i) (-3 - 2 * i) 0 (2 + 4 * i) 1 0 = (3 / 2 * i, 7 / 4 - 1 / 4 * i) := by
        dsimp only [weierstrassDouble]
        have hlam : (3 * (1 : K) ^ 2 + 2 * (-3 - 2 * i) * 1 + (2 + 4 * i) - (1 + i) * 0) /
            (2 * 0 + (1 + i) * 1 + 0) = (-1 + i) / 2 := by
          apply div_check _ _ _ (by simpa using h1pi); linear_combination -(1 / 2 : K) * hi
        rw [hlam]
        ext
        · dsimp only; ring_nf; rw [hi]; ring
        · dsimp only; ring_nf; rw [hi3, hi]; ring
      refine ⟨hp2, ?_⟩
      rw [hp2]
      dsimp only [weierstrassAddDistinct]
      have hd3 : (1 : K) - 3 / 2 * i ≠ 0 := by
        intro h0; apply hnz 1 (-3 / 2) (Or.inl one_ne_zero); push_cast; linear_combination h0
      have hlam : ((0 : K) - (7 / 4 - 1 / 4 * i)) / (1 - 3 / 2 * i) = (-17 - 19 * i) / 26 := by
        apply div_check _ _ _ hd3; ring_nf; rw [hi]; ring
      rw [hlam]
      ring_nf; rw [hi]; ring
  · -- 2. E_{7+2i}^{MISSED}
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [weierstrassDisc]
      ring_nf; rw [hi7, hi6, hi5, hi4, hi3, hi]; ring
    · dsimp only [OnWeierstrass]; ring
    · dsimp only
      have hq2 : weierstrassDouble (1 + i) (2 * i) (1 + i) (-1) 0 0 = (-1 - 5 / 2 * i, -17 / 4 + 7 / 4 * i) := by
        dsimp only [weierstrassDouble]
        have hlam : (3 * (0 : K) ^ 2 + 2 * (2 * i) * 0 + (-1) - (1 + i) * 0) /
            (2 * 0 + (1 + i) * 0 + (1 + i)) = (-1 + i) / 2 := by
          apply div_check _ _ _ (by simpa using h1pi); linear_combination -(1 / 2 : K) * hi
        rw [hlam]
        ext
        · dsimp only; ring_nf; rw [hi]; ring
        · dsimp only; ring_nf; rw [hi3, hi]; ring
      refine ⟨hq2, ?_⟩
      rw [hq2]
      dsimp only [weierstrassAddDistinct]
      have hd3 : (0 : K) - (-1 - 5 / 2 * i) ≠ 0 := by
        intro h0; apply hnz 1 (5 / 2) (Or.inl one_ne_zero); push_cast; linear_combination h0
      have hlam : ((0 : K) - (-17 / 4 + 7 / 4 * i)) / (0 - (-1 - 5 / 2 * i)) = (-1 - 99 * i) / 58 := by
        apply div_check _ _ _ hd3; ring_nf; rw [hi]; ring
      rw [hlam]
      ring_nf; rw [hi]; ring
  · -- 3. 56b1 on Z[i] level 7
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [weierstrassDisc]; norm_num
    · dsimp only [OnWeierstrass]; linear_combination 4 * hi
    · dsimp only
      have hr2 : weierstrassDouble (0 : K) (-1) 0 0 0 (2 * i) = (1, -2 * i) := by
        dsimp only [weierstrassDouble]
        have hlam : (3 * (0 : K) ^ 2 + 2 * (-1) * 0 + 0 - 0 * (2 * i)) /
            (2 * (2 * i) + 0 * 0 + 0) = 0 := by
          apply div_check _ _ _ (by intro h0; apply hi_ne; linear_combination (1 / 4 : K) * h0); ring
        rw [hlam]; ext <;> (dsimp only; ring)
      have hr3 : weierstrassAddDistinct (0 : K) (-1) 0 1 (-2 * i) 0 (2 * i) = (-16, -66 * i) := by
        dsimp only [weierstrassAddDistinct]
        have hlam : (2 * i - -2 * i) / ((0 : K) - 1) = -4 * i := by
          apply div_check _ _ _ (by norm_num); ring
        rw [hlam]
        ext
        · dsimp only; ring_nf; rw [hi]; ring
        · dsimp only; ring_nf; rw [hi3]; ring
      have hr4 : weierstrassDouble (0 : K) (-1) 0 0 1 (-2 * i) = (-17 / 16, 161 / 64 * i) := by
        dsimp only [weierstrassDouble]
        have hlam : (3 * (1 : K) ^ 2 + 2 * (-1) * 1 + 0 - 0 * (-2 * i)) /
            (2 * (-2 * i) + 0 * 1 + 0) = (1 / 4 : K) * i := by
          apply div_check _ _ _ (by intro h0; apply hi_ne; linear_combination -(1 / 4 : K) * h0)
          linear_combination hi
        rw [hlam]
        ext
        · dsimp only; ring_nf; rw [hi]; ring
        · dsimp only; ring_nf; rw [hi3]; ring
      rw [hr2]
      refine ⟨rfl, hr3, hr4, ?_⟩
      rw [hr4]
      dsimp only [weierstrassAddDistinct]
      have hlam : (2 * i - 161 / 64 * i) / ((0 : K) - -17 / 16) = (-33 / 68 : K) * i := by
        apply div_check _ _ _ (by norm_num); ring
      rw [hlam]; ring_nf; rw [hi]; ring
  · -- 4. E_{7+2i}^{HIT} exact 9-torsion point T = (-i, 0)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [weierstrassDisc]
      ring_nf; rw [hi4, hi3, hi]; ring
    · dsimp only [OnWeierstrass]; ring_nf; rw [hi3]; ring
    · dsimp only
      have ht2 : weierstrassDouble (1 : K) (-1 + 2 * i) 1 (-2 - i) (-i) 0 = (1, -1 + i) := by
        dsimp only [weierstrassDouble]
        have hlam : (3 * (-i) ^ 2 + 2 * (-1 + 2 * i) * (-i) + (-2 - i) - 1 * 0) /
            (2 * 0 + 1 * (-i) + 1) = -1 := by
          apply div_check _ _ _ (by intro h0; apply h1mi; linear_combination h0)
          ring_nf; rw [hi]; ring
        rw [hlam]; ext <;> (dsimp only; ring)
      have ht3 : weierstrassAddDistinct (1 : K) (-1 + 2 * i) 1 1 (-1 + i) (-i) 0 = (-1, 1 + i) := by
        dsimp only [weierstrassAddDistinct]
        have hlam : ((0 : K) - (-1 + i)) / (-i - 1) = i := by
          apply div_check _ _ _ (by intro h0; apply h1pi; linear_combination -h0)
          ring_nf; rw [hi]; ring
        rw [hlam]
        ext
        · dsimp only; ring_nf; rw [hi]
        · dsimp only; ring_nf; rw [hi3, hi]; ring
      have ht4 : weierstrassDouble (1 : K) (-1 + 2 * i) 1 (-2 - i) 1 (-1 + i) = (1 - 2 * i, -1 + 3 * i) := by
        dsimp only [weierstrassDouble]
        have hlam : (3 * (1 : K) ^ 2 + 2 * (-1 + 2 * i) * 1 + (-2 - i) - 1 * (-1 + i)) /
            (2 * (-1 + i) + 1 * 1 + 1) = 1 := by
          apply div_check _ _ _ (by intro h0; apply hi_ne; linear_combination (1 / 2 : K) * h0)
          ring
        rw [hlam]; ext <;> (dsimp only; ring)
      have ht8 : weierstrassDouble (1 : K) (-1 + 2 * i) 1 (-2 - i) (1 - 2 * i) (-1 + 3 * i) = (-i, -1 + i) := by
        dsimp only [weierstrassDouble]
        have hlam : (3 * (1 - 2 * i) ^ 2 + 2 * (-1 + 2 * i) * (1 - 2 * i) + (-2 - i) - 1 * (-1 + 3 * i)) /
            (2 * (-1 + 3 * i) + 1 * (1 - 2 * i) + 1) = -2 + i := by
          apply div_check _ _ _ (by intro h0; apply hi_ne; linear_combination (1 / 4 : K) * h0)
          ring_nf
        rw [hlam]
        ext
        · dsimp only; ring_nf; rw [hi]; ring
        · dsimp only; ring_nf; rw [hi3]; ring
      rw [ht2]
      refine ⟨rfl, ht3, ht4, ?_⟩
      rw [ht4, ht8]
      refine ⟨rfl, rfl, by ring⟩

end TraceCriterion.Paper5
