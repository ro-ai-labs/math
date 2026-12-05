import TraceCriterion.QuadraticPrimeDensity

/-! Natural densities of the extension degrees selected by the sextic character. -/

namespace TraceCriterion.ExtensionPrimeDensity

open DensityReductions MarkedDensity Finset

/-- Order of the twist character at a split prime. -/
noncomputable def splitOrder (p : ℕ) [Fact p.Prime] : ℕ :=
  orderOf ((-(4/5 : ZMod p)) ^ ((p-1)/6))

def GoodInert (p : ℕ) : Prop := p.Prime ∧ 7 < p ∧ p % 3 = 2

def GoodSplit (p : ℕ) : Prop := p.Prime ∧ 7 < p ∧ p % 3 = 1

/-- The good primes splitting in both the Eisenstein field and ℚ(√−5). -/
def SquareSplit (p : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime), 7 < p ∧ p % 3 = 1 ∧ IsSquare (-5 : ZMod p)

def SplitDegree (n p : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime), 7 < p ∧ p % 3 = 1 ∧ splitOrder p ∣ n

/-- The inert primes together with the split primes selected by degree `n`. -/
def AgreementDegree (n p : ℕ) : Prop := GoodInert p ∨ SplitDegree n p

/-- All inert primes have first degree one. At split primes it is the order of the twist. -/
def FirstDegree (d p : ℕ) : Prop := (d = 1 ∧ GoodInert p) ∨
  ∃ (_ : Fact p.Prime), 7 < p ∧ p % 3 = 1 ∧ splitOrder p = d

private theorem residue_tests {p : ℕ} [Fact p.Prime] (hp : 7 < p) (hs : p % 3 = 1) :
    (splitOrder p ∣ 2 ↔ ∃ z : ZMod p, z^3 = 5/4) ∧
    (splitOrder p ∣ 3 ↔ IsSquare (-5 : ZMod p)) ∧ splitOrder p ∣ 6 := by
  let k := (p-1)/6
  obtain ⟨l, hl⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hk : p = 6*k+1 := by dsimp [k]; omega
  have small (i : ℕ) (h : 0 < i) (h' : i < p) : (i : ZMod p) ≠ 0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt h h') ((ZMod.natCast_eq_zero_iff i p).mp e)
  have h₂ : (2 : ZMod p) ≠ 0 := small 2 (by decide) (by omega)
  have h₄ : (4 : ZMod p) ≠ 0 := small 4 (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := small 5 (by decide) (by omega)
  let r := -(4/5 : ZMod p)
  have hr : r ≠ 0 := neg_ne_zero.mpr (div_ne_zero h₄ h₅)
  change (orderOf (r^k) ∣ 2 ↔ _) ∧ (orderOf (r^k) ∣ 3 ↔ _) ∧ orderOf (r^k) ∣ 6
  simp only [orderOf_dvd_iff_pow_eq_one]
  refine ⟨?_, ?_, ?_⟩
  · let a := (5/4 : ZMod p)
    have ha : a ≠ 0 := div_ne_zero h₅ h₄
    have hr' : r = -a⁻¹ := by simp [r, a]
    rw [hr', ← pow_mul, Nat.mul_comm k 2, pow_mul, neg_sq, inv_pow, inv_pow, inv_eq_one]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := SexticTwist.sixth_power_of_pow_eq_one hk (by omega) (pow_ne_zero 2 ha) h
      refine ⟨a/t^2, ?_⟩
      change (a/t^2)^3 = a
      rw [div_pow, ← pow_mul, show 2*3=6 by decide, ht]
      field_simp
    · rintro ⟨z, hz⟩
      change z^3 = a at hz
      have hz0 : z ≠ 0 := by rintro rfl; simp_all
      rw [← hz, ← pow_mul, ← pow_mul, show 3*(2*k)=p-1 by omega, ZMod.pow_card_sub_one_eq_one hz0]
  · have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have test := FiniteField.isSquare_iff hc hr
    rw [ZMod.card] at test
    rw [← pow_mul, show k*3=p/2 by omega, ← test]
    constructor
    · intro h
      have e : r * (5/2)^2 = -5 := by dsimp [r]; field_simp; ring
      rw [← e]
      exact h.mul (IsSquare.sq _)
    · intro h
      have e : r = -5 * (2/5)^2 := by dsimp [r]; field_simp; ring
      rw [e]
      exact h.mul (IsSquare.sq _)
  · rw [← pow_mul, show k*6=p-1 by omega, ZMod.pow_card_sub_one_eq_one hr]

/-- The order strata are exactly the least positive agreement degrees. -/
theorem first_degree_iff_least (d p : ℕ) :
    FirstDegree d p ↔ 0 < d ∧ AgreementDegree d p ∧
      ∀ n, 0 < n → AgreementDegree n p → d ≤ n := by
  constructor
  · rintro (⟨rfl, hi⟩ | ⟨inst, hp, hs, hd⟩)
    · exact ⟨by decide, Or.inl hi, fun _ hn _ => hn⟩
    · have hpos := Nat.pos_of_dvd_of_pos (residue_tests hp hs).2.2 (by decide : 0 < 6)
      refine ⟨hd ▸ hpos, Or.inr ⟨inst, hp, hs, hd ▸ dvd_rfl⟩, ?_⟩
      rintro n hn (⟨_, _, hi⟩ | ⟨_, _, _, h⟩)
      · omega
      · exact hd ▸ Nat.le_of_dvd hn h
  · rintro ⟨hd, hi | ⟨inst, hp, hs, hv⟩, hmin⟩
    · have hle := hmin 1 (by decide) (Or.inl hi)
      exact Or.inl ⟨by omega, hi⟩
    · have ho := Nat.pos_of_dvd_of_pos (residue_tests hp hs).2.2 (by decide : 0 < 6)
      have hle := hmin (splitOrder p) ho (Or.inr ⟨inst, hp, hs, dvd_rfl⟩)
      exact Or.inr ⟨inst, hp, hs, le_antisymm (Nat.le_of_dvd hd hv) hle⟩

private theorem split_one : SplitDegree 1 = Model.twelve.splitsAt := by
  funext p
  apply propext
  rw [← (prime_predicates p).1]
  constructor
  · rintro ⟨h, hp, hs, hd⟩
    have H := residue_tests hp hs
    exact ⟨h, hp, hs, H.1.mp (hd.trans (one_dvd _)), H.2.1.mp (hd.trans (one_dvd _))⟩
  · rintro ⟨h, hp, hs, hc, hq⟩
    have H := residue_tests hp hs
    exact ⟨h, hp, hs, Nat.dvd_gcd (H.1.mpr hc) (H.2.1.mpr hq)⟩

private theorem split_two : SplitDegree 2 = Model.six.splitsAt := by
  funext p
  apply propext
  constructor
  · rintro ⟨_, hp, hs, hd⟩
    exact (six_splits_iff hp).mpr ⟨hs, (residue_tests hp hs).1.mp hd⟩
  · intro h
    have inst : Fact p.Prime := h.choose
    have hp : 7 < p := h.choose_spec.1
    obtain ⟨hs, hc⟩ := (six_splits_iff hp).mp h
    exact ⟨inst, hp, hs, (residue_tests hp hs).1.mpr hc⟩

private theorem split_three : SplitDegree 3 = SquareSplit := by
  funext p
  apply propext
  exact ⟨fun ⟨h, hp, hs, hd⟩ => ⟨h, hp, hs, (residue_tests hp hs).2.1.mp hd⟩,
    fun ⟨h, hp, hs, hq⟩ => ⟨h, hp, hs, (residue_tests hp hs).2.1.mpr hq⟩⟩

private theorem split_six : SplitDegree 6 = GoodSplit := by
  funext p
  apply propext
  constructor
  · rintro ⟨h, hp, hs, _⟩
    exact ⟨h.out, hp, hs⟩
  · rintro ⟨h, hp, hs⟩
    let inst : Fact p.Prime := ⟨h⟩
    exact ⟨inst, hp, hs, (residue_tests hp hs).2.2⟩

private theorem split_gcd (n : ℕ) : SplitDegree n = SplitDegree (n.gcd 6) := by
  funext p
  apply propext
  exact ⟨fun ⟨h, hp, hs, hd⟩ => ⟨h, hp, hs, Nat.dvd_gcd hd (residue_tests hp hs).2.2⟩,
    fun ⟨h, hp, hs, hd⟩ => ⟨h, hp, hs, hd.trans (Nat.gcd_dvd_left _ _)⟩⟩

private theorem six_divisors {d : ℕ} (h : d ∣ 6) : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by
  have := Nat.le_of_dvd (by decide : 0 < 6) h
  interval_cases d <;> first | decide | norm_num at h

private theorem density_union {A B : ℕ → Prop} {a b : ℝ} (hA : HasDensity A a) (hB : HasDensity B b)
    (hd : ∀ p, A p → B p → False) : HasDensity (fun p => A p ∨ B p) (a+b) := by
  classical
  apply (hA.add hB).congr
  intro n
  let f (P : ℕ → Prop) := (Nat.primesLE n).filter P
  have h : f (fun p => A p ∨ B p) = f A ∪ f B := by ext x; simp [f]; tauto
  have dis : Disjoint (f A) (f B) := disjoint_left.mpr fun {x} xA xB =>
    hd x (mem_filter.mp xA).2 (mem_filter.mp xB).2
  change _ / _ + _ / _ = ((f _).card : ℝ) / _
  rw [h, card_union_of_disjoint dis, Nat.cast_add, add_div]
  rfl

private theorem inert_density (h₁₂ : PrimeDensities.HasDensity Model.twelve.splitsAt (1/12)) :
    HasDensity GoodInert (1/2) := by
  have hS : Split = Model.twelve.splitsAt := funext fun p => propext (prime_predicates p).1
  have h : PointsAgree = fun p => GoodInert p ∨ Split p := by
    funext p
    apply propext
    constructor
    · rintro ⟨h, hp, he⟩
      rcases (ScalePointComparison.collision_points_seven_iff hp).mp he with hi | ⟨hs, hh⟩
      · exact Or.inl ⟨h.out, hp, hi⟩
      · exact Or.inr ⟨h, hp, hs, hh⟩
    · rintro (⟨h, hp, hi⟩ | ⟨h, hp, hs, hh⟩)
      · let inst : Fact p.Prime := ⟨h⟩
        exact ⟨inst, hp, (ScalePointComparison.collision_points_seven_iff hp).mpr (Or.inl hi)⟩
      · exact ⟨h, hp, (ScalePointComparison.collision_points_seven_iff hp).mpr (Or.inr ⟨hs, hh⟩)⟩
  have he : (fun p => PointsAgree p ∧ ¬Split p) = GoodInert := by
    funext p
    apply propext
    rw [h]
    have dis : GoodInert p → ¬Split p := by rintro ⟨_, _, hi⟩ ⟨_, _, hs, _⟩; omega
    tauto
  have H := density_diff (point_density_of_splitting (hS ▸ h₁₂)) (nat_density (hS ▸ h₁₂))
    (fun p hs => h ▸ (Or.inr hs))
  rw [he] at H
  norm_num at H ⊢
  exact H

/-- The four analytic inputs concern complete splitting in degrees 12, 6, 4 and 2.
The character tests and the dependence on the extension degree are algebraic. -/
theorem agreement_density (n : ℕ)
    (h₁₂ : PrimeDensities.HasDensity Model.twelve.splitsAt (1/12))
    (h₆ : PrimeDensities.HasDensity Model.six.splitsAt (1/6))
    (h₄ : PrimeDensities.HasDensity SquareSplit (1/4))
    (h₂ : PrimeDensities.HasDensity GoodSplit (1/2)) :
    HasDensity (AgreementDegree n) (1/2 + (n.gcd 6 : ℝ)/12) := by
  have split : HasDensity (SplitDegree n) ((n.gcd 6 : ℝ)/12) := by
    rw [split_gcd n]
    rcases six_divisors (Nat.gcd_dvd_right n 6) with e | e | e | e
    · simpa only [e, split_one, Nat.cast_one] using nat_density h₁₂
    · rw [e, split_two]
      convert nat_density h₆ using 1
      norm_num
    · rw [e, split_three]
      convert nat_density h₄ using 1
      norm_num
    · rw [e, split_six]
      convert nat_density h₂ using 1
      norm_num
  apply density_union (inert_density h₁₂) split
  rintro p ⟨_, _, hi⟩ ⟨_, _, hs, _⟩
  omega

private theorem first_sets (p : ℕ) :
    (FirstDegree 1 p ↔ AgreementDegree 1 p) ∧
    (FirstDegree 2 p ↔ AgreementDegree 2 p ∧ ¬AgreementDegree 1 p) ∧
    (FirstDegree 3 p ↔ AgreementDegree 3 p ∧ ¬AgreementDegree 1 p) ∧
    (FirstDegree 6 p ↔ AgreementDegree 6 p ∧ ¬(AgreementDegree 3 p ∨ FirstDegree 2 p)) ∧
    ¬(AgreementDegree 3 p ∧ FirstDegree 2 p) := by
  by_cases hg : GoodSplit p
  · obtain ⟨h, hp, hs⟩ := hg
    let inst : Fact p.Prime := ⟨h⟩
    have hi : ¬GoodInert p := by rintro ⟨_, _, hi⟩; omega
    have hsplit (d : ℕ) : SplitDegree d p ↔ splitOrder p ∣ d :=
      ⟨fun ⟨_, _, _, hd⟩ => hd, fun hd => ⟨inst, hp, hs, hd⟩⟩
    have hf (d : ℕ) : FirstDegree d p ↔ splitOrder p = d := by
      simp only [FirstDegree, hi, and_false, false_or]
      exact ⟨fun ⟨_, _, _, hd⟩ => hd, fun hd => ⟨inst, hp, hs, hd⟩⟩
    simp only [AgreementDegree, hi, false_or, hsplit, hf]
    rcases six_divisors (residue_tests hp hs).2.2 with e | e | e | e <;> rw [e] <;> decide
  · have hs (d : ℕ) : ¬SplitDegree d p := fun ⟨h, hp, hm, _⟩ => hg ⟨h.out, hp, hm⟩
    have hf (d : ℕ) : FirstDegree d p ↔ d = 1 ∧ GoodInert p :=
      ⟨fun h => h.elim id fun ⟨h, hp, hm, _⟩ => (hg ⟨h.out, hp, hm⟩).elim, Or.inl⟩
    simp [AgreementDegree, hs, hf]

private theorem agreement_mono {n m : ℕ} (h : n ∣ m) (p : ℕ) :
    AgreementDegree n p → AgreementDegree m p := by
  rintro (hi | ⟨inst, hp, hs, hd⟩)
  · exact Or.inl hi
  · exact Or.inr ⟨inst, hp, hs, hd.trans h⟩

/-- Densities of the primes whose first agreement degree is exactly 1, 2, 3 or 6. -/
theorem first_degree_densities
    (h₁₂ : PrimeDensities.HasDensity Model.twelve.splitsAt (1/12))
    (h₆ : PrimeDensities.HasDensity Model.six.splitsAt (1/6))
    (h₄ : PrimeDensities.HasDensity SquareSplit (1/4))
    (h₂ : PrimeDensities.HasDensity GoodSplit (1/2)) :
    HasDensity (FirstDegree 1) (7/12) ∧ HasDensity (FirstDegree 2) (1/12) ∧
      HasDensity (FirstDegree 3) (1/6) ∧ HasDensity (FirstDegree 6) (1/6) := by
  have H (n : ℕ) := agreement_density n h₁₂ h₆ h₄ h₂
  have h₁ := H 1
  have h₂' := H 2
  have h₃ := H 3
  have h₆' := H 6
  have F₁ := funext fun p => propext (first_sets p).1
  have F₂ := funext fun p => propext (first_sets p).2.1
  have F₃ := funext fun p => propext (first_sets p).2.2.1
  have F₆ := funext fun p => propext (first_sets p).2.2.2.1
  have S₂ := density_diff h₂' h₁ (agreement_mono (by decide : 1 ∣ 2))
  have S₃ := density_diff h₃ h₁ (agreement_mono (by decide : 1 ∣ 3))
  rw [← F₂] at S₂
  rw [← F₃] at S₃
  have U := density_union h₃ S₂ (fun p h₃ h₂ => (first_sets p).2.2.2.2 ⟨h₃, h₂⟩)
  have S₆ := density_diff h₆' U (fun p h => h.elim (agreement_mono (by decide : 3 ∣ 6) p)
    (fun h => agreement_mono (by decide : 2 ∣ 6) p ((first_sets p).2.1.mp h).1))
  rw [← F₆] at S₆
  rw [← F₁] at h₁
  norm_num [Nat.gcd] at h₁ S₂ S₃ S₆ ⊢
  exact ⟨h₁, S₂, S₃, S₆⟩

end TraceCriterion.ExtensionPrimeDensity
