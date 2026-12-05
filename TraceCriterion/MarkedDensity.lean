import TraceCriterion.ThinTracePrimes
import TraceCriterion.PrimeDensities
import TraceCriterion.ScalePointComparison

/-! The two splitting-density inputs and the natural density of marked equality. -/
namespace TraceCriterion.MarkedDensity

open MarkedScales Filter Finset
open scoped Topology

/-- Primes at which both nonbranch orbit pairings exist. -/
def Eligible (p : ℕ) : Prop := ∃ (_ : Fact p.Prime), 7 < p ∧ p%3=1 ∧
  (∀ a : ZMod p, a^3 ≠ 7) ∧ ∃ a : ZMod p, a^3=5/4

/-- The subfamily selected by the additional quadratic splitting condition. -/
def SquareEligible (p : ℕ) : Prop := Eligible p ∧ IsSquare (-5 : ZMod p)

/-- The marked equalities counted by the corollary, including exceptional primes. -/
def Agreement (p : ℕ) : Prop := ∃ (_ : Fact p.Prime), 7 < p ∧ p%3=1 ∧
  (∀ a : ZMod p, a^3 ≠ 7) ∧ ∃ u v : CubeOrbit (ZMod p),
    (u.val : ZMod p) = -1 ∧ (v.val : ZMod p) = 5/4 ∧ marked 7 u = marked 7 v

theorem agreement_iff (p : ℕ) : Agreement p ↔ SquareEligible p ∨ ThinTracePrimes.MarkedException p := by
  constructor
  · rintro ⟨hp,h7,hmod,hn,u,v,hu,hv,hm⟩
    by_cases h : IsSquare (-5 : ZMod p)
    · left
      obtain ⟨a,ha⟩ := v.property
      change a^3 = v.val at ha
      exact ⟨⟨hp,h7,hmod,hn,(a:ZMod p), (congrArg Units.val ha).trans hv⟩,h⟩
    · exact Or.inr ⟨hp,h7,hmod,hn,h,u,v,hu,hv,hm⟩
  · rintro (⟨⟨hp,h7,hmod,hn,a,ha⟩,hs⟩ | ⟨hp,h7,hmod,hn,_,u,v,hu,hv,hm⟩)
    · have hsmall (n : ℕ) (hn : 0<n) (hlt : n<p) : (n : ZMod p) ≠ 0 :=
        fun e => Nat.not_dvd_of_pos_of_lt hn hlt ((ZMod.natCast_eq_zero_iff n p).mp e)
      have a0 : a ≠ 0 := by
        intro e
        have h := div_ne_zero (hsmall 5 (by decide) (by omega)) (hsmall 4 (by decide) (by omega))
        exact h (by simpa [e] using ha.symm)
      let u := StandardCollision.cubeScale (-1 : ZMod p) (neg_ne_zero.mpr one_ne_zero)
      let v := StandardCollision.cubeScale a a0
      have hu : (u.val : ZMod p) = -1 := by change (-1 : ZMod p)^3 = -1; ring
      have hv : (v.val : ZMod p) = 5/4 := ha
      have nb (w : CubeOrbit (ZMod p)) : 7+(w.val:ZMod p) ≠ 0 := by
        obtain ⟨z,hz⟩ := w.property
        change z^3 = w.val at hz
        rw [← hz,Units.val_pow_eq_pow_val]
        intro h; apply hn (-(z:ZMod p)); linear_combination -h
      obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two (by omega)
      have h6 : p=6*((p-1)/6)+1 := by omega
      exact ⟨hp,h7,hmod,hn,u,v,hu,hv,(StandardCollision.marked_collision h7 h6
        (hsmall 7 (by decide) h7) nb u v hu hv ((SexticTwist.ratio_sixth_power_iff h7).mpr ⟨⟨a,ha⟩,hs⟩)).1⟩
    · exact ⟨hp,h7,hmod,hn,u,v,hu,hv,hm⟩

noncomputable def count (P : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact ((Nat.primesLE n).filter P).card

def HasDensity (P : ℕ → Prop) (x : ℝ) : Prop :=
  Tendsto (fun n => (count P n : ℝ)/Nat.primeCounting n) atTop (𝓝 x)

/-- A finite-bound identity for the actual marked counts. -/
theorem count_agreement (n : ℕ) :
    count Agreement n = count SquareEligible n + count ThinTracePrimes.MarkedException n := by
  classical
  let f (P : ℕ → Prop) := (Nat.primesLE n).filter P
  have he : f Agreement = f SquareEligible ∪ f ThinTracePrimes.MarkedException := by
    ext x; simp only [f,mem_filter,mem_union,agreement_iff]; tauto
  have hd : Disjoint (f SquareEligible) (f ThinTracePrimes.MarkedException) := by
    apply disjoint_left.mpr
    intro x h1 h2
    have hs := (mem_filter.mp h1).2.2
    obtain ⟨_,_,_,_,hn,_⟩ := (mem_filter.mp h2).2
    exact hn hs
  change (f Agreement).card = _ + _
  rw [he,card_union_of_disjoint hd]
  rfl

/-- Applying the two splitting densities to the actual count definitions
yields both natural-density conclusions of Corollary 4.4. -/
theorem marked_densities_of_splitting (hc : HasDensity SquareEligible (1/18))
    (he : HasDensity Eligible (1/9)) : HasDensity Agreement (1/18) ∧
    Tendsto (fun n => (count Agreement n : ℝ)/count Eligible n) atTop (𝓝 (1/2)) := by
  have hz : HasDensity ThinTracePrimes.MarkedException 0 := ThinTracePrimes.marked_exceptions_density_zero
  have ha := hc.add hz
  have hag : HasDensity Agreement (1/18) := by
    simp only [add_zero] at ha
    apply ha.congr
    intro n
    simp only [count_agreement, Nat.cast_add, add_div]
  refine ⟨hag,?_⟩
  have eq : ((1/18:ℝ)/(1/9)) = 1/2 := by norm_num
  have ratio' := hag.div he (by norm_num : (1/9:ℝ) ≠ 0)
  rw [eq] at ratio'
  apply ratio'.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have d : (Nat.primeCounting n : ℝ) ≠ 0 := by
    exact_mod_cast (show Nat.primeCounting n ≠ 0 by rwa [ne_eq,Nat.primeCounting_eq_zero_iff,not_le])
  exact div_div_div_cancel_right₀ d _ _

/-- The good split primes in the point-count theorem. -/
def Split (p : ℕ) : Prop := ∃ (_ : Fact p.Prime), 7<p ∧ p%3=1 ∧
  (∃ a : ZMod p, a^3=5/4) ∧ IsSquare (-5 : ZMod p)

/-- Equality of the actual ground-field point counts at primes of good reduction. -/
def PointsAgree (p : ℕ) : Prop := ∃ (_ : Fact p.Prime), 7<p ∧
  sexticPoints (7:ZMod p) (-1) = sexticPoints (7:ZMod p) (5/4)

private theorem count_at_nat (P : ℕ → Prop) (n : ℕ) :
    PrimeDensities.count P n = count P n := by
  classical
  simp only [PrimeDensities.count,count,Nat.floor_natCast,Nat.primesLE_eq_filter_Ioc_zero,filter_filter]

private theorem split_disjoint (p : ℕ) (_ : p.Prime) (hi : p ≡ 2 [MOD 3]) (hs : Split p) : False := by
  obtain ⟨_,_,h,_⟩ := hs
  change p%3=2 at hi
  omega

/-- Only the primes 2 and 5 must be removed from the inert-or-split count. -/
private theorem correction {n : ℕ} (hn : 7 ≤ n) :
    count PointsAgree n + 2 = count (fun p => p ≡ 2 [MOD 3] ∨ Split p) n := by
  classical
  let f (P : ℕ → Prop) := (Nat.primesLE n).filter P
  have he : f (fun p => p ≡ 2 [MOD 3] ∨ Split p) = (f PointsAgree) ∪ {2,5} := by
    ext x; simp only [f,mem_filter,mem_union,mem_insert,mem_singleton,Nat.mem_primesLE]
    by_cases h : 7<x
    · have h2 : x≠2 := by omega
      have h5 : x≠5 := by omega
      simp only [h2,h5,or_false]
      constructor
      · rintro ⟨⟨hx,pr⟩,hs⟩
        let _ : Fact x.Prime := ⟨pr⟩
        refine ⟨⟨hx,pr⟩,inferInstance,h,(ScalePointComparison.collision_points_seven_iff h).mpr ?_⟩
        rcases hs with i|⟨_,_,s,rest⟩
        · exact Or.inl i
        · exact Or.inr ⟨s,rest⟩
      · rintro ⟨hxp,inst,_,e⟩
        let _ : Fact x.Prime := inst
        refine ⟨hxp,?_⟩
        rcases (ScalePointComparison.collision_points_seven_iff h).mp e with i|r
        · exact Or.inl i
        · exact Or.inr ⟨inst,h,r⟩
    · have hbad : ¬PointsAgree x := fun ⟨_,hc,_⟩ => h hc
      have hnsp : ¬Split x := fun ⟨_,hc,_⟩ => h hc
      simp only [hbad,hnsp,and_false,false_or,or_false]
      have hle : x ≤ n := by omega
      simp only [hle,true_and]
      interval_cases x <;> decide
  have hd : Disjoint (f PointsAgree) ({2,5} : Finset ℕ) := by
    apply disjoint_left.mpr
    intro x h h25
    obtain ⟨_,h7,_⟩ := (mem_filter.mp h).2
    simp only [mem_insert,mem_singleton] at h25
    omega
  change (f PointsAgree).card+2 = (f _).card
  rw [he,card_union_of_disjoint hd]
  rw [card_pair (by decide : (2:ℕ) ≠ 5)]

/-- The complete-splitting density 1/12 supplies the remaining analytic input
to density 7/12 for ground-field equality. -/
theorem point_density_of_splitting (hs : PrimeDensities.HasDensity Split (1/12)) :
    HasDensity PointsAgree (7/12) := by
  have h := PrimeDensities.density_or PrimeDensities.inert_density hs split_disjoint
  have hn := h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pnt := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have hz : Tendsto (fun n : ℕ => (2:ℝ)/(Nat.primeCounting n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop pnt
  have both := hn.sub hz
  have eq : (1/2:ℝ)+1/12-0=7/12 := by norm_num
  rw [eq] at both
  apply both.congr'
  filter_upwards [eventually_ge_atTop (7:ℕ)] with n h7
  simp only [Function.comp_apply,Nat.floor_natCast,count_at_nat,← sub_div]
  have e := congrArg (fun m : ℕ => (m:ℝ)) (correction h7)
  push_cast at e
  rw [← e]
  ring

end TraceCriterion.MarkedDensity
