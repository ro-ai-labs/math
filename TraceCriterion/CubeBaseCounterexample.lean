import TraceCriterion.ArbitraryScaleReconstruction

/-! Equal ground counts with unequal quadratic counts at F₃₁ and F₁₃,
including the F₃₁ reference measurements and an F₁₃ nonzero ground trace. -/
namespace TraceCriterion.CubeBaseCounterexample

open Polynomial MarkedScales ArbitraryScaleReconstruction SingleCartierCoefficient

private instance : Fact (Nat.Prime 31) := ⟨by decide⟩
private abbrev F := ZMod 31

/-- A finite binomial sum for the measured Cartier coefficient. -/
private theorem coefficient_sum {K : Type*} [Field K] (c : K) (h j : ℕ) :
    H c h j = ∑ i ∈ Finset.range (j+1),
      (h.choose i : K) * ((h.choose (j-i) : K) * c^(j-i)) := by
  have comp : ((1+X : K[X])^h).comp (C c*X) = (1+C c*X)^h := by simp
  unfold H quadratic
  rw [C_1, mul_pow, ← comp, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_one_add_X_pow, comp_C_mul_X_coeff]

private theorem entries (c v : F) (hv : H c 15 10=v) (hs : c^5 = -1) :
    cartierValues 1 c=(v,-v) := by
  change ((1:F)^20*H c 15 10, (1:F)^10*c^5*H c 15 10) = _
  simp [hv,hs]

private theorem values29 : cartierValues (1:F) 29=(22,-22) := by
  apply entries
  · rw [coefficient_sum]
    decide +kernel
  · decide

private theorem values30 : cartierValues (1:F) 30=(4,-4) := by
  apply entries
  · rw [coefficient_sum]
    decide +kernel
  · decide

private theorem char29 : quadraticChar F 29 = -1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  rintro ⟨a,ha⟩
  exact (by decide : ∀ a : F, 29 ≠ a*a) a ha

private theorem char30 : quadraticChar F 30 = -1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  rintro ⟨a,ha⟩
  exact (by decide : ∀ a : F, 30 ≠ a*a) a ha

/-- Both scales are nonidentity cubes. -/
theorem cubes : (11:F)^3=29 ∧ (6:F)^3=30 := by decide

private theorem ground {c v : F} (hc : c ≠ 0) (hc1 : c ≠ 1)
    (hchar : quadraticChar F c = -1) (hv : cartierValues 1 c=(v,-v)) :
    sexticTrace (1:F) c = 0 := by
  symm
  apply (ground_candidate_iff (by decide : 7<31) one_ne_zero hc hc1 _).mp
  refine ⟨by decide, ?_⟩
  rw [ite_eq_left (by decide : 31%3=1),hchar,hv]
  simp

/-- The projective point count is 32 at both scales. -/
theorem ground_counts : sexticPoints (1:F) 29=32 ∧ sexticPoints (1:F) 30=32 := by
  have a := ground (by decide) (by decide) char29 values29
  have b := ground (by decide) (by decide) char30 values30
  rw [sexticTrace,ZMod.card] at a b
  omega

/-- The noncube 3 gives references 3/29=14 and 3/30=28. -/
theorem reference_counts : sexticPoints (14:F) 29=38 ∧ sexticPoints (28:F) 30=50 := by
  have H29 : H (29:F) 15 10=22 := by rw [coefficient_sum]; decide +kernel
  have H30 : H (30:F) 15 10=4 := by rw [coefficient_sum]; decide +kernel
  have ref {b c v : F} {s : ℤ} (hb : b≠0) (hc : c≠0) (hc1 : c≠1)
      (χ : quadraticChar F c = -1) (h : H c 15 10=v) (w : |s|≤32) (z : s ≡ 0 [ZMOD 3])
      (e : (s:F)=b^20*v+b^10*c^5*v) : s=sexticTrace b c := by
    apply (ground_candidate_iff (by decide : 7<31) hb hc hc1 _).mp
    refine ⟨w, ?_⟩
    rw [ite_eq_left (by decide : 31%3=1),χ]
    refine ⟨by simpa using z, ?_⟩
    change (s:F)=b^20*H c 15 10+b^10*c^5*H c 15 10
    rwa [h]
  have a := ref (b:=14) (s := -6) (by decide) (by decide) (by decide) char29 H29
    (by decide) (by decide) (by decide)
  have b := ref (b:=28) (s := -18) (by decide) (by decide) (by decide) char30 H30
    (by decide) (by decide) (by decide)
  simp only [sexticTrace,ZMod.card] at a b
  omega

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
local notation "ι" => algebraMap F K

/-- Distinct residues already give unequal quadratic counts without a Weil bound. -/
theorem quadratic_counts_ne (hK : Fintype.card K=31^2) :
    sexticPoints (ι 1) (ι 29) ≠ sexticPoints (ι 1) (ι 30) := by
  have a := second_mod_p K (by decide) hK (b := (1:F)) (c := 29) one_ne_zero (by decide)
  have b := second_mod_p K (by decide) hK (b := (1:F)) (c := 30) one_ne_zero (by decide)
  rw [ite_eq_left (by decide : 31%3=1), values29] at a
  rw [ite_eq_left (by decide : 31%3=1), values30] at b
  intro eq
  unfold sexticTrace at a b
  rw [eq] at a
  exact (by decide : ¬((22:F)^2 + (-22)^2 = 4^2 + (-4)^2)) (a.symm.trans b)

private theorem branches {c : F} (cc : ∃ a : F, a^3=c) : branchResidue 1 c=16 := by
  obtain ⟨a,ha⟩ := cc
  have h₁ : ∃ x : F, x^3=1 := ⟨1,one_pow _⟩
  have h₂ : ∃ x : F, x^3=1/c := ⟨1/a, by rw [div_pow,one_pow,ha]⟩
  simp only [branchResidue,QuadraticBranchResidue.cubeIndicator,ite_eq_left h₁,ite_eq_left h₂]
  decide

/-- The Weil interval lifts the two verified residue pairs to exact point counts. -/
theorem quadratic_counts (hK : Fintype.card K=31^2)
    (wa : |sexticTrace (ι 1) (ι 29)| ≤ 4*31) (wb : |sexticTrace (ι 1) (ι 30)| ≤ 4*31) :
    sexticPoints (ι 1) (ι 29)=862 ∧ sexticPoints (ι 1) (ι 30)=1054 := by
  have a := (second_candidate_iff K (by decide) hK (b := (1:F)) (c := 29)
    one_ne_zero (by decide) (by decide) wa 100).mp
  have b := (second_candidate_iff K (by decide) hK (b := (1:F)) (c := 30)
    one_ne_zero (by decide) (by decide) wb (-92)).mp
  have h29 : SecondCandidate (1:F) 29 100 := by
    rw [SecondCandidate,branches ⟨11,cubes.1⟩,ite_eq_left (by decide : 31%3=1),values29]
    decide
  have h30 : SecondCandidate (1:F) 30 (-92) := by
    rw [SecondCandidate,branches ⟨6,cubes.2⟩,ite_eq_left (by decide : 31%3=1),values30]
    decide
  have eq29 := a h29
  have eq30 := b h30
  rw [sexticTrace,hK] at eq29 eq30
  change 100 = 962-sexticPoints (ι 1) (ι 29) at eq29
  change -92 = 962-sexticPoints (ι 1) (ι 30) at eq30
  omega

section AcrossScales

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩
private abbrev F₁₃ := ZMod 13

/-- The nonzero collision compares one cube ratio with one noncube ratio. -/
theorem ratio_classes : (∃ x : F₁₃, x^3=9/(2:F₁₃)^2) ∧ ¬ ∃ x : F₁₃, x^3=12/(2:F₁₃)^2 := by
  simp only [eq_div_iff (by decide : (2:F₁₃)^2≠0)]
  decide

/-- At one base, two scales have nonzero trace −2 and distinct second traces.
The two exact second counts only use the usual quadratic Weil bounds. -/
theorem nonzero_collision (L : Type*) [Field L] [Fintype L] [DecidableEq L] [Algebra F₁₃ L]
    (hL : Fintype.card L=13^2)
    (w9 : |sexticTrace (algebraMap F₁₃ L 2) (algebraMap F₁₃ L 9)|≤4*13)
    (w12 : |sexticTrace (algebraMap F₁₃ L 2) (algebraMap F₁₃ L 12)|≤4*13) :
    sexticPoints (2:F₁₃) 9=16 ∧ sexticPoints (2:F₁₃) 12=16 ∧
    sexticPoints (algebraMap F₁₃ L 2) (algebraMap F₁₃ L 9)=220 ∧
    sexticPoints (algebraMap F₁₃ L 2) (algebraMap F₁₃ L 12)=148 := by
  have check (c v : F₁₃) (t : ℤ) (hc : c≠0) (hc1 : c≠1) (hs : IsSquare c)
      (hn : ¬∃ x : F₁₃, x^3=2/c) (hv : H c 6 4=v)
      (hg : (-2:F₁₃)=2^8*v+2^4*c^2*v)
      (ht : (t:F₁₃)=(2^8*v)^2+(2^4*c^2*v)^2)
      (hr : t ≡ 10 [ZMOD 12]) (hw : |t|≤4*13)
      (bound : |sexticTrace (algebraMap F₁₃ L 2) (algebraMap F₁₃ L c)|≤4*13) :
      (-2:ℤ)=sexticTrace (2:F₁₃) c ∧
        t=sexticTrace (algebraMap F₁₃ L 2) (algebraMap F₁₃ L c) := by
    apply (candidate_iff L (by decide : 7<13) hL (by decide) hc hc1 bound _ _).mp
    have e : quadraticChar F₁₃ c=1 := (quadraticChar_one_iff_isSquare hc).mpr hs
    have b : branchResidue (2:F₁₃) c=10 := by
      have nb : ¬∃ x : F₁₃, x^3=2 := by decide
      simp only [branchResidue,QuadraticBranchResidue.cubeIndicator,ite_eq_right nb,ite_eq_right hn]
      decide
    simp only [GroundCandidate, SecondCandidate, b, e]
    refine ⟨⟨by decide, by decide, ?_⟩, hw, hr, ?_⟩
    · change (-2:F₁₃) = 2^8*H c 6 4 + 2^4*c^2*H c 6 4
      rwa [hv]
    · change (t:F₁₃) = (2^8*H c 6 4)^2 + (2^4*c^2*H c 6 4)^2
      rwa [hv]
  have a := check 9 10 (-50) (by decide) (by decide) ⟨3,by decide⟩
    (by rw [show (2:F₁₃)/9=6 from (div_eq_iff (by decide)).mpr (by decide)]; decide)
    (by rw [coefficient_sum]; decide +kernel) (by decide) (by decide) (by decide) (by decide) w9
  have b := check 12 2 22 (by decide) (by decide) ⟨5,by decide⟩
    (by rw [show (2:F₁₃)/12=11 from (div_eq_iff (by decide)).mpr (by decide)]; decide)
    (by rw [coefficient_sum]; decide +kernel) (by decide) (by decide) (by decide) (by decide) w12
  simp only [sexticTrace,ZMod.card,hL] at a b
  omega

/-- At the exceptional scale 5 every nonzero base has 14 ground points. -/
theorem ground_at_thirteen (b : F₁₃) (hb : b ≠ 0) : sexticPoints b 5=14 := by
  have ns : ¬ IsSquare (5:F₁₃) := by
    rw [isSquare_iff_exists_sq]; decide
  have coeff : H (5:F₁₃) 6 4=0 := by rw [coefficient_sum]; decide +kernel
  have getTrace := (ground_candidate_iff (by decide : 7<13) hb (by decide : (5:F₁₃)≠0)
    (by decide : (5:F₁₃)≠1) 0).mp
  have h : GroundCandidate b 5 0 := by
    refine ⟨by decide, ?_⟩
    rw [ite_eq_left (by decide : 13%3=1),quadraticChar_neg_one_iff_not_isSquare.mpr ns]
    refine ⟨by decide, ?_⟩
    change (0:F₁₃)=b^8*H 5 6 4+b^4*5^2*H 5 6 4
    simp [coeff]
  specialize getTrace h
  rw [sexticTrace,ZMod.card] at getTrace
  omega

/-- The order congruence in the cubic-twist agreement theorem matters.
At q=13 the two nonsquare-scale twists already agree in degree one. -/
theorem twist_agreement_at_thirteen :
    (¬ ∃ t : F₁₃, t^3=2) ∧ (∃ t : F₁₃, t^3=5) ∧ ¬ IsSquare (5:F₁₃) ∧
      sexticPoints (2:F₁₃) 5=14 ∧ sexticPoints (4:F₁₃) 5=14 := by
  have ns : ¬ IsSquare (5:F₁₃) := by rw [isSquare_iff_exists_sq]; decide
  exact ⟨by decide,by decide,ns,ground_at_thirteen 2 (by decide),ground_at_thirteen 4 (by decide)⟩

end AcrossScales

section SplitPrimeExamples

private instance : Fact (Nat.Prime 37) := ⟨by decide⟩
private abbrev F₃₇ := ZMod 37

/-- Direct certificates for both branches of twist agreement at a single prime.
The list covers all nonsquare cubes in F₃₇. -/
theorem twist_ground_at_thirty_seven (c : F₃₇) (ns : ¬IsSquare c)
    (cube : ∃ t : F₃₇, t^3=c) :
    (c ∈ ([6,8,14,31] : List F₃₇) ∧ sexticPoints (2:F₃₇) c=38 ∧ sexticPoints (4:F₃₇) c=38) ∨
    (c ∈ ([23,29] : List F₃₇) ∧ sexticPoints (2:F₃₇) c=50 ∧ sexticPoints (4:F₃₇) c=26) := by
  have classify : ∀ c : F₃₇, (¬∃ x : F₃₇, c=x^2) → (∃ t : F₃₇, t^3=c) →
      c∈([6,8,14,31] : List F₃₇) ∨ c∈([23,29] : List F₃₇) := by decide +kernel
  have hc : c≠0 := by rintro rfl; exact ns IsSquare.zero
  have hc1 : c≠1 := by rintro rfl; exact ns IsSquare.one
  have count (b : F₃₇) (s : ℤ) (hb : b≠0) (bound : |s|≤38) (hr : s ≡ 0 [ZMOD 3])
      (res : (s:F₃₇) = b^24*H c 18 12+b^12*c^6*H c 18 12) : sexticPoints b c=38-s := by
    have cand : GroundCandidate b c s := by
      refine ⟨bound,?_⟩
      rw [ite_eq_left (by decide : 37%3=1),quadraticChar_neg_one_iff_not_isSquare.mpr ns]
      exact ⟨by simpa using hr,res⟩
    have tr := (ground_candidate_iff (by decide : 7<37) hb hc hc1 s).mp cand
    rw [sexticTrace,ZMod.card] at tr
    omega
  rcases classify c (fun h => ns ((isSquare_iff_exists_sq c).mpr h)) cube with a|a
  · have coeff : H c 18 12=0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl|rfl|rfl|rfl <;> rw [coefficient_sum] <;> decide +kernel
    refine Or.inl ⟨a,?_,?_⟩
    · exact count 2 0 (by decide) (by decide) (by decide) (by simp [coeff])
    · exact count 4 0 (by decide) (by decide) (by decide) (by simp [coeff])
  · refine Or.inr ⟨a,?_,?_⟩
    · apply count 2 (-12) (by decide) (by decide) (by decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl|rfl <;> rw [coefficient_sum] <;> decide +kernel
    · apply count 4 12 (by decide) (by decide) (by decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl|rfl <;> rw [coefficient_sum] <;> decide +kernel

/-- Two bases at the same exceptional scale over F₁₃ have different quadratic
counts. The hypotheses are the usual quadratic trace bounds. -/
theorem exceptional_counts_at_thirteen (L : Type*) [Field L] [Fintype L] [DecidableEq L]
    [Algebra (ZMod 13) L] (card : Fintype.card L=13^2)
    (w1 : |sexticTrace (algebraMap (ZMod 13) L 1) (algebraMap (ZMod 13) L 5)|≤4*13)
    (w2 : |sexticTrace (algebraMap (ZMod 13) L 2) (algebraMap (ZMod 13) L 5)|≤4*13) :
    sexticPoints (algebraMap (ZMod 13) L 1) (algebraMap (ZMod 13) L 5)=118 ∧
    sexticPoints (algebraMap (ZMod 13) L 2) (algebraMap (ZMod 13) L 5)=196 := by
  have coeff : H (5:ZMod 13) 6 4=0 := by rw [coefficient_sum]; decide +kernel
  have candidate (b : ZMod 13) (t : ℤ) (bound : |t|≤4*13) (res : t ≡ branchResidue b 5 [ZMOD 12])
      (z : (t:ZMod 13)=0) : SecondCandidate b 5 t := by
    refine ⟨bound,res,?_⟩
    rw [ite_eq_left (by decide : 13%3=1)]
    change (t:ZMod 13)=(b^8*H 5 6 4)^2+(b^4*5^2*H 5 6 4)^2
    simp [coeff,z]
  have lift (b : ZMod 13) (hb : b≠0) (t : ℤ) (bound : |sexticTrace (algebraMap _ L b) (algebraMap (ZMod 13) L 5)|≤4*13)
      (cand : SecondCandidate b 5 t) : sexticPoints (algebraMap _ L b) (algebraMap (ZMod 13) L 5)=170-t := by
    have e := (second_candidate_iff L (by decide : 7<13) card hb (by decide) (by decide) bound t).mp cand
    rw [sexticTrace,card] at e
    omega
  exact ⟨lift 1 (by decide) 52 w1 (candidate 1 52 (by decide) (by
    simp only [branchResidue,QuadraticBranchResidue.cubeIndicator,
      ite_eq_left (by decide : ∃ t : ZMod 13, t^3=1),
      show (1:ZMod 13)/5=8 from (div_eq_iff (by decide)).mpr (by decide),
      ite_eq_left (by decide : ∃ t : ZMod 13, t^3=8)]
    decide) (by decide)),
    lift 2 (by decide) (-26) w2 (candidate 2 (-26) (by decide) (by
    simp only [branchResidue,QuadraticBranchResidue.cubeIndicator,
      ite_eq_right (by decide : ¬∃ t : ZMod 13, t^3=2),
      show (2:ZMod 13)/5=3 from (div_eq_iff (by decide)).mpr (by decide),
      ite_eq_right (by decide : ¬∃ t : ZMod 13, t^3=3)]
    decide) (by decide))⟩

end SplitPrimeExamples

end TraceCriterion.CubeBaseCounterexample
