import TraceCriterion.SquareScaleQuotients

/-! Four explicit geometric classes at the trace -2 cmX, certified using
torsion points on the elliptic quotients and their quadratic twists. -/
namespace TraceCriterion.ExplicitTraceFiber

open Secp256k1 OrdinaryTraceMultiplicity Finset

abbrev ell : ℕ := 5669387787833452836421905244327672652059
abbrev ellTwist : ℕ := 41245443549316649091297836755593555342121
abbrev expected : ℕ := p+1-2*cmX
abbrev expectedTwist : ℕ := p+1+2*cmX

private theorem ell_prime : Nat.Prime ell := by
  unfold ell
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 17, 5581, 856649, 10819944659, 1074474264534912049] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 31] },
    .lucas { root := 3, primeFactors := [2, 13, 8237] },
    .lucas { root := 2, primeFactors := [2, 29, 71] },
    .lucas { root := 2, primeFactors := [2, 2729, 1982401] },
    .lucas { root := 3, primeFactors := [2, 11, 31] },
    .lucas { root := 13, primeFactors := [2, 3, 5, 7, 59] },
    .lucas { root := 11, primeFactors := [2, 3, 5634817, 3972601153] },
    .lucas { root := 5, primeFactors := [2, 3, 11, 23, 29] },
    .lucas { root := 5, primeFactors := [2, 3, 13, 89, 1987] },
    .lucas { root := 2, primeFactors := [2, 3, 331] }])

private theorem ellTwist_prime : Nat.Prime ellTwist := by
  unfold ellTwist
  primality (cert := .witnesses [
    .lucas { root := 17, primeFactors := [2, 3, 5, 23, 43, 683, 10831, 2115501083477, 10154233502317] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 19] },
    .lucas { root := 2, primeFactors := [2, 11, 137, 2819, 124493] },
    .lucas { root := 2, primeFactors := [2, 1409] },
    .lucas { root := 3, primeFactors := [2, 11] },
    .lucas { root := 2, primeFactors := [2, 31123] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 13, 19] },
    .lucas { root := 2, primeFactors := [2, 3, 31340226859] },
    .lucas { root := 2, primeFactors := [2, 3, 63997, 81619] },
    .lucas { root := 2, primeFactors := [2, 3, 5333] },
    .lucas { root := 2, primeFactors := [2, 31, 43] },
    .lucas { root := 3, primeFactors := [2, 3, 61, 223] }])

def sixthRoot : Fin 4 → F := ![
  109904042730440589221548964271416955749536544821296527728899929331986606778162,
  28100330992895610353268285829309282551047679253508854792893402393735676496408,
  51286784131133245674839067248077691482457981267938970714659665766715226593223,
  6690519445619430338524553349067258157045532584672987232278057386166357157228]

def parameter : Fin 4 → F := ![
  61667569692455396994116093504671042701902745342675380985171716373732572948260,
  111540976000410533484459778611592795386461401487025503545973729922842498370424,
  105612398145169533002082673437753428261924452693389854684802146792721911454462,
  110579275005661610797255875501182287107799892768286642878873493709087845946717]

/-- Both signs enter the character-sum proof on the genus-two curve. -/
def orientedParameter : Fin 8 → F := ![parameter 0, parameter 1, parameter 2, parameter 3,
  -parameter 0, -parameter 1, -parameter 2, -parameter 3]

def coordinates : Fin 8 → F × F := ![
  (40457723133366780115771768482747107353419582493783623876200774480356577285248,
   111180175457505134471267086682349082691726992215276086201805548023477636669607),
  (62613298369153305571773944963057707387646085601275731681502316700167822944373,
   44210698459491565407192788515176086719623747964799908910804750340581148004990),
  (102513718525082669209482677478730199395410664872402382360190773151272286078050,
   24678290991188003396301149729356543721414047766727176872916408142554908738655),
  (110046436676608642836732047868169858639941925322801013714421412498127037159091,
   107943242284691960512491388018725191854819366347164113322821717874181546511717),
  (47429598940504765136426310347466787629666712242646126488716788832347759241184,
   58700106658089085700376358474950829243008385412655561846919211226063338638345),
  (41526767687002259608793057209581114290429723440792007592893388150235829345375,
   83822704246698485393696683921943153280093133687825149913198989302422930597301),
  (35829016857251438714572422808822625884327724826849116395574664296525166208618,
   44009158617767420947186522282413254496002796640164147353156176044630279278036),
  (26086680172568958436489981695176054228859273382406752942377945801055411192454,
   34992117506750832117831053094153783698104382429816004971551901244699324864378)]

def twistCoordinates : Fin 8 → F × F := ![
  (53944632954019133347388063852834614525917544399684363593827855255931707111109,
   66314981552542435210607413489998511556662816964664526587547484991643207758719),
  (6475191851178275821568565436587799985184897374199125692761736454729976142456,
   95205928575868950301148447129636932499660781570692713227867110607153329106102),
  (62837838897845770414110050434117260558692892833931360268664923764901604369118,
   110882534740086914223496625637292057681048894929285022670177258113667073298619),
  (60993030265341376134095306336584276777218265057868839263352794967952893317876,
   13905158863169513796394363393802119657372888087778882925049542886920614742294),
  (89008020893128517209037765582674167395644832460876052493381651469645306546783,
   76322189045560958129975195962727736126338356308833118316359969714985354542514),
  (46482453737041795908614312071135890453507469926397666908019237694249393451973,
   18541231585106620667562919009256859325380513025460164199852691142432469778718),
  (7333165806466927769834048865005320350692987141417571005422669667679173550138,
   32682009497077021328093113674884219517726650615914962659171049816083418048791),
  (87780102185276464025710720753361596562576869335591656525237115977639977272897,
   15150712214467220491559589145921543930338098433449753042568959842187085888390)]

def scale (i : Fin 4) : F := sixthRoot i ^ 6
def invariant (c : F) : F := (1-c)^2/c

theorem parameters : ∀ i, sixthRoot i ≠ 0 ∧ scale i ≠ 1 ∧
    parameter i = sixthRoot i ^ 3 + (sixthRoot i)⁻¹ ^ 3 := by decide +kernel

theorem rational_scale : scale 0 = 27/28 := by decide +kernel

theorem distinct_invariants : ∀ i j, i ≠ j → invariant (scale i) ≠ invariant (scale j) := by
  decide +kernel

def witnessCubic (z : F) := 1088000000*z^3 - 4007189136*z^2 + 56991251112*z - 1

/-- All roots of the displayed cubic, via its complete factorization in F. -/
theorem witness_roots (z : F) :
    witnessCubic z = 0 ↔ z = invariant (scale 1) ∨ z = invariant (scale 2) ∨ z = invariant (scale 3) := by
  let a := invariant (scale 1)
  let b := invariant (scale 2)
  let c := invariant (scale 3)
  have e₁ : 1088000000*(a+b+c) = 4007189136 := by decide +kernel
  have e₂ : 1088000000*(a*b+b*c+c*a) = 56991251112 := by decide +kernel
  have e₃ : 1088000000*a*b*c = 1 := by decide +kernel
  have factor : witnessCubic z = 1088000000*(z-a)*(z-b)*(z-c) := by
    unfold witnessCubic
    linear_combination z^2*e₁ - z*e₂ + e₃
  rw [factor]
  simp only [mul_eq_zero, sub_eq_zero, show (1088000000:F) ≠ 0 by decide, false_or, or_assoc]
  rfl

theorem invariant_fiber {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) :
    invariant c = invariant d ↔ c = d ∨ c*d = 1 := by
  have E (u : F) (hu : u ≠ 0) : invariant u = u+u⁻¹-2 := by
    unfold invariant
    field_simp
    ring
  rw [E c hc, E d hd, sub_left_inj]
  exact reciprocal_fiber hc hd

def linearCoeff {K : Type*} [Field K] (a : K) := -15-6*a
def constantCoeff {K : Type*} [Field K] (a : K) := a^2+14*a+22
abbrev short {K : Type*} [Field K] (b d : K) : WeierstrassCurve.Affine K := ⟨0, 0, 0, b, d⟩
abbrev quotient (i : Fin 8) := short (linearCoeff (orientedParameter i)) (constantCoeff (orientedParameter i))
abbrev twist (i : Fin 8) := short (linearCoeff (orientedParameter i)) (-constantCoeff (orientedParameter i))

theorem quotient_translation {K : Type*} [Field K] (a x : K) :
    quotientRhs a (x-3) = x^3+linearCoeff a*x+constantCoeff a := by
  unfold quotientRhs linearCoeff constantCoeff
  ring

private theorem certificateData : ∀ i, (quotient i).Δ ≠ 0 ∧ (twist i).Δ ≠ 0 ∧
    (quotient i).Equation (coordinates i).1 (coordinates i).2 ∧
    (twist i).Equation (twistCoordinates i).1 (twistCoordinates i).2 := by
  simp only [WeierstrassCurve.Affine.equation_iff]
  decide +kernel

private def witness (i : Fin 8) : (quotient i).Point := .some _ _
  (((quotient i).equation_iff_nonsingular_of_Δ_ne_zero (certificateData i).1).mp (certificateData i).2.2.1)

private def twistWitness (i : Fin 8) : (twist i).Point := .some _ _
  (((twist i).equation_iff_nonsingular_of_Δ_ne_zero (certificateData i).2.1).mp (certificateData i).2.2.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem torsion : ∀ i, ell • witness i = 0 ∧ ellTwist • twistWitness i = 0 := by
  decide +kernel

theorem certified_orders (i : Fin 8) :
    addOrderOf (witness i) = ell ∧ addOrderOf (twistWitness i) = ellTwist := by
  have : Fact ell.Prime := ⟨ell_prime⟩
  have : Fact ellTwist.Prime := ⟨ellTwist_prime⟩
  exact ⟨addOrderOf_eq_prime (torsion i).1 (WeierstrassCurve.Affine.Point.some_ne_zero _),
         addOrderOf_eq_prime (torsion i).2 (WeierstrassCurve.Affine.Point.some_ne_zero _)⟩

theorem short_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h₂ : ringChar K ≠ 2) (b d : K) (hΔ : (short b d).Δ ≠ 0) :
    (Nat.card (short b d).Point : ℤ) = 1 + ∑ x : K, (quadraticChar K (x^3+b*x+d) + 1) := by
  let e : (short b d).Point ≃ Option (Σ x : K, {y : K // y^2 = x^3+b*x+d}) := {
    toFun := fun P => match P with
      | .zero => none
      | .some x y h => some ⟨x, y, by simpa [WeierstrassCurve.Affine.equation_iff, short] using h.1⟩
    invFun := fun P => match P with
      | none => .zero
      | some ⟨x,y,h⟩ => .some x y (((short b d).equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
          (by simpa [WeierstrassCurve.Affine.equation_iff, short] using h))
    left_inv := by rintro (_ | ⟨x,y,h⟩) <;> rfl
    right_inv := by rintro (_ | ⟨x,y,h⟩) <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_subtype, Nat.cast_add, Nat.cast_sum, Nat.cast_one, ← Set.toFinset_ofPred,
    quadraticChar_card_sqrts h₂]
  ring

theorem complementary_orders (i : Fin 8) :
    Nat.card (quotient i).Point + Nat.card (twist i).Point = 2*(p+1) := by
  let b := linearCoeff (orientedParameter i)
  let d := constantCoeff (orientedParameter i)
  have hn : quadraticChar F (-1) = -1 := by
    simpa only [legendreSym,Int.cast_neg,Int.cast_one] using quadratic_characters.2.2.2.2.2.2.1
  have perm := Equiv.sum_comp (Equiv.neg F) (fun x : F => quadraticChar F (x^3+b*x-d))
  have negTerm (x : F) : quadraticChar F ((-x)^3+b*(-x)-d) = -quadraticChar F (x^3+b*x+d) := by
    rw [show (-x)^3+b*(-x)-d = (-1)*(x^3+b*x+d) by ring, map_mul, hn, neg_one_mul]
  change (∑ x : F, quadraticChar F ((-x)^3+b*(-x)-d)) = _ at perm
  simp_rw [negTerm] at perm
  rw [sum_neg_distrib] at perm
  zify
  have h₂ : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  rw [short_card h₂ _ _ (certificateData i).1, short_card h₂ _ _ (certificateData i).2.1]
  change (1 + ∑ x : F, (quadraticChar F (x^3+b*x+d)+1)) +
    (1 + ∑ x : F, (quadraticChar F (x^3+b*x+ -d)+1)) = _
  simp only [← sub_eq_add_neg, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  linarith

/-- The two prime-order certificates and the exact sum of the orders
determine each cardinality, without assuming the Hasse bound. -/
theorem order_unique {m n : ℕ} (hm : ell ∣ m) (hn : ellTwist ∣ n)
    (hs : m+n=2*(p+1)) : m=expected ∧ n=expectedTwist := by
  have cop : IsCoprime (ell:ℤ) (ellTwist:ℤ) :=
    ⟨-8508876129839221034451249250588032185356, 1169586608058123089887609184492902409405, by decide +kernel⟩
  have hm' : (ell:ℤ) ∣ (m:ℤ) := by exact_mod_cast hm
  have hn' : (ellTwist:ℤ) ∣ (n:ℤ) := by exact_mod_cast hn
  have e : (ell:ℤ) ∣ (expected:ℤ) := by decide +kernel
  have t : (ellTwist:ℤ) ∣ (expectedTwist:ℤ) := by decide +kernel
  have total : expected+expectedTwist = 2*(p+1) := by decide +kernel
  have diff : (m:ℤ) - expected = (expectedTwist:ℤ) - n := by omega
  have dl := dvd_sub hm' e
  have dt := dvd_sub t hn'
  rw [←diff] at dt
  obtain ⟨k, hk⟩ := cop.mul_dvd dl dt
  norm_num [ell,ellTwist,expected,expectedTwist,cmX,p] at hk hs ⊢
  omega

theorem quotient_orders (i : Fin 8) :
    Nat.card (quotient i).Point = expected ∧ Nat.card (twist i).Point = expectedTwist := by
  apply order_unique _ _ (complementary_orders i)
  · rw [← (certified_orders i).1]
    exact addOrderOf_dvd_natCard _
  · rw [← (certified_orders i).2]
    exact addOrderOf_dvd_natCard _

theorem quotient_character_sum (i : Fin 8) :
    (∑ x : F, quadraticChar F (quotientRhs (orientedParameter i) x)) = -2*(cmX:ℤ) := by
  let a := orientedParameter i
  have shift := Equiv.sum_comp (Equiv.addRight (-3:F)) (fun x : F => quadraticChar F (quotientRhs a x))
  change (∑ x : F, quadraticChar F (quotientRhs a (x+ -3))) = _ at shift
  simp_rw [←sub_eq_add_neg, quotient_translation] at shift
  have order := short_card (by rw [ZMod.ringChar_zmod_n]; decide) _ _ (certificateData i).1
  rw [(quotient_orders i).1] at order
  simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at order
  change (∑ x : F, quadraticChar F (quotientRhs a x)) = _
  rw [←shift]
  change (expected:ℤ) = 1+((∑ x : F, quadraticChar F (x^3+linearCoeff a*x+constantCoeff a)) + p) at order
  have n : (expected:ℤ) = (p:ℤ)+1-2*cmX := by decide +kernel
  linarith

theorem nonsingular (i : Fin 8) : (quotient i).Δ ≠ 0 ∧ (twist i).Δ ≠ 0 :=
  ⟨(certificateData i).1, (certificateData i).2.1⟩

/-- The trace of the original projective genus-two curve from its two
chart counts, proved without geometric or point-count hypotheses. -/
theorem ground_trace (i : Fin 4) : MarkedScales.sexticTrace (7:F) (scale i) = -2*(cmX:ℤ) := by
  have pair : ∀ j : Fin 4, orientedParameter (j.castLE (by decide)) = parameter j ∧
      orientedParameter (j.natAdd 4) = -parameter j := by decide +kernel
  have h := SquareScaleQuotients.twice_ground_trace (by rw [ZMod.ringChar_zmod_n]; decide : ringChar F ≠ 2)
    (by decide) (parameters i).1 (parameters i).2.1 (by decide) CubicTwistTraces.secp_parameters.2.2.1
  dsimp only at h
  rw [←(parameters i).2.2, ←(pair i).1, quotient_character_sum, (pair i).1,
    ←(pair i).2, quotient_character_sum] at h
  change 2*MarkedScales.sexticTrace (7:F) (scale i) = _ at h
  linarith

/-- All four zeta series agree under the usual genus-two Weil data. -/
theorem equal_zeta (i j : Fin 4)
    (wi : WeilTraceReconstruction.GenusTwoWeilRoots p (DegreeFiveWeilBridge.chartTrace (7:F) (scale i)))
    (wj : WeilTraceReconstruction.GenusTwoWeilRoots p (DegreeFiveWeilBridge.chartTrace (7:F) (scale j))) :
    ExtensionAgreement.zetaSeries p 1 7 (scale i) = ExtensionAgreement.zetaSeries p 1 7 (scale j) := by
  have cube (k : Fin 4) : ∃ t : F, t^3=scale k := ⟨sixthRoot k^2, by unfold scale; ring⟩
  apply (Secp256k1ScaleRigidity.zeta_iff_ground (pow_ne_zero _ (parameters i).1)
    (pow_ne_zero _ (parameters j).1) (parameters i).2.1 (parameters j).2.1 (cube i) (cube j) wi wj).mpr
  simpa only [MarkedScales.sexticTrace, sub_right_inj, scale] using (ground_trace i).trans (ground_trace j).symm

/-- All scales in the explicit certificate, including both reciprocal models. -/
def listed : Finset F := univ.image scale ∪ univ.image (fun i => (scale i)⁻¹)

theorem listed_card : listed.card = 8 := by decide +kernel

theorem listed_iff {c : F} (hc : c ≠ 0) : c ∈ listed ↔
    (756*invariant c-1)*witnessCubic (invariant c) = 0 := by
  have atFirst : 756*invariant (scale 0) = 1 := by decide +kernel
  have occurs (i : Fin 4) (e : invariant c = invariant (scale i)) : c ∈ listed := by
    rcases (invariant_fiber hc (pow_ne_zero _ (parameters i).1)).mp e with h | h
    · exact mem_union_left _ (h ▸ mem_image_of_mem scale (mem_univ i))
    · have h' : c = (scale i)⁻¹ := by
        have hn : scale i ≠ 0 := pow_ne_zero 6 (parameters i).1
        rw [←one_div,eq_div_iff hn]; exact h
      exact mem_union_right _ (h' ▸ mem_image_of_mem (fun j => (scale j)⁻¹) (mem_univ i))
  constructor
  · intro h
    have check : ∀ i, (756*invariant (scale i)-1)*witnessCubic (invariant (scale i)) = 0 ∧
        (756*invariant ((scale i)⁻¹)-1)*witnessCubic (invariant ((scale i)⁻¹)) = 0 := by decide +kernel
    rcases mem_union.mp h with ha | hb
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (check i).1
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact (check i).2
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact occurs 0 (mul_left_cancel₀ (by decide : (756:F) ≠ 0) ((sub_eq_zero.mp h).trans atFirst.symm))
    · rcases (witness_roots _).mp h with h | h | h
      · exact occurs 1 h
      · exact occurs 2 h
      · exact occurs 3 h

theorem listed_ground_trace {c : F} (hc : c ∈ listed) :
    MarkedScales.sexticTrace (7:F) c = -2*(cmX:ℤ) := by
  rcases mem_union.mp hc with hm | hm
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact ground_trace i
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have hchar : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
    have base := SquareScaleQuotients.twice_ground_trace hchar (by decide) (parameters i).1
      (parameters i).2.1 (by decide) CubicTwistTraces.secp_parameters.2.2.1
    have distinct : ∀ k, ((sixthRoot k)⁻¹)^6 ≠ 1 := by decide +kernel
    have other := SquareScaleQuotients.twice_ground_trace hchar (by decide) (inv_ne_zero (parameters i).1)
      (distinct i) (by decide) CubicTwistTraces.secp_parameters.2.2.1
    dsimp only at base other
    rw [inv_inv, add_comm ((sixthRoot i)⁻¹ ^ 3) _, inv_pow] at other
    change 2*MarkedScales.sexticTrace (7:F) (scale i) = _ at base
    change 2*MarkedScales.sexticTrace (7:F) ((scale i)⁻¹) = _ at other
    linarith [ground_trace i]

open MarkedScales Secp256k1MarkedNumerator in
/-- The same eight scales have an identical number of mixed starting
orbits for their conic configurations on the standard elliptic curve. -/
theorem listed_mixed_starts {l : F} (hl : l ≠ 0) (hc : l^3 ∈ listed) :
    marked 7 (StandardCollision.cubeScale l hl) =
      19298681539552699237261830834781317975433108802192810732606416235202014907374 := by
  have h : ground l = -2*(cmX:ℤ) := listed_ground_trace hc
  have sq : IsSquare l := by
    by_contra hn
    have d := (three_dvd_ground_iff l hl).mpr hn
    rw [h] at d
    exact (by decide +kernel : ¬ (3:ℤ) ∣ -2*(cmX:ℤ)) d
  have eq := ground_eq_marked l hl
  rw [h, (quadraticChar_one_iff_isSquare hl).mpr sq] at eq
  norm_num [cmX, p] at eq
  omega

end TraceCriterion.ExplicitTraceFiber
