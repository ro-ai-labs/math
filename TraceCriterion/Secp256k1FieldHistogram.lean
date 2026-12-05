import TraceCriterion.HistogramConics
import TraceCriterion.Secp256k1Histogram

/-! # The secp256k1 histogram on sets of field abscissae -/

open WeierstrassCurve.Affine Finset
open scoped BigOperators

namespace TraceCriterion.Secp256k1

open FrobeniusSections SupportHistogram SectionCounts

variable (L : Type*) [Field L] [DecidableEq L] [Algebra F L]

private theorem delta : curve.Δ ≠ 0 :=
  Results.shortWeierstrassSeven_discriminant_ne_zero p prime (by decide) (by decide)

private theorem odd_curve : Odd (Nat.card (curve⁄F).Point) := by
  rw [show curve⁄F = curve from WeierstrassCurve.map_id _,curve_order]
  exact ⟨n/2, by decide⟩

omit [DecidableEq L] in
private theorem deltaL : (curve⁄L).Δ ≠ 0 := by
  rw [show curve⁄L = curve.map (algebraMap F L) from rfl,WeierstrassCurve.map_Δ]
  exact (map_ne_zero _).mpr delta

omit [DecidableEq L] in
private theorem equationL {x y : L} : (curve⁄L).Equation x y ↔ y^2=x^3+7 := by
  simp [equation_iff,WeierstrassCurve.baseChange,curve,Results.shortWeierstrassSeven,map_ofNat]

private theorem twist_eq {x y : F} : twist.Equation x y ↔ y^2=x^3-7 := by
  simp [equation_iff,twist,sub_eq_add_neg]

omit [DecidableEq L] in
private theorem twist_chart (a : L) (ha : a^2= -1) {x y : F} (h : twist.Nonsingular x y) :
    (curve⁄L).Nonsingular (-(algebraMap F L x)) (a*algebraMap F L y) := by
  apply ((curve⁄L).equation_iff_nonsingular_of_Δ_ne_zero (deltaL L)).mp
  rw [equationL,mul_pow,ha,←map_pow,(twist_eq.mp h.1),map_sub,map_pow,map_ofNat]
  ring

private def sendPoint (a : L) (ha : a^2= -1) : twist.Point → (curve⁄L).Point
  | .zero => 0
  | .some _ _ h => .some _ _ (twist_chart L a ha h)

private lemma twist_negY (x y : F) : twist.negY x y = -y := by simp [negY]
omit [DecidableEq L] in
private lemma base_negY (x y : L) : (curve⁄L).negY x y = -y := by
  simp [negY,WeierstrassCurve.baseChange,curve,Results.shortWeierstrassSeven]

omit [DecidableEq L] [Algebra F L] in
private lemma nonzero_i {a : L} (ha : a^2= -1) : a ≠ 0 := by
  rintro rfl; simp at ha

omit [DecidableEq L] in
private lemma coords_inverse (a : L) (ha : a^2= -1) (x u y v : F) :
    (-(algebraMap F L x) = -(algebraMap F L u) ∧
        a*algebraMap F L y = (curve⁄L).negY (-(algebraMap F L u)) (a*algebraMap F L v)) ↔
      x=u ∧ y=twist.negY u v := by
  rw [base_negY,twist_negY,neg_inj,←mul_neg,←(algebraMap F L).map_neg v,
    mul_right_inj' (nonzero_i L ha),(algebraMap F L).injective.eq_iff,(algebraMap F L).injective.eq_iff]

private lemma slope_change (a : L) (ha : a^2= -1) (x u y v : F) :
    (curve⁄L).slope (-(algebraMap F L x)) (-(algebraMap F L u))
      (a*algebraMap F L y) (a*algebraMap F L v) = -a * algebraMap F L (twist.slope x u y v) := by
  let j := algebraMap F L
  by_cases hx : x=u
  · subst u
    by_cases hy : y=twist.negY x v
    · have h := (coords_inverse L a ha x x y v).mpr ⟨rfl,hy⟩
      rw [slope_of_Y_eq h.1 h.2,slope_of_Y_eq rfl hy,map_zero,mul_zero]
    · have hnot := fun h => hy ((coords_inverse L a ha x x y v).mp ⟨rfl,h⟩).2
      rw [slope_of_Y_ne rfl hnot,slope_of_Y_ne rfl hy,twist_negY,base_negY]
      simp only [WeierstrassCurve.baseChange,curve,Results.shortWeierstrassSeven,
        WeierstrassCurve.map, map_zero,zero_mul,mul_zero,add_zero,sub_zero,map_div₀,
        map_mul,map_ofNat,map_pow,neg_sq,sub_neg_eq_add,map_add]
      change 3*(j x)^2/(a*j y+a*j y) = -a*(3*(j x)^2/(j y+j y))
      rw [←mul_add,mul_comm a _,div_mul_eq_div_div]
      have hInv : a⁻¹ = -a := by
        apply inv_eq_of_mul_eq_one_right
        linear_combination -ha
      rw [div_eq_mul_inv _ a,hInv,mul_comm]
  · have hxn : -(j x) ≠ -(j u) := fun h => hx (j.injective (neg_injective h))
    rw [slope_of_X_ne hxn,slope_of_X_ne hx,map_div₀,map_sub,map_sub]
    change (a*j y-a*j v)/(-j x-(-j u)) = -a * ((j y-j v)/(j x-j u))
    rw [←mul_sub,show -j x-(-j u) = -(j x-j u) by ring,div_neg,mul_div_assoc,neg_mul]

omit [DecidableEq L] in
private lemma sumX (a : L) (ha : a^2= -1) (x u m : F) :
    (curve⁄L).addX (-(algebraMap F L x)) (-(algebraMap F L u)) (-a*algebraMap F L m) =
      -(algebraMap F L (twist.addX x u m)) := by
  simp [addX,WeierstrassCurve.baseChange,curve,Results.shortWeierstrassSeven,mul_pow,ha]
  ring

omit [DecidableEq L] in
private lemma sumY (a : L) (ha : a^2= -1) (x u y m : F) :
    (curve⁄L).addY (-(algebraMap F L x)) (-(algebraMap F L u)) (a*algebraMap F L y) (-a*algebraMap F L m) =
      a*algebraMap F L (twist.addY x u y m) := by
  simp only [addY,negAddY,base_negY,twist_negY,sumX L a ha,map_neg,map_add,map_mul,map_sub]
  ring

/-- The concrete twist point maps to `(-x, i y)` with `i²=-1`. The map
respects secants, tangents, vertical lines and the identity. -/
noncomputable def twistHom (a : L) (ha : a^2= -1) : twist.Point →+ (curve⁄L).Point where
  toFun := sendPoint L a ha
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩)
    any_goals rfl
    by_cases hv : x=u ∧ y=twist.negY u v
    · have hvl := (coords_inverse L a ha x u y v).mpr hv
      rw [Point.add_of_Y_eq hv.1 hv.2]
      exact (Point.add_of_Y_eq hvl.1 hvl.2).symm
    · have hvl := fun h => hv ((coords_inverse L a ha x u y v).mp h)
      rw [Point.add_some hv]
      change Point.some _ _ _ = Point.some _ _ (twist_chart L a ha h) + Point.some _ _ (twist_chart L a ha k)
      rw [Point.add_some hvl,Point.some.injEq]
      exact ⟨(by rw [slope_change L a ha,sumX L a ha]),(by rw [slope_change L a ha,sumY L a ha])⟩

omit [DecidableEq L] in
private theorem imaginary [IsAlgClosed L] :
    ∃ a : L, a^2= -1 ∧ FiniteField.frobeniusAlgHom F L a= -a := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (n:=2) (by decide)
  let σ := FiniteField.frobeniusAlgHom F L
  have hh : (σ a)^2=a^2 := by rw [←map_pow,ha,map_neg,map_one]
  refine ⟨a,ha,(sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_left ?_⟩
  intro he
  obtain ⟨v,hv⟩ := Results.frobenius_fixed_in_base he
  have hn : ¬ IsSquare (-1 : F) := by
    simpa only [Int.cast_neg,Int.cast_one] using ((legendreSym.eq_neg_one_iff (p:=p) (a:=-1)).mp quadratic_characters.2.2.2.2.2.2.1)
  apply hn
  refine ⟨v,(algebraMap F L).injective ?_⟩
  rw [map_neg,map_one,map_mul,hv,←pow_two,ha]

/-- Every Frobenius-negated point comes from a unique point on the SEC
quadratic twist, with the inherited elliptic-curve group law. -/
noncomputable def twistEquivMinusOfRoot (a : L) (ha : a^2= -1) (hσ : FiniteField.frobeniusAlgHom F L a= -a) :
    twist.Point ≃+ minus (frob (L:=L) curve) := by
  let j := algebraMap F L
  let f := twistHom L a ha
  have hm (P : twist.Point) : f P ∈ minus (frob curve) := by
    cases P with
    | zero => exact (minus _).zero_mem
    | some x y h =>
      apply (mem_minus _).mpr
      exact (Point.some.injEq ..).mpr ⟨by rw [map_neg,(FiniteField.frobeniusAlgHom F L).commutes],
        by rw [base_negY,map_mul,hσ,(FiniteField.frobeniusAlgHom F L).commutes,neg_mul]⟩
  let g := f.codRestrict _ hm
  apply AddEquiv.ofBijective g
  constructor
  · intro P Q he
    have hh := congrArg (fun z : minus (frob (L:=L) curve) => z.val) he
    change sendPoint L a ha P = sendPoint L a ha Q at hh
    cases P <;> cases Q
    · rfl
    · contradiction
    · contradiction
    · obtain ⟨h₁,h₂⟩ := Point.some.inj hh
      exact (Point.some.injEq ..).mpr ⟨j.injective (neg_injective h₁),j.injective (mul_left_cancel₀ (nonzero_i L ha) h₂)⟩
  · rintro ⟨P,hP⟩
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y h =>
      obtain ⟨z,rfl⟩ := (rational_abscissa curve h).mp (Or.inr hP)
      obtain ⟨v,rfl⟩ := (twist_ordinate curve rfl rfl (nonzero_i L ha) hσ z y h).mp hP
      have hh := (equationL L).mp h.1
      rw [mul_pow,ha,neg_one_mul] at hh
      have he : v^2 = (-z)^3-7 := by
        apply j.injective
        simp only [map_pow,map_sub,map_neg,map_ofNat]
        change (algebraMap F L v)^2 = (-(algebraMap F L z))^3-7
        linear_combination -hh
      have hΔ : twist.Δ ≠ 0 := by decide +kernel
      have hpt := (twist.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (twist_eq.mpr he)
      refine ⟨.some (-z) v hpt,Subtype.ext ?_⟩
      exact (Point.some.injEq ..).mpr ⟨by rw [map_neg,neg_neg],rfl⟩

noncomputable def twistEquivMinus [IsAlgClosed L] : twist.Point ≃+ minus (frob (L:=L) curve) :=
  twistEquivMinusOfRoot L (imaginary L).choose (imaginary L).choose_spec.1 (imaginary L).choose_spec.2

private noncomputable def curveEquivPlus : curve.Point ≃+ plus (frob (L:=L) curve) := by
  let e : curve.Point ≃+ (curve⁄F).Point := by
    rw [show curve⁄F = curve from WeierstrassCurve.map_id _]
  exact e.trans (plusEquiv curve)

private theorem free {T : Type*} [AddCommGroup T] [Fintype T] (h : Odd (Fintype.card T)) (x:T) (hx : 2 • x=0) :
      x=0 := by
  obtain ⟨a,ha⟩ := h
  have hz : Fintype.card T • x=0 := card_nsmul_eq_zero
  rwa [ha,add_nsmul,mul_nsmul,hx,smul_zero,one_nsmul,zero_add] at hz

private theorem stats_equiv {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H)
    (ho : Odd (Fintype.card G)) (hs : 5 ≤ Fintype.card G) :
    (unsignedTriples H).card = (unsignedTriples G).card ∧
    (disjointPairs univ (unsignedTriples H)).card = (disjointPairs univ (unsignedTriples G)).card ∧
    (configurations 6 (0:H)).card = (configurations 6 (0:G)).card := by
  have hc := Fintype.card_congr e.toEquiv
  have hh : Odd (Fintype.card H) := hc ▸ ho
  have hsize : 5 ≤ Fintype.card H := hc ▸ hs
  have eqTor (k : ℕ) : (multipleFiber k (0:H)).card = (multipleFiber k (0:G)).card := by
    apply card_nbij e.symm
    · intro x hx
      exact mem_multipleFiber.mpr (by rw [←map_nsmul,mem_multipleFiber.mp hx,map_zero])
    · exact e.symm.injective.injOn
    · intro x hx
      exact ⟨e x,mem_multipleFiber.mpr (by rw [←map_nsmul,mem_multipleFiber.mp hx,map_zero]),e.symm_apply_apply x⟩
  have eqTor' (k : ℕ) :
      (univ.filter fun x : H => k • x=0).card = (univ.filter fun x : G => k • x=0).card := eqTor k
  have hL := unsigned_triple_count (free hh) hsize
  have hD := unsigned_disjoint_pair_formula hh
  have hZ := SixSubsetCounts.six_count hh
  dsimp only at hL hD hZ
  rw [←hc,eqTor'] at hL
  rw [←hc,eqTor',eqTor'] at hD
  rw [←hc,eqTor,eqTor] at hZ
  refine ⟨hL.trans (unsigned_triple_count (free ho) hs).symm,hD.trans (unsigned_disjoint_pair_formula ho).symm,?_⟩
  have he := hZ.trans (SixSubsetCounts.six_count ho).symm
  omega

/-- Actual ground-field supports with k normalized geometric conic lifts. -/
noncomputable def secpFieldHistogram [IsAlgClosed L] (k : ℕ) : Finset (Finset F) :=
  fieldHistogram (L:=L) curve delta odd_curve k

private theorem histogram_formula [IsAlgClosed L] :
    2*(secpFieldHistogram L 2).card +
      4*((disjointPairs univ (unsignedTriples curve.Point)).card +
         (disjointPairs univ (unsignedTriples twist.Point)).card) =
      (configurations 6 (0:curve.Point)).card + (configurations 6 (0:twist.Point)).card ∧
    (secpFieldHistogram L 4).card =
      (disjointPairs univ (unsignedTriples curve.Point)).card + (disjointPairs univ (unsignedTriples twist.Point)).card +
      (unsignedTriples curve.Point).card * (unsignedTriples twist.Point).card := by
  have hn : Fintype.card curve.Point = n := Nat.card_eq_fintype_card.symm.trans curve_order
  have hm : Fintype.card twist.Point = m := Nat.card_eq_fintype_card.symm.trans twist_order
  obtain ⟨a,b,c⟩ := stats_equiv (curveEquivPlus L) (hn ▸ (by decide : Odd n)) (hn ▸ (by decide : 5≤n))
  obtain ⟨d,e,f⟩ := stats_equiv (twistEquivMinus L) (hm ▸ (by decide : Odd m)) (hm ▸ (by decide : 5≤m))
  exact ⟨by simpa only [a,b,c,d,e,f,secpFieldHistogram] using field_two_histogram (L:=L) curve delta odd_curve,
    by simpa only [a,b,c,d,e,f,secpFieldHistogram] using field_four_histogram (L:=L) curve delta odd_curve⟩

/-- Table 1, evaluated on the actual finite sets of field abscissa supports
with respectively zero, two and four geometric conic lifts. -/
theorem table_one_field_supports [IsAlgClosed L] :
    (secpFieldHistogram L 0).card =
      3347656148501434150805717508372658490155685066591234654666215332034334681567648223043863906273829576943995816015535130914795355103887118066423433854428505207858523712634494137162626087675485705290374422606636923720449909343043484122330802124035462270745528785128088148089514467361692253237580320423530305524319173267908901951908376741653908955304099334942258033390731674596344804721945030257369500424085071957852156689546174840857571999420426157078854776022935 ∧
    (secpFieldHistogram L 2).card =
      28910922762956664116459000909344682051709061797963068903664200973337993891462279567665631637661767754702977877528691167764961818719949031596566838948171997491467874613596425501895824155971059865044134505651303036561792676260651700979614781325723905695230501173051902844111863200844427659669631587777751713243328224959844350928344170511027669421767285553035832212054082348424965620968 ∧
    (secpFieldHistogram L 4).card =
      2496796020642105427401812764984756574469412470753203573242084460523694496412233672019055564197565065322551121704823464251367748410806420970271510257678077390722263132624849745634628112653596422777484884612991958773688645981800847161535178680883504683058299276831699532486165540793478685779176639559162275878 := by
  obtain ⟨h₂,h₄⟩ := histogram_formula L
  rw [base_triple_and_disjoint_counts.2,twist_triple_and_disjoint_counts.2,signed_six_counts.1,signed_six_counts.2] at h₂
  rw [base_triple_and_disjoint_counts.2,twist_triple_and_disjoint_counts.2,
    base_triple_and_disjoint_counts.1,twist_triple_and_disjoint_counts.1] at h₄
  have ht := field_zero_two_four_total (L:=L) curve delta odd_curve
  change (secpFieldHistogram L 0).card + (secpFieldHistogram L 2).card +
    (secpFieldHistogram L 4).card = (Fintype.card F).choose 6 at ht
  have hd := six_abscissa_supports
  rw [card_powersetCard,card_univ] at hd
  rw [hd] at ht
  omega

private theorem support_triple {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ho : ∀ x : G, x= -x → x=0) {s : Finset (Abscissa G)} (hs : s.Nonempty) (hf : (signings s).Nonempty) :
    3 ≤ s.card ∧ (s.card=3 → s ∈ unsignedTriples G) := by
  classical
  have hh := hf.card_pos
  rw [signing_fiber ho] at hh
  obtain ⟨k,hk⟩ := card_pos.mp hh
  have H := (mem_filter.mp hk).1
  have hc := hs.card_pos
  constructor
  · by_contra! h
    obtain (h₁ | h₂) : s.card = 1 ∨ s.card = 2 := by omega
    · rw [h₁,configurations_one_empty (by simp)] at H
      exact notMem_empty _ H
    · rw [h₂,configurations_two_zero_empty] at H
      exact notMem_empty _ H
  · intro hn
    obtain ⟨P,hP⟩ := hf
    obtain ⟨hm,hz⟩ := (mem_filter.mp hP).2
    let f (i : Abscissa G) := if h : i ∈ s then P ⟨i,h⟩ else 0
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hn⟩,f,?_,?_⟩
    · intro a ha; simpa [f,ha] using hm ⟨a,ha⟩
    · rw [←sum_coe_sort]; simpa [f] using hz

local notation "φ₀" => frob (L:=L) curve
local notation "A₀" => Abscissa (plus φ₀)
local notation "B₀" => Abscissa (minus φ₀)

/-- The four-lift supports which contain both rational and antirational
abscissae, mapped to their actual ground-field coordinates. -/
noncomputable def mixedFieldSupports [IsAlgClosed L] : Finset (Finset F) :=
  ((geometricHistogram (curve⁄L) φ₀ 4).filter (fun p => p.1.Nonempty ∧ p.2.Nonempty)).map
    ((Finset.sumEquiv.toEquiv.symm.trans (fieldAbscissaEquiv curve delta odd_curve).finsetCongr).toEmbedding)

theorem table_one_mixed_field_supports [IsAlgClosed L] :
    (mixedFieldSupports L).card =
      1248398010321052713700906382492378287234706235376601786621042230261847248206144226973072614220565757691700738851720324748082732372328851215468832092351835780680528435286781000331052661724763731300053434094162847369087948274151335537592314396883462462654960073070835705883290367776452648315273528359451670848 := by
  classical
  have hn : Fintype.card curve.Point = n := Nat.card_eq_fintype_card.symm.trans curve_order
  have hm : Fintype.card twist.Point = m := Nat.card_eq_fintype_card.symm.trans twist_order
  have hb := stats_equiv (curveEquivPlus L) (hn ▸ (by decide : Odd n)) (hn ▸ (by decide : 5≤n))
  have ht := stats_equiv (twistEquivMinus L) (hm ▸ (by decide : Odd m)) (hm ▸ (by decide : 5≤m))
  have freePlus : ∀ x : plus φ₀, x= -x → x=0 := by
    intro x h
    have H := (Nat.card_congr (curveEquivPlus L).toEquiv).symm.trans curve_order
    exact free (T := plus φ₀) (by rw [←Nat.card_eq_fintype_card,H]; exact (by decide : Odd n)) x
      (by rw [two_nsmul,←eq_neg_iff_add_eq_zero]; exact h)
  have freeMinus : ∀ x : minus φ₀, x= -x → x=0 := by
    intro x h
    have H := (Nat.card_congr (twistEquivMinus L).toEquiv).symm.trans twist_order
    exact free (T := minus φ₀) (by rw [←Nat.card_eq_fintype_card,H]; exact (by decide : Odd m)) x
      (by rw [two_nsmul,←eq_neg_iff_add_eq_zero]; exact h)
  have fam : ((histogramSupports (plus φ₀) (minus φ₀) 4).filter (fun p => p.1.Nonempty ∧ p.2.Nonempty)) =
      unsignedTriples (plus φ₀) ×ˢ unsignedTriples (minus φ₀) := by
    ext ⟨s,t⟩
    simp only [mem_filter,histogramSupports,mem_univ,true_and,mem_product]
    constructor
    · rintro ⟨⟨hc,hh⟩,hs,ht⟩
      have hp := mul_ne_zero_iff.mp (hh.trans_ne (by decide))
      obtain ⟨le₁,H₁⟩ := support_triple freePlus hs (card_pos.mp (Nat.pos_of_ne_zero hp.1))
      obtain ⟨le₂,H₂⟩ := support_triple freeMinus ht (card_pos.mp (Nat.pos_of_ne_zero hp.2))
      exact ⟨H₁ (by omega),H₂ (by omega)⟩
    · rintro ⟨hs,ht⟩
      have h₁ := unsignedTriple_card hs
      have h₂ := unsignedTriple_card ht
      exact ⟨⟨by omega,by rw [three_signing_count freePlus hs,three_signing_count freeMinus ht]⟩,
        card_pos.mp (by omega),card_pos.mp (by omega)⟩
  rw [mixedFieldSupports,card_map,geometricHistogram_eq _ _ freePlus,fam,card_product,
    hb.1,ht.1,base_triple_and_disjoint_counts.1,twist_triple_and_disjoint_counts.1]

end TraceCriterion.Secp256k1
