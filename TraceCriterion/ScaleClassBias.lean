import TraceCriterion.ScaleBias
import TraceCriterion.TraceEvaluations

/-! The average signed bias within each of the two square classes of scales. -/
namespace TraceCriterion.ScaleClassBias

open Finset MarkedScales Secp256k1

private theorem correlation {G : Type*} [CommGroup G] [Fintype G]
    (s w : G → ℤ) (hm : ∀ a b, w (a*b)=w a*w b) (hu : ∀ a, w a*w a=1) :
    ∑ c, w c * (∑ u, s u * s (c*u)) = (∑ u, w u*s u)^2 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have row (u : G) : ∑ c, w c * (s u * s (c*u)) =
      (w u*s u) * ∑ a, w a*s a := by
    rw [mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulRight u) (fun a => (w u*s u)*(w a*s a))]
    apply sum_congr rfl
    intro c _
    change _ = (w u*s u)*(w (c*u)*s (c*u))
    rw [hm]
    linear_combination -(w c*s u*s (c*u)) * hu u
  simp_rw [row]
  rw [← sum_mul, sq]

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def color (b : K) (u : CubeOrbit K) : ℤ := quadraticChar K (b+(u.val:K))
noncomputable def scaleSign (u : CubeOrbit K) : ℤ := quadraticChar K (u.val:K)

private theorem correlation_count (b : K) (hn : ∀ u : CubeOrbit K, b+(u.val:K) ≠ 0) (c : CubeOrbit K) :
    ∑ u, color b u * color b (c*u) = (Nat.card (CubeOrbit K) : ℤ) - 2*marked b c := by
  classical
  let P (u : CubeOrbit K) := IsSquare (b+(u.val:K))
  have sg (u : CubeOrbit K) : color b u = if P u then 1 else -1 := by
    split_ifs with h
    · exact (quadraticChar_one_iff_isSquare (hn u)).2 h
    · exact quadraticChar_neg_one_iff_not_isSquare.2 h
  have term (u : CubeOrbit K) : color b u*color b (c*u) =
      1-2*(if ¬(P u ↔ P (c*u)) then 1 else 0 : ℤ) := by
    rw [sg,sg]
    by_cases h : P u <;> by_cases k : P (c*u) <;> simp [h,k]
  simp_rw [term]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp [marked, P, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem weighted_reciprocal {q : ℕ} [Fact q.Prime] (hq : 7 < q) (h₃ : 3 ∣ q-1)
    {b : ZMod q} (hb : b ≠ 0) :
    3 * ∑ u : CubeOrbit (ZMod q), scaleSign u * color b u = -SexticTwist.trace (b^2) - 1 := by
  let w := quadraticChar (ZMod q)
  let e := (Equiv.inv (ZMod q)ˣ).trans (Equiv.mulLeft (Units.mk0 b hb))
  let f (z : (ZMod q)ˣ) := w ((z:(ZMod q))^3+b^2)
  have he (z : (ZMod q)ˣ) : w ((z:(ZMod q))^3) * w (b+(z:(ZMod q))^3) = f (e z) := by
    have hz : (z:(ZMod q)) ≠ 0 := z.ne_zero
    change _ = w ((b*↑(z⁻¹))^3+b^2)
    rw [Units.val_inv_eq_inv_val]
    have eq : (b*(z:(ZMod q))⁻¹)^3+b^2 = (z:(ZMod q))^3*(b+(z:(ZMod q))^3)*(b/(z:(ZMod q))^3)^2 := by
      field_simp [hz]
    rw [eq]
    simp only [map_mul, show w ((b/(z:(ZMod q))^3)^2) = 1 from
      quadraticChar_sq_one' (div_ne_zero hb (pow_ne_zero _ hz)), mul_one]
  have cu := sum_cubes (F:=(ZMod q)) (by simpa only [ZMod.card] using h₃)
    (fun u => scaleSign u * color b u)
  change (∑ z : (ZMod q)ˣ, w ((z:(ZMod q))^3)*w (b+(z:(ZMod q))^3)) = _ at cu
  simp_rw [he] at cu
  rw [Equiv.sum_comp] at cu
  have h := SexticTwist.trace_eq_char_sum hq (b^2)
  rw [sum_zero_units] at h
  simp only [zero_pow (by decide : 3 ≠ 0),zero_add,quadraticChar_sq_one' hb] at h
  change _ = -(1+∑ z, f z) at h
  rw [← cu]
  linarith only [h]

private abbrev G := CubeOrbit F
private abbrev L : ℕ := (p-1)/3
private abbrev τ₇ : ℤ := 432420386565659656852420866390673177327
private abbrev τ₄₉ : ℤ := -238911465918039986966665730306072050093

private theorem totals : 3 * (∑ u : G, color 7 u) = 1-τ₇ ∧
    3*(∑ u : G, scaleSign u*color 7 u) = -τ₄₉-1 := by
  have h₃ : 3 ∣ p-1 := ⟨(p-1)/3, by decide⟩
  have ch : quadraticChar F 7 = -1 := by simpa only [legendreSym,Int.cast_ofNat] using quadratic_characters.2.1
  have cu := sum_cubes (F:=F) (by simpa only [ZMod.card] using h₃) (color (7:F))
  have h := SexticTwist.trace_eq_char_sum (p:=p) (by decide) (7:F)
  rw [sum_zero_units] at h
  simp only [zero_pow (by decide : 3 ≠ 0),zero_add,ch] at h
  change (∑ z : Fˣ, quadraticChar F (7+(z:F)^3)) = _ at cu
  simp_rw [add_comm (7:F) (_^3)] at cu
  rw [TraceEvaluations.standard_elliptic_traces.1, cu] at h
  have hr := weighted_reciprocal (q:=p) (b:=7) (by decide) h₃ (by decide)
  rw [show (7:F)^2=49 by decide, TraceEvaluations.standard_elliptic_traces.2] at hr
  change τ₇ = -(-1 + 3*∑ u : G, color 7 u) at h
  exact ⟨by linarith only [h],hr⟩

private theorem scale_mul (u v : G) : scaleSign (u*v) = scaleSign u*scaleSign v :=
  map_mul (quadraticChar F) _ _

private theorem scale_unit (u : G) : scaleSign u*scaleSign u = 1 := by
  simpa only [← sq,scaleSign] using quadraticChar_sq_one (show (u.val:F) ≠ 0 from u.val.ne_zero)

private theorem scale_cases (u : G) : scaleSign u = 1 ∨ scaleSign u = -1 :=
  quadraticChar_dichotomy u.val.ne_zero

private theorem full_card : Nat.card G = L := by
  have h : 3 ∣ p-1 := ⟨(p-1)/3, by decide⟩
  have k : 3 ∣ Fintype.card F-1 := by simpa only [ZMod.card] using h
  exact (orbit_card (F:=F) k).trans (congrArg (fun z : ℕ => (z-1)/3) (ZMod.card p))

private theorem sum_scale_sign : ∑ u : G, scaleSign u = 0 := by
  let c := StandardCollision.minusOne
  have hc : scaleSign c = -1 := by
    change quadraticChar F (StandardCollision.minusOne.val:F) = -1
    rw [StandardCollision.minusOne_val]
    simpa only [legendreSym,Int.cast_neg,Int.cast_one] using quadratic_characters.2.2.2.2.2.2.1
  have e := Equiv.sum_comp (Equiv.mulLeft c) (fun u => scaleSign u)
  change (∑ u : G, scaleSign (c*u)) = ∑ u : G, scaleSign u at e
  simp only [scale_mul,hc,neg_one_mul,sum_neg_distrib] at e
  omega

/-- Signed imbalance on the three abscissae of each rational rotation orbit. -/
theorem public_abscissa_imbalance :
    3*(∑ u : CubeOrbit F, if color 7 u = 1 then scaleSign u else 0) =
      119455732959019993483332865153036025046 := by
  have term (u : G) : 2*(if color 7 u = 1 then scaleSign u else 0) =
      scaleSign u + scaleSign u * color 7 u := by
    have hn : (7:F)+(u.val:F) ≠ 0 := by
      obtain ⟨z,hz⟩ := u.property
      change z^3 = u.val at hz
      rw [← hz, Units.val_pow_eq_pow_val]
      intro h; apply seven_noncube (-(z:F)); linear_combination -h
    rcases quadraticChar_dichotomy hn with h | h <;> change color 7 u = _ at h <;> simp [h] <;> ring
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => term u)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_scale_sign, zero_add] at eq
  have mass := totals.2
  dsimp only [τ₄₉] at mass
  rw [← eq] at mass
  linarith only [mass]

/-- Deviation of the marked count from half the starting orbits, in integer units. -/
noncomputable def delta (c : G) : ℤ := (marked 7 c : ℤ) - (L/2 : ℕ)

private theorem total_delta :
    (∑ c : G, delta c) * (-2) = ((1-τ₇)/3)^2 ∧
    (∑ c : G, scaleSign c * delta c) * (-2) = ((-τ₄₉-1)/3)^2 := by
  have hn (u : G) : 7+(u.val:F) ≠ 0 := by
    obtain ⟨z,hz⟩ := u.property
    change z^3 = u.val at hz
    rw [← hz, Units.val_pow_eq_pow_val]
    intro h; apply seven_noncube (-(z:F)); linear_combination -h
  have each (c : G) : ∑ u : G, color 7 u*color 7 (c*u) = delta c * (-2) := by
    rw [correlation_count (7:F) hn, full_card]
    unfold delta
    have e : (L:ℤ)=2*((L/2 : ℕ):ℤ) := by decide
    linarith only [e]
  have h := correlation (G:=G) (color 7) (fun _ => 1) (by simp) (by simp)
  have w := correlation (G:=G) (color 7) scaleSign scale_mul scale_unit
  simp only [one_mul,each, ← sum_mul] at h
  simp only [each, ← mul_assoc, ← sum_mul] at w
  have hx : (∑ u : G, color 7 u) = (1-τ₇)/3 := by
    have t := totals.1; omega
  have hy : (∑ u : G, scaleSign u*color 7 u) = (-τ₄₉-1)/3 := by
    have t := totals.2; omega
  exact ⟨h.trans (congrArg (·^2) hx), w.trans (congrArg (·^2) hy)⟩

private theorem sign_filter {A : Type*} [Fintype A] (w v : A → ℤ)
    (hd : ∀ a, w a=1 ∨ w a= -1) (σ : ℤ) (hs : σ=1 ∨ σ= -1) :
    open scoped Classical in
    2*(∑ a ∈ univ.filter (fun a => w a=σ), v a) = (∑ a, v a)+σ*∑ a, w a*v a := by
  classical
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases hs with rfl|rfl <;> rcases hd i with h|h <;> simp [h] <;> ring

private def selected {A : Type*} [Fintype A] [DecidableEq A] [One A] (w : A → ℤ) (σ : ℤ) :=
  (univ.filter (fun c : A => w c=σ)).erase 1

/-- Nonidentity cube scales of the indicated quadratic character. -/
noncomputable def scalesOfSign (σ : ℤ) : Finset G :=
  selected scaleSign σ

private theorem marked_one {A : Type*} [Field A] [Fintype A] [DecidableEq A] (b : A) : marked b 1 = 0 := by
  classical
  simp [marked, Nat.card_eq_fintype_card]

private theorem delta_id : delta 1 = -(L/2 : ℕ) := by
  unfold delta
  rw [marked_one (7:F)]
  simp

private theorem split_sums {A : Type*} [Fintype A] [DecidableEq A] [One A]
    (w d : A → ℤ) (h1 : w 1 = 1) (hs : ∀ a, w a=1 ∨ w a= -1) (zero : ∑ a, w a = 0)
    (k : ℕ) (hk : Nat.card A = 2*k) (hd : d 1 = -(k:ℤ)) :
    (selected w 1).card = k-1 ∧ (selected w (-1)).card = k ∧
    2*(∑ c ∈ selected w 1, d c) = (∑ c, d c) + (∑ c, w c*d c) + 2*k ∧
    2*(∑ c ∈ selected w (-1), d c) = (∑ c, d c) - (∑ c, w c*d c) := by
  let S (σ : ℤ) := univ.filter (fun c : A => w c=σ)
  have size (σ : ℤ) (hσ : σ=1 ∨ σ= -1) : (S σ).card = k := by
    have h := sign_filter w (fun _ : A => 1) hs σ hσ
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,zero,mul_zero,add_zero] at h
    change 2*((S σ).card:ℤ) = (Fintype.card A:ℤ) at h
    rw [← Nat.card_eq_fintype_card,hk] at h
    omega
  have pos : (1:A) ∈ S 1 := mem_filter.mpr ⟨mem_univ _,h1⟩
  have neg : (1:A) ∉ S (-1) := by
    intro h
    exact (by decide : (1:ℤ) ≠ -1) (h1.symm.trans (mem_filter.mp h).2)
  have plus := sign_filter w d hs 1 (Or.inl rfl)
  have minus := sign_filter w d hs (-1) (Or.inr rfl)
  change 2*(∑ c ∈ S 1, d c) = _ at plus
  change 2*(∑ c ∈ S (-1), d c) = _ at minus
  change ((S 1).erase 1).card = _ ∧ ((S (-1)).erase 1).card = _ ∧
    2*(∑ c ∈ (S 1).erase 1, d c) = _ ∧ 2*(∑ c ∈ (S (-1)).erase 1, d c) = _
  rw [card_erase_of_mem pos, erase_eq_of_notMem neg, sum_erase_eq_sub pos,hd]
  exact ⟨congrArg (·-1) (size 1 (Or.inl rfl)),size (-1) (Or.inr rfl),by linarith only [plus],
    by linarith only [minus]⟩

/-- Sums of the centered counts over each nonidentity scale class, exactly. -/
theorem signed_class_totals :
    (scalesOfSign 1).card = L/2-1 ∧
    (scalesOfSign (-1)).card = L/2 ∧
    ∑ c ∈ scalesOfSign 1, delta c =
      12519068226644329434099468368008815285580732550089988641846650271276139175312 ∧
    ∑ c ∈ scalesOfSign (-1), delta c =
      -3608575060291326343586170841484006704728644623568239754327414054068680091717 := by
  have hk : Nat.card G = 2*(L/2) := full_card.trans (by decide)
  obtain ⟨cp,cm,sp,sm⟩ := split_sums scaleSign delta (map_one (quadraticChar F))
    scale_cases sum_scale_sign (L/2) hk delta_id
  obtain ⟨h,w⟩ := total_delta
  change 2*(∑ c ∈ scalesOfSign 1, delta c) = _ at sp
  change 2*(∑ c ∈ scalesOfSign (-1), delta c) = _ at sm
  refine ⟨cp,cm,?_,?_⟩
  all_goals norm_num only [τ₇,τ₄₉,L,p, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv,
    Int.reduceNeg,Int.reduceSub,Int.reduceDiv, Int.reducePow] at h w sp
  all_goals linarith only [sp,sm,h,w]

private theorem opposite_values {A : Type*} (s : Finset A) (f : A → ℤ)
    (hz : ∀ a ∈ s, f a ≠ 0) (hlo : -(s.card:ℤ) < ∑ a ∈ s, f a)
    (hhi : ∑ a ∈ s, f a < (s.card:ℤ)) :
    (∃ a ∈ s, f a < 0) ∧ (∃ b ∈ s, 0 < f b) := by
  constructor
  · by_contra! h
    have e := sum_le_sum (s:=s) (f:=fun _ => (1:ℤ)) (g:=f) (fun a ha => by
      have := hz a ha; have := h a ha; omega)
    simp at e
    omega
  · by_contra! h
    have e := sum_le_sum (s:=s) (f:=f) (g:=fun _ => (-1:ℤ)) (fun a ha => by
      have := hz a ha; have := h a ha; omega)
    simp at e
    omega

private theorem delta_ne_zero (c : G) : delta c ≠ 0 := by
  have hn := marked_ne_half (7:F) c (by simpa only [ZMod.card] using prime_mod_twelve)
  rw [full_card] at hn
  have evenL : 2*(L/2) = L := by decide
  intro he
  have eq := sub_eq_zero.mp he
  change (marked 7 c:ℤ)=((L/2:ℕ):ℤ) at eq
  have ee : marked 7 c=L/2 := by exact_mod_cast eq
  exact hn ((congrArg (2*·) ee).trans evenL)

private theorem scale_bias_eq (c : G) : ScaleBias.bias c = (delta c:ℚ)/L := by
  change (marked 7 c:ℚ)/L-1/2 = (((marked 7 c:ℤ)-((L/2:ℕ):ℤ):ℤ):ℚ)/L
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  have e : (L:ℚ)/2=((L/2:ℕ):ℚ) := by decide +kernel
  rw [← e, sub_div]
  have l0 : (L:ℚ) ≠ 0 := by decide +kernel
  field_simp [l0]

private theorem bias_signs_of_values {A : Type*} (s : Finset A) (f : A → ℤ) (g : A → ℚ)
    (l : ℕ) (hl : (0:ℚ)<l) (he : ∀ a, g a = (f a:ℚ)/l)
    (h : (∃ a ∈ s, f a < 0) ∧ (∃ b ∈ s, 0 < f b)) :
    (∃ a ∈ s, g a < 0) ∧ (∃ b ∈ s, 0 < g b) := by
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := h
  refine ⟨⟨a,ha,?_⟩,⟨b,hb,?_⟩⟩
  · rw [he]; exact div_neg_of_neg_of_pos (by exact_mod_cast ha') hl
  · rw [he]; exact div_pos (by exact_mod_cast hb') hl

/-- At each quadratic character there are nonidentity scales of both bias
signs. Only the two certified j=0 elliptic traces enter this proof. -/
theorem both_signs (σ : ℤ) (hs : σ=1 ∨ σ= -1) :
    (∃ c ∈ scalesOfSign σ, ScaleBias.bias c < 0) ∧
    (∃ c ∈ scalesOfSign σ, 0 < ScaleBias.bias c) := by
  obtain ⟨cp,cm,sp,sm⟩ := signed_class_totals
  have bounds : -((scalesOfSign σ).card:ℤ) < ∑ c ∈ scalesOfSign σ, delta c ∧
      (∑ c ∈ scalesOfSign σ, delta c) < ((scalesOfSign σ).card:ℤ) := by
    rcases hs with rfl|rfl
    · rw [cp,sp]; decide
    · rw [cm,sm]; decide
  exact bias_signs_of_values (scalesOfSign σ) delta ScaleBias.bias L (by decide +kernel) scale_bias_eq
    (opposite_values (scalesOfSign σ) delta (fun c _ => delta_ne_zero c) bounds.1 bounds.2)

end TraceCriterion.ScaleClassBias
