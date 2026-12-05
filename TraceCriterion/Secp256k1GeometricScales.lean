import TraceCriterion.Secp256k1ScaleMultiplicity

/-! Geometric parameters of the square-scale sextics over the secp256k1 field. -/
namespace TraceCriterion.Secp256k1GeometricScales

open Finset Secp256k1 Secp256k1ScaleMultiplicity MarkedScales DegreeFiveWeilBridge

/-- Parameter in the Cardona–Quer normal form. -/
def parameter {K : Type*} [Field K] (c : K) := c / (1 + c)^2

/-- Rescaling the abscissa puts the marked sextic in the normal form up to
a nonzero scalar factor when the scale and the linear coefficient are nonzero. -/
theorem normal_form {K : Type*} [Field K] {b c a : K}
    (hc : c ≠ 0) (hs : 1 + c ≠ 0) (ha : a^3 = b*(1+c)/c) (x : K) :
    (b+(a*x)^3)*(b+c*(a*x)^3) = c*a^6*(x^6 + x^3 + parameter c) := by
  have ha₆ : a^6 = (a^3)^2 := by ring
  rw [ha₆, mul_pow, ha]
  unfold parameter
  field_simp [hc,hs]
  ring

theorem parameter_eq_iff {K : Type*} [Field K] {c d : K} (hc : 1+c ≠ 0) (hd : 1+d ≠ 0) :
    parameter c = parameter d ↔ c = d ∨ c*d = 1 := by
  unfold parameter
  rw [div_eq_div_iff (pow_ne_zero _ hc) (pow_ne_zero _ hd)]
  have factor : c*(1+d)^2-d*(1+c)^2 = (c-d)*(1-c*d) := by ring
  rw [← sub_eq_zero, factor, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := 1)]

private theorem denom_ne_zero (c : Scale) : 1 + (c.val:F) ≠ 0 := by
  obtain ⟨u,hu⟩ := c.property
  have he : (u:F)^6 = (c.val:F) := congrArg Units.val hu
  have hn : ¬IsSquare (-1:F) := by
    simpa only [Int.cast_neg,Int.cast_one] using
      (legendreSym.eq_neg_one_iff (p:=p) (a:=-1)).mp quadratic_characters.2.2.2.2.2.2.1
  intro h
  apply hn
  refine ⟨(u:F)^3, ?_⟩
  calc
    (-1:F) = (c.val:F) := by linear_combination -h
    _ = (u:F)^3*(u:F)^3 := by rw [← he]; ring

/-- The marked sextic lies in the ordinary dihedral locus of the published
Cardona–Quer classification, including its exceptional-automorphism exclusion. -/
theorem parameter_admissible (c : Scale) (hc : c ≠ 1) :
    parameter (c.val:F) ≠ 0 ∧ parameter (c.val:F) ≠ 1/4 ∧
      parameter (c.val:F) ≠ -1/50 := by
  have hs := denom_ne_zero c
  have hn : (c.val:F) ≠ 1 := fun h => hc (Subtype.ext (Units.ext h))
  refine ⟨div_ne_zero c.val.ne_zero (pow_ne_zero _ hs), ?_, ?_⟩
  · intro h
    have he := (div_eq_div_iff (pow_ne_zero 2 hs) (by decide : (4:F) ≠ 0)).mp h
    have hz : ((c.val:F) - 1)^2 = 0 := by linear_combination -he
    exact (pow_ne_zero 2 (sub_ne_zero.mpr hn)) hz
  · intro h
    have he := (div_eq_div_iff (pow_ne_zero 2 hs) (by decide : (50:F) ≠ 0)).mp h
    have hn₃ : ¬ IsSquare (3:F) := by
      simpa only [Int.cast_ofNat] using
        (legendreSym.eq_neg_one_iff (p:=p) (a:=3)).mp quadratic_characters.2.2.2.2.2.2.2.2.1
    apply hn₃
    refine ⟨((c.val:F)+26)/15, ?_⟩
    field_simp [show (15:F) ≠ 0 by decide]
    linear_combination -he

private theorem card_le_twice_image {A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset A) (f : A → B) (partner : A → A)
    (pairs : ∀ a ∈ s, ∀ b ∈ s, f a = f b → b = a ∨ b = partner a) :
    s.card ≤ (s.image f).card * 2 := by
  by_contra! h
  obtain ⟨v,hv,hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun a ha => mem_image_of_mem f ha) h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  have sub : s.filter (fun b => f b = f a) ⊆ {a, partner a} := by
    intro b hb
    obtain ⟨hb,he⟩ := mem_filter.mp hb
    simpa only [mem_insert, mem_singleton] using pairs a ha b hb he.symm
  have small := (card_le_card sub).trans (card_insert_le a {partner a})
  simp only [card_singleton] at small
  omega

/-- A single zeta series occurs at more than 2^126 distinct absolute
parameter values. Its geometric interpretation uses Cardona–Quer, Prop. 2.2. -/
theorem many_geometric_parameters
    (bound : ∀ c : Scale, c ≠ 1 → (sexticTrace (7:F) (c.val:F))^2 ≤ 4*(p:ℤ))
    (weil : ∀ c : Scale, c ≠ 1 → WeilTraceReconstruction.GenusTwoWeilRoots p
      (chartTrace (7:F) (c.val:F))) :
    ∃ S : Finset Scale, 2^126 < (S.image (fun c => parameter (c.val:F))).card ∧
      (∀ c ∈ S, c ≠ 1) ∧ ∀ c ∈ S, ∀ d ∈ S, ExtensionAgreement.zetaSeries p 1 7 (c.val:F) =
        ExtensionAgreement.zetaSeries p 1 7 (d.val:F) := by
  obtain ⟨S,hS,hn,hz⟩ := many_equal_zeta_series bound weil
  have hcard := card_le_twice_image S (fun c => parameter (c.val:F)) (fun c => c⁻¹) (by
    intro a _ b _ he
    rcases (parameter_eq_iff (denom_ne_zero a) (denom_ne_zero b)).mp he with he | he
    · exact Or.inl (Subtype.ext (Units.ext he.symm))
    · right
      apply Subtype.ext
      exact eq_inv_of_mul_eq_one_right (Units.ext he))
  exact ⟨S, by omega, hn, hz⟩

end TraceCriterion.Secp256k1GeometricScales
