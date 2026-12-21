import Paper3.RatioDefs

/-! Disjointness of kernel translates and the exceptional points.
A Bézout inverse for c on the marked subgroup distinguishes every
translate by a nonzero kernel point from the poles and zeros. -/
namespace Paper3
variable {L : PeriodPair}

private lemma fixed_marks (r : endRing L) (U : Torus L) (h : r • U = U)
    (i : Fin 3) : r • marks U i = marks U i := by
  fin_cases i <;> simp [marks,h]

private lemma fixed_zero (b c : endRing L) (x : Torus L)
    (h : (b*c) • x = x) : c • x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    rw [← h,mul_smul,hx,smul_zero]
  · rintro rfl
    exact smul_zero _

private lemma kernel_translate_ne (b c : endRing L) (p w : Torus L)
    (hp : p ≠ 0) (hcp : c • p = 0) (hw : (b*c) • w = w) :
    (b*c) • (p+w) ≠ p+w := by
  intro h
  rw [smul_add,hw,mul_smul,hcp,smul_zero,zero_add] at h
  exact hp (add_right_cancel (h.symm.trans (zero_add w).symm))

private lemma numerator_ne (P : SL L) (p : Torus L) (hp : p ≠ 0)
    (hcp : P 1 0 • p = 0) : P 0 0 • p ≠ 0 := by
  have hd : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 :=
    (Matrix.det_fin_two P.val).symm.trans P.property
  intro h
  apply hp
  calc
    p = (P 0 0 * P 1 1 - P 0 1 * P 1 0) • p := by rw [hd,one_smul]
    _ = 0 := by rw [sub_smul,mul_comm (P 0 0),mul_smul,mul_smul,h,hcp]; simp

private lemma marks_ne_half (U t : Torus L) (hu : U+U ≠ 0)
    (ht : t ≠ 0 ∧ t+t = 0) (i : Fin 3) : marks U i ≠ t := by
  intro h
  have he := ht.2
  rw [← h] at he
  fin_cases i
  · exact ht.1 h.symm
  · exact hu he
  · apply hu
    change -U + -U = 0 at he
    rwa [← neg_add,neg_eq_zero] at he

private lemma fixed_terminal (a r : endRing L) (U : Torus L) (h : r • U = U)
    (i k : Fin 3) :
    r • (a • marks U i + marks U k) = a • marks U i + marks U k := by
  rw [smul_add,smul_comm r a,fixed_marks r U h,fixed_marks r U h]

/-- The Bézout condition in admissibility means that (c) and twice
the annihilator ideal of U are coprime. -/
theorem bezout_iff (c : endRing L) (U : Torus L) :
    (∃ b d : endRing L, b*c + 2*d = 1 ∧ d • U = 0) ↔
      Ideal.span {c} ⊔ Ideal.span {(2 : endRing L)} *
        (Submodule.span (endRing L) {U}).annihilator = ⊤ := by
  rw [← Ideal.isCoprime_iff_sup_eq,Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨b,d,h,hd⟩
    exact ⟨b*c,Ideal.mem_span_singleton.mpr ⟨b,mul_comm _ _⟩,2*d,
      Ideal.mem_span_singleton_mul.mpr
        ⟨d,(Submodule.mem_annihilator_span_singleton U d).mpr hd,rfl⟩,h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨d,hd,rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    exact ⟨b,d,by rwa [mul_comm b c],(Submodule.mem_annihilator_span_singleton U d).mp hd⟩

private lemma inverse (P : SL L) (U : Torus L) (hp : GoodDenominator (P 1 0) U) :
    ∃ b : endRing L, (b * P 1 0) • U = U ∧
      ∀ t : Torus L, t+t = 0 → (b * P 1 0) • t = t := by
  obtain ⟨b,d,h,hd⟩ := hp.2
  rw [← eq_sub_iff_add_eq] at h
  refine ⟨b,?_,?_⟩
  · rw [h,sub_smul,one_smul,mul_smul,hd,smul_zero,sub_zero]
  · intro t ht
    rw [h,sub_smul,one_smul,mul_comm 2,mul_smul,two_smul,ht,smul_zero,sub_zero]

/-- The first coordinate never vanishes. At the second endpoint
multiplication by c introduces no new vanishing pairs. -/
theorem admissible_rows (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hp : GoodDenominator (P 1 0) U) :
    (∀ i j, P 1 0 • (marks U i-T j) ≠ 0) ∧
    (∀ i k, P 1 0 • (P 0 0 • marks U i + marks U k) = 0 ↔
      P 0 0 • marks U i + marks U k = 0) := by
  obtain ⟨b,hb,hb'⟩ := inverse P U hp
  constructor
  · intro i j
    have he : (b * P 1 0) • (marks U i-T j) = marks U i-T j := by
      rw [smul_sub,fixed_marks _ _ hb,hb' _ (ht.2 j).2]
    exact mt (fixed_zero _ _ _ he).mp (sub_ne_zero.mpr (marks_ne_half U _ hu (ht.2 j) i))
  · intro i k
    exact fixed_zero _ _ _ (fixed_terminal _ _ _ hb i k)

private lemma safe_of_not_fixed (r : endRing L) (U z : Torus L)
    (hu : r • U = U) (ht : ∀ t : Torus L, t+t = 0 → r • t = t) (hz : r • z ≠ z) :
    Safe U z := by
  refine ⟨fun h => hz (ht z h),?_,?_⟩
  · rintro rfl
    exact hz hu
  · rintro rfl
    exact hz (by rw [smul_neg,hu])

/-- On every nonzero kernel translate, both arguments of the ratio
avoid the marked points, their negatives and all points killed by two. -/
theorem admissible_safe (P : SL L) (U : Torus L) (hp : GoodDenominator (P 1 0) U)
    (p : Torus L) (h : p ∈ fib L (P 1 0) 0) (hn : p ≠ 0) (i : Fin 3) :
    Safe U (p + marks U i) ∧ Safe U (P 0 0 • (p + marks U i)) := by
  obtain ⟨b,hb,hb'⟩ := inverse P U hp
  have hcp := (mem_fib L (P 1 0) hp.1 _ _).mp h
  have hw := fixed_marks _ _ hb i
  constructor
  · exact safe_of_not_fixed _ _ _ hb hb' (kernel_translate_ne _ _ _ _ hn hcp hw)
  · rw [smul_add]
    apply safe_of_not_fixed _ _ _ hb hb'
    apply kernel_translate_ne b (P 1 0) _ _ (numerator_ne P p hn hcp)
    · rw [smul_comm,hcp,smul_zero]
    · rw [smul_comm,hw]

end Paper3
