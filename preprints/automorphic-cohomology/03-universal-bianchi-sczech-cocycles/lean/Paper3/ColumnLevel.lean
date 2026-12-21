import Paper3.Admissible

/-! Admissibility is invariant at the congruence level (2) ∩ n.
The inverse error lies in (2) ∩ Ann(U), so its square lies in (2)Ann(U). -/
namespace Paper3

/-- An inverse modulo twice the annihilator survives a change by the
level. Squaring the error gives the extra factor of two. -/
theorem good_congr {L : PeriodPair} {U : Torus L} {n : Ideal (endRing L)}
    {c c' : endRing L} (hu : U+U ≠ 0) (hn : ∀ t ∈ n, t • U = 0)
    (hc : GoodDenominator c U) (h : c'-c ∈ level n) : GoodDenominator c' U := by
  obtain ⟨b,d,hb,hd⟩ := hc.2
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp h.1
  let x := 1-b*c'
  have hx : x = 2*d - b*(c'-c) := by
    unfold x
    linear_combination -hb
  have hxU : x • U = 0 := by
    rw [hx,sub_smul,mul_smul,mul_smul,hd,hn _ h.2,smul_zero,smul_zero,sub_zero]
  have hx₂ : x = 2*(d-b*r) := by rw [hx,hr]; ring
  refine ⟨?_,(1+x)*b,(d-b*r)*x,?_,?_⟩
  · intro he
    have hz : U = 0 := by simpa [x,he] using hxU
    exact hu (by rw [hz,zero_add])
  · rw [mul_assoc (1+x),show b*c' = 1-x by simp [x],← mul_assoc 2,← hx₂]
    ring
  · rw [mul_smul,hxU,smul_zero]

/-- Left multiplication by a principal congruence matrix preserves
each entry modulo the level. -/
theorem principal_mul_sub {L : PeriodPair} {n : Ideal (endRing L)}
    (Q : principal (level n)) (P : SL L) (i j : Fin 2) :
    (Q.val * P) i j - P i j ∈ level n := by
  let f := Matrix.SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (level n))
  have hq : f Q.val = 1 := Q.property
  have he : f (Q.val * P) = f P := by rw [map_mul,hq,one_mul]
  rw [← Ideal.Quotient.eq]
  exact congrArg (fun M => M.val i j) he

/-- Both denominator coprimality and the action on the marked point
are preserved on every left translate by the principal subgroup. -/
theorem admissible_mul {L : PeriodPair} {U : Torus L} {n : Ideal (endRing L)}
    (Q : principal (level n)) (P : SL L) (hu : U+U ≠ 0)
    (hn : ∀ t ∈ n, t • U = 0) (hp : Admissible P U) : Admissible (Q.val * P) U := by
  refine ⟨good_congr hu hn hp.1 (principal_mul_sub Q P 1 0),?_⟩
  have he := hn _ (principal_mul_sub Q P 0 0).2
  rw [sub_smul,sub_eq_zero] at he
  rw [he]
  exact hp.2

end Paper3
