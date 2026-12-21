import Paper3.SevenPoints

/-! Half-period values and the two abscissae of order four on the
normalized curve of discriminant −7. -/
namespace Paper3

/-- The order of the three roots is fixed by the period basis. -/
theorem seven_half_values (L : PeriodPair) (τ : ℂ) (ht : τ^2 = τ-2)
    (hs : L.ω₂ = τ*L.ω₁) (hg : G L = 1) :
    wpStar L (sevenT L 0) = -7 ∧ wpStar L (sevenT L 1) = 3+τ ∧
      wpStar L (sevenT L 2) = 4-τ := by
  simpa [sevenT,wpStar_proj,hg] using seven_labels L τ ht hs

/-- If 2z is the nonzero point in the kernel of m, translation by it
negates z. The two summands in the isogeny formula then agree. -/
private lemma quarter_trace (L : PeriodPair) (m : endRing L) (hn : (m:ℂ)*star (m:ℂ) = 2)
    (t : Torus L) (ht : t ≠ 0 ∧ t+t = 0) (hk : m • t = 0)
    (z : Torus L) (hz : z+z = t) :
    2 * wpStar L z = (m:ℂ)^2 * wpStar L (m • z) + (2-(m:ℂ)^2)*G L := by
  have he : z+t = -z := eq_neg_iff_add_eq_zero.mpr (by rw [add_right_comm,hz,ht.2])
  rw [two_mul]
  conv_lhs => rhs; rw [← wpStar_neg z,← he]
  obtain ⟨t,rfl⟩ := proj_surjective L t
  obtain ⟨z,rfl⟩ := proj_surjective L z
  rw [← map_add,← proj_smul,wpStar_proj,wpStar_proj,wpStar_proj]
  exact degree_two_isogeny L m hn t (mt (proj_eq_zero L t).mpr ht.1)
    ((proj_eq_zero L _).mp hk) z

/-- The images of U and V under τ are T₂ and T₀ respectively. -/
theorem seven_abscissae (L : PeriodPair) (τ : ℂ) (ht : τ^2 = τ-2)
    (hs : L.ω₂ = τ*L.ω₁) (hg : G L = 1) :
    wpStar L (sevenU L) = -1+2*τ ∧ wpStar L (sevenV L) = 9-4*τ := by
  let m : endRing L := ⟨τ,seven_end L τ ht hs⟩
  have hn : τ*star τ = 2 := by rw [seven_conj τ ht]; linear_combination -ht
  obtain ⟨hu,hv,hk⟩ := seven_action L m ht hs
  obtain ⟨h₀,_,h₂⟩ := seven_half_values L τ ht hs hg
  have h := quarter_trace L m hn _ ((seven_half L).2 2) hk
  have hτ : (m:ℂ)^2 = τ-2 := ht
  have hU := h _ (seven_double L).1
  have hV := h _ (seven_double L).2.1
  rw [hτ,hu,h₂,hg] at hU
  rw [hτ,hv,h₀,hg] at hV
  constructor
  · linear_combination (hU-ht)/2
  · linear_combination hV/2

end Paper3
