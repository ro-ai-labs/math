import Paper3.SevenSupport
import Paper3.SevenValues

/-! The exact denominator is characterized on the live torus functions.
No enumeration of the kernel or identification of its values is assumed. -/
namespace Paper3
open scoped Classical
noncomputable section

variable {L : PeriodPair}

/-- The entries occurring in the Sczech generator evaluations. -/
def ClearsSeven (L : PeriodPair) (τ : endRing L) (n : ℕ) : Prop :=
  ∀ (j : Fin 3) (P Q : Torus L), P ∈ fib L (2*τ) 0 → Q ∈ fib L (2*τ) 0 →
    let c := (n : ℂ) * residue (sevenT L) (sevenU L) j
    inSeven τ (c * G L) ∧ inSeven τ (c * wpStar L P) ∧ inSeven τ (c * F₂ L P) ∧
      inSeven τ (c * (Z L P * Z L Q))

private theorem value_types (τ : endRing L) (ht : (τ:ℂ)^2 = (τ:ℂ)-2)
    (hs : L.ω₂ = (τ:ℂ)*L.ω₁) (hg : G L = 1)
    (P : Torus L) (hp : P ∈ fib L (2*τ) 0) :
    (wpStar L P = 0 ∨ wpStar L P ∈ sevenEntries τ) ∧
    (F₂ L P = 0 ∨ F₂ L P ∈ sevenEntries τ) ∧
    (Z L P = 0 ∨ Z L P = Z L (sevenU L) ∨ Z L P = -Z L (sevenU L) ∨
      Z L P = Z L (sevenV L) ∨ Z L P = -Z L (sevenV L)) := by
  obtain ⟨e₀,e₁,e₂⟩ := seven_half_values L τ ht hs hg
  obtain ⟨xu,xv⟩ := seven_abscissae L τ ht hs hg
  obtain ⟨_,_,_,fu,fv⟩ := seven_products L τ ht hs hg
  have hf (i : Fin 3) : F₂ L (sevenT L i) = -wpStar L (sevenT L i)/2 := by
    rw [F₂,Z_half _ ((seven_half L).2 i).2]; ring
  have fn (x : Torus L) : F₂ L (-x) = F₂ L x := by rw [F₂,F₂,Z_neg,wpStar_neg]; ring
  have h₀ : F₂ L 0 = 0 := by simp [F₂]
  rw [seven_support L τ ht hs] at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [fn,h₀,hf,fu,fv,wpStar_neg,xu,xv,e₀,e₁,e₂,wpStar_zero,Z_zero,Z_neg,
      fun i => Z_half _ ((seven_half L).2 i).2,neg_neg,sevenEntries,Finset.mem_insert,
      Finset.mem_singleton,or_true,true_or,and_true]

private lemma inSeven_multiple {τ z : ℂ} (h : inSeven τ z) (m : ℕ) :
    inSeven τ ((m:ℂ)*z) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨m*a,m*b,by push_cast; ring⟩

private theorem product_types (τ : endRing L) (ht : (τ:ℂ)^2 = (τ:ℂ)-2)
    (hs : L.ω₂ = (τ:ℂ)*L.ω₁) (hg : G L = 1)
    (P Q : Torus L) (hp : P ∈ fib L (2*τ) 0) (hq : Q ∈ fib L (2*τ) 0) :
    Z L P * Z L Q = 0 ∨ Z L P * Z L Q ∈ sevenEntries τ ∨
      -(Z L P * Z L Q) ∈ sevenEntries τ := by
  obtain ⟨hu,hv,hm,_⟩ := seven_products L τ ht hs hg
  have hu' := (pow_two (Z L (sevenU L))).symm.trans hu
  have hv' := (pow_two (Z L (sevenV L))).symm.trans hv
  have hm' := (mul_comm (Z L (sevenV L)) (Z L (sevenU L))).trans hm
  rcases (value_types τ ht hs hg P hp).2.2 with h|h|h|h|h <;>
    rcases (value_types τ ht hs hg Q hq).2.2 with k|k|k|k|k <;>
    rw [h,k] <;> simp only [mul_zero,zero_mul,neg_zero,neg_mul,mul_neg,neg_neg,hu',hv',hm,hm',
      sevenEntries,Finset.mem_insert,Finset.mem_singleton,or_true,true_or]

/-- Proposition 3.1(3), with minimality as divisibility for every n. -/
theorem seven_denominator_iff (τ : endRing L) (ht : (τ:ℂ)^2 = (τ:ℂ)-2)
    (hs : L.ω₂ = (τ:ℂ)*L.ω₁) (hg : G L = 1) (n : ℕ) :
    ClearsSeven L τ n ↔ 224 ∣ n := by
  have hr := seven_residues L τ ht hs hg
  constructor
  · intro h
    have hu : sevenU L ∈ fib L (2*τ) 0 := by rw [seven_support L τ ht hs]; simp
    have he := h 0 (sevenU L) (sevenU L) hu hu
    dsimp only at he
    rw [hr,hg,(seven_products L τ ht hs hg).2.2.2.1] at he
    exact seven_necessary τ ht _ he.1 he.2.2.1
  · rintro ⟨m,rfl⟩ j P Q hp hq
    dsimp only
    rw [hr,hg]
    have ok (z : ℂ) (hz : z = 0 ∨ z ∈ sevenEntries τ) :
        inSeven τ (((↑(224 * m : ℕ) : ℂ) * sevenR τ j) * z) := by
      rcases hz with rfl|hz
      · rw [mul_zero]; exact inSeven_zero _
      rw [show ((↑(224 * m : ℕ) : ℂ) * sevenR τ j) * z =
          (m:ℂ) * (224 * sevenR τ j * z) by push_cast; ring]
      exact inSeven_multiple (seven_clears τ ht j z hz) m
    obtain ⟨hx,hf,_⟩ := value_types τ ht hs hg P hp
    refine ⟨ok _ (.inr (by simp [sevenEntries])),ok _ hx,ok _ hf,?_⟩
    rcases product_types τ ht hs hg P Q hp hq with h|h|h
    · exact ok _ (.inl h)
    · exact ok _ (.inr h)
    · simpa only [mul_neg,neg_neg] using inSeven_neg (ok _ (.inr h))

end
end Paper3
