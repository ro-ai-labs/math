import Mathlib.Tactic

/-!
Paper 08. Integral coordinates on the trace-zero lattice at discriminant 469.
The basis and Galois action come from the descent in the manuscript.
The simultaneous coordinate calculation works also after completion.
-/

namespace PrimitiveOrbit

variable {A : Type*} [AddCommGroup A]

/-- Coordinates on R₁,R₂ with R₃ = −R₁−R₂. -/
def frob (X : A × A) : A × A := (X.1 - X.2, -X.2)
def generator (X : A × A) : A × A := (X.2, X.2 - X.1)
def multiple (m : A) : A × A := (-m, -m - m)

/-- The three local differences in the corresponding Pᵢ bases. -/
def simultaneous (X : A × A) : A × A × A := (-X.2, X.1, X.2 - X.1)

theorem simultaneous_image (a b c : A) :
    (∃ X, simultaneous X = (a,b,c)) ↔ a+b+c = 0 := by
  constructor
  · rintro ⟨⟨x,y⟩, h⟩
    simp [simultaneous] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    abel
  · intro h
    refine ⟨(b,-a), ?_⟩
    have hc : -a-b = c := by
      calc
        -a-b = c - (a+b+c) := by abel
        _ = c := by rw [h, sub_zero]
    simp [simultaneous, hc]

theorem simultaneous_injective : Function.Injective (simultaneous (A := A)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp [simultaneous] at h
  exact Prod.ext h.2.1 h.1

theorem fixed_iff (X : A × A) : frob X = X ↔ X.2 = 0 := by
  rcases X with ⟨x,y⟩
  simp [frob]
  aesop

theorem anti_iff (X : A × A) :
    frob X = -X ↔ ∃ m, X = multiple m := by
  rcases X with ⟨x,y⟩
  constructor
  · intro h
    have e : x-y = -x := congrArg Prod.fst h
    refine ⟨-x, ?_⟩
    have hy : y = x+x := by
      calc
        y = x - (x-y) := by abel
        _ = x+x := by rw [e, sub_neg_eq_add]
    simp [multiple, hy]
  · rintro ⟨m, hm⟩
    rw [hm]
    ext <;> simp [multiple, frob]

theorem unique_lift (X : A × A) (m : A) :
    frob X = X ∧ generator X - frob (generator X) = multiple m ↔ X = (m,0) := by
  rcases X with ⟨x,y⟩
  rw [fixed_iff]
  constructor
  · rintro ⟨hy,h⟩
    change y = 0 at hy
    subst y
    have e := congrArg Prod.fst h
    simp [generator, frob, multiple] at e
    simp [e]
  · rintro h
    cases h
    simp [generator, frob, multiple]

theorem period_multiplier (n : ℤ)
    (ht : 12 ∣ n - 1) (hl : (11:ℤ)^15 ∣ n - 1) :
    50126978032987812 ∣ n - 1 := by
  have cop : IsCoprime (12:ℤ) (11^15) := by norm_num
  have h := cop.mul_dvd ht hl
  norm_num at h
  exact h

theorem height_gap (n : ℤ)
    (ht : 12 ∣ n - 1) (hl : (11:ℤ)^15 ∣ n - 1) (hne : n ≠ 1) :
    2512713926719642553618511674571721 ≤ n^2 := by
  have h := period_multiplier n ht hl
  obtain ⟨k,hk⟩ := h
  have hk' : k ≤ -1 ∨ k ≥ 1 := by
    have hne' : k ≠ 0 := by
      rintro rfl
      exact hne (sub_eq_zero.mp (hk.trans (mul_zero _)))
    omega
  have hb : (50126978032987811:ℤ) ≤ |n| := by
    rcases hk' with hk'|hk'
    · apply le_trans _ (neg_le_abs n)
      linarith
    · apply le_trans _ (le_abs_self n)
      linarith
  have he := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 50126978032987811) hb 2
  rw [sq_abs] at he
  norm_num at he
  exact he

#print axioms simultaneous_image
#print axioms simultaneous_injective
#print axioms fixed_iff
#print axioms anti_iff
#print axioms unique_lift
#print axioms period_multiplier
#print axioms height_gap

end PrimitiveOrbit
