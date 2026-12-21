import Paper20.ClosedFormsAndClassification

/-! The directional maximum is scaled by 20 so every comparison is integral. -/
namespace Paper20
open Paper7

/-- Support function of the two dominant families, centered at 1. -/
def dirHeight (c : GInt) : ℤ :=
  max (4*|c.1-1| + 2*|c.2|) (5*|c.2|)

/-- The signed norm-five formula for the class 1+2i or its inverse.
It is used when 1+2i does not divide the modulus. -/
def dirValue (c : GInt) (inv : Bool) : ℤ :=
  4*(c.1-1)-2*c.2 +
    (if (c.1+2*c.2)%5 = 2 then 16
     else if (c.1+2*c.2)%5 = 3 then (if inv then -8 else 12)
     else if (c.1+2*c.2)%5 = 4 then (if inv then 8 else -12)
     else 0)

def dirPeak (c : GInt) : ℤ := max |dirValue c false| |dirValue c true|

def dirBase (c : GInt) : ℤ := 5*(|c.2| + 2*eps4 c)

/-- At norm 29 one of the nominal candidates belongs to the excluded set. -/
def dirMax (c : GInt) : ℤ :=
  if gnorm c = 29 then dirBase c
  else max (dirBase c) (max (dirPeak c) (dirPeak (gconj c)))

/-- The twelve short classes, including S₅. -/
def InTwelve (a c : GInt) : Prop :=
  InS5 a c ∨ GCong c a (1,0) ∨ ∃ n : GInt, (gnorm n = 2 ∨ gnorm n = 4) ∧ GInvCong c a n

private lemma peak_range (c : GInt) :
    |4*(c.1-1)-2*c.2|-16 ≤ dirPeak c ∧ dirPeak c ≤ |4*(c.1-1)-2*c.2|+16 := by
  unfold dirPeak dirValue
  simp only [Bool.false_eq_true, ite_false, ite_true]
  split_ifs <;> simp only [abs_eq_max_neg] <;> omega

/-- Both signs of the dominant slope are represented. -/
theorem dir_lower (c : GInt) (hc : IsPrimary c) (_hn : 5 < gnorm c)
    (_h5 : gnorm c % 5 ≠ 0) : dirHeight c - 16 ≤ dirMax c := by
  have hp := (peak_range c).1
  have hm := (peak_range (gconj c)).1
  simp only [gconj, mul_neg, sub_neg_eq_add] at hm
  have hb : 5*|c.2| ≤ dirBase c := by unfold dirBase eps4; split <;> omega
  unfold dirHeight dirMax
  split
  · rename_i h
    obtain ⟨hr,hs⟩ := primary_coords c hc
    have hu : -5 ≤ c.1 ∧ c.1 ≤ 5 := by unfold gnorm at h; constructor <;> nlinarith
    have hv : -5 ≤ c.2 ∧ c.2 ≤ 5 := by unfold gnorm at h; constructor <;> nlinarith
    have hne : c.2 ≠ 0 := by
      intro he; unfold gnorm at h; rw [he] at h; nlinarith
    unfold dirBase eps4
    split <;> simp only [abs_eq_max_neg] <;> omega
  · simp only [abs_eq_max_neg, gconj] at hp hm hb ⊢
    omega

end Paper20
