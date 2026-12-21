import Paper7.GaussianExtremality

/-! Affine coordinates on Y² = 4X³ − 4X, with none for the origin.
Our slope is the slope in the coordinates (X,Y/2). -/
namespace Paper20
open Paper7 Complex
noncomputable section

def cmCurve : Option (ℂ × ℂ) → Prop
  | none => True
  | some (x,y) => y^2 = 4*x^3 - 4*x

def cmNeg : Option (ℂ × ℂ) → Option (ℂ × ℂ)
  | none => none
  | some (x,y) => some (x,-y)

def cmI : Option (ℂ × ℂ) → Option (ℂ × ℂ)
  | none => none
  | some (x,y) => some (-x,I*y)

def cmPlus : Option (ℂ × ℂ) → Option (ℂ × ℂ) → Option (ℂ × ℂ)
  | none, Q => Q
  | P, none => P
  | some (x,y), some (u,v) =>
    if x = u ∧ y + v = 0 then none else
    let m := if x = u then (3*x^2-1)/y else (v-y)/(2*(u-x))
    let t := m^2-x-u
    some (t,2*m*(x-t)-y)

/-- The enumeration uses j + k i in the order j + 4k. -/
def cmPoint : Fin 8 → Option (ℂ × ℂ)
  | 0 => none
  | 1 => some (I,2-2*I)
  | 2 => some (0,0)
  | 3 => some (I,-(2-2*I))
  | 4 => some (-I,2+2*I)
  | 5 => some (1,0)
  | 6 => some (-I,-(2+2*I))
  | 7 => some (-1,0)

end
end Paper20
