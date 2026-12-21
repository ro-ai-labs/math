import Paper20.DirectionalDefs

/-! Candidates when 1−2i divides the modulus but 1+2i does not.
The first two rows are dirValue, and the next two are oneValue. -/
namespace Paper20
open Paper7

def oneValue (c : GInt) (inv : Bool) : ℤ :=
  -3*(c.1-1)-c.2 +
    (if (c.1+2*c.2)%5 = 2 then -12
     else if (c.1+2*c.2)%5 = 3 then (if inv then -4 else 16)
     else if (c.1+2*c.2)%5 = 4 then (if inv then -16 else 4)
     else 0)

def oneQ (c : GInt) : ℤ :=
  max (max (dirBase c) (dirPeak c)) (max |oneValue c false| |oneValue c true|)

def oneHeight (c : GInt) : ℤ :=
  max (max (5*|c.2|) |4*(c.1-1)-2*c.2|) |3*(c.1-1)+c.2|

def oneTarget (c : GInt) : ℤ :=
  oneQ c + if c = (-9,-2) ∨ c = (-19,-12) then 20 else 0

end Paper20
