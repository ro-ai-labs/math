import Paper20.DirectionalDefs
import Paper20.SharpGrid

/-! Explicit reduced disks for the residual directional comparisons. -/
namespace Paper20
open Paper7

/-- Upper target outside S₅. At factors of five only the uniform upper
envelope is used. -/
def dirTarget (c : GInt) : ℤ :=
  if gnorm c % 5 = 0 then dirHeight c + 16 else dirMax c

private def remZero (c z : GInt) : Bool := (divmodNearest z c).2 == (0,0)

private def diskEntry (c k : GInt) : Bool :=
  if 2*gnorm k > gnorm c then true else
  match gridValue c k with
  | none => true
  | some v =>
    let w := 5*|v|
    (decide (w ≤ dirTarget c) &&
      (decide (w < 16 ∨ (w-16)^2 < 20*gnorm c) ||
       [(1,1),(1,-1),(-1,1),(-1,-1),(2,0),(-2,0)].any fun u =>
         remZero c (gsub (gmul u k) (1,0)))) ||
    remZero c (gsub k (-1,0)) || remZero c (gsub k (0,1)) || remZero c (gsub k (0,-1)) ||
    remZero c (gsub (gmul (0,2) k) (1,0)) || remZero c (gsub (gmul (0,-2) k) (1,0))

/-- The radius encloses the nearest-division disk. -/
def dirDisk (p : GInt × ℕ) : Bool :=
  let axis := (List.range (2*p.2+1)).map fun i => (i:ℤ)-(p.2:ℤ)
  decide (gnorm p.1 < 2*((p.2:ℤ)+1)^2) &&
    axis.all fun i => axis.all fun j => diskEntry p.1 (i,j)

/-- The batches are balanced by total norm. -/
def dirWork (i : ℕ) : List (GInt × ℕ) :=
  if i = 0 then
    [((-43, 0), 30), ((-19, 20), 19), ((-25, 10), 19), ((13, 20), 16),
     ((15, 18), 16), ((-5, 22), 15), ((-1, 22), 15), ((-7, 20), 14),
     ((-19, 8), 14), ((19, 6), 14), ((-17, 6), 12), ((15, 10), 12),
     ((5, 12), 9), ((9, 8), 8), ((-7, 8), 7), ((7, 6), 6),
     ((7, 2), 5), ((-3, 4), 3), ((1, 4), 2)] else
  if i = 1 then
    [((-25, 26), 25), ((-15, 24), 20), ((-9, 26), 19), ((7, 26), 19),
     ((23, 6), 16), ((-23, 0), 16), ((3, 22), 15), ((19, 10), 15),
     ((17, 12), 14), ((-9, 18), 14), ((-19, 0), 13), ((-1, 18), 12),
     ((-1, 14), 9), ((-13, 2), 9), ((1, 12), 8), ((-9, 6), 7),
     ((-9, 2), 6), ((-5, 6), 5), ((5, 0), 3), ((3, 2), 2)] else
  if i = 2 then
    [((-31, 4), 22), ((29, 0), 20), ((27, 6), 19), ((-27, 0), 19),
     ((25, 0), 17), ((7, 22), 16), ((21, 8), 15), ((9, 20), 15),
     ((11, 18), 14), ((13, 16), 14), ((19, 2), 13), ((17, 8), 13),
     ((-13, 10), 11), ((-9, 10), 9), ((7, 10), 8), ((-11, 0), 7),
     ((5, 8), 6), ((-3, 8), 6), ((5, 4), 4)] else
  if i = 3 then
    [((-23, 20), 21), ((21, 20), 20), ((-21, 18), 19), ((27, 2), 19),
     ((-21, 14), 17), ((17, 16), 16), ((-11, 20), 16), ((-15, 16), 15),
     ((-21, 2), 14), ((5, 20), 14), ((-17, 10), 13), ((9, 16), 12),
     ((15, 2), 10), ((13, 4), 9), ((11, 6), 8), ((-5, 10), 7),
     ((3, 10), 7), ((-7, 4), 5), ((-7, 0), 4)] else
  if i = 4 then
    [((-27, 12), 20), ((19, 22), 20), ((-17, 22), 19), ((-27, 4), 19),
     ((23, 14), 19), ((23, 2), 16), ((-13, 18), 15), ((-21, 6), 15),
     ((21, 0), 14), ((-3, 20), 14), ((1, 20), 14), ((3, 18), 12),
     ((9, 12), 10), ((-11, 8), 9), ((13, 0), 9), ((11, 2), 7),
     ((-1, 10), 7), ((1, 8), 5), ((3, 6), 4)] else
  if i = 5 then
    [((17, 24), 20), ((29, 4), 20), ((25, 12), 19), ((13, 24), 19),
     ((-25, 6), 18), ((19, 14), 16), ((-19, 12), 15), ((-17, 14), 15),
     ((21, 4), 15), ((15, 14), 14), ((-11, 16), 13), ((-5, 18), 13),
     ((11, 10), 10), ((-7, 12), 9), ((-3, 12), 8), ((-11, 4), 8),
     ((9, 4), 6), ((9, 0), 6), ((-5, 2), 3), ((-3, 0), 2)] else
  []

end Paper20
