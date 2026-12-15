import Mathlib.Tactic

/-!
# Kernel-Checked Degree-18 and Degree-54 Cyclotomic Anti-Unit Tower Certificates

Purely kernel-checked (`decide`, zero `native_decide`, zero `sorry`) exact ring
verification of:
1. Degree-18 (`m = 3`, conductor `9𝔮`) anti-unit Pell identities and exact cyclotomic norms:
   - `D = -31, 𝔮 = (11, θ - 9)`: `T₃² - (-2 - θ) b₃² = 4` and `N_{H₁/H}(A₁) = u⁴`;
   - `D = -23, 𝔮 = (19, θ - 6)` (inert at `3`!): `T₃² - (-4 + θ + θ²) b₃² = 4` and `N_{H₁/H}(A₁) = u²`.
2. Degree-54 (`m = 9`, conductor `27𝔮`) exact anti-unit Pell identities `T₉² - d² b₉² = 4`
   on BOTH `D = -31` and `D = -23` (pure functional `List`-based arithmetic, strictly kernel-checked!).
-/

namespace Paper14

/-- Exact element of the `m = 3` layer ring `ℤ[θ, w] / (θ³ + f₁ θ + f₀, w³ - 3w + 1)`
    (corresponding to `E₁ = K(w₃)` in the paper), stored as 9 integers. -/
abbrev E3Elem := Vector ℤ 9

def e3Add (x y : E3Elem) : E3Elem := Vector.ofFn fun i => x[i] + y[i]
def e3Sub (x y : E3Elem) : E3Elem := Vector.ofFn fun i => x[i] - y[i]
def e3Scale (k : ℤ) (x : E3Elem) : E3Elem := Vector.ofFn fun i => k * x[i]

/-- Cubic ring `ℤ[θ] / (θ³ + f₁ θ + f₀)` represented as a triple `(a₀, a₁, a₂)`. -/
abbrev C3 := ℤ × ℤ × ℤ

def c3Add (u v : C3) : C3 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def c3Sub (u v : C3) : C3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
def c3Scale (k : ℤ) (u : C3) : C3 := (k * u.1, k * u.2.1, k * u.2.2)

def c3Mul (f0 f1 : ℤ) (u v : C3) : C3 :=
  let p0 := u.1 * v.1
  let p1 := u.1 * v.2.1 + u.2.1 * v.1
  let p2 := u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1
  let p3 := u.2.1 * v.2.2 + u.2.2 * v.2.1
  let p4 := u.2.2 * v.2.2
  (p0 - p3 * f0, p1 - p3 * f1 - p4 * f0, p2 - p4 * f1)

/-- Exact multiplication in `E₃ = ℤ[θ, w] / (θ³ + f₁ θ + f₀, w³ - 3w + 1)`. -/
def e3Mul (f0 f1 : ℤ) (x y : E3Elem) : E3Elem :=
  let x0 : C3 := (x[0], x[1], x[2])
  let x1 : C3 := (x[3], x[4], x[5])
  let x2 : C3 := (x[6], x[7], x[8])
  let y0 : C3 := (y[0], y[1], y[2])
  let y1 : C3 := (y[3], y[4], y[5])
  let y2 : C3 := (y[6], y[7], y[8])
  let m := c3Mul f0 f1
  let w0 := m x0 y0
  let w1 := c3Add (m x0 y1) (m x1 y0)
  let w2 := c3Add (c3Add (m x0 y2) (m x1 y1)) (m x2 y0)
  let w3 := c3Add (m x1 y2) (m x2 y1)
  let w4 := m x2 y2
  let r0 := c3Sub w0 w3
  let r1 := c3Sub (c3Add w1 (c3Scale 3 w3)) w4
  let r2 := c3Add w2 (c3Scale 3 w4)
  #v[r0.1, r0.2.1, r0.2.2, r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2]

/-- Galois automorphism `σ : w ↦ w² - 2` on `E₃`. -/
def e3Sigma (x : E3Elem) : E3Elem :=
  #v[x[0] - 2 * x[3] + 4 * x[6], x[1] - 2 * x[4] + 4 * x[7], x[2] - 2 * x[5] + 4 * x[8],
     -x[6], -x[7], -x[8],
     x[3] - x[6], x[4] - x[7], x[5] - x[8]]

def h1Mul (f0 f1 : ℤ) (D : E3Elem) (p q : E3Elem × E3Elem) : E3Elem × E3Elem :=
  (e3Add (e3Mul f0 f1 p.1 q.1) (e3Mul f0 f1 D (e3Mul f0 f1 p.2 q.2)),
   e3Add (e3Mul f0 f1 p.1 q.2) (e3Mul f0 f1 p.2 q.1))

def h1Sigma (p : E3Elem × E3Elem) : E3Elem × E3Elem := (e3Sigma p.1, e3Sigma p.2)

/-- Exact degree-18 Pell anti-unit identity AND exact cyclotomic norm `N_{H₁/H}(A₁) = u⁴`
    on `D = -31, 𝔮 = (11, θ - 9)` (`f₀ = -1, f₁ = 1, D = -2 - θ`). -/
theorem d31_deg18_pell_and_exact_norm :
    let T3 : E3Elem := #v[20, -13, -22, -1, 0, 3, -7, 5, 7]
    let b3 : E3Elem := #v[4, -19, 17, 0, 2, -3, -2, 7, -6]
    let D  : E3Elem := #v[-2, -1, 0, 0, 0, 0, 0, 0, 0]
    let four : E3Elem := #v[4, 0, 0, 0, 0, 0, 0, 0, 0]
    let pellOk := e3Sub (e3Mul (-1) 1 T3 T3) (e3Mul (-1) 1 D (e3Mul (-1) 1 b3 b3)) == four
    let fourA1 := h1Mul (-1) 1 D (T3, b3) (T3, b3)
    let s1 := h1Sigma fourA1
    let s2 := h1Sigma s1
    let normFourA1 := h1Mul (-1) 1 D (h1Mul (-1) 1 D fourA1 s1) s2
    let twoU : E3Elem × E3Elem := (#v[0, 1, 1, 0, 0, 0, 0, 0, 0], #v[1, 0, 0, 0, 0, 0, 0, 0, 0])
    let fourU2 := h1Mul (-1) 1 D twoU twoU
    let sixteenU4 := h1Mul (-1) 1 D fourU2 fourU2
    let sixtyFourU4 := (e3Scale 4 sixteenU4.1, e3Scale 4 sixteenU4.2)
    pellOk = true ∧ normFourA1 = sixtyFourU4 ∧ h1Sigma s2 = fourA1 := by
  decide

/-- Exact degree-18 Pell anti-unit identity AND exact cyclotomic norm `N_{H₁/H}(A₁) = u²`
    on the INERT-AT-3 complex cubic field `D = -23, 𝔮 = (19, θ - 6)`. -/
theorem d23_inert3_deg18_pell_and_exact_norm :
    let T3 : E3Elem := #v[13, 19, -23, -75, -57, 86, -44, -38, 54]
    let b3 : E3Elem := #v[-15, 17, -4, 32, -25, 0, 20, -18, 2]
    let D  : E3Elem := #v[-4, 1, 1, 0, 0, 0, 0, 0, 0]
    let four : E3Elem := #v[4, 0, 0, 0, 0, 0, 0, 0, 0]
    let pellOk := e3Sub (e3Mul (-1) (-1) T3 T3) (e3Mul (-1) (-1) D (e3Mul (-1) (-1) b3 b3)) == four
    let fourA1 := h1Mul (-1) (-1) D (T3, b3) (T3, b3)
    let s1 := h1Sigma fourA1
    let s2 := h1Sigma s1
    let normFourA1 := h1Mul (-1) (-1) D (h1Mul (-1) (-1) D fourA1 s1) s2
    let twoU : E3Elem × E3Elem := (#v[0, 0, 1, 0, 0, 0, 0, 0, 0], #v[1, 0, 0, 0, 0, 0, 0, 0, 0])
    let fourU2 := h1Mul (-1) (-1) D twoU twoU
    let sixtyFourU2 := (e3Scale 16 fourU2.1, e3Scale 16 fourU2.2)
    pellOk = true ∧ normFourA1 = sixtyFourU2 ∧ h1Sigma s2 = fourA1 := by
  decide

/-- Purely functional `E₉` representation as a list of 9 cubic-ring coefficients `C3`. -/
abbrev E9Elem := List C3

def c3Zero : C3 := (0, 0, 0)

def polyAdd : List C3 → List C3 → List C3
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => c3Add x y :: polyAdd xs ys

def polySub : List C3 → List C3 → List C3
  | [], ys => ys.map (c3Scale (-1))
  | xs, [] => xs
  | x :: xs, y :: ys => c3Sub x y :: polySub xs ys

def polyScaleC3 (f0 f1 : ℤ) (a : C3) (ys : List C3) : List C3 :=
  ys.map (c3Mul f0 f1 a)

def polyMulC3 (f0 f1 : ℤ) : List C3 → List C3 → List C3
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScaleC3 f0 f1 x ys) (c3Zero :: polyMulC3 f0 f1 xs ys)

/-- Reduce a degree `≤ 16` polynomial (reversed: highest degree first!) modulo
    `g₉(w) = w⁹ - 9w⁷ + 27w⁵ - 30w³ + 9w + 1`, using pure structural recursion! -/
def reduceRevG9 : Nat → List C3 → List C3
  | 0, rev => rev
  | n + 1, c :: r1 :: r2 :: r3 :: r4 :: r5 :: r6 :: r7 :: r8 :: r9 :: rest =>
      -- w^9 = 9 w^7 - 27 w^5 + 30 w^3 - 9 w - 1 (offsets 2, 4, 6, 8, 9 from leading term c!)
      reduceRevG9 n
        (r1 ::
         c3Add r2 (c3Scale 9 c) ::
         r3 ::
         c3Add r4 (c3Scale (-27) c) ::
         r5 ::
         c3Add r6 (c3Scale 30 c) ::
         r7 ::
         c3Add r8 (c3Scale (-9) c) ::
         c3Add r9 (c3Scale (-1) c) ::
         rest)
  | _, rev => rev

def pad9 (xs : List C3) : List C3 :=
  let rec go : Nat → List C3 → List C3
    | 0, _ => []
    | n + 1, [] => c3Zero :: go n []
    | n + 1, x :: xs => x :: go n xs
  go 9 xs

def e9Mul (f0 f1 : ℤ) (x y : E9Elem) : E9Elem :=
  let raw := polyMulC3 f0 f1 x y
  let len := raw.length
  if len ≤ 9 then pad9 raw
  else (reduceRevG9 (len - 9) raw.reverse).reverse

def e9Sub (x y : E9Elem) : E9Elem := pad9 (polySub x y)

def e9ScaleC3 (f0 f1 : ℤ) (D : C3) (x : E9Elem) : E9Elem := x.map (c3Mul f0 f1 D)

/-- Exact degree-54 Pell anti-unit identity `T₉² - (-2 - θ) b₉² = 4` on `D = -31, 𝔮 = (11, θ - 9)`
    (purely kernel-checked via structural recursion, ZERO `native_decide`!). -/
theorem d31_deg54_pell_identity :
    let T9 : E9Elem := [
      (6023262, -14723732, 8641315), (56964976, -139212523, 81670842),
      (26463893, -64364364, 37488811), (-165053734, 403414051, -236713251),
      (-76120331, 185095330, -107771627), (117180047, -286254749, 167835804),
      (55662884, -135472011, 78985635), (-22291643, 54434573, -31897544),
      (-10815176, 26338346, -15370817)]
    let b9 : E9Elem := [
      (6718531, -6763113, -4518905), (64370016, -64813585, -43271375),
      (36806194, -37194762, -24544407), (-185360493, 186615352, 124637536),
      (-106794806, 107936928, 71195197), (134937097, -135916298, -90636245),
      (75381903, -76145380, -50316236), (-26135687, 26334286, 17542045),
      (-14279215, 14417845, 9539933)]
    let four : E9Elem := pad9 [(4, 0, 0)]
    e9Sub (e9Mul (-1) 1 T9 T9) (e9ScaleC3 (-1) 1 (-2, -1, 0) (e9Mul (-1) 1 b9 b9)) = four := by
  decide

/-- Exact degree-54 Pell anti-unit identity `T₉² - (-4 + θ + θ²) b₉² = 4` on the INERT-AT-3
    complex cubic field `D = -23, 𝔮 = (19, θ - 6)` (purely kernel-checked!). -/
theorem d23_inert3_deg54_pell_identity :
    let T9 : E9Elem := [
      (198427451, 105667952, -192838333), (1697732647, 909153034, -1653735785),
      (-733813305, -341347878, 675832274), (-5430886030, -2851359713, 5247165439),
      (2573256651, 1280708277, -2433123391), (3859327264, 2013061239, -3718815140),
      (-1880939686, -953830434, 1791860509), (-760884372, -395672517, 732266918),
      (375643567, 192070199, -359046343)]
    let b9 : E9Elem := [
      (42425762, -60128247, 21213561), (354356642, -507428511, 181119759),
      (-241169867, 290919237, -82180117), (-1230626250, 1702184388, -583680561),
      (702988869, -904061631, 281864540), (897000507, -1227908204, 415773451),
      (-483696829, 636296754, -204696262), (-178914099, 243768734, -82063111),
      (93905209, -124883491, 40760786)]
    let four : E9Elem := pad9 [(4, 0, 0)]
    e9Sub (e9Mul (-1) (-1) T9 T9) (e9ScaleC3 (-1) (-1) (-4, 1, 1) (e9Mul (-1) (-1) b9 b9)) = four := by
  decide

/-- Linear action of the degree-3 Galois automorphism `σ³ ∈ Gal(E₂/E₁)` on the `m = 9` ring. -/
def e9Sigma3 (x : E9Elem) : E9Elem :=
  let get (i : Nat) : C3 := x.getD i c3Zero
  let rows : List (List ℤ) := [
    [1, 2, 4, 6, 14, 18, 48, 54, 164],
    [0, 0, 7, -3, 33, -20, 135, -98, 531],
    [0, -16, -1, -48, -4, -156, -6, -531, 32],
    [0, 0, -14, 1, -61, 10, -240, 56, -924],
    [0, 20, 0, 60, 0, 199, -6, 693, -68],
    [0, 0, 7, 0, 29, -1, 111, -7, 420],
    [0, -8, 0, -24, 0, -80, 1, -280, 16],
    [0, 0, -1, 0, -4, 0, -15, 0, -56],
    [0, 1, 0, 3, 0, 10, 0, 35, -1]]
  rows.map fun coeffs =>
    (coeffs.zip (List.range 9)).foldl (fun acc (m, j) =>
      if m == 0 then acc else c3Add acc (c3Scale m (get j))) c3Zero

/-- Canonical embedding from the `m = 3` ring (`E₁`) into the `m = 9` ring (`E₂`)
    sending `w₃ ↦ w³ - 3w` (`w₃² = w⁶ - 6w⁴ + 9w²`). -/
def e3ToE9 (x : E3Elem) : E9Elem :=
  let x0 : C3 := (x[0], x[1], x[2])
  let x1 : C3 := (x[3], x[4], x[5])
  let x2 : C3 := (x[6], x[7], x[8])
  [x0, c3Scale (-3) x1, c3Scale 9 x2, x1, c3Scale (-6) x2, c3Zero, x2, c3Zero, c3Zero]

def e9Add (x y : E9Elem) : E9Elem := pad9 (polyAdd x y)
def e9ScaleInt (k : ℤ) (x : E9Elem) : E9Elem := x.map (c3Scale k)

def h2Mul (f0 f1 : ℤ) (D : C3) (p q : E9Elem × E9Elem) : E9Elem × E9Elem :=
  (e9Add (e9Mul f0 f1 p.1 q.1) (e9ScaleC3 f0 f1 D (e9Mul f0 f1 p.2 q.2)),
   e9Add (e9Mul f0 f1 p.1 q.2) (e9Mul f0 f1 p.2 q.1))

def h2Sigma3 (p : E9Elem × E9Elem) : E9Elem × E9Elem := (e9Sigma3 p.1, e9Sigma3 p.2)

/-- Exact degree-54 → degree-18 cyclotomic norm `N_{H₂/H₁}(A₂) = A₁` on `D = -31, 𝔮 = (11, θ - 9)`
    (checked integrally as `N_{H₂/H₁}(4 A₂) = 16 · (4 A₁)` strictly in the Lean 4 kernel!). -/
theorem d31_deg54_exact_norm_to_deg18 :
    let T9 : E9Elem := [
      (6023262, -14723732, 8641315), (56964976, -139212523, 81670842),
      (26463893, -64364364, 37488811), (-165053734, 403414051, -236713251),
      (-76120331, 185095330, -107771627), (117180047, -286254749, 167835804),
      (55662884, -135472011, 78985635), (-22291643, 54434573, -31897544),
      (-10815176, 26338346, -15370817)]
    let b9 : E9Elem := [
      (6718531, -6763113, -4518905), (64370016, -64813585, -43271375),
      (36806194, -37194762, -24544407), (-185360493, 186615352, 124637536),
      (-106794806, 107936928, 71195197), (134937097, -135916298, -90636245),
      (75381903, -76145380, -50316236), (-26135687, 26334286, 17542045),
      (-14279215, 14417845, 9539933)]
    let T3 : E3Elem := #v[20, -13, -22, -1, 0, 3, -7, 5, 7]
    let b3 : E3Elem := #v[4, -19, 17, 0, 2, -3, -2, 7, -6]
    let D : C3 := (-2, -1, 0)
    let fourA2 := h2Mul (-1) 1 D (T9, b9) (T9, b9)
    let s1 := h2Sigma3 fourA2
    let s2 := h2Sigma3 s1
    let normFourA2 := h2Mul (-1) 1 D (h2Mul (-1) 1 D fourA2 s1) s2
    let fourA1 := h2Mul (-1) 1 D (e3ToE9 T3, e3ToE9 b3) (e3ToE9 T3, e3ToE9 b3)
    let sixtyFourA1 := (e9ScaleInt 16 fourA1.1, e9ScaleInt 16 fourA1.2)
    normFourA2 = sixtyFourA1 ∧ h2Sigma3 s2 = fourA2 := by
  decide

/-- Exact degree-54 → degree-18 cyclotomic norm `N_{H₂/H₁}(A₂) = A₁` on the INERT-AT-3
    complex cubic field `D = -23, 𝔮 = (19, θ - 6)` (strictly kernel-checked!). -/
theorem d23_inert3_deg54_exact_norm_to_deg18 :
    let T9 : E9Elem := [
      (198427451, 105667952, -192838333), (1697732647, 909153034, -1653735785),
      (-733813305, -341347878, 675832274), (-5430886030, -2851359713, 5247165439),
      (2573256651, 1280708277, -2433123391), (3859327264, 2013061239, -3718815140),
      (-1880939686, -953830434, 1791860509), (-760884372, -395672517, 732266918),
      (375643567, 192070199, -359046343)]
    let b9 : E9Elem := [
      (42425762, -60128247, 21213561), (354356642, -507428511, 181119759),
      (-241169867, 290919237, -82180117), (-1230626250, 1702184388, -583680561),
      (702988869, -904061631, 281864540), (897000507, -1227908204, 415773451),
      (-483696829, 636296754, -204696262), (-178914099, 243768734, -82063111),
      (93905209, -124883491, 40760786)]
    let T3 : E3Elem := #v[13, 19, -23, -75, -57, 86, -44, -38, 54]
    let b3 : E3Elem := #v[-15, 17, -4, 32, -25, 0, 20, -18, 2]
    let D : C3 := (-4, 1, 1)
    let fourA2 := h2Mul (-1) (-1) D (T9, b9) (T9, b9)
    let s1 := h2Sigma3 fourA2
    let s2 := h2Sigma3 s1
    let normFourA2 := h2Mul (-1) (-1) D (h2Mul (-1) (-1) D fourA2 s1) s2
    let fourA1 := h2Mul (-1) (-1) D (e3ToE9 T3, e3ToE9 b3) (e3ToE9 T3, e3ToE9 b3)
    let sixtyFourA1 := (e9ScaleInt 16 fourA1.1, e9ScaleInt 16 fourA1.2)
    normFourA2 = sixtyFourA1 ∧ h2Sigma3 s2 = fourA2 := by
  decide

/-- Verify every column of `e9Sigma3` against three iterated doublings `w ↦ w² - 2`
    in the implemented `m = 9` polynomial ring for both cubic models `f₁ ∈ {1, -1}`. -/
def sigma3Test (f₁ : ℤ) : Bool :=
  let w := pad9 [c3Zero, (1, 0, 0)]
  let one := pad9 [(1, 0, 0)]
  let twice := fun x => e9Sub (e9Mul (-1) f₁ x x) (e9ScaleInt 2 one)
  let s := twice (twice (twice w))
  let powers := (List.range 9).foldl (fun (l : List E9Elem) _ =>
    e9Mul (-1) f₁ s (l.headD one) :: l) [one]
  (List.range 9).all fun j =>
    e9Sigma3 (pad9 (List.replicate j c3Zero ++ [(1, 0, 0)])) ==
      powers.reverse.getD j []

set_option maxRecDepth 8192 in
theorem check_sigma3_matrix : sigma3Test 1 = true ∧ sigma3Test (-1) = true := by
  decide

end Paper14
