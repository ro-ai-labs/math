import Mathlib.Tactic

/-!
# Kernel-Checked Mod-3 Local Coleman Jets over `𝔽₉` (`D = -31`) and `𝔽_{3⁶}` (`D = -23`, Inert at 3)

Purely kernel-checked (`decide`, zero `native_decide`, zero `sorry`) verification of:
1. On `D = -31, 𝔮 = (11, θ - 9)` (`𝔭₁ = (1 + θ)` over `3`, `L = ℚ₃(i)`):
   - Exact jet compatibility `φ²(A₁) ≡ φ³(A₂) (mod (3, λ³))` in `𝔽₉[λ]/(λ³)`;
   - Exact anti-involution `F(λ)^φ · F(λ) ≡ 1 (mod (3, λ⁹))` on all 9 coefficients;
   - Exact shift congruence `σ(A₁) ≡ (1 + i λ²) A₁ (mod (3, λ³))` in `𝔽₉[λ]/(λ³)`.
2. On `D = -23, 𝔮 = (19, θ - 6)` (`(3)` INERT in `K` and INERT in `H/K`, `L = ℚ_{3⁶}`):
   - Exact jet compatibility `φ²(A₁) ≡ φ³(A₂) (mod (3, λ³))` across all 18 `𝔽₃`-coordinates;
   - Exact Frobenius-cubed anti-involution `F(λ)^{φ³} · F(λ) ≡ 1 (mod (3, λ⁹))` across all 54 `𝔽₃`-coordinates!
-/

namespace Paper14

/-! ### Part 1: `𝔽₉ = 𝔽₃[i] / (i² + 1)` local Coleman jet for `D = -31` -/

abbrev F9 := ZMod 3 × ZMod 3

def f9Zero : F9 := (0, 0)
def f9One : F9 := (1, 0)
def f9Add (a b : F9) : F9 := (a.1 + b.1, a.2 + b.2)
def f9Mul (a b : F9) : F9 := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def f9Frob (a : F9) : F9 := (a.1, -a.2)  -- i³ = -i

def f9PolyAdd : List F9 → List F9 → List F9
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => f9Add x y :: f9PolyAdd xs ys

def f9PolyMulTrunc (n : Nat) (p q : List F9) : List F9 :=
  (List.range n).map fun k =>
    (List.range (k + 1)).foldl (fun acc i =>
      f9Add acc (f9Mul (p.getD i f9Zero) (q.getD (k - i) f9Zero))) f9Zero

/-- Evaluate `A_m = ((T(θ, 2+λ) + d·b(θ, 2+λ))/2)² mod (3, λ^m)` at `θ = -1, d = 2i` in `𝔽₉[λ]/(λ^m)`. -/
def evalD31JetMod3 (m : Nat) (T b : List (ℤ × ℤ × ℤ)) : List F9 :=
  -- At θ = -1 mod 3: c0 + c1*(-1) + c2*(1) = c0 - c1 + c2 mod 3.
  -- In 𝔽₃, 1/2 = -1, and (-(T + 2i b))² = (T + 2i b)² = (T - i b)².
  let wBase : List F9 := [(2, 0), (1, 0)]
  let rec buildWPows : Nat → List F9 → List (List F9)
    | 0, _ => []
    | k + 1, cur => cur :: buildWPows k (f9PolyMulTrunc m cur wBase)
  let wpows := buildWPows m [f9One]
  let V : List F9 :=
    ((T.zip b).zip wpows).foldl (fun acc ((tc, bc), wp) =>
      let tv : ZMod 3 := ((tc.1 - tc.2.1 + tc.2.2 : ℤ) : ZMod 3)
      let bv : ZMod 3 := ((bc.1 - bc.2.1 + bc.2.2 : ℤ) : ZMod 3)
      let coeff : F9 := (tv, -bv)  -- T + 2i b = T - i b in 𝔽₉
      f9PolyAdd acc (wp.map (f9Mul coeff))) []
  f9PolyMulTrunc m V V

/-- Evaluate `A₁(σ(λ))` where `σ(2 + λ) = (2 + λ)² - 2 = 2 + 4λ + λ² ≡ 2 + λ + λ² (mod 3)`. -/
def evalD31SigmaA1Mod3 : List F9 :=
  let T3 : List (ℤ × ℤ × ℤ) := [(20, -13, -22), (-1, 0, 3), (-7, 5, 7)]
  let b3 : List (ℤ × ℤ × ℤ) := [(4, -19, 17), (0, 2, -3), (-2, 7, -6)]
  let wSig : List F9 := [(2, 0), (1, 0), (1, 0)]
  let wSig2 := f9PolyMulTrunc 3 wSig wSig
  let wpows : List (List F9) := [[f9One], wSig, wSig2]
  let V : List F9 :=
    ((T3.zip b3).zip wpows).foldl (fun acc ((tc, bc), wp) =>
      let tv : ZMod 3 := ((tc.1 - tc.2.1 + tc.2.2 : ℤ) : ZMod 3)
      let bv : ZMod 3 := ((bc.1 - bc.2.1 + bc.2.2 : ℤ) : ZMod 3)
      f9PolyAdd acc (wp.map (f9Mul (tv, -bv)))) []
  f9PolyMulTrunc 3 V V

/-- Exact kernel-checked local Coleman jet theorem on `D = -31, 𝔮 = (11, θ - 9)` over `𝔽₉`:
    1. `φ²(A₁) = A₁ ≡ φ³(A₂) (mod (3, λ³))`;
    2. `F = φ³(A₂)` equals `1 + iλ + λ² + iλ³ + iλ⁴ + (2+2i)λ⁵ + (2+i)λ⁶ + 2λ⁷ + 2iλ⁸ mod (3, λ⁹)`;
    3. `F^φ · F = 1 (mod (3, λ⁹))`;
    4. `σ(A₁) = (1 + iλ²) · A₁ (mod (3, λ³))`. -/
theorem d31_coleman_jet_and_kummer_class :
    let T3 : List (ℤ × ℤ × ℤ) := [(20, -13, -22), (-1, 0, 3), (-7, 5, 7)]
    let b3 : List (ℤ × ℤ × ℤ) := [(4, -19, 17), (0, 2, -3), (-2, 7, -6)]
    let T9 : List (ℤ × ℤ × ℤ) := [
      (6023262, -14723732, 8641315), (56964976, -139212523, 81670842),
      (26463893, -64364364, 37488811), (-165053734, 403414051, -236713251),
      (-76120331, 185095330, -107771627), (117180047, -286254749, 167835804),
      (55662884, -135472011, 78985635), (-22291643, 54434573, -31897544),
      (-10815176, 26338346, -15370817)]
    let b9 : List (ℤ × ℤ × ℤ) := [
      (6718531, -6763113, -4518905), (64370016, -64813585, -43271375),
      (36806194, -37194762, -24544407), (-185360493, 186615352, 124637536),
      (-106794806, 107936928, 71195197), (134937097, -135916298, -90636245),
      (75381903, -76145380, -50316236), (-26135687, 26334286, 17542045),
      (-14279215, 14417845, 9539933)]
    let A1 := evalD31JetMod3 3 T3 b3
    let A2 := evalD31JetMod3 9 T9 b9
    let F1 := A1.map (fun x => f9Frob (f9Frob x))
    let F2 := A2.map (fun x => f9Frob (f9Frob (f9Frob x)))
    let expectedF : List F9 := [(1, 0), (0, 1), (1, 0), (0, 1), (0, 1), (2, 2), (2, 1), (2, 0), (0, 2)]
    let oneJet : List F9 := [f9One, f9Zero, f9Zero, f9Zero, f9Zero, f9Zero, f9Zero, f9Zero, f9Zero]
    let kummerFactor : List F9 := [(1, 0), (0, 0), (0, 1)]
    F1 = F2.take 3 ∧
    F2 = expectedF ∧
    f9PolyMulTrunc 9 F2 (F2.map f9Frob) = oneJet ∧
    evalD31SigmaA1Mod3 = f9PolyMulTrunc 3 kummerFactor A1 := by
  decide

/-! ### Part 2: `𝔽_{3⁶} = 𝔽₃[θ, d] / (θ³ - θ - 1, d² - (2 + θ + θ²))` local Coleman jet for `D = -23` (Inert at 3) -/

abbrev F27 := Nat × Nat × Nat
abbrev F729 := F27 × F27

def f27Zero : F27 := (0, 0, 0)
def f27Add (a b : F27) : F27 := ((a.1 + b.1) % 3, (a.2.1 + b.2.1) % 3, (a.2.2 + b.2.2) % 3)
def f27Mul (a b : F27) : F27 :=
  let p0 := a.1 * b.1
  let p1 := a.1 * b.2.1 + a.2.1 * b.1
  let p2 := a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1
  let p3 := a.2.1 * b.2.2 + a.2.2 * b.2.1
  let p4 := a.2.2 * b.2.2
  ((p0 + p3) % 3, (p1 + p3 + p4) % 3, (p2 + p4) % 3)

def f729Zero : F729 := (f27Zero, f27Zero)
def f729One : F729 := ((1, 0, 0), f27Zero)
def f729Add (a b : F729) : F729 := (f27Add a.1 b.1, f27Add a.2 b.2)
def f729Mul (a b : F729) : F729 :=
  let d2 : F27 := (2, 1, 1)
  (f27Add (f27Mul a.1 b.1) (f27Mul d2 (f27Mul a.2 b.2)),
   f27Add (f27Mul a.1 b.2) (f27Mul a.2 b.1))
def f729Frob (a : F729) : F729 := f729Mul (f729Mul a a) a

def f729PolyAdd : List F729 → List F729 → List F729
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => f729Add x y :: f729PolyAdd xs ys

def f729PolyMulTrunc (n : Nat) (p q : List F729) : List F729 :=
  (List.range n).map fun k =>
    (List.range (k + 1)).foldl (fun acc i =>
      f729Add acc (f729Mul (p.getD i f729Zero) (q.getD (k - i) f729Zero))) f729Zero

def intMod3 (z : ℤ) : Nat := (z % 3).toNat

def evalD23JetMod3 (m : Nat) (T b : List (ℤ × ℤ × ℤ)) : List F729 :=
  let wBase : List F729 := [((2, 0, 0), f27Zero), f729One]
  let rec buildWPows : Nat → List F729 → List (List F729)
    | 0, _ => []
    | k + 1, cur => cur :: buildWPows k (f729PolyMulTrunc m cur wBase)
  let wpows := buildWPows m [f729One]
  let V : List F729 :=
    ((T.zip b).zip wpows).foldl (fun acc ((tc, bc), wp) =>
      let coeff : F729 :=
        ((intMod3 tc.1, intMod3 tc.2.1, intMod3 tc.2.2),
         (intMod3 bc.1, intMod3 bc.2.1, intMod3 bc.2.2))
      f729PolyAdd acc (wp.map (f729Mul coeff))) []
  f729PolyMulTrunc m V V

set_option maxRecDepth 4096 in
/-- Exact kernel-checked local Coleman jet theorem on the INERT-AT-3 field
    `D = -23, 𝔮 = (19, θ - 6)` over `𝔽_{3⁶}`:
    1. `φ²(A₁) ≡ φ³(A₂) (mod (3, λ³))` across all 18 `𝔽₃`-coordinates;
    2. `F^{φ³} · F = 1 (mod (3, λ⁹))` across all 54 `𝔽₃`-coordinates! -/
theorem d23_inert3_coleman_jet_compat :
    let T3 : List (ℤ × ℤ × ℤ) := [(13, 19, -23), (-75, -57, 86), (-44, -38, 54)]
    let b3 : List (ℤ × ℤ × ℤ) := [(-15, 17, -4), (32, -25, 0), (20, -18, 2)]
    let T9 : List (ℤ × ℤ × ℤ) := [
      (198427451, 105667952, -192838333), (1697732647, 909153034, -1653735785),
      (-733813305, -341347878, 675832274), (-5430886030, -2851359713, 5247165439),
      (2573256651, 1280708277, -2433123391), (3859327264, 2013061239, -3718815140),
      (-1880939686, -953830434, 1791860509), (-760884372, -395672517, 732266918),
      (375643567, 192070199, -359046343)]
    let b9 : List (ℤ × ℤ × ℤ) := [
      (42425762, -60128247, 21213561), (354356642, -507428511, 181119759),
      (-241169867, 290919237, -82180117), (-1230626250, 1702184388, -583680561),
      (702988869, -904061631, 281864540), (897000507, -1227908204, 415773451),
      (-483696829, 636296754, -204696262), (-178914099, 243768734, -82063111),
      (93905209, -124883491, 40760786)]
    let A1 := evalD23JetMod3 3 T3 b3
    let A2 := evalD23JetMod3 9 T9 b9
    let F1 := A1.map (fun x => f729Frob (f729Frob x))
    let F2 := A2.map (fun x => f729Frob (f729Frob (f729Frob x)))
    let F2c := F2.map (fun x => f729Frob (f729Frob (f729Frob x)))
    let oneJet : List F729 := [f729One, f729Zero, f729Zero, f729Zero, f729Zero, f729Zero, f729Zero, f729Zero, f729Zero]
    F1 = F2.take 3 ∧ f729PolyMulTrunc 9 F2 F2c = oneJet := by
  decide

end Paper14
