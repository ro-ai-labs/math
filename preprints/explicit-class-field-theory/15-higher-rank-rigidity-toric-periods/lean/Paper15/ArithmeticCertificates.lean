import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Paper15.ExceptionalUnit

/-!
# Paper 15: Kernel-Checked Arithmetic, Primitivity-Screening, Tower-Obstruction & S-Unit Certificates

All computational certificates in this file are proved purely by Lean's kernel (`decide` or
`norm_num`), with zero `native_decide` and zero external axioms:
1. Base complex cubic discriminants (`-23, -31, -44, -59`), exact `D = -44` 2-Eisenstein shift
   `f(x + 1) = x^3 + 2x^2 - 2`, primality of `11, 23, 31, 59`, and the `D = -59` norm-2 prime
   witness `θ - 1`.
2. Exact norm `N(4 - ε^j) = q`, automatic `q ≡ 3 (mod 4)`, `a^j ≡ 4 (mod q)`, and automatic
   Legendre symbol `(a / q) = +1` across all 17 certified `h_H = 1` examples plus the
   `D = -31, j = 19, q = 6679` example (NOTE: these check conductor/character arithmetic,
   not class numbers; class-number proofs are in the manuscript and Python/Arb certificates).
3. Exact norms `N(C_m + 2)` (`m ∈ {3, 5, 7}`) and discriminants for ALL 10 surviving small-prime
   cubic polynomials `(q, a, b)` from the `q < 78` primitivity screening, certifying that ONLY
   `(q = 11, a = 4, b = 3, disc = -31)` at `m = 3` yields `|N(C_m + 2)| = 1`.
4. Sharp negative control `D = -31, q = 11, j = 7`: `minpoly(A_{-3}) = X^3 - 4X^2 + 3X - 1`,
   `N(4 - θ^7) = 11`, `θ^7 - 2 = T_{-3}^3 - 3 T_{-3}`, and `A_7 = Φ₃(A_{-3})`.
5. All 16 supplied principal prime-ideal norm-and-residue witnesses `x + Z_j` for the split
   primes below the sextic Minkowski bound across the 17 certified `h_H = 1` examples.
6. Corrected first-layer cyclotomic tower obstruction norms in `E_1 = K(ζ_9)^+` for BOTH
   `V_1` (relative trace `T_3`) AND `A_1 = V_1^2` (relative trace `U_3 = T_3^2 - 2`), verifying
   that the `w, w^2` components of the relative norm `N_{E_1/K}` vanish identically.
7. Exact split-prime `S`-unit factorizations `π₁ π₂ = ±ℓ` and all 7 local character sign
   vectors across `(-31, 11, 3)`, `(-23, 59, 5/7)`, `(-23, 19, 5/7)`, `(-23, 43, 5/7)`.
-/

namespace Paper15

abbrev CTriple := ℤ × ℤ × ℤ

def cAdd (a b : CTriple) : CTriple :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def cSub (a b : CTriple) : CTriple :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def cScale (s : ℤ) (a : CTriple) : CTriple :=
  (s * a.1, s * a.2.1, s * a.2.2)

/-- Multiplication in `ℤ[θ] / (θ³ + f2 θ² + f1 θ + f0)`. -/
def cMul (a b : CTriple) (f0 f1 f2 : ℤ) : CTriple :=
  let c0 := a.1 * b.1
  let c1 := a.1 * b.2.1 + a.2.1 * b.1
  let c2 := a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1
  let c3 := a.2.1 * b.2.2 + a.2.2 * b.2.1
  let c4 := a.2.2 * b.2.2
  let r0 := c0 - c3 * f0 + c4 * f2 * f0
  let r1 := c1 - c3 * f1 + c4 * (f2 * f1 - f0)
  let r2 := c2 - c3 * f2 + c4 * (f2 * f2 - f1)
  (r0, r1, r2)

def cPowNat (base : CTriple) (n : ℕ) (f0 f1 f2 : ℤ) : CTriple :=
  match n with
  | 0 => (1, 0, 0)
  | k + 1 => cMul base (cPowNat base k f0 f1 f2) f0 f1 f2

/-- Exact power `θ^j` in `ℤ[θ] / (θ³ + f2 θ² + f1 θ - 1)` where `θ⁻¹ = f1 + f2 θ + θ²`. -/
def cPowUnit (j : ℤ) (f1 f2 : ℤ) : CTriple :=
  if j ≥ 0 then
    cPowNat (0, 1, 0) j.toNat (-1) f1 f2
  else
    cPowNat (f1, f2, 1) (-j).toNat (-1) f1 f2

def cNorm (a : CTriple) (f0 f1 f2 : ℤ) : ℤ :=
  cubicNorm a.1 a.2.1 a.2.2 f0 f1 f2

/-- Cubic discriminant `Δ(x³ + f2 x² + f1 x + f0)`. -/
def cubicDisc (f0 f1 f2 : ℤ) : ℤ :=
  f1 ^ 2 * f2 ^ 2 - 4 * f1 ^ 3 - 4 * f2 ^ 3 * f0 - 27 * f0 ^ 2 + 18 * f2 * f1 * f0

/-- Fail-closed structurally recursive modular exponentiation returning `none` if fuel runs out. -/
def powModOptAux : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, exp, m => if exp == 0 then some (1 % m) else none
  | fuel + 1, base, exp, m =>
    if exp == 0 then some (1 % m)
    else
      match powModOptAux fuel base (exp / 2) m with
      | none => none
      | some half =>
        let sq := (half * half) % m
        some (if exp % 2 == 1 then (sq * (base % m)) % m else sq)

def powModOpt (base exp m : ℕ) : Option ℕ :=
  if m == 0 then none else powModOptAux 20 base exp m

/-- Exact conductor/character arithmetic certificate for one member `(D, j, q, a)`. -/
def checkExceptionalMember (f1 f2 j : ℤ) (q a : ℕ) : Bool :=
  let A := cPowUnit j f1 f2
  let q_chk := cNorm (cSub (4, 0, 0) A) (-1) f1 f2 == (q : ℤ)
  let mod4_chk := q % 4 == 3
  let poly_chk := ((a : ℤ) ^ 3 + f2 * (a : ℤ) ^ 2 + f1 * (a : ℤ) - 1) % (q : ℤ) == 0
  let leg_chk := powModOpt a ((q - 1) / 2) q == some 1
  let exp_chk :=
    if j ≥ 0 then
      powModOpt a j.toNat q == some (4 % q)
    else
      match powModOpt a (-j).toNat q with
      | some v => (v * 4) % q == 1 % q
      | none => false
  q_chk && mod4_chk && poly_chk && leg_chk && exp_chk

/-- Check membership of `u ∈ ℤ[θ]` in a prime ideal `(p, g(θ))` of degree 1 or 3 (rejects unsupported degrees). -/
def inPrimeIdeal (u : CTriple) (p : ℤ) (gDeg : ℕ) (g0 : ℤ) : Bool :=
  if gDeg == 1 then
    let r := (-g0) % p
    (u.1 + u.2.1 * r + u.2.2 * r * r) % p == 0
  else if gDeg == 3 then
    u.1 % p == 0 && u.2.1 % p == 0 && u.2.2 % p == 0
  else
    false

/-- Check supplied principal witness `x + Z_j` for a split prime `p_K = (p, g(θ))` of norm `npk`:
    verifies `|N(x² + T_j x + 1)| = npk` AND `x² + T_j x + 1 ∈ p_K`. -/
def checkSplitWitness (f1 f2 j : ℤ) (x : CTriple) (p : ℤ) (gDeg : ℕ) (g0 : ℤ) (npk : ℤ) : Bool :=
  let A := cPowUnit j f1 f2
  let T := cSub A (2, 0, 0)
  let nrel := cAdd (cAdd (cMul x x (-1) f1 f2) (cMul T x (-1) f1 f2)) (1, 0, 0)
  let norm_val := cNorm nrel (-1) f1 f2
  (norm_val == npk || norm_val == -npk) && inPrimeIdeal nrel p gDeg g0

/-- Compute `(disc, N(C_3 + 2), N(C_5 + 2), N(C_7 + 2))` in `ℤ[u] / (u³ - a u² + b u - 1)`
    where `C_0 = 2, C_1 = u - 2, C_{k+1} = (u - 2) C_k - C_{k-1}`. -/
def primitivityCandidateNorms (a b : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let f0 : ℤ := -1
  let f1 : ℤ := b
  let f2 : ℤ := -a
  let C0 : CTriple := (2, 0, 0)
  let C1 : CTriple := (-2, 1, 0)
  let C2 := cSub (cMul C1 C1 f0 f1 f2) C0
  let C3 := cSub (cMul C1 C2 f0 f1 f2) C1
  let C4 := cSub (cMul C1 C3 f0 f1 f2) C2
  let C5 := cSub (cMul C1 C4 f0 f1 f2) C3
  let C6 := cSub (cMul C1 C5 f0 f1 f2) C4
  let C7 := cSub (cMul C1 C6 f0 f1 f2) C5
  (cubicDisc f0 f1 f2,
   cNorm (cAdd C3 (2, 0, 0)) f0 f1 f2,
   cNorm (cAdd C5 (2, 0, 0)) f0 f1 f2,
   cNorm (cAdd C7 (2, 0, 0)) f0 f1 f2)

/-- **Certificate 1:** Base complex cubic discriminants (`-23, -31, -44, -59`), exact
    `D = -44` 2-Eisenstein shift `f(x + 1) = x³ + 2x² - 2`, and the `D = -59` norm-2 prime
    witness `θ - 1`. -/
theorem base_cubic_discriminants_and_d59_norm2 :
    cubicDisc (-1) (-1) 0 = -23 ∧
    cubicDisc (-1) 1 0 = -31 ∧
    cubicDisc (-1) (-1) (-1) = -44 ∧
    cubicDisc (-1) 2 0 = -59 ∧
    (∀ x : ℤ, (x + 1) ^ 3 - (x + 1) ^ 2 - (x + 1) - 1 = x ^ 3 + 2 * x ^ 2 - 2) ∧
    cNorm (-1, 1, 0) (-1) 2 0 = -2 ∧
    inPrimeIdeal (-1, 1, 0) 2 1 1 = true := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  intro x; ring

/-- **Certificate 2:** Conductor and character arithmetic for all 8 examples over `D = -23`
    (`q ∈ {19, 43, 59, 79, 107, 167, 223a, 223b}`). -/
theorem d23_eight_exceptional_members :
    checkExceptionalMember (-1) 0 1 59 4 = true ∧
    checkExceptionalMember (-1) 0 (-5) 19 6 = true ∧
    checkExceptionalMember (-1) 0 (-3) 43 10 = true ∧
    checkExceptionalMember (-1) 0 (-1) 79 20 = true ∧
    checkExceptionalMember (-1) 0 (-7) 107 34 = true ∧
    checkExceptionalMember (-1) 0 (-11) 167 127 = true ∧
    checkExceptionalMember (-1) 0 (-9) 223 33 = true ∧
    checkExceptionalMember (-1) 0 (-15) 223 127 = true := by
  decide

/-- **Certificate 3:** Conductor and character arithmetic for the 9 examples over
    `D ∈ {-31, -44, -59}` plus the `D = -31, j = 19, q = 6679` example. -/
theorem d31_d44_d59_exceptional_members_and_q6679 :
    checkExceptionalMember 1 0 (-3) 11 9 = true ∧
    checkExceptionalMember 1 0 (-1) 47 12 = true ∧
    checkExceptionalMember 1 0 1 67 4 = true ∧
    checkExceptionalMember 1 0 5 167 144 = true ∧
    checkExceptionalMember (-1) (-1) 1 43 4 = true ∧
    checkExceptionalMember (-1) (-1) (-1) 83 21 = true ∧
    checkExceptionalMember (-1) (-1) (-5) 163 100 = true ∧
    checkExceptionalMember 2 0 (-1) 31 8 = true ∧
    checkExceptionalMember 2 0 1 71 4 = true ∧
    checkExceptionalMember 1 0 19 6679 5991 = true := by
  decide

/-- **Certificate 4 (Primality of key conductors and base discriminant factors):**
    All 14 distinct rational prime conductors in the 17-field table, plus `6679` and `23`. -/
theorem exceptional_conductors_prime :
    Nat.Prime 11 ∧ Nat.Prime 19 ∧ Nat.Prime 23 ∧ Nat.Prime 31 ∧ Nat.Prime 43 ∧ Nat.Prime 47 ∧
    Nat.Prime 59 ∧ Nat.Prime 67 ∧ Nat.Prime 71 ∧ Nat.Prime 79 ∧ Nat.Prime 83 ∧
    Nat.Prime 107 ∧ Nat.Prime 163 ∧ Nat.Prime 167 ∧ Nat.Prime 223 ∧ Nat.Prime 6679 := by
  norm_num

/-- **Certificate 5 (Complete `q < 78` Primitivity-Screening Norm Table):**
    Exact discriminants and norms `(N(C_3 + 2), N(C_5 + 2), N(C_7 + 2))` for all 10 surviving
    small-prime cubic polynomials `X³ - a X² + b X - 1`, certifying that ONLY
    `(q = 11, a = 4, b = 3, disc = -31)` at `m = 3` yields `|N(C_m + 2)| = 1`. -/
theorem primitivity_ten_small_candidates_norms :
    primitivityCandidateNorms 4 2 = (-107, 16, 16, 729) ∧
    primitivityCandidateNorms 6 10 = (-211, 4, 256, 1681) ∧
    primitivityCandidateNorms 3 (-1) = (-176, 16, 361, 19321) ∧
    primitivityCandidateNorms 4 3 = (-31, 1, 81, 169) ∧
    primitivityCandidateNorms 5 7 = (-44, 4, 121, 169) ∧
    primitivityCandidateNorms 3 1 = (-76, 4, 841, 1681) ∧
    primitivityCandidateNorms 4 5 = (-23, 25, 121, 729) ∧
    primitivityCandidateNorms 3 2 = (-23, 25, 361, 64) ∧
    primitivityCandidateNorms 4 6 = (-139, 64, 1296, 19321) ∧
    primitivityCandidateNorms 3 4 = (-31, 121, 961, 10816) := by
  decide

/-- **Certificate 6 (Unique Nonprimitive Control `D = -31, q = 11, j = 7`):**
    `minpoly(A_{-3}) = X³ - 4X² + 3X - 1`, `N(4 - θ^7) = 11`, `θ^7 - 2 = T_{-3}³ - 3 T_{-3}`,
    and `A_7 = Φ₃(A_{-3})`, proving `Z_7 = Z_{-3}³` (after aligning square-root sheets). -/
theorem d31_q11_j7_cubed_control :
    let A_m3 := cPowUnit (-3) 1 0
    let A_7 := cPowUnit 7 1 0
    let A_m3_sq := cMul A_m3 A_m3 (-1) 1 0
    let A_m3_cb := cMul A_m3_sq A_m3 (-1) 1 0
    let minpoly_Am3 := cSub (cAdd (cSub A_m3_cb (cScale 4 A_m3_sq)) (cScale 3 A_m3)) (1, 0, 0)
    let T_m3 := cSub A_m3 (2, 0, 0)
    let T_7 := cSub A_7 (2, 0, 0)
    let T_m3_cube := cMul (cMul T_m3 T_m3 (-1) 1 0) T_m3 (-1) 1 0
    let Am3_sub3 := cSub A_m3 (3, 0, 0)
    let phi3_Am3 := cMul A_m3 (cMul Am3_sub3 Am3_sub3 (-1) 1 0) (-1) 1 0
    minpoly_Am3 = (0, 0, 0) ∧
    cNorm (cSub (4, 0, 0) A_7) (-1) 1 0 = 11 ∧
    T_7 = cSub T_m3_cube (cScale 3 T_m3) ∧
    A_7 = phi3_Am3 := by
  decide

/-- **Certificate 7 (Supplied Principal Prime-Ideal Witnesses `x + Z_j`):**
    Verifies exact norm `|N(x² + T_j x + 1)| = N(p_K)` and ideal membership for all 16
    supplied split-prime witnesses across the 10 certified `h_H = 1` examples with `s ≥ 1`.
    (Exhaustive enumeration of split primes below `M_H` is checked in Python/Arb.) -/
theorem all_split_prime_class_number_1_witnesses :
    -- D = -23
    checkSplitWitness (-1) 0 1 (0, -1, 0) 5 1 3 5 = true ∧
    checkSplitWitness (-1) 0 (-7) (-1, 0, 1) 5 1 3 5 = true ∧
    checkSplitWitness (-1) 0 (-7) (-1, -1, 2) 7 1 2 7 = true ∧
    checkSplitWitness (-1) 0 (-11) (0, 0, 1) 2 3 0 8 = true ∧
    checkSplitWitness (-1) 0 (-11) (-1, 0, 1) 5 1 3 5 = true ∧
    checkSplitWitness (-1) 0 (-9) (-1, 0, 1) 2 3 0 8 = true ∧
    checkSplitWitness (-1) 0 (-15) (-2, 1, 1) 2 3 0 8 = true ∧
    checkSplitWitness (-1) 0 (-15) (-1, 0, 1) 5 1 3 5 = true ∧
    -- D = -31
    checkSplitWitness 1 0 5 (0, 1, 0) 2 3 0 8 = true ∧
    -- D = -44
    checkSplitWitness (-1) (-1) 1 (0, -1, -1) 7 1 4 7 = true ∧
    checkSplitWitness (-1) (-1) (-1) (-1, -2, -2) 11 1 2 11 = true ∧
    checkSplitWitness (-1) (-1) (-5) (-1, 1, 0) 7 1 4 7 = true ∧
    checkSplitWitness (-1) (-1) (-5) (-2, -2, 2) 11 1 4 11 = true ∧
    checkSplitWitness (-1) (-1) (-5) (-1, -1, 1) 13 1 6 13 = true ∧
    checkSplitWitness (-1) (-1) (-5) (1, 2, -1) 17 1 3 17 = true ∧
    -- D = -59
    checkSplitWitness 2 0 1 (0, -1, -1) 13 1 2 13 = true := by
  decide

/-! ### First-Layer Cyclotomic Tower Obstruction (`R = 9`, `E_1 = K ℚ(ζ_9)^+`) -/

abbrev E1Elem := CTriple × CTriple × CTriple

def e1Mul (u v : E1Elem) (f1 : ℤ) : E1Elem :=
  let w0 := cMul u.1 v.1 (-1) f1 0
  let w1 := cAdd (cMul u.1 v.2.1 (-1) f1 0) (cMul u.2.1 v.1 (-1) f1 0)
  let w2 := cAdd (cAdd (cMul u.1 v.2.2 (-1) f1 0) (cMul u.2.1 v.2.1 (-1) f1 0))
      (cMul u.2.2 v.1 (-1) f1 0)
  let w3 := cAdd (cMul u.2.1 v.2.2 (-1) f1 0) (cMul u.2.2 v.2.1 (-1) f1 0)
  let w4 := cMul u.2.2 v.2.2 (-1) f1 0
  let r0 := cSub w0 w3
  let r1 := cSub (cAdd w1 (cScale 3 w3)) w4
  let r2 := cAdd w2 (cScale 3 w4)
  (r0, r1, r2)

def e1Sig (u : E1Elem) : E1Elem :=
  let r0 := cAdd (cSub u.1 (cScale 2 u.2.1)) (cScale 4 u.2.2)
  let r1 := cScale (-1) u.2.2
  let r2 := cSub u.2.1 u.2.2
  (r0, r1, r2)

/-- Compute `N_{E_1/ℚ}(u)` returning `none` if the `w, w^2` components of `N_{E_1/K}(u)` fail to vanish. -/
def e1NormChecked (u : E1Elem) (f1 : ℤ) : Option ℕ :=
  let s1 := e1Sig u
  let s2 := e1Sig s1
  let prod := e1Mul (e1Mul u s1 f1) s2 f1
  if prod.2.1 == (0, 0, 0) && prod.2.2 == (0, 0, 0) then
    some (cNorm prod.1 (-1) f1 0).natAbs
  else
    none

/-- **Certificate 8 (Corrected First-Layer Cyclotomic Tower Obstruction for BOTH `V_1` and `A_1 = V_1^2`):**
    In `E_1 = K ℚ(ζ_9)^+`, verifies exact absolute norms of `T_3`, `2 ± T_3` (for `V_1`), and
    `2 ± U_3` where `U_3 = T_3^2 - 2 = A_1 + A_1^{-1}` (for `A_1 = V_1^2`), confirming
    that none of `2 ± T_3` or `2 ± U_3` is a unit on `(-23, 19)` or `(-31, 11)`. -/
theorem first_layer_tower_obstruction_norms :
    let t23 : E1Elem := ((13, 19, -23), (-75, -57, 86), (-44, -38, 54))
    let t31 : E1Elem := ((20, -13, -22), (-1, 0, 3), (-7, 5, 7))
    let addC (v : E1Elem) (c : ℤ) : E1Elem := ((v.1.1 + c, v.1.2.1, v.1.2.2), v.2.1, v.2.2)
    let subFrom2 (v : E1Elem) : E1Elem := ((2 - v.1.1, -v.1.2.1, -v.1.2.2),
      cScale (-1) v.2.1, cScale (-1) v.2.2)
    let u23 : E1Elem := addC (e1Mul t23 t23 (-1)) (-2)
    let u31 : E1Elem := addC (e1Mul t31 t31 1) (-2)
    e1NormChecked t23 (-1) = some 4448252152 ∧
    e1NormChecked (addC t23 2) (-1) = some 2534464 ∧
    e1NormChecked (subFrom2 t23) (-1) = some 95735836864 ∧
    e1NormChecked (addC u23 2) (-1) = some 19786947207772631104 ∧
    e1NormChecked (subFrom2 u23) (-1) = some 242639032041680896 ∧
    e1NormChecked t31 1 = some 1399357 ∧
    e1NormChecked (addC t31 2) 1 = some 39275289 ∧
    e1NormChecked (subFrom2 t31) 1 = some 1822139 ∧
    e1NormChecked (addC u31 2) 1 = some 1958200013449 ∧
    e1NormChecked (subFrom2 u31) 1 = some 71565035823171 := by
  decide

/-! ### Split-Prime `S`-Unit Tori & Local Character Splitting Signs -/

/-- Fail-closed character evaluator returning `none` if `q < 3`, modular-powering fuel is
    exhausted, or Euler's criterion fails to yield `±1 (mod q)`. -/
def chiElemOpt (g : CTriple) (q a : ℕ) (f0 f1 f2 : ℤ) : Option ℤ :=
  if q < 3 then none
  else
    let nrm := cNorm g f0 f1 f2
    let sgn : ℤ := if nrm > 0 then 1 else -1
    let val := ((g.1 + g.2.1 * (a : ℤ) + g.2.2 * (a : ℤ) * (a : ℤ)) % (q : ℤ) + (q : ℤ)) % (q : ℤ)
    if val == 0 then some 0
    else
      match powModOpt val.toNat ((q - 1) / 2) q with
      | none => none
      | some v =>
        if v == 1 then some sgn
        else if v == q - 1 then some (-sgn)
        else none

/-- **Certificate 9 (Split-Prime `S`-Unit Factorizations, Fail-Closed Character Sign Matrix, and Fuel-Exhaustion Guard):**
    Certifies exact factorizations `π₁ π₂ = ±ℓ`, all 7 character-sign pairs across
    `(-31, 11, 3)`, `(-23, 59, 5/7)`, `(-23, 19, 5/7)`, `(-23, 43, 5/7)`, and verifies
    explicitly that `powModOpt` and `chiElemOpt` return `none` on zero moduli and fuel exhaustion. -/
theorem split_prime_s_unit_matrix :
    cMul (1, 1, 0) (2, -1, 1) (-1) 1 0 = (3, 0, 0) ∧
    cMul (-2, 1, 0) (3, 2, 1) (-1) (-1) 0 = (-5, 0, 0) ∧
    cMul (2, 1, 0) (3, -2, 1) (-1) (-1) 0 = (7, 0, 0) ∧
    (chiElemOpt (1, 1, 0) 11 9 (-1) 1 0, chiElemOpt (2, -1, 1) 11 9 (-1) 1 0) = (some (-1), some (-1)) ∧
    (chiElemOpt (-2, 1, 0) 59 4 (-1) (-1) 0, chiElemOpt (3, 2, 1) 59 4 (-1) (-1) 0) = (some 1, some 1) ∧
    (chiElemOpt (2, 1, 0) 59 4 (-1) (-1) 0, chiElemOpt (3, -2, 1) 59 4 (-1) (-1) 0) = (some (-1), some (-1)) ∧
    (chiElemOpt (-2, 1, 0) 19 6 (-1) (-1) 0, chiElemOpt (3, 2, 1) 19 6 (-1) (-1) 0) = (some (-1), some (-1)) ∧
    (chiElemOpt (2, 1, 0) 19 6 (-1) (-1) 0, chiElemOpt (3, -2, 1) 19 6 (-1) (-1) 0) = (some (-1), some (-1)) ∧
    (chiElemOpt (-2, 1, 0) 43 10 (-1) (-1) 0, chiElemOpt (3, 2, 1) 43 10 (-1) (-1) 0) = (some 1, some (-1)) ∧
    (chiElemOpt (2, 1, 0) 43 10 (-1) (-1) 0, chiElemOpt (3, -2, 1) 43 10 (-1) (-1) 0) = (some (-1), some 1) ∧
    powModOpt 1 0 0 = none ∧
    powModOpt 1 1048611 2097223 = none ∧
    chiElemOpt (1, 0, 0) 2097223 1800182 (-1) (-1) 0 = none := by
  decide

end Paper15
