import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Finite Special Unitary Image at `p = 127`

Combines:
1. Exponent-safe computable arithmetic over `F_{127}` and `F_{127^2} = F_{127}[a]/(a^2 - a + 4)`
   with universal structural correctness theorems (`modPow127_eq_pow`,
   `f127Sq_canonical_ring_laws`, `fConj_automorphism_laws`, `cub_poly_annihilation`).
2. Kernel-checked finite-field certificates over `F_{127}` and `F_{127^2}` for:
   - inertness of `127` in `Q(sqrt(-15))`,
   - exact normalized `Frob_2` order `128`,
   - exact normalized `Frob_3` order `16003 = 13 * 1231 = 127^2 - 127 + 1`,
   - irreducibility (`gcd(P_3, Y^{127^2} - Y) = 1`), `gcd(P_3, Y^{126} - 1) = 1`,
     and decomposed genericity (`gcd(P_3(Y), P_3(3Y)) = 1`) for both conjugates of `a_3`,
   - exact normalized `Frob_5` order `16128 = 127^2 - 1`.
3. Complete exclusion of every proper maximal subgroup order in the `PSU_3(127) = SU_3(127)`
   classification superset (`gcd(3, 128) = 1`, Mitchell 1911 / BHRD Tables 8.5-8.6 /
   Montanucci-Zini Thm 2.1).
4. Abstract group-theoretic deduction `H = ⊤` from the two Frobenius orders and
   the maximal subgroup list.
-/

namespace Paper16

/-- Computable arithmetic in `F_{127^2} = F_{127}[a] / (a^2 - a + 4)`. -/
abbrev F127Sq := Nat × Nat

/-- Canonical reduction of a pair `(u, v) : Nat × Nat` to `{0, ..., 126} × {0, ..., 126}`. -/
def fNorm (x : F127Sq) : F127Sq := (x.1 % 127, x.2 % 127)

def fAdd (x y : F127Sq) : F127Sq := ((x.1 + y.1) % 127, (x.2 + y.2) % 127)
def fSub (x y : F127Sq) : F127Sq := ((x.1 + 127 - y.1 % 127) % 127, (x.2 + 127 - y.2 % 127) % 127)
def fNeg (x : F127Sq) : F127Sq := ((127 - x.1 % 127) % 127, (127 - x.2 % 127) % 127)

/-- Multiplication in `F_{127}[a] / (a^2 - a + 4)`: `a^2 = a - 4 ≡ a + 123 (mod 127)`. -/
def fMul (x y : F127Sq) : F127Sq :=
  let c0 := x.1 * y.1
  let c1 := x.1 * y.2 + x.2 * y.1
  let c2 := x.2 * y.2
  ((c0 + 123 * c2) % 127, (c1 + c2) % 127)

def fScale (c : Nat) (x : F127Sq) : F127Sq := ((c * x.1) % 127, (c * x.2) % 127)

/-- Frobenius conjugation `x ↦ x^127` on `F_{127}[a] / (a^2 - a + 4)`: `a ↦ 1 - a`. -/
def fConj (x : F127Sq) : F127Sq := ((x.1 + x.2) % 127, (127 - x.2 % 127) % 127)

/-- Structurally recursive binary powering in `F_{127}` with exponent-dependent fuel
`Nat.log 2 exp + 1` (never truncates for any `exp : Nat`, kernel-reducible, no `native_decide`). -/
def modPow127Go : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % 127 else acc
      modPow127Go fuel ((b * b) % 127) (e / 2) acc'

def modPow127 (base exp : Nat) : Nat :=
  modPow127Go (Nat.log 2 exp + 1) (base % 127) exp (1 % 127)

/-- Correctness of the fueled binary powering loop whenever `e < 2^fuel` and `acc < 127`. -/
theorem modPow127Go_correct :
    ∀ fuel b e acc : Nat, e < 2 ^ fuel → acc < 127 →
      modPow127Go fuel b e acc = (acc * b ^ e) % 127 := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he hacc
    have he0 : e = 0 := by omega
    subst he0
    simp [modPow127Go, Nat.mod_eq_of_lt hacc]
  | succ f ih =>
    intro b e acc he hacc
    by_cases he0 : e = 0
    · subst he0
      simp [modPow127Go, Nat.mod_eq_of_lt hacc]
    · have hhalf : e / 2 < 2 ^ f := by
        rw [pow_succ'] at he
        omega
      have hbeq : (e == 0) = false := beq_false_of_ne he0
      simp only [modPow127Go, hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hodd : e % 2 = 1
      · have hodd_b : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hodd_b, ↓reduceIte]
        rw [ih _ _ _ hhalf (Nat.mod_lt _ (by decide))]
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        calc
          (acc * b % 127 * (b * b % 127) ^ (e / 2)) % 127
              = ((acc * b) * (b * b) ^ (e / 2)) % 127 := by
                  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * (b * (b ^ 2) ^ (e / 2))) % 127 := by
                  rw [pow_two, mul_assoc]
          _ = (acc * b ^ (2 * (e / 2) + 1)) % 127 := by
                  rw [← pow_mul, pow_succ', mul_comm 2 (e / 2)]
          _ = (acc * b ^ e) % 127 := by rw [← hdecomp]
      · have heven : e % 2 = 0 := by omega
        have hodd_b : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hodd_b, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ _ _ hhalf hacc]
        have hdecomp : e = 2 * (e / 2) := by omega
        calc
          (acc * (b * b % 127) ^ (e / 2)) % 127
              = (acc * (b * b) ^ (e / 2)) % 127 := by
                  rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * (b ^ 2) ^ (e / 2)) % 127 := by rw [pow_two]
          _ = (acc * b ^ (2 * (e / 2))) % 127 := by rw [← pow_mul]
          _ = (acc * b ^ e) % 127 := by rw [← hdecomp]

/-- Structural correctness theorem: `modPow127 base exp = base ^ exp % 127` for EVERY
`base, exp : Nat` (zero possibility of silent fuel truncation). -/
theorem modPow127_eq_pow (base exp : Nat) :
    modPow127 base exp = base ^ exp % 127 := by
  unfold modPow127
  have hlt : exp < 2 ^ (Nat.log 2 exp + 1) := Nat.lt_pow_succ_log_self (by decide) exp
  rw [modPow127Go_correct _ _ _ _ hlt (by decide)]
  simp [Nat.pow_mod]

def fPowGo : Nat → F127Sq → Nat → F127Sq → F127Sq
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then fMul acc b else acc
      fPowGo fuel (fMul b b) (e / 2) acc'

/-- Exponent-safe binary powering in `F_{127^2}` using fuel `Nat.log 2 exp + 1`. -/
def fPow (base : F127Sq) (exp : Nat) : F127Sq :=
  fPowGo (Nat.log 2 exp + 1) base exp (1, 0)

private lemma mod127_eq_of_zmod {a b : Nat} (h : (a : ZMod 127) = (b : ZMod 127)) :
    a % 127 = b % 127 :=
  (ZMod.natCast_eq_natCast_iff' a b 127).mp h

private lemma zmod127_zero : (127 : ZMod 127) = 0 := by decide

private lemma zmod127_sub_mod (u : Nat) :
    ((127 - u % 127 : Nat) : ZMod 127) = -(u : ZMod 127) := by
  rw [Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt u (by decide)))]
  simp [ZMod.natCast_mod, zmod127_zero]

/-- Universal ring laws for the computable `F_{127^2}` encoding modulo `127`
(holding for ALL `x y z : F127Sq` and `c : Nat`, with `fNorm` as canonical residue):
additive identity/commutativity/associativity, subtraction inverse, multiplicative
identity/commutativity/associativity/distributivity, scalar multiplication specification,
and the defining quadratic relation `a^2 - a + 4 = 0`. -/
theorem f127Sq_canonical_ring_laws (x y z : F127Sq) (c : Nat) :
    fAdd x (0, 0) = fNorm x ∧
    fAdd x y = fAdd y x ∧
    fAdd (fAdd x y) z = fAdd x (fAdd y z) ∧
    fSub x x = (0, 0) ∧
    fAdd (fSub x y) y = fNorm x ∧
    fMul x (1, 0) = fNorm x ∧
    fMul x y = fMul y x ∧
    fMul (fMul x y) z = fMul x (fMul y z) ∧
    fMul x (fAdd y z) = fAdd (fMul x y) (fMul x z) ∧
    fScale c x = fMul (c, 0) x ∧
    fAdd (fSub (fMul (0, 1) (0, 1)) (0, 1)) (4, 0) = (0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · simp [fAdd, fNorm]
  · simp only [fAdd, Prod.mk.injEq]; constructor <;> congr 1 <;> ring
  · simp only [fAdd, Prod.mk.injEq]
    constructor <;> (apply mod127_eq_of_zmod; simp [ZMod.natCast_mod]; ring)
  · simp only [fSub, Prod.mk.injEq]; constructor <;> omega
  · simp only [fAdd, fSub, fNorm, Prod.mk.injEq]
    constructor <;>
      (apply mod127_eq_of_zmod; simp only [Nat.cast_add, ZMod.natCast_mod];
       rw [Nat.cast_sub (by omega)]; simp [zmod127_zero, ZMod.natCast_mod])
  · simp [fMul, fNorm]
  · simp only [fMul, Prod.mk.injEq]; constructor <;> congr 1 <;> ring
  · simp only [fMul, Prod.mk.injEq]
    constructor <;> (apply mod127_eq_of_zmod; simp [ZMod.natCast_mod]; ring)
  · simp only [fMul, fAdd, Prod.mk.injEq]
    constructor <;> (apply mod127_eq_of_zmod; simp [ZMod.natCast_mod]; ring)
  · simp [fScale, fMul]

/-- Universal Frobenius-automorphism specification for `fConj` across ALL `x y : F127Sq`:
fixes `1 = (1,0)`, sends `a = (0,1)` to `1 - a = (1,126)`, factors through `fNorm`,
is an involution on canonical residues, and preserves `fAdd` and `fMul`. Together these
laws uniquely determine `fConj` on every pair in `Nat × Nat`. -/
theorem fConj_automorphism_laws (x y : F127Sq) :
    fConj (1, 0) = (1, 0) ∧
    fConj (0, 1) = (1, 126) ∧
    fConj (fNorm x) = fConj x ∧
    fConj (fConj x) = fNorm x ∧
    fConj (fAdd x y) = fAdd (fConj x) (fConj y) ∧
    fConj (fMul x y) = fMul (fConj x) (fConj y) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · simp only [fConj, fNorm, Prod.mk.injEq]
    exact ⟨by apply mod127_eq_of_zmod; simp [ZMod.natCast_mod], by simp⟩
  · simp only [fConj, fNorm, Prod.mk.injEq]
    constructor
    · apply mod127_eq_of_zmod
      simp only [Nat.cast_add, ZMod.natCast_mod, zmod127_sub_mod]; ring
    · apply mod127_eq_of_zmod
      simp only [zmod127_sub_mod, ZMod.natCast_mod]; ring
  · simp only [fConj, fAdd, Prod.mk.injEq]
    constructor
    · apply mod127_eq_of_zmod; simp [ZMod.natCast_mod]; ring
    · apply mod127_eq_of_zmod; simp [zmod127_sub_mod, ZMod.natCast_mod]; ring
  · simp only [fConj, fMul, Prod.mk.injEq]
    constructor
    · apply mod127_eq_of_zmod
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, zmod127_sub_mod]; ring
    · apply mod127_eq_of_zmod
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, zmod127_sub_mod]; ring

/-- Elements of `F_{127^2}[Y] / (Y^3 - c2 Y^2 + c1 Y - c0)` represented as triples
`(r0, r1, r2)` standing for `r0 + r1 Y + r2 Y^2`. -/
abbrev CubElem := F127Sq × F127Sq × F127Sq

def cubAdd (x y : CubElem) : CubElem :=
  (fAdd x.1 y.1, fAdd x.2.1 y.2.1, fAdd x.2.2 y.2.2)

def cubSub (x y : CubElem) : CubElem :=
  (fSub x.1 y.1, fSub x.2.1 y.2.1, fSub x.2.2 y.2.2)

/-- Multiply by `Y` modulo `Y^3 - c2 Y^2 + c1 Y - c0`:
`Y * (r0 + r1 Y + r2 Y^2) = r2 c0 + (r0 - r2 c1) Y + (r1 + r2 c2) Y^2`. -/
def cubMulY (c2 c1 c0 : F127Sq) (x : CubElem) : CubElem :=
  (fMul x.2.2 c0, fSub x.1 (fMul x.2.2 c1), fAdd x.2.1 (fMul x.2.2 c2))

def cubScale (s : F127Sq) (x : CubElem) : CubElem :=
  (fMul s x.1, fMul s x.2.1, fMul s x.2.2)

def cubMul (c2 c1 c0 : F127Sq) (x y : CubElem) : CubElem :=
  let y1 := cubMulY c2 c1 c0 y
  let y2 := cubMulY c2 c1 c0 y1
  cubAdd (cubScale x.1 y) (cubAdd (cubScale x.2.1 y1) (cubScale x.2.2 y2))

def cubPowGo (c2 c1 c0 : F127Sq) : Nat → CubElem → Nat → CubElem → CubElem
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then cubMul c2 c1 c0 acc b else acc
      cubPowGo c2 c1 c0 fuel (cubMul c2 c1 c0 b b) (e / 2) acc'

/-- Exponent-safe binary powering in `F_{127^2}[Y]/(P)` using fuel `Nat.log 2 exp + 1`. -/
def cubPow (c2 c1 c0 : F127Sq) (base : CubElem) (exp : Nat) : CubElem :=
  cubPowGo c2 c1 c0 (Nat.log 2 exp + 1) base exp ((1, 0), (0, 0), (0, 0))

/-- Evaluate a monic cubic `Y^3 - d2 Y^2 + d1 Y - d0` at `x` inside `F_{127^2}[Y]/(P)`. -/
def cubEvalMonicCubic (c2 c1 c0 d2 d1 d0 : F127Sq) (x : CubElem) : CubElem :=
  let x2 := cubMul c2 c1 c0 x x
  let x3 := cubMul c2 c1 c0 x2 x
  cubSub (cubAdd (cubSub x3 (cubScale d2 x2)) (cubScale d1 x)) (d0, (0, 0), (0, 0))

/-- Verification that the encoded generator `Y = (0, 1, 0)` annihilates its
defining Satake cubic `P_3(Y) = Y^3 - a Y^2 + 3(1-a) Y - 27` for both conjugates of `a`. -/
theorem cub_poly_annihilation :
    let Y : CubElem := ((0, 0), (1, 0), (0, 0))
    let zero : CubElem := ((0, 0), (0, 0), (0, 0))
    let checkP3 (a : F127Sq) : Bool :=
      let c1 := fScale 3 (fConj a)
      cubEvalMonicCubic a c1 (27, 0) a c1 (27, 0) Y == zero
    checkP3 (0, 1) = true ∧ checkP3 (1, 126) = true := by
  decide

/-- Check invertibility of `z` in `F_{127^2}[Y]/(P)` by computing the determinant
of the 3x3 multiplication-by-`z` matrix over `F_{127^2}`. -/
def cubDet (c2 c1 c0 : F127Sq) (z : CubElem) : F127Sq :=
  let col0 := z
  let col1 := cubMulY c2 c1 c0 z
  let col2 := cubMulY c2 c1 c0 col1
  let a00 := col0.1;   let a01 := col1.1;   let a02 := col2.1
  let a10 := col0.2.1; let a11 := col1.2.1; let a12 := col2.2.1
  let a20 := col0.2.2; let a21 := col1.2.2; let a22 := col2.2.2
  let m0 := fSub (fMul a11 a22) (fMul a12 a21)
  let m1 := fSub (fMul a10 a22) (fMul a12 a20)
  let m2 := fSub (fMul a10 a21) (fMul a11 a20)
  fAdd (fSub (fMul a00 m0) (fMul a01 m1)) (fMul a02 m2)

/-- `127` is inert in `Q(sqrt(-15))`: `(127 - 15)^63 % 127 = 126` (i.e. `(-15)^63 ≡ -1`),
and the root `a` of `X^2 - X + 4` satisfies `a^127 = 1 - a ≠ a`. -/
theorem inert_127_and_frobenius_conj :
    (127 - 15) ^ 63 % 127 = 126 ∧
    fPow (0, 1) 127 = (1, 126) ∧
    fPow (0, 1) 127 ≠ (0, 1) := by
  refine ⟨?_, by decide, by decide⟩
  rw [← modPow127_eq_pow]
  decide

/-- At `t = 2`, the normalized eigenvalue `Y / 2` in `F_{127}[Y]/(Y^2 - Y + 4)` has
exact multiplicative order `128`: `(Y/2)^64 = -1` and `(Y/2)^128 = 1`. -/
theorem frob2_order_128_mod127 :
    let inv2 : Nat := 64  -- 2 * 64 = 128 ≡ 1 (mod 127)
    let y2 : F127Sq := fScale inv2 (0, 1)
    (2 * inv2) % 127 = 1 ∧
    fPow y2 64 = (126, 0) ∧
    fPow y2 128 = (1, 0) := by
  decide

/-- At `t = 3`, for BOTH conjugates `a` and `1 - a` of `X^2 - X + 4`, the Satake cubic
`P_3(Y) = Y^3 - a Y^2 + 3(1-a) Y - 27` over `F_{127^2}` satisfies:
1. `gcd(P_3, Y^{126} - 1) = 1` (invertible multiplication matrix of `Y^{126} - 1`),
2. `gcd(P_3, Y^{127^2} - Y) = 1` (irreducibility over `F_{127^2}`),
3. `gcd(P_3(Y), P_3(3Y)) = 1` (decomposed genericity at `3`),
4. Normalized `y_3 = Y/3` has exact order `16003 = 13 * 1231`: `y_3^16003 = 1`,
   `y_3^1231 ≠ 1`, and `y_3^13 ≠ 1`. -/
theorem frob3_irreducible_generic_and_order_16003_mod127 :
    let inv3 : Nat := 85  -- 3 * 85 = 255 ≡ 1 (mod 127)
    let checkConj (a : F127Sq) : Bool :=
      let c2 := a
      let c1 := fScale 3 (fConj a)
      let c0 : F127Sq := (27, 0)
      let Y : CubElem := ((0, 0), (1, 0), (0, 0))
      let one : CubElem := ((1, 0), (0, 0), (0, 0))
      let y3 : CubElem := ((0, 0), (inv3, 0), (0, 0))
      let y126_sub_1 := cubSub (cubPow c2 c1 c0 Y 126) one
      let yq_sub_y := cubSub (cubPow c2 c1 c0 Y (127 * 127)) Y
      let p3_of_3Y := cubEvalMonicCubic c2 c1 c0 c2 c1 c0 (cubScale (3, 0) Y)
      (cubDet c2 c1 c0 y126_sub_1 != (0, 0)) &&
      (cubDet c2 c1 c0 yq_sub_y != (0, 0)) &&
      (cubDet c2 c1 c0 p3_of_3Y != (0, 0)) &&
      (cubPow c2 c1 c0 y3 16003 == one) &&
      (cubPow c2 c1 c0 y3 1231 != one) &&
      (cubPow c2 c1 c0 y3 13 != one)
    (3 * inv3) % 127 = 1 ∧
    13 * 1231 = 16003 ∧
    127 * 127 - 127 + 1 = 16003 ∧
    checkConj (0, 1) = true ∧
    checkConj (1, 126) = true := by
  decide

/-- Exact-value regression checks for `cubDet` on `0`, `1`, `Y`, and all three
gcd witnesses (`Y^126 - 1`, `Y^{127^2} - Y`, `P_3(3Y)`) for both conjugates of `a_3`,
guarding against degenerate or constant nonzero determinant implementations. -/
theorem cubDet_exact_values :
    let Y : CubElem := ((0, 0), (1, 0), (0, 0))
    let one : CubElem := ((1, 0), (0, 0), (0, 0))
    let zero : CubElem := ((0, 0), (0, 0), (0, 0))
    let checkExact (a d126 dq d3 : F127Sq) : Bool :=
      let c2 := a
      let c1 := fScale 3 (fConj a)
      let c0 : F127Sq := (27, 0)
      let y126_sub_1 := cubSub (cubPow c2 c1 c0 Y 126) one
      let yq_sub_y := cubSub (cubPow c2 c1 c0 Y (127 * 127)) Y
      let p3_of_3Y := cubEvalMonicCubic c2 c1 c0 c2 c1 c0 (cubScale (3, 0) Y)
      (cubDet c2 c1 c0 zero == (0, 0)) &&
      (cubDet c2 c1 c0 one == (1, 0)) &&
      (cubDet c2 c1 c0 Y == (27, 0)) &&
      (cubDet c2 c1 c0 y126_sub_1 == d126) &&
      (cubDet c2 c1 c0 yq_sub_y == dq) &&
      (cubDet c2 c1 c0 p3_of_3Y == d3)
    checkExact (0, 1) (42, 43) (112, 30) (125, 0) = true ∧
    checkExact (1, 126) (85, 84) (15, 97) (125, 0) = true := by
  decide

/-- At `t = 5`, with `a_5 = -3 a_3`, the normalized element `y_5 = Y/5` modulo
`P_5(Y) = Y^3 - a_5 Y^2 + 5 bar(a_5) Y - 125` has exact full order `16128 = 127^2 - 1`
(a maximally split unitary torus of type `(2,1)`) for both conjugates. -/
theorem frob5_order_16128_mod127 :
    let inv5 : Nat := 51  -- 5 * 51 = 255 ≡ 1 (mod 127)
    let checkConj (a3 : F127Sq) : Bool :=
      let a5 := fScale 124 a3  -- -3 ≡ 124 (mod 127)
      let c2 := a5
      let c1 := fScale 5 (fConj a5)
      let c0 : F127Sq := (125, 0)
      let one : CubElem := ((1, 0), (0, 0), (0, 0))
      let y5 : CubElem := ((0, 0), (inv5, 0), (0, 0))
      (cubPow c2 c1 c0 y5 16128 == one) &&
      (cubPow c2 c1 c0 y5 (16128 / 2) != one) &&
      (cubPow c2 c1 c0 y5 (16128 / 3) != one) &&
      (cubPow c2 c1 c0 y5 (16128 / 7) != one)
    (5 * inv5) % 127 = 1 ∧
    127 * 127 - 1 = 16128 ∧
    checkConj (0, 1) = true ∧
    checkConj (1, 126) = true := by
  decide

/-- Primality of `13`, `127`, and `1231`, and coprimality `gcd(3, 128) = 1`
(so `PSU_3(127) = SU_3(127) = PGU_3(127)`). -/
theorem level127_primes_and_center :
    Nat.Prime 13 ∧ Nat.Prime 127 ∧ Nat.Prime 1231 ∧ Nat.gcd 3 (127 + 1) = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide⟩

/-- A superset of all possible maximal subgroup orders of `PSU_3(p) = SU_3(p)`
for an odd prime `p` satisfying `gcd(3, p + 1) = 1` (specialized here to `p = 127`,
where Mitchell 1911, Bray-Holt-Roney-Dougal Tables 8.5-8.6, and Montanucci-Zini
Section 2 & Theorem 2.1 apply; no proper unitary subfield groups or central
factor `3` occur at `p = 127`). -/
def candidateOrders (p : ℕ) : List ℕ :=
  [p ^ 3 * (p ^ 2 - 1), p * (p + 1) ^ 2 * (p - 1), 6 * (p + 1) ^ 2, 3 * (p ^ 2 - p + 1),
   p * (p ^ 2 - 1), 216, 72, 168, 360, 720, 2520]

/-- No candidate maximal subgroup order at `p = 127` is divisible by both `128` and `16003`. -/
theorem exclude_orders_127 :
    ∀ n ∈ candidateOrders 127, ¬ (128 ∣ n ∧ 16003 ∣ n) := by
  decide

/-- Abstract finite-group surjectivity: any subgroup `H` of a finite group `G`
whose maximal proper subgroups all have orders in `candidateOrders 127` and which
contains elements of exact orders `128` and `16003` equals the whole group `G`. -/
theorem full_image_127 {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (classification : ∀ M : Subgroup G, IsCoatom M →
      Nat.card M ∈ candidateOrders 127)
    (x y : G) (hx : x ∈ H) (hy : y ∈ H)
    (ox : orderOf x = 128) (oy : orderOf y = 16003) : H = ⊤ := by
  rcases eq_top_or_exists_le_coatom H with h | ⟨M, hM, hle⟩
  · exact h
  · exfalso
    apply exclude_orders_127 _ (classification M hM)
    exact ⟨ox ▸ M.orderOf_dvd_natCard (hle hx), oy ▸ M.orderOf_dvd_natCard (hle hy)⟩

end Paper16
