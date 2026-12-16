import Mathlib.Tactic
import Paper15.ArithmeticCertificates

/-!
# Paper 15: Kernel-Checked Finite-Ring `p`-Adic Period & Cross-Conductor Certificates

Kernel-checked (`decide`, zero `native_decide`) finite-ring verifications in `(ℤ/p^N)[β]/(β³ - β - 1)`:
1. Cross-conductor isometry base valuations on `D = -23`:
   - `p = 3`: `β^{13} ≡ 7 + 3β (mod 9)` (`r_3 = 13`, `c_3 = v_3(β^{13} - 1) = 1`);
   - `p = 5`: `β^{24} ≡ 1 + 15β (mod 25)` (`r_5 = 24`, `c_5 = v_5(β^{24} - 1) = 1`).
2. Finite-ring powering identities for `D = -23, q = 59` and `D = -23, q = 107`:
   - Verifies Hensel square roots `Y² ≡ A(A - 4) (mod 3^8)`;
   - Computes `Z^{728 * 3^4}` in `(ℤ/3^8)[β, Y]/(Y² - D)` and certifies `pow.1 = 1` and
     `pow.2 = 728 * 3^4 * G_3(A) (mod 3^8)` (effective period precision `mod 3^4`);
   - Verifies supplied finite-ring products `Y * G_3(A) ≡ log_3(Z) (mod 3^8)`.
3. Explicit finite-ring `SL₃(𝒪_K)` cup-product pairing identity mod `3^4` on `D = -23, q = 107`,
   checking exact divisibility by `81` before quotienting and verifying the nonzero residue
   `(45, 18, 63) (mod 81)`.
4. Multi-prime `p = 5` powering identity on `D = -23, q = 107`: computes `Z^{624 * 5^3}` in
   `(ℤ/5^6)[β, Y]/(Y² - D)` and certifies `pow.1 = 1` and `pow.2 = 624 * 5^3 * G_5(A_{-7}) (mod 5^6)`
   (effective period precision `mod 5^3`).
-/

namespace Paper15

abbrev MTriple := Nat × Nat × Nat

/-- Reduction of `ℤ`-triple modulo `m`. -/
def toMod (a : CTriple) (m : Nat) : MTriple :=
  (((a.1 % (m : ℤ) + (m : ℤ)) % (m : ℤ)).toNat,
   ((a.2.1 % (m : ℤ) + (m : ℤ)) % (m : ℤ)).toNat,
   ((a.2.2 % (m : ℤ) + (m : ℤ)) % (m : ℤ)).toNat)

def mAdd (a b : MTriple) (m : Nat) : MTriple :=
  ((a.1 + b.1) % m, (a.2.1 + b.2.1) % m, (a.2.2 + b.2.2) % m)

def mSub (a b : MTriple) (m : Nat) : MTriple :=
  ((a.1 + m - b.1 % m) % m, (a.2.1 + m - b.2.1 % m) % m, (a.2.2 + m - b.2.2 % m) % m)

def mScale (s : Nat) (a : MTriple) (m : Nat) : MTriple :=
  ((s * a.1) % m, (s * a.2.1) % m, (s * a.2.2) % m)

/-- Multiplication in `(ℤ/m)[β] / (β³ - β - 1)`. -/
def mMul23 (a b : MTriple) (m : Nat) : MTriple :=
  let c0 := a.1 * b.1
  let c1 := a.1 * b.2.1 + a.2.1 * b.1
  let c2 := a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1
  let c3 := a.2.1 * b.2.2 + a.2.2 * b.2.1
  let c4 := a.2.2 * b.2.2
  ((c0 + c3) % m, (c1 + c3 + c4) % m, (c2 + c4) % m)

/-- Fail-closed structurally recursive powering in `(ℤ/m)[β]/(β³ - β - 1)`. -/
def mPow23OptAux : Nat → MTriple → Nat → Nat → Option MTriple
  | 0, _, e, m => if e == 0 then some (1 % m, 0, 0) else none
  | fuel + 1, base, e, m =>
    if e == 0 then some (1 % m, 0, 0)
    else
      match mPow23OptAux fuel base (e / 2) m with
      | none => none
      | some half =>
        let sq := mMul23 half half m
        some (if e % 2 == 1 then mMul23 sq base m else sq)

def mPow23Opt (base : MTriple) (e m : Nat) : Option MTriple :=
  if m == 0 then none else mPow23OptAux 20 base e m

/-- Multiplication in the quadratic algebra `R[Y]/(Y² - D)` over `R = (ℤ/m)[β]/(β³ - β - 1)`. -/
def qMul23 (u v : MTriple × MTriple) (D : MTriple) (m : Nat) : MTriple × MTriple :=
  let r0 := mAdd (mMul23 u.1 v.1 m) (mMul23 D (mMul23 u.2 v.2 m) m) m
  let r1 := mAdd (mMul23 u.1 v.2 m) (mMul23 u.2 v.1 m) m
  (r0, r1)

/-- Fail-closed structurally recursive powering in `R[Y]/(Y² - D)`. -/
def qPow23OptAux : Nat → (MTriple × MTriple) → Nat → MTriple → Nat → Option (MTriple × MTriple)
  | 0, _, e, _, m => if e == 0 then some ((1 % m, 0, 0), (0, 0, 0)) else none
  | fuel + 1, base, e, D, m =>
    if e == 0 then some ((1 % m, 0, 0), (0, 0, 0))
    else
      match qPow23OptAux fuel base (e / 2) D m with
      | none => none
      | some half =>
        let sq := qMul23 half half D m
        some (if e % 2 == 1 then qMul23 sq base D m else sq)

def qPow23Opt (base : MTriple × MTriple) (e : Nat) (D : MTriple) (m : Nat) : Option (MTriple × MTriple) :=
  if m == 0 then none else qPow23OptAux 20 base e D m

/-- **Certificate 10 (Cross-Exponent Local Isometry Base Valuations & Exact Orders on `D = -23`):**
    `β^{13} ≡ 7 + 3β (mod 9)` (exact order `r_3 = 13` in `(ℤ/3ℤ)[β]`, `c_3 = 1`) and
    `β^{24} ≡ 1 + 15β (mod 25)` (exact order `r_5 = 24` in the full finite algebra `(ℤ/5ℤ)[β]`,
    certified by the maximal proper-divisor exclusions `β^8 ≡ (2, 3, 2)` and `β^{12} ≡ (0, 4, 2)` mod 5, `c_5 = 1`). -/
theorem d23_beta13_and_beta24_isometry_bases :
    mPow23Opt (0, 1, 0) 13 9 = some (7, 3, 0) ∧
    mPow23Opt (0, 1, 0) 13 3 = some (1, 0, 0) ∧
    mPow23Opt (0, 1, 0) 1 3 ≠ some (1, 0, 0) ∧
    mPow23Opt (0, 1, 0) 24 25 = some (1, 15, 0) ∧
    mPow23Opt (0, 1, 0) 24 5 = some (1, 0, 0) ∧
    mPow23Opt (0, 1, 0) 8 5 = some (2, 3, 2) ∧
    mPow23Opt (0, 1, 0) 12 5 = some (0, 4, 2) ∧
    mPow23Opt (0, 1, 0) 1 5 ≠ some (1, 0, 0) := by
  decide

/-- **Certificate 11 (`p = 3` Finite-Ring Powering Identities on `D = -23, q ∈ {59, 107}`):**
    Ring modulus `3^8`, effective powering period precision `3^4`. -/
theorem d23_q59_and_q107_p3_period_certificates :
    let m8 : Nat := 6561 -- 3^8
    let inv2_8 : Nat := 3281 -- 2⁻¹ mod 3^8
    -- Case 1: D = -23, j = 1, q = 59
    let A59 : MTriple := (0, 1, 0)
    let D59 : MTriple := mMul23 A59 (mSub A59 (4, 0, 0) m8) m8
    let Y59 : MTriple := (5276, 5015, 1160)
    let G59 : MTriple := (1689, 3294, 5934)
    let Z59 : MTriple × MTriple := (mScale inv2_8 (mSub A59 (2, 0, 0) m8) m8, (inv2_8, 0, 0))
    let pow59 := qPow23Opt Z59 (728 * 81) D59 m8
    -- Case 2: D = -23, j = -7, q = 107
    let A107 : MTriple := toMod (cPowUnit (-7) (-1) 0) m8
    let D107 : MTriple := mMul23 A107 (mSub A107 (4, 0, 0) m8) m8
    let Y107 : MTriple := (2572, 4092, 3427)
    let G107 : MTriple := (4395, 5424, 1725)
    let Z107 : MTriple × MTriple := (mScale inv2_8 (mSub A107 (2, 0, 0) m8) m8, (inv2_8, 0, 0))
    let pow107 := qPow23Opt Z107 (728 * 81) D107 m8
    -- Assertions for q = 59 (ring mod 3^8, effective period precision mod 3^4):
    mMul23 Y59 Y59 m8 = D59 ∧
    mMul23 Y59 G59 m8 = (2178, 942, 2517) ∧
    pow59 = some ((1, 0, 0), mScale ((728 * 81) % m8) G59 m8) ∧
    -- Assertions for q = 107 (ring mod 3^8, effective period precision mod 3^4):
    mMul23 Y107 Y107 m8 = D107 ∧
    mMul23 Y107 G107 m8 = (5697, 2394, 4893) ∧
    pow107 = some ((1, 0, 0), mScale ((728 * 81) % m8) G107 m8) := by
  decide

/-- **Certificate 12 (Explicit Finite-Ring `SL₃(𝒪_K)` Cup-Product Pairing mod `3^4` on `D = -23, q = 107`):**
    Checks exact divisibility by `81` before quotienting and verifies
    `log_3(W_+) * log_3(ε) - log_3(ε) * log_3(W_-) ≡ log_3(ε) * Y * G_3(A_{-7}) ≡ (45, 18, 63) (mod 81)`. -/
theorem d23_q107_sl3_cup_product_mod81 :
    let m8 : Nat := 6561
    let m4 : Nat := 81
    let inv2_8 : Nat := 3281
    let inv26_m4 : Nat := 53
    let A : MTriple := toMod (cPowUnit (-7) (-1) 0) m8
    let Y : MTriple := (2572, 4092, 3427)
    let G : MTriple := (4395, 5424, 1725)
    let Wp : MTriple := mScale inv2_8 (mAdd A Y m8) m8
    let Wm : MTriple := mScale inv2_8 (mSub A Y m8) m8
    let eps : MTriple := (0, 1, 0)
    let log3_m4_opt (u : MTriple) : Option MTriple :=
      match mPow23Opt u (26 * 81) m8 with
      | none => none
      | some r =>
        let r0 := (r.1 + m8 - 1) % m8
        if r0 % 81 == 0 && r.2.1 % 81 == 0 && r.2.2 % 81 == 0 then
          some (mScale inv26_m4 (r0 / 81, r.2.1 / 81, r.2.2 / 81) m4)
        else
          none
    let YG8 := mMul23 Y G m8
    let YG4 : MTriple := (YG8.1 % m4, YG8.2.1 % m4, YG8.2.2 % m4)
    (26 * inv26_m4) % m4 = 1 ∧
    mMul23 Wp Wm m8 = A ∧
    (match log3_m4_opt Wp, log3_m4_opt Wm, log3_m4_opt eps with
     | some lWp, some lWm, some leps =>
       let cup := mSub (mMul23 lWp leps m4) (mMul23 leps lWm m4) m4
       let rhs := mMul23 leps YG4 m4
       (cup == rhs) && (cup == (45, 18, 63))
     | _, _, _ => false) = true := by
  decide

/-- **Certificate 13 (Multi-Prime `p = 5` Finite-Ring Powering Identity on `D = -23, q = 107`):**
    Ring modulus `5^6`, effective powering period precision `5^3`. -/
theorem d23_q107_p5_period_certificate :
    let m6 : Nat := 15625 -- 5^6
    let inv2_6 : Nat := 7813 -- 2⁻¹ mod 5^6
    let A : MTriple := toMod (cPowUnit (-7) (-1) 0) m6
    let D : MTriple := mMul23 A (mSub A (4, 0, 0) m6) m6
    let G5 : MTriple := (245, 450, 395)
    let Z : MTriple × MTriple := (mScale inv2_6 (mSub A (2, 0, 0) m6) m6, (inv2_6, 0, 0))
    ((qPow23Opt Z 624 D m6).bind (fun Z624 => qPow23Opt Z624 125 D m6)) =
      some ((1, 0, 0), mScale ((624 * 125) % m6) G5 m6) := by
  decide

end Paper15
