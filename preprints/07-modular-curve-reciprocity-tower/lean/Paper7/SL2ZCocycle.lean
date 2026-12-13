import Mathlib.Tactic

/-!
# Paper 07, Module 2a: Universal Polymorphic `SL_2(ℤ)` 1-Cocycle Engine

Proves from scratch (zero external presentation axioms, pure Lean 4 kernel):
  1. `SL2Z` group structure (`mul`, `inv`, `S`, `T`, `Dm1`, `iotaConj`), `SL2Z.Gen`, `wordMat`.
  2. Symmetric Euclidean division `divmodSymZ` (`divmodSymZ (-a) (-c) = (q, -r)`), deterministic
     factorization `factorSL2Z`, and pure-kernel fuelled evaluator `factorSL2ZFuel` + soundness.
  3. **UNIVERSAL POLYMORPHIC `SL_2(ℤ)` 1-COCYCLE THEOREM (`SL2ZCocycleData.evalMat_mul`):**
     For ANY abelian group `V` and ANY state type `σ` with right `S, T` actions and generator tables
     `valS, valT : σ → V` satisfying the finite `SL_2(ℤ)` generator identities (`S^2 = -I` vanishes,
     `valT` is `T`- and `S^2`-invariant, and `(ST)^3 = S^2`), the Euclidean evaluator satisfies
       `evalMat (M1 * M2) x = evalMat M1 x + evalMat M2 (matAct M1 x)`
     for ALL `M1, M2 ∈ SL_2(ℤ)` and ALL `x : σ`.
-/

namespace Paper7

/-! ## 1. `SL_2(ℤ)` Matrix Group & Generator Words -/

structure SL2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det_eq : a * d - b * c = 1
deriving DecidableEq

namespace SL2Z

@[ext] lemma ext {M1 M2 : SL2Z} (ha : M1.a = M2.a) (hb : M1.b = M2.b)
    (hc : M1.c = M2.c) (hd : M1.d = M2.d) : M1 = M2 := by
  cases M1; cases M2; cases ha; cases hb; cases hc; cases hd; rfl

def one : SL2Z := ⟨1, 0, 0, 1, by decide⟩

def mul (M1 M2 : SL2Z) : SL2Z :=
  ⟨M1.a * M2.a + M1.b * M2.c, M1.a * M2.b + M1.b * M2.d,
   M1.c * M2.a + M1.d * M2.c, M1.c * M2.b + M1.d * M2.d, by
    have h1 := M1.det_eq; have h2 := M2.det_eq
    linear_combination M2.a * M2.d * h1 - M2.b * M2.c * h1 + h2⟩

def inv (M : SL2Z) : SL2Z :=
  ⟨M.d, -M.b, -M.c, M.a, by have h := M.det_eq; linarith⟩

instance : One SL2Z := ⟨one⟩
instance : Mul SL2Z := ⟨mul⟩

lemma one_def : (1 : SL2Z) = one := rfl
lemma mul_def (M1 M2 : SL2Z) : M1 * M2 = mul M1 M2 := rfl

lemma mul_assoc' (A B C : SL2Z) : A * B * C = A * (B * C) := by
  ext <;> (simp only [mul_def, mul]; ring)
lemma one_mul' (A : SL2Z) : 1 * A = A := by
  ext <;> (simp only [mul_def, mul, one_def, one]; ring)
lemma mul_one' (A : SL2Z) : A * 1 = A := by
  ext <;> (simp only [mul_def, mul, one_def, one]; ring)
lemma mul_inv_self (A : SL2Z) : A * A.inv = 1 := by
  have h := A.det_eq
  ext <;> (simp only [mul_def, mul, inv, one_def, one]; linarith)
lemma inv_mul_self (A : SL2Z) : A.inv * A = 1 := by
  have h := A.det_eq
  ext <;> (simp only [mul_def, mul, inv, one_def, one]; linarith)

def S : SL2Z := ⟨0, -1, 1, 0, by decide⟩
def T (q : ℤ) : SL2Z := ⟨1, q, 0, 1, by ring⟩
def Dm1 : SL2Z := ⟨-1, 0, 0, -1, by decide⟩

/-- Complex-conjugation involution `ι * M * ι` where `ι = diag(-1, 1)`. -/
def iotaConj (M : SL2Z) : SL2Z :=
  ⟨M.a, -M.b, -M.c, M.d, by have h := M.det_eq; linarith⟩

lemma S_mul_S : S * S = Dm1 := by decide
lemma Dm1_mul_Dm1 : Dm1 * Dm1 = 1 := by decide
lemma Dm1_mul_comm (M : SL2Z) : Dm1 * M = M * Dm1 := by
  ext <;> (simp only [mul_def, mul, Dm1]; ring)
lemma T_zero : T 0 = 1 := by ext <;> simp [T, one_def, one]
lemma T_mul (p q : ℤ) : T p * T q = T (p + q) := by
  ext <;> (simp only [mul_def, mul, T]; ring)

inductive Gen where
  | S : Gen
  | T : ℤ → Gen
deriving DecidableEq

def genMat : Gen → SL2Z
  | .S => S
  | .T q => T q

def wordMat : List Gen → SL2Z
  | [] => 1
  | g :: gs => genMat g * wordMat gs

lemma wordMat_append (w1 w2 : List Gen) : wordMat (w1 ++ w2) = wordMat w1 * wordMat w2 := by
  induction w1 with
  | nil => simp [wordMat, one_mul']
  | cons g gs ih => simp only [List.cons_append, wordMat, ih, mul_assoc']

end SL2Z

/-! ## 2. Symmetric Euclidean Division & Deterministic `factorSL2Z` -/

/-- Nearest-integer division for positive divisor `c > 0`: `q = (2a + c) / (2c)`, `r = a - q*c`. -/
def divmodPosZ (a c : ℤ) : ℤ × ℤ :=
  let q := (2 * a + c) / (2 * c)
  (q, a - q * c)

/-- Sign-symmetric nearest-integer division: satisfies `divmodSymZ (-a) (-c) = (q, -r)` identically! -/
def divmodSymZ (a c : ℤ) : ℤ × ℤ :=
  if 0 ≤ c then divmodPosZ a c
  else
    let p := divmodPosZ (-a) (-c)
    (p.1, -p.2)

lemma divmodSymZ_spec (a c : ℤ) : (divmodSymZ a c).1 * c + (divmodSymZ a c).2 = a := by
  unfold divmodSymZ divmodPosZ
  split_ifs <;> ring

lemma divmodSymZ_neg_neg (a c : ℤ) (hc : c ≠ 0) :
    divmodSymZ (-a) (-c) = ((divmodSymZ a c).1, -(divmodSymZ a c).2) := by
  unfold divmodSymZ
  split_ifs with h1 h2
  · omega
  · simp only [divmodPosZ, neg_neg]
  · simp only [divmodPosZ, neg_neg]
  · omega

lemma divmodSymZ_add_mul (a c k : ℤ) (hc : c ≠ 0) :
    divmodSymZ (a + k * c) c = ((divmodSymZ a c).1 + k, (divmodSymZ a c).2) := by
  have hpos : ∀ (x y : ℤ), 0 < y →
      divmodPosZ (x + k * y) y = ((divmodPosZ x y).1 + k, (divmodPosZ x y).2) := by
    intro x y hy
    unfold divmodPosZ
    have hq : (2 * (x + k * y) + y) / (2 * y) = (2 * x + y) / (2 * y) + k := by
      have h1 : 2 * (x + k * y) + y = (2 * x + y) + k * (2 * y) := by ring
      rw [h1, Int.add_mul_ediv_right _ _ (by omega)]
    ext
    · exact hq
    · rw [hq]; ring
  unfold divmodSymZ
  split_ifs with h1
  · exact hpos a c (by omega)
  · have h := hpos (-a) (-c) (by omega)
    have heq : -(a + k * c) = -a + k * (-c) := by ring
    rw [heq, h]

lemma divmodSymZ_rem_bound (a c : ℤ) (hc : c ≠ 0) :
    2 * |(divmodSymZ a c).2| ≤ |c| := by
  have hpos : ∀ (x y : ℤ), 0 < y → 2 * |(divmodPosZ x y).2| ≤ y := by
    intro x y hy
    unfold divmodPosZ
    have h2y : 0 < 2 * y := by omega
    have hmod := Int.emod_add_mul_ediv (2 * x + y) (2 * y)
    have hlo := Int.emod_nonneg (2 * x + y) (by omega : 2 * y ≠ 0)
    have hhi := Int.emod_lt_of_pos (2 * x + y) h2y
    have hr : 2 * (x - (2 * x + y) / (2 * y) * y) = (2 * x + y) % (2 * y) - y := by linarith
    rcases abs_choice (x - (2 * x + y) / (2 * y) * y) with h | h <;> linarith
  unfold divmodSymZ
  split_ifs with h1
  · have hy : 0 < c := by omega
    rw [abs_of_pos hy]; exact hpos a c hy
  · have hy : 0 < -c := by omega
    rw [abs_neg, abs_of_neg (by omega : c < 0)]; exact hpos (-a) (-c) hy

lemma divmodSymZ_rem_natAbs_lt (a c : ℤ) (hc : c ≠ 0) :
    (divmodSymZ a c).2.natAbs < c.natAbs := by
  have hb := divmodSymZ_rem_bound a c hc
  have h1 : ((divmodSymZ a c).2.natAbs : ℤ) = |(divmodSymZ a c).2| := Int.natCast_natAbs _
  have h2 : (c.natAbs : ℤ) = |c| := Int.natCast_natAbs _
  have hc0 : 0 < |c| := abs_pos.mpr hc
  omega

def stepMatZ (M : SL2Z) : ℤ × SL2Z :=
  let qr := divmodSymZ M.a M.c
  let q := qr.1
  let r := qr.2
  let M' : SL2Z := ⟨M.c, M.d, -r, -(M.b - q * M.d), by
    have hd := M.det_eq
    have hs := divmodSymZ_spec M.a M.c
    linear_combination hd + M.d * hs⟩
  (q, M')

lemma stepMatZ_eq (M : SL2Z) : SL2Z.T (stepMatZ M).1 * SL2Z.S * (stepMatZ M).2 = M := by
  have hs := divmodSymZ_spec M.a M.c
  ext <;> (simp only [SL2Z.mul_def, SL2Z.mul, stepMatZ, SL2Z.T, SL2Z.S]; linarith)

lemma stepMatZ_norm_lt (M : SL2Z) (hc : M.c ≠ 0) :
    (stepMatZ M).2.c.natAbs < M.c.natAbs := by
  dsimp only [stepMatZ]; rw [Int.natAbs_neg]; exact divmodSymZ_rem_natAbs_lt M.a M.c hc

def factorSL2Z (M : SL2Z) : List SL2Z.Gen :=
  if hc : M.c = 0 then
    if M.a = 1 then [.T M.b] else [.S, .S, .T (-M.b)]
  else
    .T (stepMatZ M).1 :: .S :: factorSL2Z (stepMatZ M).2
termination_by M.c.natAbs
decreasing_by exact stepMatZ_norm_lt M hc

lemma wordMat_factorSL2Z (M : SL2Z) : SL2Z.wordMat (factorSL2Z M) = M := by
  rw [factorSL2Z.eq_def M]
  split_ifs with hc ha
  · have hd : M.d = 1 := by have := M.det_eq; rw [hc, ha] at this; linarith
    ext <;> simp [SL2Z.wordMat, SL2Z.genMat, SL2Z.T, SL2Z.mul_one', hc, ha, hd]
  · have ha' : M.a = -1 ∧ M.d = -1 := by
      have hdet := M.det_eq; rw [hc, mul_zero, sub_zero] at hdet
      have h1 : M.a = 1 ∨ M.a = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
      rcases h1 with h1 | h1
      · exact absurd h1 ha
      · exact ⟨h1, by nlinarith⟩
    ext <;> simp [SL2Z.wordMat, SL2Z.genMat, SL2Z.S, SL2Z.T, SL2Z.mul_def, SL2Z.mul, SL2Z.one_def, SL2Z.one, hc, ha'.1, ha'.2]
  · simp only [SL2Z.wordMat, SL2Z.genMat]
    rw [wordMat_factorSL2Z (stepMatZ M).2, ← SL2Z.mul_assoc', stepMatZ_eq M]
termination_by M.c.natAbs
decreasing_by exact stepMatZ_norm_lt M hc

/-- Structural-recursion fuelled Euclidean word on `(a, b, c, d)` (reducible inside pure kernel `decide`). -/
def factorSL2ZFuel : Nat → ℤ → ℤ → ℤ → ℤ → Option (List SL2Z.Gen)
  | 0, _, _, _, _ => none
  | fuel + 1, a, b, c, d =>
    if c = 0 then
      some (if a = 1 then [.T b] else [.S, .S, .T (-b)])
    else
      let qr := divmodSymZ a c
      (factorSL2ZFuel fuel c d (-qr.2) (-(b - qr.1 * d))).map (fun w => .T qr.1 :: .S :: w)

lemma factorSL2ZFuel_sound (fuel : Nat) (M : SL2Z) (w : List SL2Z.Gen)
    (h : factorSL2ZFuel fuel M.a M.b M.c M.d = some w) : factorSL2Z M = w := by
  induction fuel generalizing M w with
  | zero => simp [factorSL2ZFuel] at h
  | succ k ih =>
    rw [factorSL2Z.eq_def M]
    unfold factorSL2ZFuel at h
    by_cases hc : M.c = 0
    · rw [dite_eq_left hc]
      simp only [hc, ↓reduceIte, Option.some.injEq] at h
      exact h
    · rw [dite_eq_right hc]
      simp only [hc, ↓reduceIte] at h
      cases hsub : factorSL2ZFuel k M.c M.d (-(divmodSymZ M.a M.c).2)
          (-(M.b - (divmodSymZ M.a M.c).1 * M.d)) with
      | none => simp only [hsub, Option.map_none, reduceCtorEq] at h
      | some w' =>
        simp only [hsub, Option.map_some, Option.some.injEq] at h
        have hstep1 : (stepMatZ M).1 = (divmodSymZ M.a M.c).1 := rfl
        have hstep2 : factorSL2Z (stepMatZ M).2 = w' :=
          ih (stepMatZ M).2 w' (by simpa [stepMatZ] using hsub)
        rw [hstep1, hstep2, h]

/-! ## 3. Polymorphic `SL_2(ℤ)` 1-Cocycle Structure & Universal Cocycle Theorem -/

structure SL2ZCocycleData (σ : Type) (V : Type) [AddCommGroup V] where
  actS : σ → σ
  actT : ℤ → σ → σ
  valS : σ → V
  valT : σ → V
  actT_zero : ∀ x, actT 0 x = x
  actT_add : ∀ p q x, actT (p + q) x = actT q (actT p x)
  actS_S_S_S : ∀ x, actS (actS (actS (actS x))) = x
  actS_S_T : ∀ q x, actT q (actS (actS x)) = actS (actS (actT q x))
  actST3 : ∀ x, actT 1 (actS (actT 1 (actS (actT 1 (actS x))))) = actS (actS x)
  valS_S : ∀ x, valS (actS x) = -valS x
  valT_S2 : ∀ x, valT (actS (actS x)) = valT x
  valT_T : ∀ q x, valT (actT q x) = valT x
  rel_ST3 : ∀ x,
    valS x + valT (actS x) + valS (actT 1 (actS x)) +
    valT (actS (actT 1 (actS x))) + valS (actT 1 (actS (actT 1 (actS x)))) +
    valT (actS (actT 1 (actS (actT 1 (actS x))))) = 0

namespace SL2ZCocycleData

variable {σ V : Type} [AddCommGroup V] (D : SL2ZCocycleData σ V)

def stepAct : SL2Z.Gen → σ → σ
  | .S, x => D.actS x
  | .T q, x => D.actT q x

def stepVal : SL2Z.Gen → σ → V
  | .S, x => D.valS x
  | .T q, x => q • D.valT x

def wordAct (D : SL2ZCocycleData σ V) : List SL2Z.Gen → σ → σ
  | [], x => x
  | g :: gs, x => wordAct D gs (D.stepAct g x)

def evalWord (D : SL2ZCocycleData σ V) : List SL2Z.Gen → σ → V
  | [], _ => 0
  | g :: gs, x => D.stepVal g x + evalWord D gs (D.stepAct g x)

def matAct (M : SL2Z) (x : σ) : σ := D.wordAct (factorSL2Z M) x
def evalMat (M : SL2Z) (x : σ) : V := D.evalWord (factorSL2Z M) x

lemma wordAct_append (w1 w2 : List SL2Z.Gen) (x : σ) :
    D.wordAct (w1 ++ w2) x = D.wordAct w2 (D.wordAct w1 x) := by
  induction w1 generalizing x with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, wordAct, ih]

lemma evalWord_append (w1 w2 : List SL2Z.Gen) (x : σ) :
    D.evalWord (w1 ++ w2) x = D.evalWord w1 x + D.evalWord w2 (D.wordAct w1 x) := by
  induction w1 generalizing x with
  | nil => simp [evalWord, wordAct]
  | cons g gs ih => simp only [List.cons_append, evalWord, wordAct, ih, add_assoc]

def WordEquiv (w1 w2 : List SL2Z.Gen) : Prop :=
  ∀ x : σ, D.wordAct w1 x = D.wordAct w2 x ∧ D.evalWord w1 x = D.evalWord w2 x

lemma weq_refl (w : List SL2Z.Gen) : D.WordEquiv w w := fun _ => ⟨rfl, rfl⟩
lemma weq_symm {w1 w2} (h : D.WordEquiv w1 w2) : D.WordEquiv w2 w1 :=
  fun x => ⟨(h x).1.symm, (h x).2.symm⟩
lemma weq_trans {w1 w2 w3} (h1 : D.WordEquiv w1 w2) (h2 : D.WordEquiv w2 w3) : D.WordEquiv w1 w3 :=
  fun x => ⟨(h1 x).1.trans (h2 x).1, (h1 x).2.trans (h2 x).2⟩
lemma weq_append_left (w : List SL2Z.Gen) {w1 w2} (h : D.WordEquiv w1 w2) :
    D.WordEquiv (w ++ w1) (w ++ w2) := fun x => by
  simp only [wordAct_append, evalWord_append, (h _).1, (h _).2, and_self]
lemma weq_append_right {w1 w2} (h : D.WordEquiv w1 w2) (w : List SL2Z.Gen) :
    D.WordEquiv (w1 ++ w) (w2 ++ w) := fun x => by
  simp only [wordAct_append, evalWord_append, (h x).1, (h x).2, and_self]
lemma weq_cons (g : SL2Z.Gen) {w1 w2} (h : D.WordEquiv w1 w2) :
    D.WordEquiv (g :: w1) (g :: w2) := D.weq_append_left [g] h

lemma weq_T_zero : D.WordEquiv [.T 0] [] := fun x => by
  simp [wordAct, evalWord, stepAct, stepVal, D.actT_zero]

lemma weq_T_add (p q : ℤ) : D.WordEquiv [.T p, .T q] [.T (p + q)] := fun x => by
  simp only [wordAct, evalWord, stepAct, stepVal, add_zero, D.actT_add, D.valT_T, add_zsmul, and_self]

lemma weq_S4 : D.WordEquiv [.S, .S, .S, .S] [] := fun x => by
  refine ⟨D.actS_S_S_S x, ?_⟩
  simp only [evalWord, stepVal, stepAct, add_zero, D.valS_S]
  abel

lemma weq_S2_T (q : ℤ) : D.WordEquiv [.S, .S, .T q] [.T q, .S, .S] := fun x => by
  refine ⟨D.actS_S_T q x, ?_⟩
  simp only [evalWord, stepVal, stepAct, add_zero, D.valS_S, D.valT_S2, D.valT_T]
  abel

lemma weq_ST1_cube : D.WordEquiv [.S, .T 1, .S, .T 1, .S, .T 1] [.S, .S] := fun x => by
  refine ⟨D.actST3 x, ?_⟩
  have h := D.rel_ST3 x
  simp only [evalWord, stepVal, stepAct, one_zsmul, add_zero, D.valS_S]
  calc D.valS x + (D.valT (D.actS x) + (D.valS (D.actT 1 (D.actS x)) +
        (D.valT (D.actS (D.actT 1 (D.actS x))) + (D.valS (D.actT 1 (D.actS (D.actT 1 (D.actS x)))) +
          D.valT (D.actS (D.actT 1 (D.actS (D.actT 1 (D.actS x)))))))))
      = D.valS x + D.valT (D.actS x) + D.valS (D.actT 1 (D.actS x)) +
        D.valT (D.actS (D.actT 1 (D.actS x))) + D.valS (D.actT 1 (D.actS (D.actT 1 (D.actS x)))) +
        D.valT (D.actS (D.actT 1 (D.actS (D.actT 1 (D.actS x))))) := by abel
    _ = 0 := h
    _ = D.valS x + -D.valS x := by abel

/-- `S * T(1) * S = T(-1) * S * T(-1)` in `WordEquiv`. -/
lemma weq_S_T1_S : D.WordEquiv [.S, .T 1, .S] [.T (-1), .S, .T (-1)] := by
  have h1 : D.WordEquiv ([.T (-1), .S, .S, .S] ++ [.S, .T 1, .S, .T 1, .S, .T 1] ++ [.T (-1)])
                        ([.T (-1), .S, .S, .S] ++ [.S, .S] ++ [.T (-1)]) :=
    D.weq_append_right (D.weq_append_left _ D.weq_ST1_cube) _
  have hL : D.WordEquiv ([.T (-1), .S, .S, .S] ++ [.S, .T 1, .S, .T 1, .S, .T 1] ++ [.T (-1)])
                        [.S, .T 1, .S] := by
    refine D.weq_trans (D.weq_append_left [.T (-1)] (D.weq_append_right D.weq_S4 [.T 1, .S, .T 1, .S, .T 1, .T (-1)])) ?_
    refine D.weq_trans (D.weq_append_right (D.weq_T_add (-1) 1) [.S, .T 1, .S, .T 1, .T (-1)]) ?_
    refine D.weq_trans (D.weq_append_right D.weq_T_zero [.S, .T 1, .S, .T 1, .T (-1)]) ?_
    refine D.weq_trans (D.weq_append_left [.S, .T 1, .S] (D.weq_T_add 1 (-1))) ?_
    simpa using D.weq_append_left [.S, .T 1, .S] D.weq_T_zero
  have hR : D.WordEquiv ([.T (-1), .S, .S, .S] ++ [.S, .S] ++ [.T (-1)])
                        [.T (-1), .S, .T (-1)] := by
    have h4 : D.WordEquiv ([.T (-1)] ++ [.S, .S, .S, .S] ++ [.S, .T (-1)]) ([.T (-1)] ++ [] ++ [.S, .T (-1)]) :=
      D.weq_append_right (D.weq_append_left [.T (-1)] D.weq_S4) [.S, .T (-1)]
    simpa using h4
  exact D.weq_trans (D.weq_symm hL) (D.weq_trans h1 hR)

/-- `S * T(-1) * S = T(1) * S * T(1) * S^2` in `WordEquiv`. -/
lemma weq_S_Tm1_S : D.WordEquiv [.S, .T (-1), .S] [.T 1, .S, .T 1, .S, .S] := by
  -- Multiply `[.S, .T (-1), .S]` on right by `[.S, .T 1, .S]` (= `[.T (-1), .S, .T (-1)]`):
  have hinv : D.WordEquiv [.S, .T (-1), .S, .S, .T 1, .S] [] := by
    refine D.weq_trans (D.weq_append_left [.S] (D.weq_append_right (D.weq_symm (D.weq_S2_T (-1))) [.T 1, .S])) ?_
    refine D.weq_trans (D.weq_append_left [.S, .S, .S] (D.weq_append_right (D.weq_T_add (-1) 1) [.S])) ?_
    refine D.weq_trans (D.weq_append_left [.S, .S, .S] (D.weq_append_right D.weq_T_zero [.S])) ?_
    exact D.weq_S4
  have h1 : D.WordEquiv ([.S, .T (-1), .S] ++ [.T (-1), .S, .T (-1)] ++ [.T 1, .S, .T 1, .S, .S])
                        ([.S, .T (-1), .S] ++ [.S, .T 1, .S] ++ [.T 1, .S, .T 1, .S, .S]) :=
    D.weq_append_right (D.weq_append_left [.S, .T (-1), .S] (D.weq_symm D.weq_S_T1_S)) _
  have hR : D.WordEquiv ([.S, .T (-1), .S] ++ [.S, .T 1, .S] ++ [.T 1, .S, .T 1, .S, .S])
                        [.T 1, .S, .T 1, .S, .S] := by
    simpa using D.weq_append_right hinv [.T 1, .S, .T 1, .S, .S]
  have hL : D.WordEquiv ([.S, .T (-1), .S] ++ [.T (-1), .S, .T (-1)] ++ [.T 1, .S, .T 1, .S, .S])
                        [.S, .T (-1), .S] := by
    have hmid : D.WordEquiv ([.T (-1), .S, .T (-1)] ++ [.T 1, .S, .T 1, .S, .S]) [] := by
      refine D.weq_trans (D.weq_append_left [.T (-1), .S] (D.weq_append_right (D.weq_T_add (-1) 1) [.S, .T 1, .S, .S])) ?_
      refine D.weq_trans (D.weq_append_left [.T (-1), .S] (D.weq_append_right D.weq_T_zero [.S, .T 1, .S, .S])) ?_
      refine D.weq_trans (D.weq_append_left [.T (-1)] (D.weq_append_right (D.weq_S2_T 1) [.S, .S])) ?_
      refine D.weq_trans (D.weq_append_right (D.weq_T_add (-1) 1) [.S, .S, .S, .S]) ?_
      refine D.weq_trans (D.weq_append_right D.weq_T_zero [.S, .S, .S, .S]) ?_
      exact D.weq_S4
    simpa using D.weq_append_left [.S, .T (-1), .S] hmid
  exact D.weq_trans (D.weq_symm hL) (D.weq_trans h1 hR)

/-- Exact left `T(q)` multiplication law on `factorSL2Z`. -/
lemma factorSL2Z_T_mul (q : ℤ) (M : SL2Z) :
    D.WordEquiv (factorSL2Z (SL2Z.T q * M)) (.T q :: factorSL2Z M) := by
  rw [factorSL2Z.eq_def (SL2Z.T q * M), factorSL2Z.eq_def M]
  have hTc : (SL2Z.T q * M).c = M.c := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.T]
  by_cases hc : M.c = 0
  · have hc' : (SL2Z.T q * M).c = 0 := by rw [hTc, hc]
    rw [dite_eq_left hc', dite_eq_left hc]
    have hTa : (SL2Z.T q * M).a = M.a := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.T, hc]
    have hTb : (SL2Z.T q * M).b = M.b + q * M.d := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.T]
    by_cases ha : M.a = 1
    · have ha' : (SL2Z.T q * M).a = 1 := by rw [hTa, ha]
      have hd : M.d = 1 := by have := M.det_eq; rw [hc, ha] at this; linarith
      rw [ite_eq_left ha', ite_eq_left ha, hTb, hd, mul_one, add_comm]
      exact D.weq_symm (D.weq_T_add q M.b)
    · have ha' : (SL2Z.T q * M).a ≠ 1 := by rw [hTa]; exact ha
      have hd : M.d = -1 := by
        have hdet := M.det_eq; rw [hc, mul_zero, sub_zero] at hdet
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h1 | h1
        · exact absurd h1 ha
        · nlinarith
      rw [ite_eq_right ha', ite_eq_right ha, hTb, hd]
      have hcomm := D.weq_append_right (D.weq_S2_T q) [.T (-M.b)]
      have hadd := D.weq_append_left [.S, .S] (D.weq_T_add q (-M.b))
      have heq : -(M.b + q * -1) = q + -M.b := by ring
      rw [heq]
      exact D.weq_trans (D.weq_symm hadd) hcomm
  · have hc' : (SL2Z.T q * M).c ≠ 0 := by rw [hTc]; exact hc
    rw [dite_eq_right hc', dite_eq_right hc]
    have hTa : (SL2Z.T q * M).a = M.a + q * M.c := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.T]
    have hdm : divmodSymZ (SL2Z.T q * M).a (SL2Z.T q * M).c =
        ((divmodSymZ M.a M.c).1 + q, (divmodSymZ M.a M.c).2) := by
      rw [hTa, hTc]; exact divmodSymZ_add_mul M.a M.c q hc
    have hM'eq : (stepMatZ (SL2Z.T q * M)).2 = (stepMatZ M).2 := by
      apply SL2Z.ext
      · simp [stepMatZ, hTc]
      · simp [stepMatZ, SL2Z.mul_def, SL2Z.mul, SL2Z.T]
      · dsimp only [stepMatZ]; rw [hdm]
      · dsimp only [stepMatZ]; rw [hdm]; simp only [SL2Z.mul_def, SL2Z.mul, SL2Z.T]; ring
    have hqeq : (stepMatZ (SL2Z.T q * M)).1 = q + (stepMatZ M).1 := by
      dsimp only [stepMatZ]; rw [hdm]; ring
    rw [hqeq, hM'eq]
    exact D.weq_symm (D.weq_append_right (D.weq_T_add q (stepMatZ M).1) (.S :: factorSL2Z (stepMatZ M).2))

/-- Exact left `Dm1 = -I` multiplication law on `factorSL2Z`. -/
lemma factorSL2Z_Dm1_mul (D : SL2ZCocycleData σ V) (M : SL2Z) :
    D.WordEquiv (factorSL2Z (SL2Z.Dm1 * M)) (.S :: .S :: factorSL2Z M) := by
  rw [factorSL2Z.eq_def (SL2Z.Dm1 * M), factorSL2Z.eq_def M]
  have hDc : (SL2Z.Dm1 * M).c = -M.c := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.Dm1]
  have hDa : (SL2Z.Dm1 * M).a = -M.a := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.Dm1]
  have hDb : (SL2Z.Dm1 * M).b = -M.b := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.Dm1]
  by_cases hc : M.c = 0
  · have hc' : (SL2Z.Dm1 * M).c = 0 := by rw [hDc, hc]; rfl
    rw [dite_eq_left hc', dite_eq_left hc]
    by_cases ha : M.a = 1
    · have ha' : (SL2Z.Dm1 * M).a ≠ 1 := by rw [hDa, ha]; decide
      rw [ite_eq_right ha', ite_eq_left ha, hDb, neg_neg]
      exact D.weq_refl _
    · have ha_neg : M.a = -1 := by
        have hdet := M.det_eq; rw [hc, mul_zero, sub_zero] at hdet
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h1 | h1
        · exact absurd h1 ha
        · exact h1
      have ha' : (SL2Z.Dm1 * M).a = 1 := by rw [hDa, ha_neg]; decide
      rw [ite_eq_left ha', ite_eq_right ha, hDb]
      exact D.weq_symm (D.weq_append_right D.weq_S4 [.T (-M.b)])
  · have hc' : (SL2Z.Dm1 * M).c ≠ 0 := by rw [hDc]; omega
    rw [dite_eq_right hc', dite_eq_right hc]
    have hdm : divmodSymZ (SL2Z.Dm1 * M).a (SL2Z.Dm1 * M).c =
        ((divmodSymZ M.a M.c).1, -(divmodSymZ M.a M.c).2) := by
      rw [hDa, hDc]; exact divmodSymZ_neg_neg M.a M.c hc
    have hM'eq : (stepMatZ (SL2Z.Dm1 * M)).2 = SL2Z.Dm1 * (stepMatZ M).2 := by
      apply SL2Z.ext
      · simp [stepMatZ, SL2Z.mul_def, SL2Z.mul, SL2Z.Dm1]
      · simp [stepMatZ, SL2Z.mul_def, SL2Z.mul, SL2Z.Dm1]
      · dsimp only [stepMatZ]; rw [hdm]; simp [SL2Z.mul_def, SL2Z.mul, SL2Z.Dm1]
      · dsimp only [stepMatZ]; rw [hdm]; simp only [SL2Z.mul_def, SL2Z.mul, SL2Z.Dm1]; ring
    have hqeq : (stepMatZ (SL2Z.Dm1 * M)).1 = (stepMatZ M).1 := by
      dsimp only [stepMatZ]; rw [hdm]
    rw [hqeq, hM'eq]
    have ih := factorSL2Z_Dm1_mul D (stepMatZ M).2
    have h1 := D.weq_append_left [.T (stepMatZ M).1, .S] ih
    have h2 : D.WordEquiv ([.T (stepMatZ M).1, .S, .S, .S] ++ factorSL2Z (stepMatZ M).2)
                          ([.S, .S, .T (stepMatZ M).1, .S] ++ factorSL2Z (stepMatZ M).2) :=
      D.weq_append_right (D.weq_append_right (D.weq_symm (D.weq_S2_T _)) [.S]) _
    exact D.weq_trans h1 h2
termination_by M.c.natAbs
decreasing_by exact stepMatZ_norm_lt M hc

/-- Exact left `S` multiplication law on `factorSL2Z` (simultaneous strong induction on `|a| + |c|`). -/
lemma factorSL2Z_S_mul :
    ∀ n : ℕ, ∀ M : SL2Z, M.a.natAbs + M.c.natAbs ≤ n →
      D.WordEquiv (factorSL2Z (SL2Z.S * M)) (.S :: factorSL2Z M) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hle
    -- First handle |M.c| ≤ |M.a| directly; then |M.a| < |M.c| follows in 3 lines by symmetry!
    have handle_ge : ∀ (X : SL2Z), X.a.natAbs + X.c.natAbs ≤ n → X.c.natAbs ≤ X.a.natAbs →
        D.WordEquiv (factorSL2Z (SL2Z.S * X)) (.S :: factorSL2Z X) := by
      intro X hXle hca
      by_cases hXc : X.c = 0
      · -- X = ±T(b), S*X = [[0, ∓1], [±1, ±b]]!
        rw [factorSL2Z.eq_def (SL2Z.S * X), factorSL2Z.eq_def X]
        have hXa_ne : X.a ≠ 0 := by intro h0; have := X.det_eq; rw [h0, hXc] at this; omega
        have hSXc : (SL2Z.S * X).c = X.a := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.S]
        have hSXc_ne : (SL2Z.S * X).c ≠ 0 := by rw [hSXc]; exact hXa_ne
        rw [dite_eq_right hSXc_ne, dite_eq_left hXc]
        have hSXa : (SL2Z.S * X).a = 0 := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.S, hXc]
        have hdm0 : divmodSymZ 0 X.a = (0, 0) := by
          unfold divmodSymZ divmodPosZ
          split_ifs with h1
          · have hd : X.a / (2 * X.a) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
            ext <;> simp only [mul_zero, zero_add, hd, zero_mul, sub_zero]
          · have hd : (-X.a) / (2 * -X.a) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
            ext <;> simp only [neg_zero, mul_zero, zero_add, hd, zero_mul, sub_zero]
        have hdm : divmodSymZ (SL2Z.S * X).a (SL2Z.S * X).c = (0, 0) := by rw [hSXa, hSXc]; exact hdm0
        have hM' : (stepMatZ (SL2Z.S * X)).2 = X := by
          apply SL2Z.ext
          · simp [stepMatZ, hSXc]
          · simp [stepMatZ, SL2Z.mul_def, SL2Z.mul, SL2Z.S]
          · dsimp only [stepMatZ]; rw [hdm]; simp [hXc]
          · dsimp only [stepMatZ]; rw [hdm]; simp [SL2Z.mul_def, SL2Z.mul, SL2Z.S]
        have hqeq : (stepMatZ (SL2Z.S * X)).1 = 0 := by dsimp only [stepMatZ]; rw [hdm]
        rw [hqeq, hM', factorSL2Z.eq_def X, dite_eq_left hXc]
        exact D.weq_append_right D.weq_T_zero _
      · -- 0 < |X.c| ≤ |X.a|! Evaluate q := (divmodSymZ (-X.c) X.a).1 ∈ {-1, 0, 1}!
        have hXa_ne : X.a ≠ 0 := by intro h0; rw [h0] at hca; simp at hca; exact hXc hca
        have hSXc : (SL2Z.S * X).c = X.a := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.S]
        have hSXa : (SL2Z.S * X).a = -X.c := by simp [SL2Z.mul_def, SL2Z.mul, SL2Z.S]
        have hSXc_ne : (SL2Z.S * X).c ≠ 0 := by rw [hSXc]; exact hXa_ne
        set qr := divmodSymZ (-X.c) X.a with hqr_def
        have hspec : qr.1 * X.a + qr.2 = -X.c := divmodSymZ_spec (-X.c) X.a
        have hrb : 2 * |qr.2| ≤ |X.a| := divmodSymZ_rem_bound (-X.c) X.a hXa_ne
        have hca_z : |X.c| ≤ |X.a| := by
          have h1 : (X.c.natAbs : ℤ) = |X.c| := Int.natCast_natAbs _
          have h2 : (X.a.natAbs : ℤ) = |X.a| := Int.natCast_natAbs _
          omega
        have hq_cases : qr.1 = 0 ∨ qr.1 = -1 ∨ qr.1 = 1 := by
          have habs : |qr.1 * X.a| < 2 * |X.a| := by
            have h1 : qr.1 * X.a = -X.c - qr.2 := by linarith
            rw [h1]
            have htri := abs_sub (-X.c) qr.2
            rw [abs_neg] at htri
            have hpos : 0 < |X.a| := abs_pos.mpr hXa_ne
            linarith
          rw [abs_mul] at habs
          have hpos : 0 < |X.a| := abs_pos.mpr hXa_ne
          have hqlt : |qr.1| < 2 := by nlinarith
          have hq0 : 0 ≤ |qr.1| := abs_nonneg qr.1
          rcases abs_choice qr.1 with h | h <;> (rw [h] at hqlt hq0; omega)
        rw [factorSL2Z.eq_def (SL2Z.S * X), dite_eq_right hSXc_ne]
        have hqr_eq : divmodSymZ (SL2Z.S * X).a (SL2Z.S * X).c = qr := by rw [hSXa, hSXc]
        have hq_step : (stepMatZ (SL2Z.S * X)).1 = qr.1 := by dsimp only [stepMatZ]; rw [hqr_eq]
        rcases hq_cases with hq0 | hqm1 | hq1
        · -- q = 0 => (stepMatZ (S * X)).2 = X!
          have hr0 : qr.2 = -X.c := by rw [hq0, zero_mul, zero_add] at hspec; exact hspec
          have hM' : (stepMatZ (SL2Z.S * X)).2 = X := by
            apply SL2Z.ext
            · simp [stepMatZ, hSXc]
            · simp [stepMatZ, SL2Z.mul_def, SL2Z.mul, SL2Z.S]
            · dsimp only [stepMatZ]; rw [hqr_eq, hr0]; ring
            · dsimp only [stepMatZ]; rw [hqr_eq, hq0]; simp [SL2Z.mul_def, SL2Z.mul, SL2Z.S]
          rw [hq_step, hq0, hM']
          exact D.weq_append_right D.weq_T_zero _
        · -- q = -1 => N = T(-1) * X
          set N := SL2Z.T (-1) * X
          have hr_m1 : qr.2 = X.a - X.c := by rw [hqm1] at hspec; linarith
          have hNa : N.a = qr.2 := by simp [N, SL2Z.mul_def, SL2Z.mul, SL2Z.T]; linarith
          have hNc : N.c = X.c := by simp [N, SL2Z.mul_def, SL2Z.mul, SL2Z.T]
          have hN_lt : N.a.natAbs + N.c.natAbs < n := by
            rw [hNa, hNc]
            have hlt : qr.2.natAbs < X.a.natAbs := divmodSymZ_rem_natAbs_lt (-X.c) X.a hXa_ne
            omega
          have hM' : (stepMatZ (SL2Z.S * X)).2 = SL2Z.T (-1) * (SL2Z.Dm1 * (SL2Z.S * N)) := by
            apply SL2Z.ext
            · simp [stepMatZ, N, SL2Z.mul_def, SL2Z.mul, SL2Z.T, SL2Z.S, SL2Z.Dm1]
            · simp [stepMatZ, N, SL2Z.mul_def, SL2Z.mul, SL2Z.T, SL2Z.S, SL2Z.Dm1]
            · dsimp only [stepMatZ]; rw [hqr_eq, hr_m1]; simp only [N, SL2Z.mul_def, SL2Z.mul, SL2Z.T, SL2Z.S, SL2Z.Dm1]; ring
            · dsimp only [stepMatZ]; rw [hqr_eq, hqm1]; simp only [N, SL2Z.mul_def, SL2Z.mul, SL2Z.T, SL2Z.S, SL2Z.Dm1]; ring
          rw [hq_step, hqm1, hM']
          have h1 := D.factorSL2Z_T_mul (-1) (SL2Z.Dm1 * (SL2Z.S * N))
          have h2 := D.factorSL2Z_Dm1_mul (SL2Z.S * N)
          have h3 := ih _ hN_lt N (le_refl _)
          have hchain : D.WordEquiv (.T (-1) :: .S :: factorSL2Z (SL2Z.T (-1) * (SL2Z.Dm1 * (SL2Z.S * N))))
              ([.T (-1), .S, .T (-1), .S, .S, .S] ++ factorSL2Z N) :=
            D.weq_cons (.T (-1)) (D.weq_cons .S (D.weq_trans h1
              (D.weq_cons (.T (-1)) (D.weq_trans h2 (D.weq_cons .S (D.weq_cons .S h3))))))
          have hword : D.WordEquiv [.T (-1), .S, .T (-1), .S, .S, .S] [.S, .T 1] := by
            refine D.weq_trans (D.weq_append_right (D.weq_symm D.weq_S_T1_S) [.S, .S, .S]) ?_
            simpa using D.weq_append_left [.S, .T 1] D.weq_S4
          have hX : X = SL2Z.T 1 * N := by simp [N, ← SL2Z.mul_assoc', SL2Z.T_mul, SL2Z.T_zero, SL2Z.one_mul']
          have h4 : D.WordEquiv (.S :: .T 1 :: factorSL2Z N) (.S :: factorSL2Z X) := by
            rw [hX]; exact D.weq_cons .S (D.weq_symm (D.factorSL2Z_T_mul 1 N))
          exact D.weq_trans hchain (D.weq_trans (D.weq_append_right hword _) h4)
        · -- q = +1 => N = T(1) * X
          set N := SL2Z.T 1 * X
          have hr_p1 : qr.2 = -X.a - X.c := by rw [hq1] at hspec; linarith
          have hNa : N.a = -qr.2 := by simp [N, SL2Z.mul_def, SL2Z.mul, SL2Z.T]; linarith
          have hNc : N.c = X.c := by simp [N, SL2Z.mul_def, SL2Z.mul, SL2Z.T]
          have hN_lt : N.a.natAbs + N.c.natAbs < n := by
            rw [hNa, Int.natAbs_neg, hNc]
            have hlt : qr.2.natAbs < X.a.natAbs := divmodSymZ_rem_natAbs_lt (-X.c) X.a hXa_ne
            omega
          have hM' : (stepMatZ (SL2Z.S * X)).2 = SL2Z.T 1 * (SL2Z.S * N) := by
            apply SL2Z.ext
            · simp [stepMatZ, N, SL2Z.mul_def, SL2Z.mul, SL2Z.T, SL2Z.S]
            · simp [stepMatZ, N, SL2Z.mul_def, SL2Z.mul, SL2Z.T, SL2Z.S]
            · dsimp only [stepMatZ]; rw [hqr_eq, hr_p1]; simp only [N, SL2Z.mul_def, SL2Z.mul, SL2Z.T, SL2Z.S]; ring
            · dsimp only [stepMatZ]; rw [hqr_eq, hq1]; simp only [N, SL2Z.mul_def, SL2Z.mul, SL2Z.T, SL2Z.S]; ring
          rw [hq_step, hq1, hM']
          have h1 := D.factorSL2Z_T_mul 1 (SL2Z.S * N)
          have h2 := ih _ hN_lt N (le_refl _)
          have hchain : D.WordEquiv (.T 1 :: .S :: factorSL2Z (SL2Z.T 1 * (SL2Z.S * N)))
              ([.T 1, .S, .T 1, .S] ++ factorSL2Z N) :=
            D.weq_cons (.T 1) (D.weq_cons .S (D.weq_trans h1 (D.weq_cons (.T 1) h2)))
          have hword : D.WordEquiv [.T 1, .S, .T 1, .S] [.S, .T (-1)] := by
            -- `[.T 1, .S, .T 1, .S, .S, .S, .S, .S]` -> use `weq_S_Tm1_S`!
            have hA : D.WordEquiv [.T 1, .S, .T 1, .S] ([.T 1, .S, .T 1, .S, .S] ++ [.S, .S, .S]) := by
              simpa using D.weq_symm (D.weq_append_left [.T 1, .S, .T 1, .S] D.weq_S4)
            refine D.weq_trans hA ?_
            refine D.weq_trans (D.weq_append_right (D.weq_symm D.weq_S_Tm1_S) [.S, .S, .S]) ?_
            simpa using D.weq_append_left [.S, .T (-1)] D.weq_S4
          have hX : X = SL2Z.T (-1) * N := by simp [N, ← SL2Z.mul_assoc', SL2Z.T_mul, SL2Z.T_zero, SL2Z.one_mul']
          have h4 : D.WordEquiv (.S :: .T (-1) :: factorSL2Z N) (.S :: factorSL2Z X) := by
            rw [hX]; exact D.weq_cons .S (D.weq_symm (D.factorSL2Z_T_mul (-1) N))
          exact D.weq_trans hchain (D.weq_trans (D.weq_append_right hword _) h4)
    by_cases hca : M.c.natAbs ≤ M.a.natAbs
    · exact handle_ge M hle hca
    · -- |M.a| < |M.c|: apply `handle_ge` to `X := S * M` (same |a| + |c| ≤ n, and |X.c| = |M.a| ≤ |M.c| = |X.a|)!
      have hXle : (SL2Z.S * M).a.natAbs + (SL2Z.S * M).c.natAbs ≤ n := by
        simp only [SL2Z.mul_def, SL2Z.mul, SL2Z.S, zero_mul, neg_one_mul, zero_add, one_mul, add_zero, Int.natAbs_neg]
        omega
      have hXca : (SL2Z.S * M).c.natAbs ≤ (SL2Z.S * M).a.natAbs := by
        simp only [SL2Z.mul_def, SL2Z.mul, SL2Z.S, zero_mul, neg_one_mul, zero_add, one_mul, add_zero, Int.natAbs_neg]
        omega
      have h1 := handle_ge (SL2Z.S * M) hXle hXca
      have hS2 : SL2Z.S * (SL2Z.S * M) = SL2Z.Dm1 * M := by rw [← SL2Z.mul_assoc', SL2Z.S_mul_S]
      rw [hS2] at h1
      have h2 := D.weq_trans (D.weq_symm (D.factorSL2Z_Dm1_mul M)) h1
      -- h2 : [.S, .S] ++ factorSL2Z M ≈ .S :: factorSL2Z (S * M); left-multiply by `[.S, .S, .S]`!
      have h3 := D.weq_append_left [.S, .S, .S] (D.weq_symm h2)
      have hL : D.WordEquiv ([.S, .S, .S] ++ .S :: factorSL2Z (SL2Z.S * M)) (factorSL2Z (SL2Z.S * M)) := by
        simpa using D.weq_append_right D.weq_S4 (factorSL2Z (SL2Z.S * M))
      have hR : D.WordEquiv ([.S, .S, .S] ++ .S :: .S :: factorSL2Z M) (.S :: factorSL2Z M) := by
        simpa using D.weq_append_right D.weq_S4 (.S :: factorSL2Z M)
      exact D.weq_trans (D.weq_symm hL) (D.weq_trans h3 hR)

lemma factorSL2Z_word_mul (w : List SL2Z.Gen) (M : SL2Z) :
    D.WordEquiv (factorSL2Z (SL2Z.wordMat w * M)) (w ++ factorSL2Z M) := by
  induction w with
  | nil => simp [SL2Z.wordMat, SL2Z.one_mul']; exact D.weq_refl _
  | cons g gs ih =>
    simp only [SL2Z.wordMat, List.cons_append, SL2Z.mul_assoc']
    cases g with
    | S =>
      exact D.weq_trans (D.factorSL2Z_S_mul _ _ (le_refl _)) (D.weq_cons .S ih)
    | T q =>
      exact D.weq_trans (D.factorSL2Z_T_mul q _) (D.weq_cons (.T q) ih)

/-- **UNIVERSAL `SL_2(ℤ)` 1-COCYCLE THEOREM:**
For ANY `M1, M2 ∈ SL_2(ℤ)` and ANY state `x : σ`:
  `evalMat (M1 * M2) x = evalMat M1 x + evalMat M2 (matAct M1 x)`. -/
theorem evalMat_mul (M1 M2 : SL2Z) (x : σ) :
    D.evalMat (M1 * M2) x = D.evalMat M1 x + D.evalMat M2 (D.matAct M1 x) := by
  have h := D.factorSL2Z_word_mul (factorSL2Z M1) M2 x
  rw [wordMat_factorSL2Z M1] at h
  unfold evalMat matAct
  rw [h.2, D.evalWord_append]

theorem matAct_mul (M1 M2 : SL2Z) (x : σ) :
    D.matAct (M1 * M2) x = D.matAct M2 (D.matAct M1 x) := by
  have h := D.factorSL2Z_word_mul (factorSL2Z M1) M2 x
  rw [wordMat_factorSL2Z M1] at h
  unfold matAct
  rw [h.1, D.wordAct_append]

theorem evalMat_one (x : σ) : D.evalMat 1 x = 0 := by
  have h := D.evalMat_mul 1 1 x
  rw [SL2Z.one_mul'] at h
  have hact : D.matAct 1 x = x := by
    have : factorSL2Z 1 = [.T 0] := by rw [factorSL2Z.eq_def]; simp [SL2Z.one_def, SL2Z.one]
    unfold matAct; rw [this]; exact (D.weq_T_zero x).1
  rw [hact] at h
  exact left_eq_add.mp h

theorem evalMat_eq_of_word (w : List SL2Z.Gen) (x : σ) :
    D.evalMat (SL2Z.wordMat w) x = D.evalWord w x := by
  have h := D.factorSL2Z_word_mul w 1 x
  rw [SL2Z.mul_one'] at h
  unfold evalMat
  rw [h.2, D.evalWord_append]
  have h0 : D.evalWord (factorSL2Z 1) (D.wordAct w x) = 0 := D.evalMat_one _
  rw [h0, add_zero]

/-- Fast pure-kernel reducible evaluator `evalMatFast fuel M x : Option V`. -/
def evalMatFast (fuel : Nat) (M : SL2Z) (x : σ) : Option V :=
  (factorSL2ZFuel fuel M.a M.b M.c M.d).map (fun w => D.evalWord w x)

lemma evalMatFast_sound (fuel : Nat) (M : SL2Z) (x : σ) (v : V)
    (h : D.evalMatFast fuel M x = some v) : D.evalMat M x = v := by
  unfold evalMatFast at h
  cases hw : factorSL2ZFuel fuel M.a M.b M.c M.d with
  | none => simp [hw] at h
  | some w =>
    simp only [hw, Option.map_some, Option.some.injEq] at h
    unfold evalMat; rw [factorSL2ZFuel_sound fuel M w hw, h]

/-- Orbit-sum homomorphism theorem: for ANY finite list `orb : List σ` invariant (as a permutation
or multiset — here via an explicit bijection `π : σ → σ` or general `sum_perm`) under `matAct γ`,
`F(M) := ∑ x ∈ orb, evalMat M x` satisfies `F(γ * M) = F(γ) + F(M)` for ALL `M ∈ SL_2(ℤ)`! -/
def sumOrb (orb : List σ) (M : SL2Z) : V :=
  orb.foldl (fun acc x => acc + D.evalMat M x) 0

private lemma foldl_add_shift (L : List σ) (f : σ → V) (init : V) :
    L.foldl (fun acc x => acc + f x) init = init + L.foldl (fun acc x => acc + f x) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih, ih (f x), add_assoc]

lemma sumOrb_eq_sum (orb : List σ) (M : SL2Z) :
    D.sumOrb orb M = (orb.map (D.evalMat M)).sum := by
  unfold sumOrb
  induction orb with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, zero_add]
    rw [foldl_add_shift xs (D.evalMat M), ih]

/-- **ORBIT-INVARIANT COCYCLE DESCENT THEOREM:**
If `orb.map (D.matAct γ)` is a permutation of `orb`, then for EVERY `M ∈ SL_2(ℤ)`:
  `D.sumOrb orb (γ * M) = D.sumOrb orb γ + D.sumOrb orb M`! -/
theorem sumOrb_mul_of_perm (orb : List σ) (γ M : SL2Z)
    (hperm : (orb.map (D.matAct γ)).Perm orb) :
    D.sumOrb orb (γ * M) = D.sumOrb orb γ + D.sumOrb orb M := by
  rw [D.sumOrb_eq_sum, D.sumOrb_eq_sum, D.sumOrb_eq_sum]
  have hmap : ∀ l : List σ, l.map (D.evalMat (γ * M)) =
      List.zipWith (· + ·) (l.map (D.evalMat γ)) ((l.map (D.matAct γ)).map (D.evalMat M)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.zipWith_cons_cons, D.evalMat_mul, ih]
  have hzip : ∀ (l1 l2 : List V), l1.length = l2.length →
      (List.zipWith (· + ·) l1 l2).sum = l1.sum + l2.sum := by
    intro l1 l2 hlen
    induction l1 generalizing l2 with
    | nil => cases l2 with | nil => simp | cons _ _ => simp at hlen
    | cons a as ih =>
      cases l2 with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.zipWith_cons_cons, List.sum_cons]
        rw [ih bs (by simpa using hlen)]; abel
  rw [hmap orb, hzip _ _ (by simp), (hperm.map (D.evalMat M)).sum_eq]

end SL2ZCocycleData

end Paper7
