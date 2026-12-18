import Paper7.GaussianExtremality

/-!
# Paper 20, Module 1: The 384-State Cocycle on `SL_2(Z[i])` Indexed by `SL_2(Z[i]/(2+2i))`

Builds directly on `Paper7.GaussianExtremality` (`evalMat_mul`, `W128`, `KPlusMat`, `st11`).
Establishes inside the pure Lean 4 kernel (`0` sorry, `0` nonstandard axioms):
1. The finite group `SL2Mod8 = SL_2(Z[i]/(2+2i))` of order 384 and reduction homomorphism `mod8`.
2. Exact O(1) closed-form generator laws over all 384 states directly certified against `Paper7.st11`:
   - `W128g g S = (32 * sVal4 g, 0)` where `sVal4 g = deltaS (a*b) + deltaS (c*d) ∈ {-1, 0, 1}`,
   - `W128g g (T q) = (32 * (q.1 * (L4Col1 g.a g.c).1 + q.2 * (L4Col1 g.a g.c).2), 0)`.
3. Global `1/4`-integrality `W128g g P = (32 * W4g g P, 0)` and universal 384-state cocycle law
   `W4g g (P * Q) = W4g g P + W4g (g.mul (mod8 P)) Q`, with `W4g 1 M = 4 * KPlusMat M`
   for primary `(M.a, M.c)`.
4. Exact generator bounds `|sVal4 g| ≤ 1`, `(L4Col1 a c).1^2 + (L4Col1 a c).2^2 ≤ 4`,
   vanishing of `L4Col1` on all 16 odd-odd columns and at `(1, 0)`, vanishing `W4g g D_u = 0`,
   exact 8-fold left state symmetry (`±I, ±S` preserve `W4g`; `±D_i, ±J` negate `W4g`) collapsing
   all 384 states into 48 canonical orbits, and complex conjugation anti-symmetry
   `W4g g.conjMat8 (conjMat P) = -W4g g P`.
-/

namespace Paper20

open Paper7

/-! ## 1. The Finite Group `SL2Mod8 = SL_2(Z[i]/(2+2i))` -/

/-- Exact determinant-1 predicate in `Z[i]/(2+2i)` (represented via `Fin 8`). -/
@[inline] def isDet1 (a b c d : Fin 8) : Bool :=
  add8 (mul8 a d) (neg8 (mul8 b c)) == 1

/-- Elements of `SL_2(Z[i]/(2+2i))`. -/
structure SL2Mod8 where
  a : Fin 8
  b : Fin 8
  c : Fin 8
  d : Fin 8
  det_eq : isDet1 a b c d = true
  deriving DecidableEq

/-- Complex conjugation on `Z[i]/(2+2i)` (fixes `0,1,2,3`, swaps `4↔6` and `5↔7`). -/
@[inline] def conj8 : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩ | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨4, by decide⟩ | ⟨7, _⟩ => ⟨5, by decide⟩

lemma idx8_gconj (z : GInt) : idx8 (gconj z) = conj8 (idx8 z) := by
  rw [idx8_eq_mod4, idx8_eq_mod4]
  have hz2_lo := Int.emod_nonneg z.2 (by decide : (4 : ℤ) ≠ 0)
  have hz2_hi := Int.emod_lt_of_pos z.2 (by decide : (0 : ℤ) < 4)
  have hfin : ∀ u0 v0 : Fin 4,
      idx8Mod4 u0 ⟨(4 - v0.1) % 4, Nat.mod_lt _ (by decide)⟩ = conj8 (idx8Mod4 u0 v0) := by
    decide
  have hmod2 : mod4Fin (gconj z).2 = ⟨(4 - (mod4Fin z.2).1) % 4, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    simp only [mod4Fin, gconj]
    have hneg : (-z.2) % 4 = (4 - z.2 % 4) % 4 := by omega
    rw [hneg]
    omega
  rw [show mod4Fin (gconj z).1 = mod4Fin z.1 by rfl, hmod2]
  exact hfin (mod4Fin z.1) (mod4Fin z.2)

/-- Gaussian-odd predicate in `Z[i]/(2+2i)` (`1, 3, 4, 6` correspond to `±1, ±i`). -/
@[inline] def isOdd8 (x : Fin 8) : Bool :=
  x == 1 || x == 3 || x == 4 || x == 6

lemma isOdd8_iff_gnorm_odd (z : GInt) : isOdd8 (idx8 z) = true ↔ gnorm z % 2 = 1 := by
  rw [idx8_eq_mod4]
  have h1 := Int.emod_nonneg z.1 (by decide : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos z.1 (by decide : (0 : ℤ) < 4)
  have h3 := Int.emod_nonneg z.2 (by decide : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos z.2 (by decide : (0 : ℤ) < 4)
  have hfin : ∀ u0 v0 : Fin 4,
      isOdd8 (idx8Mod4 u0 v0) = true ↔
        ((u0.1 : ℤ) * (u0.1 : ℤ) + (v0.1 : ℤ) * (v0.1 : ℤ)) % 2 = 1 := by
    decide
  rw [hfin (mod4Fin z.1) (mod4Fin z.2)]
  unfold mod4Fin gnorm
  have hsq1 : z.1 * z.1 % 2 = (z.1 % 4) * (z.1 % 4) % 2 := by
    have hq : z.1 = 4 * (z.1 / 4) + z.1 % 4 := by omega
    conv_lhs => rw [hq]
    have hexp : (4 * (z.1 / 4) + z.1 % 4) * (4 * (z.1 / 4) + z.1 % 4) =
        (z.1 % 4) * (z.1 % 4) + 2 * (4 * (z.1 / 4) * (2 * (z.1 / 4) + z.1 % 4)) := by ring
    rw [hexp]; omega
  have hsq2 : z.2 * z.2 % 2 = (z.2 % 4) * (z.2 % 4) % 2 := by
    have hq : z.2 = 4 * (z.2 / 4) + z.2 % 4 := by omega
    conv_lhs => rw [hq]
    have hexp : (4 * (z.2 / 4) + z.2 % 4) * (4 * (z.2 / 4) + z.2 % 4) =
        (z.2 % 4) * (z.2 % 4) + 2 * (4 * (z.2 / 4) * (2 * (z.2 / 4) + z.2 % 4)) := by ring
    rw [hexp]; omega
  simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3]
  omega

namespace SL2Mod8

@[ext] lemma ext {g1 g2 : SL2Mod8} (ha : g1.a = g2.a) (hb : g1.b = g2.b)
    (hc : g1.c = g2.c) (hd : g1.d = g2.d) : g1 = g2 := by
  cases g1; cases g2; simp only at ha hb hc hd; subst ha hb hc hd; rfl

def one : SL2Mod8 := ⟨1, 0, 0, 1, by decide⟩
def S : SL2Mod8 := ⟨0, 3, 1, 0, by decide⟩
def Dm1 : SL2Mod8 := ⟨3, 0, 0, 3, by decide⟩
def Di : SL2Mod8 := ⟨4, 0, 0, 6, by decide⟩
def Dmi : SL2Mod8 := ⟨6, 0, 0, 4, by decide⟩
def J : SL2Mod8 := ⟨0, 4, 4, 0, by decide⟩

def T (q : Fin 8) : SL2Mod8 :=
  ⟨1, q, 0, 1, by revert q; decide⟩

private def rep8 (k : Fin 8) : GInt :=
  match k.1 with
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (-1, 0)
  | 4 => (0, 1) | 5 => (1, 1) | 6 => (0, -1) | _ => (-1, 1)

private lemma idx8_rep8 (k : Fin 8) : idx8 (rep8 k) = k := by revert k; decide

private lemma mul_det1 (a1 b1 c1 d1 a2 b2 c2 d2 : Fin 8)
    (h1 : isDet1 a1 b1 c1 d1 = true) (h2 : isDet1 a2 b2 c2 d2 = true) :
    isDet1 (add8 (mul8 a1 a2) (mul8 b1 c2)) (add8 (mul8 a1 b2) (mul8 b1 d2))
           (add8 (mul8 c1 a2) (mul8 d1 c2)) (add8 (mul8 c1 b2) (mul8 d1 d2)) = true := by
  have hdet_mul :
      add8 (mul8 (add8 (mul8 a1 a2) (mul8 b1 c2)) (add8 (mul8 c1 b2) (mul8 d1 d2)))
           (neg8 (mul8 (add8 (mul8 a1 b2) (mul8 b1 d2)) (add8 (mul8 c1 a2) (mul8 d1 c2)))) =
      mul8 (add8 (mul8 a1 d1) (neg8 (mul8 b1 c1))) (add8 (mul8 a2 d2) (neg8 (mul8 b2 c2))) := by
    have hid :
        gsub (gmul (gadd (gmul (rep8 a1) (rep8 a2)) (gmul (rep8 b1) (rep8 c2)))
                   (gadd (gmul (rep8 c1) (rep8 b2)) (gmul (rep8 d1) (rep8 d2))))
             (gmul (gadd (gmul (rep8 a1) (rep8 b2)) (gmul (rep8 b1) (rep8 d2)))
                   (gadd (gmul (rep8 c1) (rep8 a2)) (gmul (rep8 d1) (rep8 c2)))) =
        gmul (gsub (gmul (rep8 a1) (rep8 d1)) (gmul (rep8 b1) (rep8 c1)))
             (gsub (gmul (rep8 a2) (rep8 d2)) (gmul (rep8 b2) (rep8 c2))) := by
      ext <;> (simp only [gadd, gsub, gmul]; ring)
    have h := congrArg idx8 hid
    simp only [idx8_gsub, idx8_gadd, idx8_gmul, idx8_rep8] at h
    exact h
  unfold isDet1 at h1 h2 ⊢
  simp only [beq_iff_eq] at h1 h2 ⊢
  rw [hdet_mul, h1, h2]; decide

def mul (g1 g2 : SL2Mod8) : SL2Mod8 :=
  ⟨add8 (mul8 g1.a g2.a) (mul8 g1.b g2.c),
   add8 (mul8 g1.a g2.b) (mul8 g1.b g2.d),
   add8 (mul8 g1.c g2.a) (mul8 g1.d g2.c),
   add8 (mul8 g1.c g2.b) (mul8 g1.d g2.d),
   mul_det1 g1.a g1.b g1.c g1.d g2.a g2.b g2.c g2.d g1.det_eq g2.det_eq⟩

private lemma assoc_coord (a1 b1 a2 b2 c2 d2 a3 c3 : Fin 8) :
    add8 (mul8 (add8 (mul8 a1 a2) (mul8 b1 c2)) a3) (mul8 (add8 (mul8 a1 b2) (mul8 b1 d2)) c3) =
    add8 (mul8 a1 (add8 (mul8 a2 a3) (mul8 b2 c3))) (mul8 b1 (add8 (mul8 c2 a3) (mul8 d2 c3))) := by
  have hid : gadd (gmul (gadd (gmul (rep8 a1) (rep8 a2)) (gmul (rep8 b1) (rep8 c2))) (rep8 a3))
                  (gmul (gadd (gmul (rep8 a1) (rep8 b2)) (gmul (rep8 b1) (rep8 d2))) (rep8 c3)) =
             gadd (gmul (rep8 a1) (gadd (gmul (rep8 a2) (rep8 a3)) (gmul (rep8 b2) (rep8 c3))))
                  (gmul (rep8 b1) (gadd (gmul (rep8 c2) (rep8 a3)) (gmul (rep8 d2) (rep8 c3)))) := by
    ext <;> (simp only [gadd, gmul]; ring)
  have h := congrArg idx8 hid
  simp only [idx8_gadd, idx8_gmul, idx8_rep8] at h
  exact h

lemma mul_assoc (g1 g2 g3 : SL2Mod8) : (g1.mul g2).mul g3 = g1.mul (g2.mul g3) := by
  apply SL2Mod8.ext
  · exact assoc_coord g1.a g1.b g2.a g2.b g2.c g2.d g3.a g3.c
  · exact assoc_coord g1.a g1.b g2.a g2.b g2.c g2.d g3.b g3.d
  · exact assoc_coord g1.c g1.d g2.a g2.b g2.c g2.d g3.a g3.c
  · exact assoc_coord g1.c g1.d g2.a g2.b g2.c g2.d g3.b g3.d

lemma one_mul (g : SL2Mod8) : one.mul g = g := by
  have h1 : ∀ x y : Fin 8, add8 (mul8 1 x) (mul8 0 y) = x := by decide
  have h2 : ∀ x y : Fin 8, add8 (mul8 0 x) (mul8 1 y) = y := by decide
  apply SL2Mod8.ext
  · exact h1 g.a g.c
  · exact h1 g.b g.d
  · exact h2 g.a g.c
  · exact h2 g.b g.d

lemma mul_one (g : SL2Mod8) : g.mul one = g := by
  have h1 : ∀ x y : Fin 8, add8 (mul8 x 1) (mul8 y 0) = x := by decide
  have h2 : ∀ x y : Fin 8, add8 (mul8 x 0) (mul8 y 1) = y := by decide
  apply SL2Mod8.ext
  · exact h1 g.a g.b
  · exact h2 g.a g.b
  · exact h1 g.c g.d
  · exact h2 g.c g.d

/-- Row-vector action `(u, v) ↦ (u, v) * g` matching `Paper7.matAct`. -/
@[inline] def act (g : SL2Mod8) (uv : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  (add8 (mul8 g.a uv.1) (mul8 g.c uv.2),
   add8 (mul8 g.b uv.1) (mul8 g.d uv.2))

lemma act_one (uv : Fin 8 × Fin 8) : one.act uv = uv := by
  rcases uv with ⟨u, v⟩; revert u v; decide

lemma act_mul (g1 g2 : SL2Mod8) (uv : Fin 8 × Fin 8) :
    (g1.mul g2).act uv = g2.act (g1.act uv) := by
  have hstep : ∀ a1 b1 c1 d1 x y u v : Fin 8,
      add8 (mul8 (add8 (mul8 a1 x) (mul8 b1 y)) u) (mul8 (add8 (mul8 c1 x) (mul8 d1 y)) v) =
      add8 (mul8 x (add8 (mul8 a1 u) (mul8 c1 v))) (mul8 y (add8 (mul8 b1 u) (mul8 d1 v))) := by
    intro a1 b1 c1 d1 x y u v
    have hid : gadd (gmul (gadd (gmul (rep8 a1) (rep8 x)) (gmul (rep8 b1) (rep8 y))) (rep8 u))
                    (gmul (gadd (gmul (rep8 c1) (rep8 x)) (gmul (rep8 d1) (rep8 y))) (rep8 v)) =
               gadd (gmul (rep8 x) (gadd (gmul (rep8 a1) (rep8 u)) (gmul (rep8 c1) (rep8 v))))
                    (gmul (rep8 y) (gadd (gmul (rep8 b1) (rep8 u)) (gmul (rep8 d1) (rep8 v)))) := by
      ext <;> (simp only [gadd, gmul]; ring)
    have h := congrArg idx8 hid
    simp only [idx8_gadd, idx8_gmul, idx8_rep8] at h
    exact h
  apply Prod.ext
  · exact hstep g1.a g1.b g1.c g1.d g2.a g2.c uv.1 uv.2
  · exact hstep g1.a g1.b g1.c g1.d g2.b g2.d uv.1 uv.2

def conjMat8 (g : SL2Mod8) : SL2Mod8 :=
  ⟨conj8 g.a, conj8 g.b, conj8 g.c, conj8 g.d, by
    have h := g.det_eq
    generalize g.a = a at h ⊢; generalize g.b = b at h ⊢
    generalize g.c = c at h ⊢; generalize g.d = d at h ⊢
    revert a b c d h; decide⟩

lemma conjMat8_mul (g1 g2 : SL2Mod8) :
    (g1.mul g2).conjMat8 = g1.conjMat8.mul g2.conjMat8 := by
  have hadd : ∀ x y : Fin 8, conj8 (add8 x y) = add8 (conj8 x) (conj8 y) := by decide
  have hmul : ∀ x y : Fin 8, conj8 (mul8 x y) = mul8 (conj8 x) (conj8 y) := by decide
  apply SL2Mod8.ext <;> simp only [conjMat8, mul, hadd, hmul]

/-- Exact count of determinant-1 matrices with fixed top row `(a, b)`. -/
def countDet1Cell (a b : Fin 8) : Nat :=
  (List.finRange 8).foldl (fun acc3 c =>
    (List.finRange 8).foldl (fun acc4 d =>
      if isDet1 a b c d then acc4 + 1 else acc4) acc3) 0

/-- Exact count of determinant-1 matrices with fixed top-left entry `a`. -/
def countDet1Row (a : Fin 8) : Nat :=
  countDet1Cell a 0 + countDet1Cell a 1 + countDet1Cell a 2 + countDet1Cell a 3 +
  countDet1Cell a 4 + countDet1Cell a 5 + countDet1Cell a 6 + countDet1Cell a 7

/-- Exact group order `|SL_2(Z[i]/(2+2i))| = 384`. -/
def countDet1 : Nat :=
  countDet1Row 0 + countDet1Row 1 + countDet1Row 2 + countDet1Row 3 +
  countDet1Row 4 + countDet1Row 5 + countDet1Row 6 + countDet1Row 7

private lemma countDet1Row_eq (a : Fin 8) :
    countDet1Row a = if isOdd8 a then 64 else 32 := by
  fin_cases a <;> decide

theorem card_SL2Mod8 : countDet1 = 384 := by
  unfold countDet1
  simp only [countDet1Row_eq]
  decide

end SL2Mod8

/-- Reduction homomorphism `SL_2(Z[i]) → SL_2(Z[i]/(2+2i))`. -/
def mod8 (M : SL2Zi) : SL2Mod8 :=
  ⟨idx8 M.a, idx8 M.b, idx8 M.c, idx8 M.d, by
    unfold isDet1
    rw [beq_iff_eq]
    have h := congrArg idx8 M.det_eq
    rw [idx8_gsub, idx8_gmul, idx8_gmul] at h
    exact h⟩

lemma mod8_one : mod8 1 = SL2Mod8.one := by apply SL2Mod8.ext <;> decide
lemma mod8_S : mod8 SL2Zi.S = SL2Mod8.S := by apply SL2Mod8.ext <;> decide
lemma mod8_T (q : GInt) : mod8 (SL2Zi.T q) = SL2Mod8.T (idx8 q) := by
  apply SL2Mod8.ext <;> rfl
lemma mod8_Dm1 : mod8 SL2Zi.Dm1 = SL2Mod8.Dm1 := by apply SL2Mod8.ext <;> decide
lemma mod8_Di : mod8 SL2Zi.Di = SL2Mod8.Di := by apply SL2Mod8.ext <;> decide
lemma mod8_Dmi : mod8 SL2Zi.Dmi = SL2Mod8.Dmi := by apply SL2Mod8.ext <;> decide

lemma mod8_mul (M N : SL2Zi) : mod8 (M * N) = (mod8 M).mul (mod8 N) := by
  apply SL2Mod8.ext <;> simp only [mod8, SL2Mod8.mul, SL2Zi.mul_def, SL2Zi.mul, idx8_gadd, idx8_gmul]

lemma act_mod8 (M : SL2Zi) (uv : Fin 8 × Fin 8) :
    (mod8 M).act uv = matAct M uv := rfl

/-- Complex conjugation on `SL_2(Z[i])`. -/
def conjMat (M : SL2Zi) : SL2Zi :=
  ⟨gconj M.a, gconj M.b, gconj M.c, gconj M.d, by
    have h1 : M.a.1 * M.d.1 - M.a.2 * M.d.2 - (M.b.1 * M.c.1 - M.b.2 * M.c.2) = 1 :=
      congrArg Prod.fst M.det_eq
    have h2 : M.a.1 * M.d.2 + M.a.2 * M.d.1 - (M.b.1 * M.c.2 + M.b.2 * M.c.1) = 0 :=
      congrArg Prod.snd M.det_eq
    ext <;> (simp only [gsub, gmul, gconj]; linarith)⟩

lemma mod8_conjMat (M : SL2Zi) : mod8 (conjMat M) = (mod8 M).conjMat8 := by
  apply SL2Mod8.ext <;> simp only [mod8, conjMat, SL2Mod8.conjMat8, idx8_gconj]

lemma conjMat_mul (M N : SL2Zi) : conjMat (M * N) = conjMat M * conjMat N := by
  ext <;> (simp only [conjMat, SL2Zi.mul_def, SL2Zi.mul, gadd, gmul, gconj]; ring)

lemma conjMat_S : conjMat SL2Zi.S = SL2Zi.S := by ext <;> decide
lemma conjMat_T (q : GInt) : conjMat (SL2Zi.T q) = SL2Zi.T (gconj q) := by
  ext <;> simp [conjMat, SL2Zi.T, gconj]

/-! ## 2. Exact O(1) Closed-Form Generator Laws and 384-State Cocycle `W4g` -/

/-- Exact O(1) indicator `δ : Z[i]/(2+2i) → {-1, 0, 1}` (`δ(i) = -1, δ(-i) = +1`, else `0`). -/
@[inline] def deltaS (x : Fin 8) : ℤ :=
  match x.1 with
  | 4 => -1
  | 6 => 1
  | _ => 0

/-- Exact closed form `4 * s_g = δ(a*b) + δ(c*d)` on `SL_2(Z[i]/(2+2i))`. -/
@[inline] def sVal4 (g : SL2Mod8) : ℤ :=
  deltaS (mul8 g.a g.b) + deltaS (mul8 g.c g.d)

/-- Exact O(1) helper for `4 * L_g(1, i)` as a symmetric function of the first column `(a, c)`. -/
@[inline] def lPair (odd ev : Fin 8) : ℤ × ℤ :=
  let sgn : ℤ := if odd == 1 || odd == 3 then 1 else if odd == 4 || odd == 6 then -1 else 0
  if sgn == 0 then (0, 0)
  else if ev == 2 then (0, 2 * sgn)
  else if ev == 5 then (-1, sgn)
  else if ev == 7 then (1, sgn)
  else (0, 0)

/-- Exact closed form `4 * (L_g(1), L_g(i))` depending solely on the first column `(a, c)`. -/
@[inline] def L4Col1 (a c : Fin 8) : ℤ × ℤ :=
  let p1 := lPair a c
  let p2 := lPair c a
  (p1.1 + p2.1, p1.2 + p2.2)

@[inline] def L1Val4 (g : SL2Mod8) : ℤ := (L4Col1 g.a g.c).1
@[inline] def LiVal4 (g : SL2Mod8) : ℤ := (L4Col1 g.a g.c).2

/-- The 384-state twisted 128-scaled Sczech symbol `W_{128, g}(P)`. -/
def W128g (g : SL2Mod8) (P : SL2Zi) : GInt :=
  sumSt11 (fun j uv => evalMat P j (g.act uv))

theorem W128g_one (P : SL2Zi) : W128g SL2Mod8.one P = W128 P := by
  rw [W128g, W128_eq_sumSt11]
  exact sumSt11_congr (fun j uv => by rw [SL2Mod8.act_one])

theorem W128g_mul (g : SL2Mod8) (P Q : SL2Zi) :
    W128g g (P * Q) = gadd (W128g g P) (W128g (g.mul (mod8 P)) Q) := by
  unfold W128g
  rw [← sumSt11_add]
  refine sumSt11_congr (fun j uv => ?_)
  rw [evalMat_mul, ← act_mod8, ← SL2Mod8.act_mul]

private lemma evalMat_S (j : Fin 3) (uv : Fin 8 × Fin 8) :
    evalMat SL2Zi.S j uv = ZZTab j uv.1 uv.2 := by
  have hS : SL2Zi.S = SL2Zi.wordMat [.S] := by
    simp [SL2Zi.wordMat, SL2Zi.genMat, SL2Zi.mul_one']
  rw [hS, evalMat_eq_of_word]
  simp [evalScalar, stepVal, gadd_zero]

private lemma evalMat_T (q : GInt) (j : Fin 3) (uv : Fin 8 × Fin 8) :
    evalMat (SL2Zi.T q) j uv = stepVal (.T q) j uv := by
  have hT : SL2Zi.T q = SL2Zi.wordMat [.T q] := by
    simp [SL2Zi.wordMat, SL2Zi.genMat, SL2Zi.mul_one']
  rw [hT, evalMat_eq_of_word]
  simp [evalScalar, gadd_zero]

private lemma stepVal_T_linear (q : GInt) (j : Fin 3) (uv : Fin 8 × Fin 8) :
    stepVal (.T q) j uv =
      gadd (gsmul q.1 (stepVal (.T (1, 0)) j uv)) (gsmul q.2 (stepVal (.T (0, 1)) j uv)) := by
  unfold stepVal
  split_ifs <;> ext <;> (simp only [gadd, gsmul]; ring)

private lemma foldl_shift_st (L : List (Fin 3 × Fin 8 × Fin 8 × ℤ))
    (f : Fin 3 → Fin 8 × Fin 8 → GInt) (init : GInt) :
    L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (f t.1 (t.2.1, t.2.2.1)))) init =
      gadd init (L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (f t.1 (t.2.1, t.2.2.1)))) (0, 0)) := by
  induction L generalizing init with
  | nil => simp [gadd_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_gadd]
    rw [ih, ih (gsmul x.2.2.2 (f x.1 (x.2.1, x.2.2.1))), gadd_assoc]

private lemma sumSt11_gsmul (k : ℤ) (f : Fin 3 → Fin 8 × Fin 8 → GInt) :
    sumSt11 (fun j uv => gsmul k (f j uv)) = gsmul k (sumSt11 f) := by
  unfold sumSt11
  suffices ∀ L : List (Fin 3 × Fin 8 × Fin 8 × ℤ),
      L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (gsmul k (f t.1 (t.2.1, t.2.2.1))))) (0, 0) =
      gsmul k (L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (f t.1 (t.2.1, t.2.2.1)))) (0, 0)) from
    this st11
  intro L
  induction L with
  | nil => simp [gsmul]
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_gadd]
    rw [foldl_shift_st xs (fun j uv => gsmul k (f j uv)), foldl_shift_st xs f, ih]
    ext <;> (simp only [gadd, gsmul]; ring)

-- Certify `W128g` on `S`, `T(1,0)`, `T(0,1)` directly against `sVal4` and `L4Col1`,
-- split by `a : Fin 8` so every pure-kernel `decide` stays well under default heartbeats!
private def checkSRow (a : Fin 8) : Bool :=
  (List.finRange 8).all fun b =>
    (List.finRange 8).all fun c =>
      (List.finRange 8).all fun d =>
        if isDet1 a b c d then
          let vs := sumSt11 (fun j uv =>
            ZZTab j (add8 (mul8 a uv.1) (mul8 c uv.2)) (add8 (mul8 b uv.1) (mul8 d uv.2)))
          vs == (32 * (deltaS (mul8 a b) + deltaS (mul8 c d)), 0)
        else true

private def checkTRow (a : Fin 8) : Bool :=
  (List.finRange 8).all fun b =>
    (List.finRange 8).all fun c =>
      (List.finRange 8).all fun d =>
        if isDet1 a b c d then
          let vt1 := sumSt11 (fun j uv =>
            stepVal (.T (1, 0)) j (add8 (mul8 a uv.1) (mul8 c uv.2), add8 (mul8 b uv.1) (mul8 d uv.2)))
          let vti := sumSt11 (fun j uv =>
            stepVal (.T (0, 1)) j (add8 (mul8 a uv.1) (mul8 c uv.2), add8 (mul8 b uv.1) (mul8 d uv.2)))
          let lv := L4Col1 a c
          (vt1 == (32 * lv.1, 0)) && (vti == (32 * lv.2, 0))
        else true

private lemma checkSRow_0 : checkSRow 0 = true := by decide
private lemma checkSRow_1 : checkSRow 1 = true := by decide
private lemma checkSRow_2 : checkSRow 2 = true := by decide
private lemma checkSRow_3 : checkSRow 3 = true := by decide
private lemma checkSRow_4 : checkSRow 4 = true := by decide
private lemma checkSRow_5 : checkSRow 5 = true := by decide
private lemma checkSRow_6 : checkSRow 6 = true := by decide
private lemma checkSRow_7 : checkSRow 7 = true := by decide

private lemma checkTRow_0 : checkTRow 0 = true := by decide
private lemma checkTRow_1 : checkTRow 1 = true := by decide
private lemma checkTRow_2 : checkTRow 2 = true := by decide
private lemma checkTRow_3 : checkTRow 3 = true := by decide
private lemma checkTRow_4 : checkTRow 4 = true := by decide
private lemma checkTRow_5 : checkTRow 5 = true := by decide
private lemma checkTRow_6 : checkTRow 6 = true := by decide
private lemma checkTRow_7 : checkTRow 7 = true := by decide

private lemma checkSRow_all (a : Fin 8) : checkSRow a = true := by
  fin_cases a
  · exact checkSRow_0
  · exact checkSRow_1
  · exact checkSRow_2
  · exact checkSRow_3
  · exact checkSRow_4
  · exact checkSRow_5
  · exact checkSRow_6
  · exact checkSRow_7

private lemma checkTRow_all (a : Fin 8) : checkTRow a = true := by
  fin_cases a
  · exact checkTRow_0
  · exact checkTRow_1
  · exact checkTRow_2
  · exact checkTRow_3
  · exact checkTRow_4
  · exact checkTRow_5
  · exact checkTRow_6
  · exact checkTRow_7

theorem W128g_S_exact (g : SL2Mod8) :
    W128g g SL2Zi.S = (32 * sVal4 g, 0) := by
  have h := checkSRow_all g.a
  unfold checkSRow at h
  have hb := List.all_eq_true.mp h g.b (List.mem_finRange g.b)
  have hc := List.all_eq_true.mp hb g.c (List.mem_finRange g.c)
  have hd := List.all_eq_true.mp hc g.d (List.mem_finRange g.d)
  rw [ite_eq_left_iff.mpr (fun h => absurd g.det_eq h), beq_iff_eq] at hd
  rw [W128g, sumSt11_congr (fun j uv => evalMat_S j (g.act uv))]
  exact hd

theorem W128g_T_exact (g : SL2Mod8) (q : GInt) :
    W128g g (SL2Zi.T q) = (32 * (q.1 * L1Val4 g + q.2 * LiVal4 g), 0) := by
  have h := checkTRow_all g.a
  unfold checkTRow at h
  have hb := List.all_eq_true.mp h g.b (List.mem_finRange g.b)
  have hc := List.all_eq_true.mp hb g.c (List.mem_finRange g.c)
  have hd := List.all_eq_true.mp hc g.d (List.mem_finRange g.d)
  rw [ite_eq_left_iff.mpr (fun h => absurd g.det_eq h), Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hd
  rw [W128g, sumSt11_congr (fun j uv => evalMat_T q j (g.act uv)),
      sumSt11_congr (fun j uv => stepVal_T_linear q j (g.act uv)),
      sumSt11_add, sumSt11_gsmul, sumSt11_gsmul]
  dsimp only [SL2Mod8.act]
  rw [hd.1, hd.2]
  ext <;> (simp only [gadd, gsmul, L1Val4, LiVal4]; ring)

/-- Exact generator bounds & vanishing properties (instant O(1) pure-kernel `decide`). -/
theorem sVal4_bound (g : SL2Mod8) : -1 ≤ sVal4 g ∧ sVal4 g ≤ 1 := by
  have h := g.det_eq
  unfold sVal4
  generalize g.a = a at h ⊢; generalize g.b = b at h ⊢
  generalize g.c = c at h ⊢; generalize g.d = d at h ⊢
  revert a b c d h; decide

theorem LVal4_norm_bound (g : SL2Mod8) : (L1Val4 g) ^ 2 + (LiVal4 g) ^ 2 ≤ 4 := by
  unfold L1Val4 LiVal4
  generalize g.a = a; generalize g.c = c
  revert a c; decide

theorem LVal4_odd_odd_zero (g : SL2Mod8) (ha : isOdd8 g.a = true) (hc : isOdd8 g.c = true) :
    L1Val4 g = 0 ∧ LiVal4 g = 0 := by
  unfold L1Val4 LiVal4
  generalize g.a = a at ha ⊢; generalize g.c = c at hc ⊢
  revert a c ha hc; decide

theorem LVal4_one_zero : L1Val4 SL2Mod8.one = 0 ∧ LiVal4 SL2Mod8.one = 0 := by decide

theorem LVal4_mul_T (g : SL2Mod8) (q : Fin 8) :
    L1Val4 (g.mul (SL2Mod8.T q)) = L1Val4 g ∧ LiVal4 (g.mul (SL2Mod8.T q)) = LiVal4 g := by
  have h1 : ∀ x y : Fin 8, add8 (mul8 x 1) (mul8 y 0) = x := by decide
  have ha : (g.mul (SL2Mod8.T q)).a = g.a := h1 g.a g.b
  have hc : (g.mul (SL2Mod8.T q)).c = g.c := h1 g.c g.d
  simp only [L1Val4, LiVal4, ha, hc, and_self]

theorem LVal4_mul_Dm1 (g : SL2Mod8) :
    L1Val4 (g.mul SL2Mod8.Dm1) = L1Val4 g ∧ LiVal4 (g.mul SL2Mod8.Dm1) = LiVal4 g := by
  have h : ∀ a c : Fin 8, L4Col1 (add8 (mul8 a 3) (mul8 0 0)) (add8 (mul8 c 3) (mul8 0 0)) = L4Col1 a c := by
    decide
  have h0 : ∀ x : Fin 8, mul8 x 0 = 0 := by decide
  simp only [L1Val4, LiVal4, SL2Mod8.mul, SL2Mod8.Dm1, h0]
  have h' := h g.a g.c
  simp only [h0] at h'
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

theorem LVal4_mul_Di (g : SL2Mod8) :
    L1Val4 (g.mul SL2Mod8.Di) = -L1Val4 g ∧ LiVal4 (g.mul SL2Mod8.Di) = -LiVal4 g := by
  have h : ∀ a c : Fin 8,
      (L4Col1 (add8 (mul8 a 4) 0) (add8 (mul8 c 4) 0)).1 = -(L4Col1 a c).1 ∧
      (L4Col1 (add8 (mul8 a 4) 0) (add8 (mul8 c 4) 0)).2 = -(L4Col1 a c).2 := by
    decide
  have h0 : ∀ x : Fin 8, mul8 x 0 = 0 := by decide
  simp only [L1Val4, LiVal4, SL2Mod8.mul, SL2Mod8.Di, h0]
  exact h g.a g.c

theorem LVal4_mul_Dmi (g : SL2Mod8) :
    L1Val4 (g.mul SL2Mod8.Dmi) = -L1Val4 g ∧ LiVal4 (g.mul SL2Mod8.Dmi) = -LiVal4 g := by
  have h : ∀ a c : Fin 8,
      (L4Col1 (add8 (mul8 a 6) 0) (add8 (mul8 c 6) 0)).1 = -(L4Col1 a c).1 ∧
      (L4Col1 (add8 (mul8 a 6) 0) (add8 (mul8 c 6) 0)).2 = -(L4Col1 a c).2 := by
    decide
  have h0 : ∀ x : Fin 8, mul8 x 0 = 0 := by decide
  simp only [L1Val4, LiVal4, SL2Mod8.mul, SL2Mod8.Dmi, h0]
  exact h g.a g.c

/-- The exact `1/4`-integral scaled 384-state cocycle `W_{4, g}(P) := (W_{128, g}(P)).1 / 32`. -/
def W4g (g : SL2Mod8) (P : SL2Zi) : ℤ := (W128g g P).1 / 32

private lemma W128g_word_div32 (w : List SL2Zi.Gen) (g : SL2Mod8) :
    ∃ k : ℤ, W128g g (SL2Zi.wordMat w) = (32 * k, 0) := by
  induction w generalizing g with
  | nil =>
    refine ⟨0, ?_⟩
    have h1 : SL2Zi.wordMat [] = 1 := rfl
    rw [h1, W128g, sumSt11_congr (fun j uv => evalMat_one j (g.act uv))]
    decide
  | cons gen gs ih =>
    simp only [SL2Zi.wordMat]
    rw [W128g_mul]
    obtain ⟨k2, hk2⟩ := ih (g.mul (mod8 (SL2Zi.genMat gen)))
    cases gen with
    | S =>
      refine ⟨sVal4 g + k2, ?_⟩
      simp only [SL2Zi.genMat] at hk2 ⊢
      rw [W128g_S_exact, hk2]
      ext <;> (simp only [gadd]; ring)
    | T q =>
      refine ⟨q.1 * L1Val4 g + q.2 * LiVal4 g + k2, ?_⟩
      simp only [SL2Zi.genMat] at hk2 ⊢
      rw [W128g_T_exact, hk2]
      ext <;> (simp only [gadd]; ring)

theorem W128g_eq_32_W4g (g : SL2Mod8) (P : SL2Zi) :
    W128g g P = (32 * W4g g P, 0) := by
  have hP := wordMat_factorSL2 P
  obtain ⟨k, hk⟩ := W128g_word_div32 (factorSL2 P) g
  rw [hP] at hk
  have hk_eq : W4g g P = k := by unfold W4g; rw [hk]; omega
  rw [hk_eq]; exact hk

theorem W4g_one_mat (g : SL2Mod8) : W4g g 1 = 0 := by
  have h : W128g g 1 = (0, 0) := by
    rw [W128g, sumSt11_congr (fun j uv => evalMat_one j (g.act uv))]; decide
  unfold W4g; rw [h]; rfl

theorem W4g_S (g : SL2Mod8) : W4g g SL2Zi.S = sVal4 g := by
  unfold W4g; rw [W128g_S_exact]; omega

theorem W4g_T (g : SL2Mod8) (q : GInt) :
    W4g g (SL2Zi.T q) = q.1 * L1Val4 g + q.2 * LiVal4 g := by
  unfold W4g; rw [W128g_T_exact]; omega

theorem W4g_mul (g : SL2Mod8) (P Q : SL2Zi) :
    W4g g (P * Q) = W4g g P + W4g (g.mul (mod8 P)) Q := by
  have h := W128g_mul g P Q
  rw [W128g_eq_32_W4g g (P * Q), W128g_eq_32_W4g g P, W128g_eq_32_W4g (g.mul (mod8 P)) Q] at h
  have h1 := congrArg Prod.fst h
  dsimp only [gadd] at h1
  omega

theorem W4g_one_eq_four_KPlus (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    W4g SL2Mod8.one M = 4 * KPlusMat M := by
  have h1 := W128g_eq_32_W4g SL2Mod8.one M
  rw [W128g_one, gaussian_unconditional_integrality M ha hc] at h1
  have hf := congrArg Prod.fst h1
  dsimp only at hf
  omega

/-! ## 3. Vanishing on Diagonal Units, 8-Fold Left Symmetry, and Conjugation -/

private lemma checkDuZero_all (a b c d : Fin 8) (hdet : isDet1 a b c d = true) :
    let g : SL2Mod8 := ⟨a, b, c, d, hdet⟩
    let g1 := g.mul SL2Mod8.S
    let g_i2 := g1.mul (SL2Mod8.T 4)
    let g_i3 := g_i2.mul SL2Mod8.S
    let g_i4 := g_i3.mul (SL2Mod8.T 6)
    let g_i5 := g_i4.mul SL2Mod8.S
    let g_m2 := g1.mul (SL2Mod8.T 6)
    let g_m3 := g_m2.mul SL2Mod8.S
    let g_m4 := g_m3.mul (SL2Mod8.T 4)
    let g_m5 := g_m4.mul SL2Mod8.S
    sVal4 g + sVal4 g1 = 0 ∧
    sVal4 g + LiVal4 g1 + sVal4 g_i2 - LiVal4 g_i3 + sVal4 g_i4 + LiVal4 g_i5 = 0 ∧
    sVal4 g - LiVal4 g1 + sVal4 g_m2 + LiVal4 g_m3 + sVal4 g_m4 - LiVal4 g_m5 = 0 := by
  revert a b c d hdet; decide

theorem W4g_Du_zero (g : SL2Mod8) :
    W4g g SL2Zi.Dm1 = 0 ∧ W4g g SL2Zi.Di = 0 ∧ W4g g SL2Zi.Dmi = 0 := by
  have h := checkDuZero_all g.a g.b g.c g.d g.det_eq
  have hDm1_eq : SL2Zi.Dm1 = SL2Zi.S * SL2Zi.S := by ext <;> decide
  have hDi_eq : SL2Zi.Di =
      SL2Zi.S * SL2Zi.T (0, 1) * SL2Zi.S * SL2Zi.T (0, -1) * SL2Zi.S * SL2Zi.T (0, 1) := by
    ext <;> decide
  have hDmi_eq : SL2Zi.Dmi =
      SL2Zi.S * SL2Zi.T (0, -1) * SL2Zi.S * SL2Zi.T (0, 1) * SL2Zi.S * SL2Zi.T (0, -1) := by
    ext <;> decide
  have hi4 : idx8 (0, 1) = 4 := by decide
  have hi6 : idx8 (0, -1) = 6 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hDm1_eq, W4g_mul, W4g_S, W4g_S, mod8_S]; exact h.1
  · rw [hDi_eq]
    simp only [W4g_mul, W4g_S, W4g_T, mod8_mul, mod8_S, mod8_T, hi4, hi6, ← SL2Mod8.mul_assoc]
    linarith [h.2.1]
  · rw [hDmi_eq]
    simp only [W4g_mul, W4g_S, W4g_T, mod8_mul, mod8_S, mod8_T, hi4, hi6, ← SL2Mod8.mul_assoc]
    linarith [h.2.2]

private lemma sVal4_left_S (g : SL2Mod8) : sVal4 (SL2Mod8.S.mul g) = sVal4 g := by
  have hS1 : ∀ x y z w : Fin 8,
      deltaS (mul8 (add8 (mul8 0 x) (mul8 3 z)) (add8 (mul8 0 y) (mul8 3 w))) = deltaS (mul8 z w) := by
    decide
  have hS2 : ∀ x y z w : Fin 8,
      deltaS (mul8 (add8 (mul8 1 x) (mul8 0 z)) (add8 (mul8 1 y) (mul8 0 w))) = deltaS (mul8 x y) := by
    decide
  simp only [sVal4, SL2Mod8.mul, SL2Mod8.S]
  rw [hS1, hS2]; ring

private lemma L1Val4_left_S (g : SL2Mod8) : L1Val4 (SL2Mod8.S.mul g) = L1Val4 g := by
  have h : ∀ a c : Fin 8,
      (L4Col1 (add8 (mul8 0 a) (mul8 3 c)) (add8 (mul8 1 a) (mul8 0 c))).1 = (L4Col1 a c).1 := by
    decide
  simp only [L1Val4, SL2Mod8.mul, SL2Mod8.S]
  exact h g.a g.c

private lemma LiVal4_left_S (g : SL2Mod8) : LiVal4 (SL2Mod8.S.mul g) = LiVal4 g := by
  have h : ∀ a c : Fin 8,
      (L4Col1 (add8 (mul8 0 a) (mul8 3 c)) (add8 (mul8 1 a) (mul8 0 c))).2 = (L4Col1 a c).2 := by
    decide
  simp only [LiVal4, SL2Mod8.mul, SL2Mod8.S]
  exact h g.a g.c

private lemma sVal4_left_Di (g : SL2Mod8) : sVal4 (SL2Mod8.Di.mul g) = -sVal4 g := by
  have h1 : ∀ x y z w : Fin 8,
      deltaS (mul8 (add8 (mul8 4 x) (mul8 0 z)) (add8 (mul8 4 y) (mul8 0 w))) = -deltaS (mul8 x y) := by
    decide
  have h2 : ∀ x y z w : Fin 8,
      deltaS (mul8 (add8 (mul8 0 x) (mul8 6 z)) (add8 (mul8 0 y) (mul8 6 w))) = -deltaS (mul8 z w) := by
    decide
  simp only [sVal4, SL2Mod8.mul, SL2Mod8.Di]
  rw [h1, h2]; ring

private lemma L1Val4_left_Di (g : SL2Mod8) : L1Val4 (SL2Mod8.Di.mul g) = -L1Val4 g := by
  have h : ∀ a c : Fin 8,
      (L4Col1 (add8 (mul8 4 a) (mul8 0 c)) (add8 (mul8 0 a) (mul8 6 c))).1 = -(L4Col1 a c).1 := by
    decide
  simp only [L1Val4, SL2Mod8.mul, SL2Mod8.Di]
  exact h g.a g.c

private lemma LiVal4_left_Di (g : SL2Mod8) : LiVal4 (SL2Mod8.Di.mul g) = -LiVal4 g := by
  have h : ∀ a c : Fin 8,
      (L4Col1 (add8 (mul8 4 a) (mul8 0 c)) (add8 (mul8 0 a) (mul8 6 c))).2 = -(L4Col1 a c).2 := by
    decide
  simp only [LiVal4, SL2Mod8.mul, SL2Mod8.Di]
  exact h g.a g.c

private lemma sVal4_conj (g : SL2Mod8) : sVal4 g.conjMat8 = -sVal4 g := by
  have h : ∀ x y : Fin 8, deltaS (mul8 (conj8 x) (conj8 y)) = -deltaS (mul8 x y) := by decide
  simp only [sVal4, SL2Mod8.conjMat8, h]; ring

private lemma L1Val4_conj (g : SL2Mod8) : L1Val4 g.conjMat8 = -L1Val4 g := by
  have h : ∀ a c : Fin 8, (L4Col1 (conj8 a) (conj8 c)).1 = -(L4Col1 a c).1 := by decide
  simp only [L1Val4, SL2Mod8.conjMat8]
  exact h g.a g.c

private lemma LiVal4_conj (g : SL2Mod8) : LiVal4 g.conjMat8 = LiVal4 g := by
  have h : ∀ a c : Fin 8, (L4Col1 (conj8 a) (conj8 c)).2 = (L4Col1 a c).2 := by decide
  simp only [LiVal4, SL2Mod8.conjMat8]
  exact h g.a g.c

private lemma W4g_word_left_S (w : List SL2Zi.Gen) (g : SL2Mod8) :
    W4g (SL2Mod8.S.mul g) (SL2Zi.wordMat w) = W4g g (SL2Zi.wordMat w) := by
  induction w generalizing g with
  | nil => simp only [SL2Zi.wordMat, W4g_one_mat]
  | cons gen gs ih =>
    simp only [SL2Zi.wordMat, W4g_mul, SL2Mod8.mul_assoc]
    rw [ih]
    cases gen with
    | S => simp only [SL2Zi.genMat, W4g_S, sVal4_left_S]
    | T q => simp only [SL2Zi.genMat, W4g_T, L1Val4_left_S, LiVal4_left_S]

theorem W4g_left_S (g : SL2Mod8) (P : SL2Zi) :
    W4g (SL2Mod8.S.mul g) P = W4g g P := by
  rw [← wordMat_factorSL2 P]; exact W4g_word_left_S (factorSL2 P) g

private lemma W4g_word_left_Di (w : List SL2Zi.Gen) (g : SL2Mod8) :
    W4g (SL2Mod8.Di.mul g) (SL2Zi.wordMat w) = -W4g g (SL2Zi.wordMat w) := by
  induction w generalizing g with
  | nil => simp only [SL2Zi.wordMat, W4g_one_mat, neg_zero]
  | cons gen gs ih =>
    simp only [SL2Zi.wordMat, W4g_mul, SL2Mod8.mul_assoc]
    rw [ih]
    cases gen with
    | S => simp only [SL2Zi.genMat, W4g_S, sVal4_left_Di]; ring
    | T q => simp only [SL2Zi.genMat, W4g_T, L1Val4_left_Di, LiVal4_left_Di]; ring

theorem W4g_left_Di (g : SL2Mod8) (P : SL2Zi) :
    W4g (SL2Mod8.Di.mul g) P = -W4g g P := by
  rw [← wordMat_factorSL2 P]; exact W4g_word_left_Di (factorSL2 P) g

private lemma W4g_word_conj (w : List SL2Zi.Gen) (g : SL2Mod8) :
    W4g g.conjMat8 (conjMat (SL2Zi.wordMat w)) = -W4g g (SL2Zi.wordMat w) := by
  induction w generalizing g with
  | nil =>
    have h1 : conjMat 1 = 1 := by ext <;> decide
    simp only [SL2Zi.wordMat, h1, W4g_one_mat, neg_zero]
  | cons gen gs ih =>
    simp only [SL2Zi.wordMat, conjMat_mul, W4g_mul, mod8_conjMat, ← SL2Mod8.conjMat8_mul]
    rw [ih]
    cases gen with
    | S => simp only [SL2Zi.genMat, conjMat_S, W4g_S, sVal4_conj]; ring
    | T q => simp only [SL2Zi.genMat, conjMat_T, W4g_T, gconj, L1Val4_conj, LiVal4_conj]; ring

theorem W4g_conj (g : SL2Mod8) (P : SL2Zi) :
    W4g g.conjMat8 (conjMat P) = -W4g g P := by
  rw [← wordMat_factorSL2 P]; exact W4g_word_conj (factorSL2 P) g

/-- The 8-element left-symmetry subgroup `H_8 = ⟨S, D_i⟩` of `SL_2(Z[i]/(2+2i))`,
tagged by sign (`false` = `+1`, `true` = `-1`). -/
def leftSymGroup : List (SL2Mod8 × Bool) := [
  (SL2Mod8.one, false),
  (SL2Mod8.S, false),
  (SL2Mod8.S.mul SL2Mod8.S, false),
  (SL2Mod8.S.mul (SL2Mod8.S.mul SL2Mod8.S), false),
  (SL2Mod8.Di, true),
  (SL2Mod8.Di.mul SL2Mod8.S, true),
  (SL2Mod8.Di.mul (SL2Mod8.S.mul SL2Mod8.S), true),
  (SL2Mod8.Di.mul (SL2Mod8.S.mul (SL2Mod8.S.mul SL2Mod8.S)), true)
]

/-- Explicit list of the 48 canonical orbit representatives of `SL_2(Z[i]/(2+2i))` modulo `H_8`. -/
def orbitReps48 : List SL2Mod8 := [
  ⟨0, 1, 3, 0, by decide⟩, ⟨0, 1, 3, 1, by decide⟩, ⟨0, 1, 3, 2, by decide⟩, ⟨0, 1, 3, 3, by decide⟩, ⟨0, 1, 3, 4, by decide⟩, ⟨0, 1, 3, 5, by decide⟩,
  ⟨0, 1, 3, 6, by decide⟩, ⟨0, 1, 3, 7, by decide⟩, ⟨1, 0, 1, 1, by decide⟩, ⟨1, 0, 2, 1, by decide⟩, ⟨1, 0, 3, 1, by decide⟩, ⟨1, 0, 4, 1, by decide⟩,
  ⟨1, 0, 5, 1, by decide⟩, ⟨1, 0, 6, 1, by decide⟩, ⟨1, 0, 7, 1, by decide⟩, ⟨1, 1, 1, 2, by decide⟩, ⟨1, 1, 2, 3, by decide⟩, ⟨1, 1, 4, 5, by decide⟩,
  ⟨1, 1, 5, 6, by decide⟩, ⟨1, 1, 6, 7, by decide⟩, ⟨1, 1, 7, 4, by decide⟩, ⟨1, 2, 1, 3, by decide⟩, ⟨1, 2, 2, 1, by decide⟩, ⟨1, 2, 4, 3, by decide⟩,
  ⟨1, 2, 5, 1, by decide⟩, ⟨1, 2, 6, 3, by decide⟩, ⟨1, 2, 7, 1, by decide⟩, ⟨1, 3, 2, 3, by decide⟩, ⟨1, 3, 4, 7, by decide⟩, ⟨1, 3, 5, 6, by decide⟩,
  ⟨1, 3, 6, 5, by decide⟩, ⟨1, 3, 7, 4, by decide⟩, ⟨1, 4, 1, 5, by decide⟩, ⟨1, 4, 2, 3, by decide⟩, ⟨1, 4, 3, 7, by decide⟩, ⟨1, 4, 5, 4, by decide⟩,
  ⟨1, 4, 7, 6, by decide⟩, ⟨1, 5, 1, 6, by decide⟩, ⟨1, 5, 2, 1, by decide⟩, ⟨1, 5, 5, 3, by decide⟩, ⟨1, 5, 7, 3, by decide⟩, ⟨1, 6, 1, 7, by decide⟩,
  ⟨1, 6, 2, 3, by decide⟩, ⟨1, 6, 5, 4, by decide⟩, ⟨1, 6, 7, 6, by decide⟩, ⟨1, 7, 2, 1, by decide⟩, ⟨1, 7, 5, 3, by decide⟩, ⟨1, 7, 7, 3, by decide⟩
]

theorem card_orbitReps48 : orbitReps48.length = 48 := by decide

lemma W4g_leftSym_action (g : SL2Mod8) (hs : SL2Mod8 × Bool) (hmem : hs ∈ leftSymGroup) (P : SL2Zi) :
    W4g (hs.1.mul g) P = if hs.2 then -W4g g P else W4g g P := by
  simp only [leftSymGroup, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [SL2Mod8.one_mul]
  · simp [W4g_left_S]
  · simp [SL2Mod8.mul_assoc, W4g_left_S]
  · simp [SL2Mod8.mul_assoc, W4g_left_S]
  · simp [W4g_left_Di]
  · simp [SL2Mod8.mul_assoc, W4g_left_Di, W4g_left_S]
  · simp [SL2Mod8.mul_assoc, W4g_left_Di, W4g_left_S]
  · simp [SL2Mod8.mul_assoc, W4g_left_Di, W4g_left_S]

lemma LVal4_leftSym_action (g : SL2Mod8) (hs : SL2Mod8 × Bool) (hmem : hs ∈ leftSymGroup) :
    L1Val4 (hs.1.mul g) = (if hs.2 then -L1Val4 g else L1Val4 g) ∧
    LiVal4 (hs.1.mul g) = (if hs.2 then -LiVal4 g else LiVal4 g) := by
  have h1 := W4g_leftSym_action g hs hmem (SL2Zi.T (1, 0))
  have h2 := W4g_leftSym_action g hs hmem (SL2Zi.T (0, 1))
  simp only [W4g_T, one_mul, zero_mul, add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

private lemma hasOrbitRep_all (a b c d : Fin 8) (hdet : isDet1 a b c d = true) :
    leftSymGroup.any (fun hs => orbitReps48.contains (hs.1.mul ⟨a, b, c, d, hdet⟩)) = true := by
  revert a b c d hdet; decide

theorem exists_orbitRep48 (g : SL2Mod8) :
    ∃ r ∈ orbitReps48, ∃ hs ∈ leftSymGroup, hs.1.mul g = r := by
  have h := hasOrbitRep_all g.a g.b g.c g.d g.det_eq
  rw [List.any_eq_true] at h
  obtain ⟨hs, hhs, hcont⟩ := h
  rw [List.contains_iff_mem] at hcont
  exact ⟨hs.1.mul g, hcont, hs, hhs, rfl⟩

/-! ## 3. Exact 384-State Enumeration, Distribution Counts, and 48-Orbit Partition -/

private def rowStates8 (a : Fin 8) : List SL2Mod8 :=
  (List.finRange 8).flatMap fun b =>
    (List.finRange 8).flatMap fun c =>
      (List.finRange 8).filterMap fun d =>
        if h : isDet1 a b c d = true then some ⟨a, b, c, d, h⟩ else none

/-- Complete duplicate-free enumeration of all 384 elements of `SL_2(Z[i]/(2+2i))`. -/
def allSL2Mod8 : List SL2Mod8 :=
  (List.finRange 8).flatMap rowStates8

private def fin8List : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

private lemma finRange8_eq : List.finRange 8 = fin8List := by decide

private def rowCountP (a : Fin 8) (q : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Bool) : Nat :=
  (fin8List.map fun b =>
    (fin8List.map fun c =>
      fin8List.countP fun d => isDet1 a b c d && q a b c d).sum).sum

private lemma countP_rowStates8 (a : Fin 8) (p : SL2Mod8 → Bool)
    (q : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Bool)
    (hpq : ∀ g : SL2Mod8, p g = q g.a g.b g.c g.d) :
    (rowStates8 a).countP p = rowCountP a q := by
  unfold rowStates8 rowCountP
  rw [finRange8_eq]
  rw [List.countP_flatMap]; congr 1; apply List.map_congr_left; intro b _
  simp only [Function.comp_apply]
  rw [List.countP_flatMap]; congr 1; apply List.map_congr_left; intro c _
  simp only [Function.comp_apply]
  induction fin8List with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.filterMap_cons, List.countP_cons]
    by_cases h : isDet1 a b c d = true
    · simp only [h, ↓reduceDIte, List.countP_cons, Bool.true_and, hpq, ih]
    · have hf : isDet1 a b c d = false := Bool.eq_false_iff.mpr h
      rw [dite_eq_right_of_eq_false (eq_false h)]
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]

private lemma sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma sum_map_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum =
      (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction l2 with
    | nil => rfl
    | cons b bs ih => rw [List.map_cons, List.sum_cons, ← ih, Nat.zero_add]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← sum_map_add]

private def countDet1Col (a c : Fin 8) : Nat :=
  fin8List.foldl (fun acc2 b =>
    fin8List.foldl (fun acc4 d =>
      if isDet1 a b c d then acc4 + 1 else acc4) acc2) 0

private lemma foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma foldl_countP_shift {α : Type} (l : List α) (p : α → Bool) (init : Nat) :
    l.foldl (fun acc x => if p x then acc + 1 else acc) init = init + l.countP p := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.countP_cons]
    cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte, ih] <;> omega

private lemma countDet1Col_eq_sum (a c : Fin 8) :
    countDet1Col a c = (fin8List.map fun b => fin8List.countP fun d => isDet1 a b c d).sum := by
  unfold countDet1Col
  have hinner : ∀ acc b,
      fin8List.foldl (fun acc4 d => if isDet1 a b c d then acc4 + 1 else acc4) acc =
      acc + fin8List.countP (fun d => isDet1 a b c d) := fun acc b =>
    foldl_countP_shift fin8List (fun d => isDet1 a b c d) acc
  simp only [hinner]
  rw [foldl_add_shift, Nat.zero_add]

private lemma countDet1Col_row (a : Fin 8) :
    fin8List.all (fun c => countDet1Col a c == (if isOdd8 a || isOdd8 c then 8 else 0)) = true := by
  fin_cases a <;> decide

private lemma countDet1Col_eq (a c : Fin 8) :
    countDet1Col a c = if isOdd8 a || isOdd8 c then 8 else 0 := by
  have h := List.all_eq_true.mp (countDet1Col_row a) c (by rw [← finRange8_eq]; exact List.mem_finRange c)
  exact beq_iff_eq.mp h

private lemma countP_rowStates8_col (a : Fin 8) (p : SL2Mod8 → Bool) (q : Fin 8 → Fin 8 → Bool)
    (hpq : ∀ g : SL2Mod8, p g = q g.a g.c) :
    (rowStates8 a).countP p = (fin8List.map fun c => if q a c then countDet1Col a c else 0).sum := by
  rw [countP_rowStates8 a p (fun a _ c _ => q a c) hpq]
  unfold rowCountP
  have h1 : ∀ b c,
      (fin8List.countP fun d => isDet1 a b c d && q a c) =
      if q a c then fin8List.countP (fun d => isDet1 a b c d) else 0 := by
    intro b c
    cases hq : q a c
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.countP_false]; rfl
    · simp only [Bool.and_true, ↓reduceIte]
  simp only [h1]
  rw [sum_map_swap]
  congr 1; apply List.map_congr_left; intro c _
  cases hq : q a c
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte, ← countDet1Col_eq_sum]

private lemma rowStates8_length (a : Fin 8) :
    (rowStates8 a).length = if isOdd8 a then 64 else 32 := by
  rw [← List.countP_true]
  rw [countP_rowStates8_col a (fun _ => true) (fun _ _ => true) (fun _ => rfl)]
  simp only [↓reduceIte, countDet1Col_eq]
  fin_cases a <;> decide

theorem allSL2Mod8_length : allSL2Mod8.length = 384 := by
  unfold allSL2Mod8
  rw [finRange8_eq]
  unfold fin8List
  simp only [List.length_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    rowStates8_length]
  decide

theorem mem_allSL2Mod8 (g : SL2Mod8) : g ∈ allSL2Mod8 := by
  unfold allSL2Mod8 rowStates8
  refine List.mem_flatMap.mpr ⟨g.a, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨g.b, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨g.c, List.mem_finRange _, ?_⟩
  refine List.mem_filterMap.mpr ⟨g.d, List.mem_finRange _, ?_⟩
  simp [g.det_eq]

private lemma mem_rowStates8_a {a : Fin 8} {g : SL2Mod8} (h : g ∈ rowStates8 a) : g.a = a := by
  unfold rowStates8 at h
  rcases List.mem_flatMap.mp h with ⟨b, _, hb⟩
  rcases List.mem_flatMap.mp hb with ⟨c, _, hc⟩
  rcases List.mem_filterMap.mp hc with ⟨d, _, hd⟩
  split_ifs at hd with hdet
  injection hd with hEq; rw [← hEq]

private lemma rowStates8_nodup (a : Fin 8) : (rowStates8 a).Nodup := by
  unfold rowStates8
  rw [List.nodup_flatMap]
  refine ⟨fun b _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · refine List.Nodup.filterMap ?_ (List.nodup_finRange 8)
      intro d1 d2 g h1 h2
      split_ifs at h1 h2 with hd1 hd2
      · simp only [Option.mem_def, Option.some.injEq] at h1 h2
        have hEq : (⟨a, b, c, d1, hd1⟩ : SL2Mod8) = ⟨a, b, c, d2, hd2⟩ := h1.trans h2.symm
        exact congrArg SL2Mod8.d hEq
      · simp at h2
      · simp at h1
      · simp at h1
    · refine List.Pairwise.imp (fun {c1 c2} hne => ?_) (List.nodup_finRange 8)
      intro g hg1 hg2
      rcases List.mem_filterMap.mp hg1 with ⟨d1, _, hd1⟩
      rcases List.mem_filterMap.mp hg2 with ⟨d2, _, hd2⟩
      split_ifs at hd1 hd2 with h1 h2
      injection hd1 with e1; injection hd2 with e2
      have hc1 : g.c = c1 := by rw [← e1]
      have hc2 : g.c = c2 := by rw [← e2]
      exact hne (hc1.symm.trans hc2)
  · refine List.Pairwise.imp (fun {b1 b2} hne => ?_) (List.nodup_finRange 8)
    intro g hg1 hg2
    rcases List.mem_flatMap.mp hg1 with ⟨c1, _, hc1⟩
    rcases List.mem_filterMap.mp hc1 with ⟨d1, _, hd1⟩
    rcases List.mem_flatMap.mp hg2 with ⟨c2, _, hc2⟩
    rcases List.mem_filterMap.mp hc2 with ⟨d2, _, hd2⟩
    split_ifs at hd1 hd2 with h1 h2
    injection hd1 with e1; injection hd2 with e2
    have hb1 : g.b = b1 := by rw [← e1]
    have hb2 : g.b = b2 := by rw [← e2]
    exact hne (hb1.symm.trans hb2)

theorem allSL2Mod8_nodup : allSL2Mod8.Nodup := by
  unfold allSL2Mod8
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => rowStates8_nodup a, ?_⟩
  refine List.Pairwise.imp (fun {a1 a2} hne => ?_) (List.nodup_finRange 8)
  intro g h1 h2
  exact hne ((mem_rowStates8_a h1).symm.trans (mem_rowStates8_a h2))

private lemma countP_allSL2Mod8 (p : SL2Mod8 → Bool) :
    allSL2Mod8.countP p =
      (rowStates8 0).countP p + (rowStates8 1).countP p +
      (rowStates8 2).countP p + (rowStates8 3).countP p +
      (rowStates8 4).countP p + (rowStates8 5).countP p +
      (rowStates8 6).countP p + (rowStates8 7).countP p := by
  unfold allSL2Mod8
  rw [finRange8_eq]
  unfold fin8List
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.countP_append]
  omega

@[inline] private def isSm1 (x y : Fin 8) : Bool :=
  (x == 4 && y != 4 && y != 6) || (y == 4 && x != 4 && x != 6)

@[inline] private def isSp1 (x y : Fin 8) : Bool :=
  (x == 6 && y != 4 && y != 6) || (y == 6 && x != 4 && x != 6)

private lemma isSm1_iff (x y : Fin 8) : (deltaS x + deltaS y == -1) = isSm1 x y := by
  revert x y; decide

private lemma isSp1_iff (x y : Fin 8) : (deltaS x + deltaS y == 1) = isSp1 x y := by
  revert x y; decide

private def cellCountPFold (a b : Fin 8) (q : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Bool) : Nat :=
  fin8List.foldl (fun acc3 c =>
    fin8List.foldl (fun acc4 d =>
      if isDet1 a b c d && q a b c d then acc4 + 1 else acc4) acc3) 0

private def rowCountPFold (a : Fin 8) (q : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Bool) : Nat :=
  cellCountPFold a 0 q + cellCountPFold a 1 q + cellCountPFold a 2 q + cellCountPFold a 3 q +
  cellCountPFold a 4 q + cellCountPFold a 5 q + cellCountPFold a 6 q + cellCountPFold a 7 q

private lemma cellCountPFold_eq (a b : Fin 8) (q : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Bool) :
    cellCountPFold a b q = (fin8List.map fun c => fin8List.countP fun d => isDet1 a b c d && q a b c d).sum := by
  unfold cellCountPFold
  have h1 : ∀ acc c,
      fin8List.foldl (fun acc4 d => if isDet1 a b c d && q a b c d then acc4 + 1 else acc4) acc =
      acc + fin8List.countP (fun d => isDet1 a b c d && q a b c d) := fun acc c =>
    foldl_countP_shift fin8List (fun d => isDet1 a b c d && q a b c d) acc
  simp only [h1]
  rw [foldl_add_shift, Nat.zero_add]

private lemma rowCountPFold_eq (a : Fin 8) (q : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Bool) :
    rowCountPFold a q = rowCountP a q := by
  unfold rowCountPFold rowCountP
  simp only [cellCountPFold_eq]
  change _ = (([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map fun b =>
    (fin8List.map fun c => fin8List.countP fun d => isDet1 a b c d && q a b c d).sum).sum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private lemma sVal4_row_m1 (a : Fin 8) :
    (rowStates8 a).countP (fun g => sVal4 g == -1) = if isOdd8 a then 12 else 4 := by
  rw [countP_rowStates8 a (fun g => sVal4 g == -1) (fun a b c d => isSm1 (mul8 a b) (mul8 c d))
    (fun g => isSm1_iff (mul8 g.a g.b) (mul8 g.c g.d)), ← rowCountPFold_eq]
  fin_cases a <;> decide

private lemma sVal4_row_p1 (a : Fin 8) :
    (rowStates8 a).countP (fun g => sVal4 g == 1) = if isOdd8 a then 12 else 4 := by
  rw [countP_rowStates8 a (fun g => sVal4 g == 1) (fun a b c d => isSp1 (mul8 a b) (mul8 c d))
    (fun g => isSp1_iff (mul8 g.a g.b) (mul8 g.c g.d)), ← rowCountPFold_eq]
  fin_cases a <;> decide

private lemma countP_three_partition {α : Type} (l : List α) (p1 p2 p3 : α → Bool)
    (hpart : ∀ x ∈ l,
      (p1 x = true ∧ p2 x = false ∧ p3 x = false) ∨
      (p1 x = false ∧ p2 x = true ∧ p3 x = false) ∨
      (p1 x = false ∧ p2 x = false ∧ p3 x = true)) :
    l.countP p1 + l.countP p2 + l.countP p3 = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := hpart x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hpart y (List.mem_cons_of_mem _ hy))
    simp only [List.countP_cons, List.length_cons]
    rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Exact distribution of `sVal4` over all 384 states: `(-1: 64, 0: 256, 1: 64)`. -/
theorem sVal4_counts_exact :
    allSL2Mod8.countP (fun g => sVal4 g == -1) = 64 ∧
    allSL2Mod8.countP (fun g => sVal4 g == 0) = 256 ∧
    allSL2Mod8.countP (fun g => sVal4 g == 1) = 64 := by
  have hm1 : allSL2Mod8.countP (fun g => sVal4 g == -1) = 64 := by
    rw [countP_allSL2Mod8]; simp only [sVal4_row_m1]; decide
  have hp1 : allSL2Mod8.countP (fun g => sVal4 g == 1) = 64 := by
    rw [countP_allSL2Mod8]; simp only [sVal4_row_p1]; decide
  have hsum : allSL2Mod8.countP (fun g => sVal4 g == -1) +
      allSL2Mod8.countP (fun g => sVal4 g == 0) +
      allSL2Mod8.countP (fun g => sVal4 g == 1) = 384 := by
    rw [← allSL2Mod8_length]
    apply countP_three_partition
    intro g _
    have hb := sVal4_bound g
    rcases (by omega : sVal4 g = -1 ∨ sVal4 g = 0 ∨ sVal4 g = 1) with h | h | h <;>
      simp [h]
  exact ⟨hm1, by omega, hp1⟩

private lemma countP_allSL2Mod8_col (p : SL2Mod8 → Bool) (q : Fin 8 → Fin 8 → Bool)
    (hpq : ∀ g : SL2Mod8, p g = q g.a g.c) :
    allSL2Mod8.countP p =
      (fin8List.map fun a =>
        (fin8List.map fun c => if q a c then (if isOdd8 a || isOdd8 c then 8 else 0) else 0).sum).sum := by
  rw [countP_allSL2Mod8]
  simp only [countP_rowStates8_col _ p q hpq, countDet1Col_eq]
  unfold fin8List
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Exact distribution of `(L1Val4 g, LiVal4 g)` over all 384 states:
`(0, 0)` occurs 192 times and each of `(0, ±2), (±1, ±1)` occurs 32 times (proving BOTH exact
7-value image equality and exact state frequencies). -/
theorem LVal4_counts_exact :
    allSL2Mod8.countP (fun g => L1Val4 g == 0 && LiVal4 g == 0) = 192 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == 0 && LiVal4 g == 2) = 32 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == 0 && LiVal4 g == -2) = 32 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == 1 && LiVal4 g == 1) = 32 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == 1 && LiVal4 g == -1) = 32 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == -1 && LiVal4 g == 1) = 32 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == -1 && LiVal4 g == -1) = 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [countP_allSL2Mod8_col (fun g => L1Val4 g == 0 && LiVal4 g == 0)
      (fun a c => (L4Col1 a c).1 == 0 && (L4Col1 a c).2 == 0) (fun _ => rfl)]; decide
  · rw [countP_allSL2Mod8_col (fun g => L1Val4 g == 0 && LiVal4 g == 2)
      (fun a c => (L4Col1 a c).1 == 0 && (L4Col1 a c).2 == 2) (fun _ => rfl)]; decide
  · rw [countP_allSL2Mod8_col (fun g => L1Val4 g == 0 && LiVal4 g == -2)
      (fun a c => (L4Col1 a c).1 == 0 && (L4Col1 a c).2 == -2) (fun _ => rfl)]; decide
  · rw [countP_allSL2Mod8_col (fun g => L1Val4 g == 1 && LiVal4 g == 1)
      (fun a c => (L4Col1 a c).1 == 1 && (L4Col1 a c).2 == 1) (fun _ => rfl)]; decide
  · rw [countP_allSL2Mod8_col (fun g => L1Val4 g == 1 && LiVal4 g == -1)
      (fun a c => (L4Col1 a c).1 == 1 && (L4Col1 a c).2 == -1) (fun _ => rfl)]; decide
  · rw [countP_allSL2Mod8_col (fun g => L1Val4 g == -1 && LiVal4 g == 1)
      (fun a c => (L4Col1 a c).1 == -1 && (L4Col1 a c).2 == 1) (fun _ => rfl)]; decide
  · rw [countP_allSL2Mod8_col (fun g => L1Val4 g == -1 && LiVal4 g == -1)
      (fun a c => (L4Col1 a c).1 == -1 && (L4Col1 a c).2 == -1) (fun _ => rfl)]; decide

private lemma mul8_comm (x y : Fin 8) : mul8 x y = mul8 y x := by revert x y; decide
private lemma add8_comm (x y : Fin 8) : add8 x y = add8 y x := by revert x y; decide
private lemma mul8_neg8_right (x y : Fin 8) : mul8 x (neg8 y) = neg8 (mul8 x y) := by revert x y; decide
private lemma mul8_neg8_left (x y : Fin 8) : mul8 (neg8 x) y = neg8 (mul8 x y) := by revert x y; decide
private lemma add8_neg8_self (x : Fin 8) : add8 x (neg8 x) = 0 := by revert x; decide
private lemma neg8_neg8 (x : Fin 8) : neg8 (neg8 x) = x := by revert x; decide

private def inv8 (g : SL2Mod8) : SL2Mod8 :=
  ⟨g.d, neg8 g.b, neg8 g.c, g.a, by
    have h := g.det_eq
    unfold isDet1 at h ⊢
    rw [beq_iff_eq] at h ⊢
    rw [mul8_comm g.d g.a, mul8_neg8_left, mul8_neg8_right, neg8_neg8]
    exact h⟩

private lemma mul_inv8_self (g : SL2Mod8) : g.mul (inv8 g) = SL2Mod8.one := by
  have h := g.det_eq
  unfold isDet1 at h
  rw [beq_iff_eq] at h
  apply SL2Mod8.ext
  · change add8 (mul8 g.a g.d) (mul8 g.b (neg8 g.c)) = 1
    rw [mul8_neg8_right]; exact h
  · change add8 (mul8 g.a (neg8 g.b)) (mul8 g.b g.a) = 0
    rw [mul8_neg8_right, mul8_comm g.b g.a, add8_comm, add8_neg8_self]
  · change add8 (mul8 g.c g.d) (mul8 g.d (neg8 g.c)) = 0
    rw [mul8_neg8_right, mul8_comm g.d g.c, add8_neg8_self]
  · change add8 (mul8 g.c (neg8 g.b)) (mul8 g.d g.a) = 1
    rw [mul8_neg8_right, mul8_comm g.c g.b, mul8_comm g.d g.a, add8_comm]; exact h

private lemma inv8_mul_self (g : SL2Mod8) : (inv8 g).mul g = SL2Mod8.one := by
  have h := g.det_eq
  unfold isDet1 at h
  rw [beq_iff_eq] at h
  apply SL2Mod8.ext
  · change add8 (mul8 g.d g.a) (mul8 (neg8 g.b) g.c) = 1
    rw [mul8_comm g.d g.a, mul8_neg8_left]; exact h
  · change add8 (mul8 g.d g.b) (mul8 (neg8 g.b) g.d) = 0
    rw [mul8_neg8_left, mul8_comm g.b g.d, add8_neg8_self]
  · change add8 (mul8 (neg8 g.c) g.a) (mul8 g.a g.c) = 0
    rw [mul8_neg8_left, mul8_comm g.c g.a, add8_comm, add8_neg8_self]
  · change add8 (mul8 (neg8 g.c) g.b) (mul8 g.a g.d) = 1
    rw [mul8_neg8_left, mul8_comm g.c g.b, add8_comm]; exact h

private abbrev Raw8 := Fin 8 × Fin 8 × Fin 8 × Fin 8

@[inline] private def toRaw8 (g : SL2Mod8) : Raw8 := (g.a, g.b, g.c, g.d)

private lemma toRaw8_inj {g1 g2 : SL2Mod8} (h : toRaw8 g1 = toRaw8 g2) : g1 = g2 := by
  apply SL2Mod8.ext
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.1) h
  · exact congrArg (fun x => x.2.2.1) h
  · exact congrArg (fun x => x.2.2.2) h

@[inline] private def mulRaw8 (x y : Raw8) : Raw8 :=
  (add8 (mul8 x.1 y.1) (mul8 x.2.1 y.2.2.1),
   add8 (mul8 x.1 y.2.1) (mul8 x.2.1 y.2.2.2),
   add8 (mul8 x.2.2.1 y.1) (mul8 x.2.2.2 y.2.2.1),
   add8 (mul8 x.2.2.1 y.2.1) (mul8 x.2.2.2 y.2.2.2))

@[inline] private def invRaw8 (x : Raw8) : Raw8 :=
  (x.2.2.2, neg8 x.2.1, neg8 x.2.2.1, x.1)

private lemma toRaw8_mul (g1 g2 : SL2Mod8) : toRaw8 (g1.mul g2) = mulRaw8 (toRaw8 g1) (toRaw8 g2) := rfl
private lemma toRaw8_inv8 (g : SL2Mod8) : toRaw8 (inv8 g) = invRaw8 (toRaw8 g) := rfl

private def leftSymRaw8 : List (Raw8 × Bool) := leftSymGroup.map fun hs => (toRaw8 hs.1, hs.2)
private def orbitReps48Raw8 : List Raw8 := orbitReps48.map toRaw8

private def leftSymLit : List (Raw8 × Bool) := [
  ((1, 0, 0, 1), false), ((0, 3, 1, 0), false), ((3, 0, 0, 3), false), ((0, 1, 3, 0), false),
  ((4, 0, 0, 6), true), ((0, 6, 6, 0), true), ((6, 0, 0, 4), true), ((0, 4, 4, 0), true)
]

private def orbitReps48Lit : List Raw8 := [
  (0, 1, 3, 0), (0, 1, 3, 1), (0, 1, 3, 2), (0, 1, 3, 3), (0, 1, 3, 4), (0, 1, 3, 5),
  (0, 1, 3, 6), (0, 1, 3, 7), (1, 0, 1, 1), (1, 0, 2, 1), (1, 0, 3, 1), (1, 0, 4, 1),
  (1, 0, 5, 1), (1, 0, 6, 1), (1, 0, 7, 1), (1, 1, 1, 2), (1, 1, 2, 3), (1, 1, 4, 5),
  (1, 1, 5, 6), (1, 1, 6, 7), (1, 1, 7, 4), (1, 2, 1, 3), (1, 2, 2, 1), (1, 2, 4, 3),
  (1, 2, 5, 1), (1, 2, 6, 3), (1, 2, 7, 1), (1, 3, 2, 3), (1, 3, 4, 7), (1, 3, 5, 6),
  (1, 3, 6, 5), (1, 3, 7, 4), (1, 4, 1, 5), (1, 4, 2, 3), (1, 4, 3, 7), (1, 4, 5, 4),
  (1, 4, 7, 6), (1, 5, 1, 6), (1, 5, 2, 1), (1, 5, 5, 3), (1, 5, 7, 3), (1, 6, 1, 7),
  (1, 6, 2, 3), (1, 6, 5, 4), (1, 6, 7, 6), (1, 7, 2, 1), (1, 7, 5, 3), (1, 7, 7, 3)
]

private lemma leftSymRaw8_eq_lit : leftSymRaw8 = leftSymLit := by decide
private lemma orbitReps48Raw8_eq_lit : orbitReps48Raw8 = orbitReps48Lit := rfl

private def nodupBool : List Raw8 → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupBool xs

private lemma nodupBool_sound : ∀ l : List Raw8, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodupBool_sound xs h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private lemma orbitReps48Raw8_nodup : orbitReps48Raw8.Nodup := by
  rw [orbitReps48Raw8_eq_lit]
  exact nodupBool_sound orbitReps48Lit (by decide)

private lemma leftSymRaw8_inv_closed :
    leftSymRaw8.all (fun hs => leftSymRaw8.any (fun hs' => hs'.1 == invRaw8 hs.1)) = true := by
  rw [leftSymRaw8_eq_lit]; decide

private lemma leftSymRaw8_mul_closed :
    leftSymRaw8.all (fun h1 =>
      leftSymRaw8.all (fun h2 =>
        leftSymRaw8.any (fun h3 => h3.1 == mulRaw8 h1.1 h2.1))) = true := by
  rw [leftSymRaw8_eq_lit]; decide

private lemma leftSymRaw8_fst_inj :
    leftSymRaw8.all (fun h1 =>
      leftSymRaw8.all (fun h2 =>
        if h1.1 == h2.1 then h1 == h2 else true)) = true := by
  rw [leftSymRaw8_eq_lit]; decide

private lemma orbitReps48Raw8_disjoint :
    orbitReps48Raw8.all (fun r1 =>
      leftSymRaw8.all (fun hs =>
        if orbitReps48Raw8.contains (mulRaw8 hs.1 r1) then mulRaw8 hs.1 r1 == r1 else true)) = true := by
  rw [orbitReps48Raw8_eq_lit, leftSymRaw8_eq_lit]; decide

/-- Exact 48-orbit partition of `SL_2(Z[i]/(2+2i))` under the 8-element left symmetry group `H_8`:
`leftSymGroup` has size 8, `orbitReps48` has 48 distinct elements, and EVERY state `g : SL2Mod8`
decomposes UNIQUELY as `g = h * r` with `h ∈ leftSymGroup` and `r ∈ orbitReps48`. -/
theorem orbit_partition_384 :
    leftSymGroup.length = 8 ∧
    orbitReps48.length = 48 ∧
    orbitReps48.Nodup ∧
    (∀ g : SL2Mod8, ∃! p : (SL2Mod8 × Bool) × SL2Mod8,
      p.1 ∈ leftSymGroup ∧ p.2 ∈ orbitReps48 ∧ p.1.1.mul p.2 = g) := by
  refine ⟨by decide, card_orbitReps48, List.Nodup.of_map toRaw8 orbitReps48Raw8_nodup, ?_⟩
  intro g
  obtain ⟨r, hr, hs, hhs, hgr⟩ := exists_orbitRep48 g
  have hmem_raw : ∀ x ∈ leftSymGroup, (toRaw8 x.1, x.2) ∈ leftSymRaw8 := fun x hx =>
    List.mem_map.mpr ⟨x, hx, rfl⟩
  have hinv_any := List.all_eq_true.mp leftSymRaw8_inv_closed _ (hmem_raw hs hhs)
  obtain ⟨hs'_r, hhs'_r, hhs'_req⟩ := List.any_eq_true.mp hinv_any
  rcases List.mem_map.mp hhs'_r with ⟨hs', hhs', rfl⟩
  rw [beq_iff_eq] at hhs'_req
  have hhs'_eq : hs'.1 = inv8 hs.1 := toRaw8_inj (hhs'_req.trans (toRaw8_inv8 hs.1).symm)
  have hg_eq : hs'.1.mul r = g := by
    rw [hhs'_eq, ← hgr, ← SL2Mod8.mul_assoc, inv8_mul_self, SL2Mod8.one_mul]
  refine ⟨(hs', r), ⟨hhs', hr, hg_eq⟩, ?_⟩
  rintro ⟨h2, r2⟩ ⟨hh2, hr2, hmul2⟩
  have heq_mul : h2.1.mul r2 = hs'.1.mul r := hmul2.trans hg_eq.symm
  have hinv_hs' := List.all_eq_true.mp leftSymRaw8_inv_closed _ (hmem_raw hs' hhs')
  obtain ⟨hs'_inv_r, hhs'_inv_r, hhs'_inv_req⟩ := List.any_eq_true.mp hinv_hs'
  rcases List.mem_map.mp hhs'_inv_r with ⟨hs'_inv, hhs'_inv, rfl⟩
  rw [beq_iff_eq] at hhs'_inv_req
  have hhs'_inv_eq : hs'_inv.1 = inv8 hs'.1 := toRaw8_inj (hhs'_inv_req.trans (toRaw8_inv8 hs'.1).symm)
  have hprod_any := List.all_eq_true.mp
    (List.all_eq_true.mp leftSymRaw8_mul_closed _ (hmem_raw hs'_inv hhs'_inv)) _ (hmem_raw h2 hh2)
  obtain ⟨h3_r, hh3_r, hh3_req⟩ := List.any_eq_true.mp hprod_any
  rcases List.mem_map.mp hh3_r with ⟨h3, hh3, rfl⟩
  rw [beq_iff_eq] at hh3_req
  have hh3_eq : h3.1 = hs'_inv.1.mul h2.1 := toRaw8_inj (hh3_req.trans (toRaw8_mul hs'_inv.1 h2.1).symm)
  have hr_eq_h3 : h3.1.mul r2 = r := by
    rw [hh3_eq, hhs'_inv_eq, SL2Mod8.mul_assoc, heq_mul, ← SL2Mod8.mul_assoc, inv8_mul_self, SL2Mod8.one_mul]
  have hdisj := List.all_eq_true.mp
    (List.all_eq_true.mp orbitReps48Raw8_disjoint (toRaw8 r2) (List.mem_map.mpr ⟨r2, hr2, rfl⟩))
    _ (hmem_raw h3 hh3)
  have hcont : orbitReps48Raw8.contains (mulRaw8 (toRaw8 h3.1) (toRaw8 r2)) = true := by
    rw [← toRaw8_mul, hr_eq_h3, List.contains_iff_mem]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  rw [hcont] at hdisj
  simp only [↓reduceIte, beq_iff_eq] at hdisj
  have hr2_eq_r : r2 = r := by
    have hmul_eq : h3.1.mul r2 = r2 := toRaw8_inj hdisj
    exact hmul_eq.symm.trans hr_eq_h3
  subst hr2_eq_r
  have hh_mat : h2.1 = hs'.1 := by
    have hcancel := congrArg (fun x => x.mul (inv8 r2)) heq_mul
    simpa only [SL2Mod8.mul_assoc, mul_inv8_self, SL2Mod8.mul_one] using hcancel
  have hh_inj := List.all_eq_true.mp
    (List.all_eq_true.mp leftSymRaw8_fst_inj _ (hmem_raw h2 hh2)) _ (hmem_raw hs' hhs')
  have hbeq : (toRaw8 h2.1 == toRaw8 hs'.1) = true := by simp [hh_mat]
  rw [hbeq] at hh_inj
  simp only [↓reduceIte, beq_iff_eq] at hh_inj
  have h2_snd : h2.2 = hs'.2 := congrArg (fun x : Raw8 × Bool => x.2) hh_inj
  exact Prod.ext (Prod.ext hh_mat h2_snd) rfl

end Paper20
