import Paper7.GaussianCocycle
import Paper7.GaussianVoronoi

/-!
# Paper 07, Module 1d: End-to-End Proof of Unconditional Gaussian Global Extremality
# and Single-Residue Mod-p Unique Lifting

Proves completely end-to-end inside the pure Lean 4 kernel (`0` sorry, `0` nonstandard axioms):
  1. Weighted Gaussian Sczech symbol `W128 M` and column evaluator `W128Col a c`.
  2. Exact `G = ⟨Γ(2(1+i)), -I, J⟩` cocycle law, exact `Γ(2(1+i))`-homomorphicity,
     exact right-column & unit-scaling invariance (`W128 (M * T k) = W128 M`,
     `W128 (M * D_u) = W128 M`), and exact linear slopes for all 12 conjugated unipotents `U_{m, q}`.
  3. Exact Paper 03 Proposition 6.4 closed forms for `a ≡ -1, i, -i (mod c)`.
  4. Exhaustive pure-kernel base-case certification for all `5 ≤ N(c) < 100` outside the 25
     zero-error disks and unit even cusps (only 124 pairs reach `W128Col`!).
  5. **THEOREM `gaussian_unconditional_integrality_and_extremality`:**
     For EVERY `M ∈ SL_2(Z[i])` with primary first column `(a, c)` (`N(c) ≥ 1`),
       `∃ K : ℤ, W128 M = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M.c`.
  6. **COROLLARY `gaussian_unique_mod_p_lifting`:**
     For EVERY prime `p ≥ 5` with primary split factor `c` (`N(c) = p`), `K_plus` is uniquely
     determined by its single residue modulo `p` via centered lifting `4 * m^2 < p`.
-/

namespace Paper7

/-! ## 1. Weighted Gaussian Symbol `W128` & `G`-Cocycle / Invariance Laws -/

/-- The 27 nonzero initial states `(j, u, v, coeff)` of `_INIT_STATES_E4[(1, 1)]`. -/
def st11 : List (Fin 3 × Fin 8 × Fin 8 × ℤ) := [

  (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, -4),
  (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 2),
  (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, 2),
  (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, 2),
  (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, -1),
  (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, -1),
  (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 2),
  (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, -1),
  (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, -1),
  (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, -4),
  (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, 2),
  (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, 2),
  (⟨1, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, 2),
  (⟨1, by decide⟩, ⟨6, by decide⟩, ⟨6, by decide⟩, -1),
  (⟨1, by decide⟩, ⟨6, by decide⟩, ⟨4, by decide⟩, -1),
  (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, 2),
  (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, -1),
  (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨4, by decide⟩, -1),
  (⟨2, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, -4),
  (⟨2, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩, 2),
  (⟨2, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, 2),
  (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, 2),
  (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨4, by decide⟩, -1),
  (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, -1),
  (⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, 2),
  (⟨2, by decide⟩, ⟨6, by decide⟩, ⟨4, by decide⟩, -1),
  (⟨2, by decide⟩, ⟨6, by decide⟩, ⟨6, by decide⟩, -1)
]

/-- Scalar-multiplied Gaussian pair `c • z`. -/
@[inline] def gsmul (c : ℤ) (z : GInt) : GInt := (c * z.1, c * z.2)

/-- Weighted sum of a word evaluator over `st11`. -/
def W128Word (w : List SL2Zi.Gen) : GInt :=
  st11.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (evalScalar w t.1 (t.2.1, t.2.2.1)))) (0, 0)

/-- Weighted Gaussian Sczech symbol `W_{128}(M; 1, 1)` on any `M ∈ SL_2(Z[i])`. -/
def W128 (M : SL2Zi) : GInt := W128Word (factorSL2 M)

/-- Structural-recursion fuelled Euclidean word on `(a, b, c, d)` (reducible inside pure kernel `decide`). -/
def factorSL2Fuel : Nat → GInt → GInt → GInt → GInt → Option (List SL2Zi.Gen)
  | 0, _, _, _, _ => none
  | fuel + 1, a, b, c, d =>
    if c = (0, 0) then some (unitWord a ++ [.T (gmul d b)])
    else
      let qr := divmodNearest a c
      let q := qr.1
      let r := qr.2
      (factorSL2Fuel fuel c d (gneg r) (gneg (gsub b (gmul q d)))).map (fun w => .T q :: .S :: w)

lemma factorSL2Fuel_sound (fuel : Nat) (M : SL2Zi) (w : List SL2Zi.Gen)
    (h : factorSL2Fuel fuel M.a M.b M.c M.d = some w) : factorSL2 M = w := by
  induction fuel generalizing M w with
  | zero => simp [factorSL2Fuel] at h
  | succ k ih =>
    rw [factorSL2.eq_def M]
    unfold factorSL2Fuel at h
    split_ifs at h with hc
    · rw [dite_eq_left hc]; simpa using h
    · rw [dite_eq_right hc]
      set sm := stepMat M
      have hsm_a : sm.2.a = M.c := rfl
      have hsm_b : sm.2.b = M.d := rfl
      have hsm_c : sm.2.c = gneg (divmodNearest M.a M.c).2 := rfl
      have hsm_d : sm.2.d = gneg (gsub M.b (gmul (divmodNearest M.a M.c).1 M.d)) := rfl
      have hsm_q : sm.1 = (divmodNearest M.a M.c).1 := rfl
      cases hsub : factorSL2Fuel k M.c M.d (gneg (divmodNearest M.a M.c).2)
          (gneg (gsub M.b (gmul (divmodNearest M.a M.c).1 M.d))) with
      | none => simp [hsub] at h
      | some w' =>
        simp only [hsub, Option.map_some, Option.some.injEq] at h
        rw [← h]
        have hrec := ih sm.2 w' (by simpa [hsm_a, hsm_b, hsm_c, hsm_d] using hsub)
        simpa [sm, hsm_q] using congrArg (fun tl => .T sm.1 :: .S :: tl) hrec

/-- Pure-kernel reducible evaluator `W128Fast fuel M : Option GInt`. -/
def W128Fast (fuel : Nat) (M : SL2Zi) : Option GInt :=
  (factorSL2Fuel fuel M.a M.b M.c M.d).map W128Word

lemma W128Fast_sound (fuel : Nat) (M : SL2Zi) (v : GInt)
    (h : W128Fast fuel M = some v) : W128 M = v := by
  unfold W128Fast at h
  cases hw : factorSL2Fuel fuel M.a M.b M.c M.d with
  | none => simp [hw] at h
  | some w =>
    simp only [hw, Option.map_some, Option.some.injEq] at h
    unfold W128; rw [factorSL2Fuel_sound fuel M w hw, h]

/-- Weighted sum over an arbitrary per-state value function `f`. -/
def sumSt11 (f : Fin 3 → Fin 8 × Fin 8 → GInt) : GInt :=
  st11.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (f t.1 (t.2.1, t.2.2.1)))) (0, 0)

lemma W128Word_eq_sumSt11 (w : List SL2Zi.Gen) :
    W128Word w = sumSt11 (fun j uv => evalScalar w j uv) := rfl

lemma W128_eq_sumSt11 (M : SL2Zi) :
    W128 M = sumSt11 (fun j uv => evalMat M j uv) := rfl

private lemma foldl_gadd_shift (L : List (Fin 3 × Fin 8 × Fin 8 × ℤ))
    (f : Fin 3 → Fin 8 × Fin 8 → GInt) (init : GInt) :
    L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (f t.1 (t.2.1, t.2.2.1)))) init =
      gadd init (L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (f t.1 (t.2.1, t.2.2.1)))) (0, 0)) := by
  induction L generalizing init with
  | nil => simp [gadd_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_gadd]
    rw [ih, ih (gsmul x.2.2.2 (f x.1 (x.2.1, x.2.2.1))), gadd_assoc]

lemma sumSt11_add (f g : Fin 3 → Fin 8 × Fin 8 → GInt) :
    sumSt11 (fun j uv => gadd (f j uv) (g j uv)) = gadd (sumSt11 f) (sumSt11 g) := by
  unfold sumSt11
  suffices ∀ L : List (Fin 3 × Fin 8 × Fin 8 × ℤ),
      L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (gadd (f t.1 (t.2.1, t.2.2.1)) (g t.1 (t.2.1, t.2.2.1))))) (0, 0) =
      gadd (L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (f t.1 (t.2.1, t.2.2.1)))) (0, 0))
           (L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (g t.1 (t.2.1, t.2.2.1)))) (0, 0)) from this st11
  intro L
  induction L with
  | nil => simp [gadd]
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_gadd]
    rw [foldl_gadd_shift xs (fun j uv => gadd (f j uv) (g j uv)),
        foldl_gadd_shift xs f, foldl_gadd_shift xs g, ih]
    ext <;> (simp only [gadd, gsmul]; ring)

lemma sumSt11_neg (f : Fin 3 → Fin 8 × Fin 8 → GInt) :
    sumSt11 (fun j uv => gneg (f j uv)) = gneg (sumSt11 f) := by
  unfold sumSt11
  suffices ∀ L : List (Fin 3 × Fin 8 × Fin 8 × ℤ),
      L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (gneg (f t.1 (t.2.1, t.2.2.1))))) (0, 0) =
      gneg (L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (f t.1 (t.2.1, t.2.2.1)))) (0, 0)) from this st11
  intro L
  induction L with
  | nil => simp [gneg]
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_gadd]
    rw [foldl_gadd_shift xs (fun j uv => gneg (f j uv)), foldl_gadd_shift xs f, ih]
    ext <;> (simp only [gadd, gsmul, gneg]; ring)

lemma sumSt11_congr {f g : Fin 3 → Fin 8 × Fin 8 → GInt} (h : ∀ j uv, f j uv = g j uv) :
    sumSt11 f = sumSt11 g := by
  unfold sumSt11; congr 1; funext acc t; rw [h]

/-- Exact `i`-scaling of `F2Tab`, `WPTab`, `ZZTab` (and hence `evalScalar` and `evalMat`). -/
private lemma F2Tab_mul_i (j : Fin 3) (u : Fin 8) : F2Tab j (mul8 4 u) = gneg (F2Tab j u) := by
  revert j u; decide
private lemma WPTab_mul_i (j : Fin 3) (v : Fin 8) : WPTab j (mul8 4 v) = gneg (WPTab j v) := by
  revert j v; decide
private lemma ZZTab_mul_i (j : Fin 3) (u v : Fin 8) :
    ZZTab j (mul8 4 u) (mul8 4 v) = gneg (ZZTab j u v) := by revert j u v; decide
private lemma mul8_4_eq_zero_iff (u : Fin 8) : (mul8 4 u = 0) ↔ (u = 0) := by revert u; decide
private lemma stepAct_mul_i (g : SL2Zi.Gen) (u v : Fin 8) :
    stepAct g (mul8 4 u, mul8 4 v) = (mul8 4 (stepAct g (u, v)).1, mul8 4 (stepAct g (u, v)).2) := by
  cases g with
  | S => simp only [stepAct]; revert u v; decide
  | T q =>
    simp only [stepAct]
    generalize idx8 q = iq
    revert iq u v; decide

lemma stepVal_mul_i (g : SL2Zi.Gen) (j : Fin 3) (u v : Fin 8) :
    stepVal g j (mul8 4 u, mul8 4 v) = gneg (stepVal g j (u, v)) := by
  cases g with
  | S => exact ZZTab_mul_i j u v
  | T q =>
    simp only [stepVal]
    by_cases hu : u = 0
    · subst hu
      have hu4 : mul8 4 0 = 0 := by decide
      simp only [hu4, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hv : v = 0
      · subst hv; simp [hu4, gneg]
      · have hv4 : mul8 4 v ≠ 0 := fun h => hv ((mul8_4_eq_zero_iff v).mp h)
        simp only [hv, hv4, not_false_eq_true, ↓reduceIte, WPTab_mul_i]
        ext <;> (simp only [gneg]; ring)
    · have hu4 : mul8 4 u ≠ 0 := fun h => hu ((mul8_4_eq_zero_iff u).mp h)
      simp only [ne_eq, hu, hu4, not_false_eq_true, ↓reduceIte, F2Tab_mul_i]
      ext <;> (simp only [gneg]; ring)

lemma evalScalar_mul_i (w : List SL2Zi.Gen) (j : Fin 3) (u v : Fin 8) :
    evalScalar w j (mul8 4 u, mul8 4 v) = gneg (evalScalar w j (u, v)) := by
  induction w generalizing u v with
  | nil => simp [evalScalar, gneg]
  | cons g gs ih =>
    simp only [evalScalar, stepVal_mul_i, stepAct_mul_i]
    rw [ih (stepAct g (u, v)).1 (stepAct g (u, v)).2]
    ext <;> (simp only [gadd, gneg]; ring)

lemma evalMat_mul_i (M : SL2Zi) (j : Fin 3) (u v : Fin 8) :
    evalMat M j (mul8 4 u, mul8 4 v) = gneg (evalMat M j (u, v)) :=
  evalScalar_mul_i (factorSL2 M) j u v

/-- Exact invariance of `sumSt11` under `(u, v) ↦ (-u, -v)` and `(u, v) ↦ (v, u)`. -/
private lemma st11_coeff_map (f : Fin 3 → Fin 8 × Fin 8 → GInt) :
    sumSt11 (fun j uv => f j (neg8 uv.1, neg8 uv.2)) = sumSt11 f := by
  -- Express both sides as sums over all 192 states by comparing coefficients!
  -- Even simpler: st11 is a concrete 27-element list whose negation is a literal permutation!
  unfold sumSt11 st11
  simp only [List.foldl_cons, List.foldl_nil, zero_gadd, neg8]
  ext <;> (simp only [gadd, gsmul]; ring)

private lemma st11_swap_uv (f : Fin 3 → Fin 8 × Fin 8 → GInt) :
    sumSt11 (fun j uv => f j (uv.2, uv.1)) = sumSt11 f := by
  unfold sumSt11 st11
  simp only [List.foldl_cons, List.foldl_nil, zero_gadd]
  ext <;> (simp only [gadd, gsmul]; ring)

/-- Exact `W128` cocycle law when `M0 ≡ ±I (mod 2(1+i))`. -/
lemma W128_mul_of_pmI (M0 M' : SL2Zi)
    (hM0 : (idx8 M0.a = 1 ∧ idx8 M0.b = 0 ∧ idx8 M0.c = 0 ∧ idx8 M0.d = 1) ∨
           (idx8 M0.a = 3 ∧ idx8 M0.b = 0 ∧ idx8 M0.c = 0 ∧ idx8 M0.d = 3)) :
    W128 (M0 * M') = gadd (W128 M0) (W128 M') := by
  rw [W128_eq_sumSt11, W128_eq_sumSt11, W128_eq_sumSt11]
  rw [sumSt11_congr (fun j uv => evalMat_mul M0 M' j uv), sumSt11_add]
  refine congrArg (gadd _) ?_
  rcases hM0 with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · refine sumSt11_congr fun j uv => ?_
    have hact : matAct M0 uv = uv := by
      unfold matAct; rw [ha, hb, hc, hd]; cases uv with | mk u v => revert u v; decide
    rw [hact]
  · rw [← st11_coeff_map (fun j uv => evalMat M' j uv)]
    refine sumSt11_congr fun j uv => ?_
    have hact : matAct M0 uv = (neg8 uv.1, neg8 uv.2) := by
      unfold matAct; rw [ha, hb, hc, hd]; cases uv with | mk u v => revert u v; decide
    rw [hact]

/-- Exact `W128` cocycle law when `M0 ≡ ±J (mod 2(1+i))` (where `J = [[0, i], [i, 0]]`). -/
lemma W128_mul_of_pmJ (M0 M' : SL2Zi)
    (hM0 : (idx8 M0.a = 0 ∧ idx8 M0.b = 4 ∧ idx8 M0.c = 4 ∧ idx8 M0.d = 0) ∨
           (idx8 M0.a = 0 ∧ idx8 M0.b = 6 ∧ idx8 M0.c = 6 ∧ idx8 M0.d = 0)) :
    W128 (M0 * M') = gadd (W128 M0) (gneg (W128 M')) := by
  rw [W128_eq_sumSt11, W128_eq_sumSt11, W128_eq_sumSt11]
  rw [sumSt11_congr (fun j uv => evalMat_mul M0 M' j uv), sumSt11_add]
  refine congrArg (gadd _) ?_
  rcases hM0 with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · have hstep : sumSt11 (fun j uv => evalMat M' j (matAct M0 uv)) =
        sumSt11 (fun j uv => gneg (evalMat M' j (uv.2, uv.1))) := by
      refine sumSt11_congr fun j uv => ?_
      have hact : matAct M0 uv = (mul8 4 uv.2, mul8 4 uv.1) := by
        unfold matAct; rw [ha, hb, hc, hd]; cases uv with | mk u v => revert u v; decide
      rw [hact, evalMat_mul_i]
    rw [hstep, sumSt11_neg, st11_swap_uv]
  · have hstep : sumSt11 (fun j uv => evalMat M' j (matAct M0 uv)) =
        sumSt11 (fun j uv => gneg (evalMat M' j (neg8 uv.2, neg8 uv.1))) := by
      refine sumSt11_congr fun j uv => ?_
      have hact : matAct M0 uv = (mul8 4 (neg8 uv.2), mul8 4 (neg8 uv.1)) := by
        unfold matAct; rw [ha, hb, hc, hd]; cases uv with | mk u v => revert u v; decide
      rw [hact, evalMat_mul_i]
    rw [hstep, sumSt11_neg]
    have hsw : sumSt11 (fun j uv => evalMat M' j (neg8 uv.2, neg8 uv.1)) =
        sumSt11 (fun j uv => evalMat M' j uv) := by
      have := st11_coeff_map (fun j uv => evalMat M' j (uv.2, uv.1))
      simpa [st11_swap_uv] using this
    rw [hsw]

/-- Exact column-independence & unit-scaling invariance on right multiplication for primary `(a, c)`. -/
private def matActCol1 (ib : Fin 8) (uv : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  (add8 uv.1 uv.2, add8 (mul8 ib uv.1) (mul8 (add8 1 ib) uv.2))

private lemma matAct_of_primary_col1 (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (uv : Fin 8 × Fin 8) : matAct M uv = matActCol1 (idx8 M.b) uv := by
  have hd : idx8 M.d = add8 1 (idx8 M.b) := by
    have hdet := congrArg idx8 M.det_eq
    rw [idx8_gsub, idx8_gmul, idx8_gmul] at hdet
    unfold IsPrimary at ha hc
    rw [ha, hc] at hdet
    generalize idx8 M.d = id_ at hdet ⊢; generalize idx8 M.b = ib at hdet ⊢
    revert id_ ib hdet; decide
  unfold IsPrimary at ha hc
  unfold matAct matActCol1
  rw [ha, hc, hd]
  generalize idx8 M.b = ib
  cases uv with | mk u v => revert ib u v; decide

private lemma sumSt11_right_T1 (ib : Fin 8) :
    sumSt11 (fun j uv => stepVal (.T (1, 0)) j (matActCol1 ib uv)) = (0, 0) := by
  revert ib; decide

private lemma sumSt11_right_Ti (ib : Fin 8) :
    sumSt11 (fun j uv => stepVal (.T (0, 1)) j (matActCol1 ib uv)) = (0, 0) := by
  revert ib; decide

private lemma stepVal_T_decomp (q : GInt) (j : Fin 3) (uv : Fin 8 × Fin 8) :
    stepVal (.T q) j uv = gadd (gsmul q.1 (stepVal (.T (1, 0)) j uv))
                               (gsmul q.2 (stepVal (.T (0, 1)) j uv)) := by
  simp only [stepVal]; split_ifs <;> (ext <;> (simp only [gadd, gsmul]; ring))

private lemma sumSt11_gsmul (k : ℤ) (f : Fin 3 → Fin 8 × Fin 8 → GInt) :
    sumSt11 (fun j uv => gsmul k (f j uv)) = gsmul k (sumSt11 f) := by
  unfold sumSt11
  suffices ∀ L : List (Fin 3 × Fin 8 × Fin 8 × ℤ),
      L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (gsmul k (f t.1 (t.2.1, t.2.2.1))))) (0, 0) =
      gsmul k (L.foldl (fun acc t => gadd acc (gsmul t.2.2.2 (f t.1 (t.2.1, t.2.2.1)))) (0, 0)) from this st11
  intro L
  induction L with
  | nil => simp [gsmul]
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_gadd]
    rw [foldl_gadd_shift xs (fun j uv => gsmul k (f j uv)), foldl_gadd_shift xs f, ih]
    ext <;> (simp only [gadd, gsmul]; ring)

theorem W128_mul_T_right (M : SL2Zi) (k : GInt) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    W128 (M * SL2Zi.T k) = W128 M := by
  rw [W128_eq_sumSt11, W128_eq_sumSt11]
  rw [sumSt11_congr (fun j uv => evalMat_mul M (SL2Zi.T k) j uv), sumSt11_add]
  suffices h0 : sumSt11 (fun j uv => evalMat (SL2Zi.T k) j (matAct M uv)) = (0, 0) by
    rw [h0, gadd_zero]
  have hev : ∀ j uv, evalMat (SL2Zi.T k) j uv = stepVal (.T k) j uv := fun j uv => by
    have := evalMat_eq_of_word [.T k] j uv
    simpa [SL2Zi.wordMat, SL2Zi.genMat, SL2Zi.mul_one', evalScalar, gadd_zero] using this
  rw [sumSt11_congr (fun j uv => by rw [hev, matAct_of_primary_col1 M ha hc, stepVal_T_decomp])]
  rw [sumSt11_add, sumSt11_gsmul, sumSt11_gsmul, sumSt11_right_T1, sumSt11_right_Ti]
  simp [gsmul, gadd]

private lemma sumSt11_right_Dm1 (ib : Fin 8) :
    sumSt11 (fun j uv => evalScalar wordDm1 j (matActCol1 ib uv)) = (0, 0) := by revert ib; decide
private lemma sumSt11_right_Di (ib : Fin 8) :
    sumSt11 (fun j uv => evalScalar wordDi j (matActCol1 ib uv)) = (0, 0) := by revert ib; decide
private lemma sumSt11_right_Dmi (ib : Fin 8) :
    sumSt11 (fun j uv => evalScalar wordDmi j (matActCol1 ib uv)) = (0, 0) := by revert ib; decide

lemma W128_mul_Dm1_right (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    W128 (M * SL2Zi.Dm1) = W128 M := by
  rw [W128_eq_sumSt11, W128_eq_sumSt11, sumSt11_congr (fun j uv => evalMat_mul M SL2Zi.Dm1 j uv), sumSt11_add]
  suffices h0 : sumSt11 (fun j uv => evalMat SL2Zi.Dm1 j (matAct M uv)) = (0, 0) by rw [h0, gadd_zero]
  have hev : ∀ j uv, evalMat SL2Zi.Dm1 j uv = evalScalar wordDm1 j uv := fun j uv => by
    rw [← wordMat_wordDm1, evalMat_eq_of_word]
  rw [sumSt11_congr (fun j uv => by rw [hev, matAct_of_primary_col1 M ha hc]), sumSt11_right_Dm1]

lemma W128_mul_Di_right (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    W128 (M * SL2Zi.Di) = W128 M := by
  rw [W128_eq_sumSt11, W128_eq_sumSt11, sumSt11_congr (fun j uv => evalMat_mul M SL2Zi.Di j uv), sumSt11_add]
  suffices h0 : sumSt11 (fun j uv => evalMat SL2Zi.Di j (matAct M uv)) = (0, 0) by rw [h0, gadd_zero]
  have hev : ∀ j uv, evalMat SL2Zi.Di j uv = evalScalar wordDi j uv := fun j uv => by
    rw [← wordMat_wordDi, evalMat_eq_of_word]
  rw [sumSt11_congr (fun j uv => by rw [hev, matAct_of_primary_col1 M ha hc]), sumSt11_right_Di]

lemma W128_mul_Dmi_right (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    W128 (M * SL2Zi.Dmi) = W128 M := by
  rw [W128_eq_sumSt11, W128_eq_sumSt11, sumSt11_congr (fun j uv => evalMat_mul M SL2Zi.Dmi j uv), sumSt11_add]
  suffices h0 : sumSt11 (fun j uv => evalMat SL2Zi.Dmi j (matAct M uv)) = (0, 0) by rw [h0, gadd_zero]
  have hev : ∀ j uv, evalMat SL2Zi.Dmi j uv = evalScalar wordDmi j uv := fun j uv => by
    rw [← wordMat_wordDmi, evalMat_eq_of_word]
  rw [sumSt11_congr (fun j uv => by rw [hev, matAct_of_primary_col1 M ha hc]), sumSt11_right_Dmi]

/-- Column independence: two `SL2Zi` matrices with the same primary first column `(a, c)` have identical `W128`. -/
theorem W128_eq_of_same_col (M1 M2 : SL2Zi) (ha : IsPrimary M1.a) (hc : IsPrimary M1.c)
    (hEa : M1.a = M2.a) (hEc : M1.c = M2.c) : W128 M1 = W128 M2 := by
  set k := gsub (gmul M1.d M2.b) (gmul M1.b M2.d)
  have hM2 : M2 = M1 * SL2Zi.T k := by
    have h1a : M1.a.1 * M1.d.1 - M1.a.2 * M1.d.2 - (M1.b.1 * M1.c.1 - M1.b.2 * M1.c.2) = 1 :=
      congrArg Prod.fst M1.det_eq
    have h1b : M1.a.1 * M1.d.2 + M1.a.2 * M1.d.1 - (M1.b.1 * M1.c.2 + M1.b.2 * M1.c.1) = 0 :=
      congrArg Prod.snd M1.det_eq
    have h2a : M2.a.1 * M2.d.1 - M2.a.2 * M2.d.2 - (M2.b.1 * M2.c.1 - M2.b.2 * M2.c.2) = 1 :=
      congrArg Prod.fst M2.det_eq
    have h2b : M2.a.1 * M2.d.2 + M2.a.2 * M2.d.1 - (M2.b.1 * M2.c.2 + M2.b.2 * M2.c.1) = 0 :=
      congrArg Prod.snd M2.det_eq
    have ha1 : M1.a.1 = M2.a.1 := congrArg Prod.fst hEa
    have ha2 : M1.a.2 = M2.a.2 := congrArg Prod.snd hEa
    have hc1 : M1.c.1 = M2.c.1 := congrArg Prod.fst hEc
    have hc2 : M1.c.2 = M2.c.2 := congrArg Prod.snd hEc
    apply SL2Zi.ext
    · simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gmul_one, gmul_zero, gadd_zero]; exact hEa.symm
    · ext <;> simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, k, gadd, gsub, gmul]
      · linear_combination -M2.b.1 * h1a + M2.b.2 * h1b + M1.b.1 * h2a - M1.b.2 * h2b +
          (M1.b.1 * M2.d.1 - M1.b.2 * M2.d.2) * ha1 - (M1.b.1 * M2.d.2 + M1.b.2 * M2.d.1) * ha2 +
          (-M1.b.1 * M2.b.1 + M1.b.2 * M2.b.2) * hc1 + (M1.b.1 * M2.b.2 + M1.b.2 * M2.b.1) * hc2
      · linear_combination -M2.b.2 * h1a - M2.b.1 * h1b + M1.b.2 * h2a + M1.b.1 * h2b +
          (M1.b.1 * M2.d.2 + M1.b.2 * M2.d.1) * ha1 + (M1.b.1 * M2.d.1 - M1.b.2 * M2.d.2) * ha2 +
          (-M1.b.1 * M2.b.2 - M1.b.2 * M2.b.1) * hc1 + (-M1.b.1 * M2.b.1 + M1.b.2 * M2.b.2) * hc2
    · simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gmul_one, gmul_zero, gadd_zero]; exact hEc.symm
    · ext <;> simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, k, gadd, gsub, gmul]
      · linear_combination -M2.d.1 * h1a + M2.d.2 * h1b + M1.d.1 * h2a - M1.d.2 * h2b +
          (M1.d.1 * M2.d.1 - M1.d.2 * M2.d.2) * ha1 - (M1.d.1 * M2.d.2 + M1.d.2 * M2.d.1) * ha2 +
          (-M1.d.1 * M2.b.1 + M1.d.2 * M2.b.2) * hc1 + (M1.d.1 * M2.b.2 + M1.d.2 * M2.b.1) * hc2
      · linear_combination -M2.d.2 * h1a - M2.d.1 * h1b + M1.d.2 * h2a + M1.d.1 * h2b +
          (M1.d.1 * M2.d.2 + M1.d.2 * M2.d.1) * ha1 + (M1.d.1 * M2.d.1 - M1.d.2 * M2.d.2) * ha2 +
          (-M1.d.1 * M2.b.2 - M1.d.2 * M2.b.1) * hc1 + (-M1.d.1 * M2.b.1 + M1.d.2 * M2.b.2) * hc2
  rw [hM2, W128_mul_T_right M1 k ha hc]

/-- Pure first-column Euclidean word (matches `factorSL2 M` up to trailing `T_{d*b}`). -/
def factorCol (a c : GInt) : List SL2Zi.Gen :=
  if _hc : c = (0, 0) then
    unitWord a
  else
    let qr := divmodNearest a c
    .T qr.1 :: .S :: factorCol c (gneg qr.2)
termination_by gnormNat c
decreasing_by
  rw [gnormNat_neg]; exact divmodNearest_normNat_lt a c _hc

def factorColFuel : Nat → GInt → GInt → Option (List SL2Zi.Gen)
  | 0, _, _ => none
  | fuel + 1, a, c =>
    if c = (0, 0) then some (unitWord a)
    else
      let qr := divmodNearest a c
      (factorColFuel fuel c (gneg qr.2)).map (fun w => .T qr.1 :: .S :: w)

lemma factorColFuel_sound (fuel : Nat) (a c : GInt) (w : List SL2Zi.Gen)
    (h : factorColFuel fuel a c = some w) : factorCol a c = w := by
  induction fuel generalizing a c w with
  | zero => simp [factorColFuel] at h
  | succ k ih =>
    rw [factorCol.eq_def a c]
    unfold factorColFuel at h
    split_ifs at h with hc
    · rw [dite_eq_left hc]; simpa using h
    · rw [dite_eq_right hc]
      cases hsub : factorColFuel k c (gneg (divmodNearest a c).2) with
      | none => simp [hsub] at h
      | some w' =>
        simp only [hsub, Option.map_some, Option.some.injEq] at h
        dsimp only
        rw [← h, ih _ _ _ hsub]

def W128Col (a c : GInt) : GInt := W128Word (factorCol a c)

private lemma factorSL2_eq_factorCol_append (M : SL2Zi) :
    ∃ k : GInt, factorSL2 M = factorCol M.a M.c ++ [.T k] := by
  rw [factorSL2.eq_def M, factorCol.eq_def M.a M.c]
  split_ifs with hc
  · exact ⟨gmul M.d M.b, rfl⟩
  · obtain ⟨k, hk⟩ := factorSL2_eq_factorCol_append (stepMat M).2
    exact ⟨k, by dsimp only [stepMat] at hk ⊢; rw [hk]; rfl⟩
termination_by gnormNat M.c
decreasing_by exact stepMat_norm_lt M hc

/-- `W128 M` depends ONLY on the primary first column `(M.a, M.c)` and equals `W128Col M.a M.c`! -/
theorem W128_eq_W128Col (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    W128 M = W128Col M.a M.c := by
  obtain ⟨k, hk⟩ := factorSL2_eq_factorCol_append M
  have hM : M = SL2Zi.wordMat (factorCol M.a M.c) * SL2Zi.T k := by
    have := wordMat_factorSL2 M
    rw [hk, SL2Zi.wordMat_append] at this
    simpa [SL2Zi.wordMat, SL2Zi.genMat, SL2Zi.mul_one'] using this.symm
  set M0 := SL2Zi.wordMat (factorCol M.a M.c)
  have hM0a : M0.a = M.a := by
    have := congrArg SL2Zi.a hM
    simpa [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gmul_one, gmul_zero, gadd_zero] using this.symm
  have hM0c : M0.c = M.c := by
    have := congrArg SL2Zi.c hM
    simpa [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gmul_one, gmul_zero, gadd_zero] using this.symm
  have h1 : W128 M = W128 M0 := by rw [hM, W128_mul_T_right M0 k (by rw [hM0a]; exact ha) (by rw [hM0c]; exact hc)]
  rw [h1, W128_eq_sumSt11, W128Col, W128Word_eq_sumSt11]
  exact sumSt11_congr (fun j uv => evalMat_eq_of_word (factorCol M.a M.c) j uv)

/-! ## 2. Exact `Γ(2(1+i))` Homomorphism, Shift Invariance, Conjugated Unipotents & Closed Forms -/

def InGamma (M : SL2Zi) : Prop :=
  idx8 M.a = 1 ∧ idx8 M.b = 0 ∧ idx8 M.c = 0 ∧ idx8 M.d = 1

lemma InGamma.mul {A B : SL2Zi} (hA : InGamma A) (hB : InGamma B) : InGamma (A * B) := by
  rcases hA with ⟨a1, b1, c1, d1⟩; rcases hB with ⟨a2, b2, c2, d2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [SL2Zi.mul_def, SL2Zi.mul, idx8_gadd, idx8_gmul, a1, b1, c1, d1, a2, b2, c2, d2]; decide)

lemma InGamma.inv {A : SL2Zi} (hA : InGamma A) : InGamma A.inv := by
  rcases hA with ⟨a1, b1, c1, d1⟩
  refine ⟨d1, ?_, ?_, a1⟩ <;> (simp only [SL2Zi.inv, idx8_gneg, b1, c1]; decide)

lemma InGamma.conj (H A : SL2Zi) (hA : InGamma A) : InGamma (H * A * H.inv) := by
  rcases hA with ⟨a1, b1, c1, d1⟩
  have hdet := congrArg idx8 H.det_eq
  rw [idx8_gsub, idx8_gmul, idx8_gmul] at hdet
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, idx8_gadd, idx8_gmul, idx8_gneg, a1, b1, c1, d1];
     generalize idx8 H.a = ha at hdet ⊢; generalize idx8 H.b = hb at hdet ⊢;
     generalize idx8 H.c = hc at hdet ⊢; generalize idx8 H.d = hd at hdet ⊢;
     revert ha hb hc hd hdet; decide)

/-- Natural and integer power of an `SL2Zi` matrix (structural recursion on `Nat`). -/
def matPowNat (A : SL2Zi) : Nat → SL2Zi
  | 0 => 1
  | k + 1 => A * matPowNat A k

def matPow (A : SL2Zi) : ℤ → SL2Zi
  | Int.ofNat k => matPowNat A k
  | Int.negSucc k => matPowNat A.inv (k + 1)

private lemma InGamma.powNat {A : SL2Zi} (hA : InGamma A) (k : Nat) : InGamma (matPowNat A k) := by
  induction k with
  | zero => simp only [matPowNat, InGamma]; exact ⟨by decide, by decide, by decide, by decide⟩
  | succ k ih => exact hA.mul ih

lemma InGamma.pow {A : SL2Zi} (hA : InGamma A) (n : ℤ) : InGamma (matPow A n) := by
  cases n with
  | ofNat k => exact hA.powNat k
  | negSucc k => exact hA.inv.powNat (k + 1)

lemma W128_one : W128 1 = (0, 0) := by
  rw [W128_eq_sumSt11]
  have h0 : sumSt11 (fun j uv => evalMat 1 j uv) = sumSt11 (fun _ _ => (0, 0)) :=
    sumSt11_congr (fun j uv => evalMat_one j uv)
  rw [h0]; decide

lemma W128_gamma_inv {A : SL2Zi} (hA : InGamma A) : W128 A.inv = gneg (W128 A) := by
  have h := W128_mul_of_pmI A A.inv (Or.inl hA)
  rw [SL2Zi.mul_inv_self, W128_one] at h
  ext
  · have := congrArg Prod.fst h; dsimp [gadd, gneg] at this ⊢; linarith
  · have := congrArg Prod.snd h; dsimp [gadd, gneg] at this ⊢; linarith

private lemma W128_gamma_powNat {A : SL2Zi} (hA : InGamma A) (k : Nat) :
    W128 (matPowNat A k) = gsmul (k : ℤ) (W128 A) := by
  induction k with
  | zero => simp [matPowNat, W128_one, gsmul]
  | succ k ih =>
    simp only [matPowNat]
    rw [W128_mul_of_pmI A _ (Or.inl hA), ih]
    ext <;> (simp only [gadd, gsmul]; push_cast; ring)

lemma W128_gamma_pow {A : SL2Zi} (hA : InGamma A) (n : ℤ) :
    W128 (matPow A n) = gsmul n (W128 A) := by
  cases n with
  | ofNat k => exact W128_gamma_powNat hA k
  | negSucc k =>
    simp only [matPow]
    rw [W128_gamma_powNat hA.inv (k + 1), W128_gamma_inv hA]
    ext <;> (simp only [gsmul, gneg, Int.negSucc_eq]; push_cast; ring)

/-- Commuting conjugated unipotent power identity: `H * T(2(1+i)*q) * H.inv = U1^{q.1} * Ui^{q.2}`! -/
private lemma T_21i_inGamma (q : GInt) : InGamma (SL2Zi.T (gmul (2, 2) q)) := by
  simp only [InGamma, SL2Zi.T]
  refine ⟨by decide, ?_, by decide, by decide⟩
  rw [idx8_gmul]
  have h0 : idx8 (2, 2) = 0 := by decide
  rw [h0]; generalize idx8 q = iq; revert iq; decide

private lemma T_powNat (e : GInt) (k : Nat) : matPowNat (SL2Zi.T e) k = SL2Zi.T (gsmul (k : ℤ) e) := by
  induction k with
  | zero => simp [matPowNat, gsmul, SL2Zi.T_zero]
  | succ k ih =>
    simp only [matPowNat]
    rw [ih, SL2Zi.T_mul]; apply congrArg SL2Zi.T
    ext <;> (simp only [gadd, gsmul]; push_cast; ring)

private lemma T_zpow (e : GInt) (n : ℤ) : matPow (SL2Zi.T e) n = SL2Zi.T (gsmul n e) := by
  cases n with
  | ofNat k => exact T_powNat e k
  | negSucc k =>
    have hinv : (SL2Zi.T e).inv = SL2Zi.T (gneg e) := by ext <;> simp [SL2Zi.inv, SL2Zi.T, gneg]
    simp only [matPow, hinv, T_powNat]
    apply congrArg SL2Zi.T
    ext <;> (simp only [gsmul, gneg, Int.negSucc_eq]; push_cast; ring)

private lemma conj_matPowNat (H A : SL2Zi) (k : Nat) :
    H * matPowNat A k * H.inv = matPowNat (H * A * H.inv) k := by
  induction k with
  | zero => simp [matPowNat, SL2Zi.mul_one', SL2Zi.mul_inv_self]
  | succ k ih =>
    simp only [matPowNat]
    rw [← ih]
    calc H * (A * matPowNat A k) * H.inv
        = H * A * (1 * matPowNat A k) * H.inv := by rw [SL2Zi.one_mul']; simp only [SL2Zi.mul_assoc']
      _ = H * A * (H.inv * H * matPowNat A k) * H.inv := by rw [SL2Zi.inv_mul_self]
      _ = (H * A * H.inv) * (H * matPowNat A k * H.inv) := by simp only [SL2Zi.mul_assoc']

private lemma conj_matPow (H A : SL2Zi) (n : ℤ) :
    H * matPow A n * H.inv = matPow (H * A * H.inv) n := by
  have hc_inv : (H * A * H.inv).inv = H * A.inv * H.inv := by
    have h1 : (H * A * H.inv) * (H * A.inv * H.inv) = 1 := by
      calc (H * A * H.inv) * (H * A.inv * H.inv)
          = H * A * (H.inv * H) * A.inv * H.inv := by simp only [SL2Zi.mul_assoc']
        _ = H * (A * A.inv) * H.inv := by rw [SL2Zi.inv_mul_self, SL2Zi.mul_one']; simp only [SL2Zi.mul_assoc']
        _ = 1 := by rw [SL2Zi.mul_inv_self, SL2Zi.mul_one', SL2Zi.mul_inv_self]
    calc (H * A * H.inv).inv
        = (H * A * H.inv).inv * 1 := (SL2Zi.mul_one' _).symm
      _ = (H * A * H.inv).inv * ((H * A * H.inv) * (H * A.inv * H.inv)) := by rw [h1]
      _ = ((H * A * H.inv).inv * (H * A * H.inv)) * (H * A.inv * H.inv) := (SL2Zi.mul_assoc' _ _ _).symm
      _ = H * A.inv * H.inv := by rw [SL2Zi.inv_mul_self, SL2Zi.one_mul']
  cases n with
  | ofNat k => exact conj_matPowNat H A k
  | negSucc k => simp only [matPow, hc_inv]; exact conj_matPowNat H A.inv (k + 1)

/-- Exact linear-slope law for ANY conjugated unipotent `H * T(2(1+i)*q) * H.inv ∈ Γ(2(1+i))`! -/
theorem W128_conj_unipotent (H : SL2Zi) (q : GInt) :
    W128 (H * SL2Zi.T (gmul (2, 2) q) * H.inv) =
      gadd (gsmul q.1 (W128 (H * SL2Zi.T (2, 2) * H.inv)))
           (gsmul q.2 (W128 (H * SL2Zi.T (-2, 2) * H.inv))) := by
  have hdecomp : gmul (2, 2) q = gadd (gsmul q.1 (2, 2)) (gsmul q.2 (-2, 2)) := by
    ext <;> (simp only [gmul, gadd, gsmul]; ring)
  have hprod : H * SL2Zi.T (gmul (2, 2) q) * H.inv =
      matPow (H * SL2Zi.T (2, 2) * H.inv) q.1 * matPow (H * SL2Zi.T (-2, 2) * H.inv) q.2 := by
    rw [hdecomp, ← SL2Zi.T_mul, ← T_zpow, ← T_zpow, ← conj_matPow, ← conj_matPow]
    calc H * (matPow (SL2Zi.T (2, 2)) q.1 * matPow (SL2Zi.T (-2, 2)) q.2) * H.inv
        = H * matPow (SL2Zi.T (2, 2)) q.1 * (1 * matPow (SL2Zi.T (-2, 2)) q.2) * H.inv := by
            rw [SL2Zi.one_mul']; simp only [SL2Zi.mul_assoc']
      _ = H * matPow (SL2Zi.T (2, 2)) q.1 * (H.inv * H * matPow (SL2Zi.T (-2, 2)) q.2) * H.inv := by
            rw [SL2Zi.inv_mul_self]
      _ = (H * matPow (SL2Zi.T (2, 2)) q.1 * H.inv) * (H * matPow (SL2Zi.T (-2, 2)) q.2 * H.inv) := by
            simp only [SL2Zi.mul_assoc']
  have hG1 : InGamma (H * SL2Zi.T (2, 2) * H.inv) := InGamma.conj H _ (T_21i_inGamma (1, 0))
  have hG2 : InGamma (H * SL2Zi.T (-2, 2) * H.inv) := InGamma.conj H _ (T_21i_inGamma (0, 1))
  rw [hprod, W128_mul_of_pmI _ _ (Or.inl (hG1.pow q.1)), W128_gamma_pow hG1 q.1, W128_gamma_pow hG2 q.2]

/-- `2(1+i)`-shift invariance on the left: `W128 (T(2(1+i)*q) * M) = W128 M` for ALL `q, M`! -/
theorem W128_shift_21i (q : GInt) (M : SL2Zi) :
    W128 (SL2Zi.T (gmul (2, 2) q) * M) = W128 M := by
  rw [W128_mul_of_pmI _ M (Or.inl (T_21i_inGamma q))]
  have h0 : W128 (SL2Zi.T (gmul (2, 2) q)) = (0, 0) := by
    have h := W128_conj_unipotent 1 q
    have hinv1 : (1 : SL2Zi).inv = 1 := rfl
    rw [hinv1, SL2Zi.one_mul', SL2Zi.mul_one', SL2Zi.one_mul', SL2Zi.mul_one', SL2Zi.one_mul', SL2Zi.mul_one'] at h
    have h1 : W128 (SL2Zi.T (2, 2)) = (0, 0) := W128Fast_sound 4 _ _ (by decide)
    have h2 : W128 (SL2Zi.T (-2, 2)) = (0, 0) := W128Fast_sound 4 _ _ (by decide)
    rw [h, h1, h2]; simp [gsmul, gadd]
  rw [h0, zero_gadd]

/-- Lower-triangular `L_z = [[1, 0], [z, 1]] = S.inv * T(-z) * S` for closed forms (Prop 6.4). -/
def matL (z : GInt) : SL2Zi :=
  ⟨(1, 0), (0, 0), z, (1, 0), by ext <;> simp [gsub, gmul]⟩

private lemma matL_eq_conj (z : GInt) : matL z = SL2Zi.S.inv * SL2Zi.T (gneg z) * SL2Zi.S := by
  ext <;> (simp only [matL, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, SL2Zi.T, SL2Zi.S, gadd, gmul, gneg]; ring)

private def H_m1 : SL2Zi := ⟨(1, 0), (-2, 0), (1, 0), (-1, 0), by decide⟩
private def H_i  : SL2Zi := ⟨(1, 0), (-1, -1), (1, 0), (0, -1), by decide⟩
private def H_mi : SL2Zi := ⟨(1, 0), (-1, 1), (1, 0), (0, 1), by decide⟩

private lemma W128_H_m1_vals :
    W128 H_m1 = (0, 0) ∧
    W128 ((H_m1 * SL2Zi.S.inv) * SL2Zi.T (2, 2) * (H_m1 * SL2Zi.S.inv).inv) = (128, 0) ∧
    W128 ((H_m1 * SL2Zi.S.inv) * SL2Zi.T (-2, 2) * (H_m1 * SL2Zi.S.inv).inv) = (128, 0) :=
  ⟨W128Fast_sound 16 _ _ (by decide), W128Fast_sound 16 _ _ (by decide), W128Fast_sound 16 _ _ (by decide)⟩

private lemma W128_H_i_vals :
    W128 H_i = (0, 0) ∧
    W128 ((H_i * SL2Zi.S.inv) * SL2Zi.T (2, 2) * (H_i * SL2Zi.S.inv).inv) = (-128, 0) ∧
    W128 ((H_i * SL2Zi.S.inv) * SL2Zi.T (-2, 2) * (H_i * SL2Zi.S.inv).inv) = (0, 0) :=
  ⟨W128Fast_sound 16 _ _ (by decide), W128Fast_sound 16 _ _ (by decide), W128Fast_sound 16 _ _ (by decide)⟩

private lemma W128_H_mi_vals :
    W128 H_mi = (0, 0) ∧
    W128 ((H_mi * SL2Zi.S.inv) * SL2Zi.T (2, 2) * (H_mi * SL2Zi.S.inv).inv) = (0, 0) ∧
    W128 ((H_mi * SL2Zi.S.inv) * SL2Zi.T (-2, 2) * (H_mi * SL2Zi.S.inv).inv) = (-128, 0) :=
  ⟨W128Fast_sound 16 _ _ (by decide), W128Fast_sound 16 _ _ (by decide), W128Fast_sound 16 _ _ (by decide)⟩

/-- Primary characterization: `IsPrimary c` implies `c.1` is odd, `c.2` is even, and `4 ∣ (c.1 - c.2 - 1)`. -/
lemma primary_coords (c : GInt) (hc : IsPrimary c) :
    (c.1 - c.2 - 1) % 4 = 0 ∧ c.2 % 2 = 0 := by
  unfold IsPrimary at hc
  rw [idx8_eq_mod4] at hc
  have h1 := Int.emod_nonneg c.1 (by decide : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos c.1 (by decide : (0 : ℤ) < 4)
  have h3 := Int.emod_nonneg c.2 (by decide : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos c.2 (by decide : (0 : ℤ) < 4)
  have hfin : ∀ u0 v0 : Fin 4, idx8Mod4 u0 v0 = 1 → (u0.1 = 1 ∧ v0.1 = 0) ∨ (u0.1 = 3 ∧ v0.1 = 2) := by decide
  have hm := hfin (mod4Fin c.1) (mod4Fin c.2) hc
  unfold mod4Fin at hm
  simp only at hm
  rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega

/-- Exact closed forms & strict `< |c|/2` bound at the three unit residues `a ≡ u (mod c)` (`u ∈ {-1, i, -i}`). -/
theorem unit_residue_bound (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (m u : GInt)
    (hu : u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1))
    (hrem : gsub M.a (gmul m M.c) = u) :
    ∃ K : ℤ, W128 M = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M.c := by
  obtain ⟨hmod4, hmod2⟩ := primary_coords M.c hc
  -- Helper: given H and z = u0 * (c - 1) = 2(1+i) * q such that (H * L_z).a == u mod c and (H * L_z).c = c:
  have from_HL : ∀ (H : SL2Zi) (q : GInt) (l1 l2 : ℤ) (K : ℤ),
      W128 H = (0, 0) →
      W128 ((H * SL2Zi.S.inv) * SL2Zi.T (2, 2) * (H * SL2Zi.S.inv).inv) = (128 * l1, 0) →
      W128 ((H * SL2Zi.S.inv) * SL2Zi.T (-2, 2) * (H * SL2Zi.S.inv).inv) = (128 * l2, 0) →
      (H * matL (gmul (2, 2) q)).c = M.c →
      (∃ t : GInt, gadd M.a (gmul (gmul (2, 2) t) M.c) = (H * matL (gmul (2, 2) q)).a) →
      K = -q.1 * l1 - q.2 * l2 →
      4 * K ^ 2 < gnorm M.c →
      ∃ K' : ℤ, W128 M = (128 * K', 0) ∧ 4 * K' ^ 2 < gnorm M.c := by
    intro H q l1 l2 K hWH hL1 hL2 hHc ⟨t, hHa⟩ hK hKlt
    have hMT : W128 M = W128 (SL2Zi.T (gmul (2, 2) t) * M) := (W128_shift_21i t M).symm
    have hMa' : (SL2Zi.T (gmul (2, 2) t) * M).a = (H * matL (gmul (2, 2) q)).a := by
      simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, one_gmul]; exact hHa
    have hMc' : (SL2Zi.T (gmul (2, 2) t) * M).c = (H * matL (gmul (2, 2) q)).c := by
      simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, zero_gmul, one_gmul, zero_gadd]; exact hHc.symm
    have ha_sh : IsPrimary (SL2Zi.T (gmul (2, 2) t) * M).a := by
      rw [hMa', ← hHa]
      unfold IsPrimary at ha ⊢
      rw [idx8_gadd, idx8_gmul, idx8_gmul]
      have h0 : idx8 (2, 2) = 0 := by decide
      rw [ha, h0]; generalize idx8 t = it; generalize idx8 M.c = ic; revert it ic; decide
    have hc_sh : IsPrimary (SL2Zi.T (gmul (2, 2) t) * M).c := by
      rw [hMc', hHc]; exact hc
    have hEq := W128_eq_of_same_col _ _ ha_sh hc_sh hMa' hMc'
    -- Now evaluate W128 (H * matL (2(1+i)q)) = W128 ((H * matL (2(1+i)q) * H.inv) * H)!
    set U := H * matL (gmul (2, 2) q) * H.inv
    have hUeq : U = (H * SL2Zi.S.inv) * SL2Zi.T (gmul (2, 2) (gneg q)) * (H * SL2Zi.S.inv).inv := by
      have hng : gneg (gmul (2, 2) q) = gmul (2, 2) (gneg q) := by ext <;> (simp only [gmul, gneg]; ring)
      have hSinv : (H * SL2Zi.S.inv).inv = SL2Zi.S * H.inv := by
        have h1 : (H * SL2Zi.S.inv) * (SL2Zi.S * H.inv) = 1 := by
          calc (H * SL2Zi.S.inv) * (SL2Zi.S * H.inv)
              = H * (SL2Zi.S.inv * SL2Zi.S) * H.inv := by simp only [SL2Zi.mul_assoc']
            _ = 1 := by rw [SL2Zi.inv_mul_self, SL2Zi.mul_one', SL2Zi.mul_inv_self]
        calc (H * SL2Zi.S.inv).inv
            = (H * SL2Zi.S.inv).inv * 1 := (SL2Zi.mul_one' _).symm
          _ = (H * SL2Zi.S.inv).inv * ((H * SL2Zi.S.inv) * (SL2Zi.S * H.inv)) := by rw [h1]
          _ = ((H * SL2Zi.S.inv).inv * (H * SL2Zi.S.inv)) * (SL2Zi.S * H.inv) := (SL2Zi.mul_assoc' _ _ _).symm
          _ = SL2Zi.S * H.inv := by rw [SL2Zi.inv_mul_self, SL2Zi.one_mul']
      rw [hSinv]; unfold U; rw [matL_eq_conj, hng]; simp only [SL2Zi.mul_assoc']
    have hUinG : InGamma U := by rw [hUeq]; exact InGamma.conj _ _ (T_21i_inGamma (gneg q))
    have hUH : U * H = H * matL (gmul (2, 2) q) := by
      unfold U; simp only [SL2Zi.mul_assoc', SL2Zi.inv_mul_self, SL2Zi.mul_one']
    have hWU : W128 U = (128 * K, 0) := by
      rw [hUeq, W128_conj_unipotent, hL1, hL2, hK]
      ext <;> (simp only [gadd, gsmul, gneg]; ring)
    refine ⟨K, ?_, hKlt⟩
    rw [hMT, hEq, ← hUH, W128_mul_of_pmI U H (Or.inl hUinG), hWU, hWH, gadd_zero]
  -- Check each of the three unit residues u ∈ {-1, i, -i}!
  rcases hu with rfl | rfl | rfl
  · -- u = (-1, 0): c - 1 = 2(1+i) * q0 => L_{1-c} has q = -q0 = (-(r+s-1)/4, (r-s-1)/4)!
    -- Wait: H_m1 * L_{1-c} has col1 = (2c - 1, c), and a - m*c = -1 => 2c - 1 - a = (2 - m)*c!
    -- Since a and c are primary, 2c - 1 = 1 mod 2(1+i) => (2 - m) is divisible by 2(1+i)!
    set q : GInt := (-(M.c.1 + M.c.2 - 1) / 4, (M.c.1 - M.c.2 - 1) / 4)
    have hq_spec : gmul (2, 2) q = gsub (1, 0) M.c := by
      ext <;> (simp only [q, gmul, gsub]; omega)
    have hdiv_m : idx8 (gsub (2, 0) m) = 0 := by
      have ha1 : M.a = gadd (gmul m M.c) (-1, 0) := by
        ext
        · have := congrArg Prod.fst hrem; dsimp [gsub] at this; dsimp [gadd]; linarith
        · have := congrArg Prod.snd hrem; dsimp [gsub] at this; dsimp [gadd]; linarith
      have hi := congrArg idx8 ha1
      rw [idx8_gadd, idx8_gmul] at hi
      unfold IsPrimary at ha hc; rw [ha, hc] at hi
      rw [idx8_gsub]; generalize idx8 m = im at hi ⊢; revert im hi; decide
    have ht_ex : ∃ t : GInt, gmul (2, 2) t = gsub (2, 0) m := by
      have hcoord : ∀ z : GInt, idx8 z = 0 → (z.1 + z.2) % 4 = 0 ∧ (-z.1 + z.2) % 4 = 0 := by
        intro z hz; rw [idx8_eq_mod4] at hz
        have hfin : ∀ u0 v0 : Fin 4, idx8Mod4 u0 v0 = 0 → (u0.1 = 0 ∧ v0.1 = 0) ∨ (u0.1 = 2 ∧ v0.1 = 2) := by decide
        have hm := hfin (mod4Fin z.1) (mod4Fin z.2) hz
        unfold mod4Fin at hm; simp only at hm
        have := Int.emod_nonneg z.1 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos z.1 (by decide : (0 : ℤ) < 4)
        have := Int.emod_nonneg z.2 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos z.2 (by decide : (0 : ℤ) < 4)
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      obtain ⟨h1, h2⟩ := hcoord (gsub (2, 0) m) hdiv_m
      refine ⟨(((gsub (2, 0) m).1 + (gsub (2, 0) m).2) / 4, (-(gsub (2, 0) m).1 + (gsub (2, 0) m).2) / 4), ?_⟩
      ext <;> (simp only [gmul]; omega)
    obtain ⟨t, ht⟩ := ht_ex
    refine from_HL H_m1 q 1 1 (M.c.2 / 2) W128_H_m1_vals.1 W128_H_m1_vals.2.1 W128_H_m1_vals.2.2 ?_ ⟨t, ?_⟩ ?_ ?_
    · simp only [H_m1, matL, SL2Zi.mul_def, SL2Zi.mul, hq_spec]; ext <;> (simp only [gadd, gsub, gmul]; ring)
    · simp only [H_m1, matL, SL2Zi.mul_def, SL2Zi.mul, hq_spec, ht]
      have ha1 : M.a.1 - (m.1 * M.c.1 - m.2 * M.c.2) = -1 := congrArg Prod.fst hrem
      have ha2 : M.a.2 - (m.1 * M.c.2 + m.2 * M.c.1) = 0 := congrArg Prod.snd hrem
      ext <;> (simp only [gadd, gsub, gmul]; linarith)
    · dsimp only [q]; omega
    · have hodd : M.c.1 * M.c.1 ≥ 1 := by
        rcases (by omega : M.c.1 ≤ -1 ∨ 1 ≤ M.c.1) with h | h <;> nlinarith
      have hsq : 4 * (M.c.2 / 2) ^ 2 = M.c.2 * M.c.2 := by
        set t2 := M.c.2 / 2
        have h2 : M.c.2 = 2 * t2 := by omega
        rw [h2]; ring
      unfold gnorm; linarith
  · -- u = (0, 1): H_i * L_{i*(c-1)} has col1 = ((1-i)c + i, c)!
    set q : GInt := ((M.c.1 - M.c.2 - 1) / 4, (M.c.1 + M.c.2 - 1) / 4)
    have hq_spec : gmul (2, 2) q = gmul (0, 1) (gsub M.c (1, 0)) := by
      ext <;> (simp only [q, gmul, gsub]; omega)
    have hdiv_m : idx8 (gsub (1, -1) m) = 0 := by
      have ha1 : M.a = gadd (gmul m M.c) (0, 1) := by
        ext
        · have := congrArg Prod.fst hrem; dsimp [gsub] at this; dsimp [gadd]; linarith
        · have := congrArg Prod.snd hrem; dsimp [gsub] at this; dsimp [gadd]; linarith
      have hi := congrArg idx8 ha1
      rw [idx8_gadd, idx8_gmul] at hi
      unfold IsPrimary at ha hc; rw [ha, hc] at hi
      rw [idx8_gsub]; generalize idx8 m = im at hi ⊢; revert im hi; decide
    have ht_ex : ∃ t : GInt, gmul (2, 2) t = gsub (1, -1) m := by
      have hcoord : ∀ z : GInt, idx8 z = 0 → (z.1 + z.2) % 4 = 0 ∧ (-z.1 + z.2) % 4 = 0 := by
        intro z hz; rw [idx8_eq_mod4] at hz
        have hfin : ∀ u0 v0 : Fin 4, idx8Mod4 u0 v0 = 0 → (u0.1 = 0 ∧ v0.1 = 0) ∨ (u0.1 = 2 ∧ v0.1 = 2) := by decide
        have hm := hfin (mod4Fin z.1) (mod4Fin z.2) hz
        unfold mod4Fin at hm; simp only at hm
        have := Int.emod_nonneg z.1 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos z.1 (by decide : (0 : ℤ) < 4)
        have := Int.emod_nonneg z.2 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos z.2 (by decide : (0 : ℤ) < 4)
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      obtain ⟨h1, h2⟩ := hcoord (gsub (1, -1) m) hdiv_m
      refine ⟨(((gsub (1, -1) m).1 + (gsub (1, -1) m).2) / 4, (-(gsub (1, -1) m).1 + (gsub (1, -1) m).2) / 4), ?_⟩
      ext <;> (simp only [gmul]; omega)
    obtain ⟨t, ht⟩ := ht_ex
    refine from_HL H_i q (-1) 0 ((M.c.1 - M.c.2 - 1) / 4) W128_H_i_vals.1 W128_H_i_vals.2.1 W128_H_i_vals.2.2 ?_ ⟨t, ?_⟩ ?_ ?_
    · simp only [H_i, matL, SL2Zi.mul_def, SL2Zi.mul, hq_spec]; ext <;> (simp only [gadd, gsub, gmul]; ring)
    · simp only [H_i, matL, SL2Zi.mul_def, SL2Zi.mul, hq_spec, ht]
      have ha1 : M.a.1 - (m.1 * M.c.1 - m.2 * M.c.2) = 0 := congrArg Prod.fst hrem
      have ha2 : M.a.2 - (m.1 * M.c.2 + m.2 * M.c.1) = 1 := congrArg Prod.snd hrem
      ext <;> (simp only [gadd, gsub, gmul]; linarith)
    · dsimp only [q]; ring
    · have h4 : 4 * ((M.c.1 - M.c.2 - 1) / 4) = M.c.1 - M.c.2 - 1 := by omega
      unfold gnorm at hN ⊢
      nlinarith [sq_nonneg (M.c.1 + M.c.2), sq_nonneg (M.c.1 + 1), sq_nonneg (M.c.2 - 1)]
  · -- u = (0, -1): H_mi * L_{-i*(c-1)} has col1 = ((1+i)c - i, c)!
    set q : GInt := ((-M.c.1 + M.c.2 + 1) / 4, (-M.c.1 - M.c.2 + 1) / 4)
    have hq_spec : gmul (2, 2) q = gmul (0, -1) (gsub M.c (1, 0)) := by
      ext <;> (simp only [q, gmul, gsub]; omega)
    have hdiv_m : idx8 (gsub (1, 1) m) = 0 := by
      have ha1 : M.a = gadd (gmul m M.c) (0, -1) := by
        ext
        · have := congrArg Prod.fst hrem; dsimp [gsub] at this; dsimp [gadd]; linarith
        · have := congrArg Prod.snd hrem; dsimp [gsub] at this; dsimp [gadd]; linarith
      have hi := congrArg idx8 ha1
      rw [idx8_gadd, idx8_gmul] at hi
      unfold IsPrimary at ha hc; rw [ha, hc] at hi
      rw [idx8_gsub]; generalize idx8 m = im at hi ⊢; revert im hi; decide
    have ht_ex : ∃ t : GInt, gmul (2, 2) t = gsub (1, 1) m := by
      have hcoord : ∀ z : GInt, idx8 z = 0 → (z.1 + z.2) % 4 = 0 ∧ (-z.1 + z.2) % 4 = 0 := by
        intro z hz; rw [idx8_eq_mod4] at hz
        have hfin : ∀ u0 v0 : Fin 4, idx8Mod4 u0 v0 = 0 → (u0.1 = 0 ∧ v0.1 = 0) ∨ (u0.1 = 2 ∧ v0.1 = 2) := by decide
        have hm := hfin (mod4Fin z.1) (mod4Fin z.2) hz
        unfold mod4Fin at hm; simp only at hm
        have := Int.emod_nonneg z.1 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos z.1 (by decide : (0 : ℤ) < 4)
        have := Int.emod_nonneg z.2 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos z.2 (by decide : (0 : ℤ) < 4)
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      obtain ⟨h1, h2⟩ := hcoord (gsub (1, 1) m) hdiv_m
      refine ⟨(((gsub (1, 1) m).1 + (gsub (1, 1) m).2) / 4, (-(gsub (1, 1) m).1 + (gsub (1, 1) m).2) / 4), ?_⟩
      ext <;> (simp only [gmul]; omega)
    obtain ⟨t, ht⟩ := ht_ex
    refine from_HL H_mi q 0 (-1) ((-M.c.1 - M.c.2 + 1) / 4) W128_H_mi_vals.1 W128_H_mi_vals.2.1 W128_H_mi_vals.2.2 ?_ ⟨t, ?_⟩ ?_ ?_
    · simp only [H_mi, matL, SL2Zi.mul_def, SL2Zi.mul, hq_spec]; ext <;> (simp only [gadd, gsub, gmul]; ring)
    · simp only [H_mi, matL, SL2Zi.mul_def, SL2Zi.mul, hq_spec, ht]
      have ha1 : M.a.1 - (m.1 * M.c.1 - m.2 * M.c.2) = 0 := congrArg Prod.fst hrem
      have ha2 : M.a.2 - (m.1 * M.c.2 + m.2 * M.c.1) = -1 := congrArg Prod.snd hrem
      ext <;> (simp only [gadd, gsub, gmul]; linarith)
    · dsimp only [q]; ring
    · have h4 : 4 * ((-M.c.1 - M.c.2 + 1) / 4) = -M.c.1 - M.c.2 + 1 := by omega
      unfold gnorm at hN ⊢
      nlinarith [sq_nonneg (M.c.1 - M.c.2), sq_nonneg (M.c.1 + 1), sq_nonneg (M.c.2 + 1)]

/-! ## 3. Exact 33 Minimal `G`-Isometric Disks & 12 Conjugated Unipotent Cusp Reductions -/

/-- Each `G`-isometric disk stores `(M0, C_val, isJ)`:
`M0 ∈ G` has `W128 M0 = (128 * C_val, 0)` and `M0 ≡ ±I` (`isJ = false`) or `±J` (`isJ = true`). -/
structure IsoDiskData where
  M0 : SL2Zi
  C : ℤ
  isJ : Bool

def isoDiskList : List IsoDiskData := [

  --  0: center=(0, 0), N=1, C=+0, tag=mJ
  ⟨⟨(0, 0), (0, -1), (0, -1), (0, 0), by decide⟩, 0, true⟩,
  --  1: center=(-6/5, -2/5), N=5, C=+0, tag=J
  ⟨⟨(2, 2), (2, 3), (-2, -1), (-2, -2), by decide⟩, 0, true⟩,
  --  2: center=(-6/5, 2/5), N=5, C=+0, tag=mJ
  ⟨⟨(2, -2), (2, -3), (-2, 1), (-2, 2), by decide⟩, 0, true⟩,
  --  3: center=(-2/5, -6/5), N=5, C=+0, tag=mJ
  ⟨⟨(2, 2), (2, 5), (-2, 1), (-4, 0), by decide⟩, 0, true⟩,
  --  4: center=(-2/5, 6/5), N=5, C=+0, tag=J
  ⟨⟨(2, -2), (2, 3), (-2, -1), (2, -2), by decide⟩, 0, true⟩,
  --  5: center=(2/5, -6/5), N=5, C=+0, tag=J
  ⟨⟨(-2, 2), (-6, 3), (-2, -1), (-4, -4), by decide⟩, 0, true⟩,
  --  6: center=(2/5, 6/5), N=5, C=+0, tag=mJ
  ⟨⟨(-2, -2), (2, -3), (-2, 1), (-2, -2), by decide⟩, 0, true⟩,
  --  7: center=(6/5, -2/5), N=5, C=+0, tag=mJ
  ⟨⟨(-2, 2), (-6, 5), (-2, 1), (-6, 2), by decide⟩, 0, true⟩,
  --  8: center=(6/5, 2/5), N=5, C=+0, tag=J
  ⟨⟨(-2, -2), (-6, -5), (-2, -1), (-6, -2), by decide⟩, 0, true⟩,
  --  9: center=(-7/4, -1/4), N=8, C=-1, tag=mI
  ⟨⟨(3, 4), (8, 8), (-2, -2), (-5, -4), by decide⟩, -1, false⟩,
  -- 10: center=(-7/4, 1/4), N=8, C=+1, tag=mI
  ⟨⟨(3, -4), (8, -8), (-2, 2), (-5, 4), by decide⟩, 1, false⟩,
  -- 11: center=(-5/4, -3/4), N=8, C=+0, tag=I
  ⟨⟨(1, 4), (-4, 4), (-2, -2), (1, -4), by decide⟩, 0, false⟩,
  -- 12: center=(-5/4, 3/4), N=8, C=+0, tag=I
  ⟨⟨(1, -4), (6, -10), (-2, 2), (-7, 4), by decide⟩, 0, false⟩,
  -- 13: center=(-3/4, -5/4), N=8, C=+0, tag=mI
  ⟨⟨(-1, 4), (-4, 4), (-2, -2), (-1, -4), by decide⟩, 0, false⟩,
  -- 14: center=(-3/4, 5/4), N=8, C=+0, tag=mI
  ⟨⟨(-1, -4), (2, -14), (-2, 2), (-9, 4), by decide⟩, 0, false⟩,
  -- 15: center=(-1/4, -7/4), N=8, C=+1, tag=I
  ⟨⟨(-3, 4), (-6, 6), (-2, -2), (-3, -4), by decide⟩, 1, false⟩,
  -- 16: center=(-1/4, 7/4), N=8, C=-1, tag=I
  ⟨⟨(-3, -4), (-6, -6), (-2, 2), (-3, 4), by decide⟩, -1, false⟩,
  -- 17: center=(1/4, -7/4), N=8, C=+1, tag=mI
  ⟨⟨(3, 4), (6, 10), (-2, 2), (-5, 4), by decide⟩, 1, false⟩,
  -- 18: center=(1/4, 7/4), N=8, C=-1, tag=mI
  ⟨⟨(3, -4), (6, -10), (-2, -2), (-5, -4), by decide⟩, -1, false⟩,
  -- 19: center=(3/4, -5/4), N=8, C=+0, tag=I
  ⟨⟨(1, 4), (0, 12), (-2, 2), (-7, 4), by decide⟩, 0, false⟩,
  -- 20: center=(3/4, 5/4), N=8, C=+0, tag=I
  ⟨⟨(1, -4), (6, -2), (-2, -2), (1, -4), by decide⟩, 0, false⟩,
  -- 21: center=(5/4, -3/4), N=8, C=+0, tag=mI
  ⟨⟨(-1, 4), (-8, 12), (-2, 2), (-9, 4), by decide⟩, 0, false⟩,
  -- 22: center=(5/4, 3/4), N=8, C=+0, tag=mI
  ⟨⟨(-1, -4), (2, -6), (-2, -2), (-1, -4), by decide⟩, 0, false⟩,
  -- 23: center=(7/4, -1/4), N=8, C=-1, tag=I
  ⟨⟨(-3, 4), (-4, 8), (-2, 2), (-3, 4), by decide⟩, -1, false⟩,
  -- 24: center=(7/4, 1/4), N=8, C=+1, tag=I
  ⟨⟨(-3, -4), (-4, -8), (-2, -2), (-3, -4), by decide⟩, 1, false⟩,
  -- 25: center=(-4/3, 0), N=9, C=+0, tag=J
  ⟨⟨(0, 4), (0, 5), (0, -3), (0, -4), by decide⟩, 0, true⟩,
  -- 26: center=(-2/3, -2/3), N=9, C=+1, tag=J
  ⟨⟨(-2, 2), (-8, 5), (0, -3), (2, -10), by decide⟩, 1, true⟩,
  -- 27: center=(-2/3, 2/3), N=9, C=-1, tag=J
  ⟨⟨(2, 2), (0, -3), (0, -3), (-2, 2), by decide⟩, -1, true⟩,
  -- 28: center=(0, -4/3), N=9, C=+0, tag=J
  ⟨⟨(-4, 0), (-8, -3), (0, -3), (2, -6), by decide⟩, 0, true⟩,
  -- 29: center=(0, 4/3), N=9, C=+0, tag=J
  ⟨⟨(4, 0), (0, 5), (0, -3), (4, 0), by decide⟩, 0, true⟩,
  -- 30: center=(2/3, -2/3), N=9, C=+1, tag=J
  ⟨⟨(-2, -2), (0, -3), (0, -3), (2, -2), by decide⟩, 1, true⟩,
  -- 31: center=(2/3, 2/3), N=9, C=-1, tag=J
  ⟨⟨(2, -2), (8, -3), (0, -3), (4, -8), by decide⟩, -1, true⟩,
  -- 32: center=(4/3, 0), N=9, C=+0, tag=J
  ⟨⟨(0, -4), (0, -11), (0, -3), (0, -8), by decide⟩, 0, true⟩
]

/-- Check every one of the 33 `G`-isometric matrices has the certified `W128` value & mod-`2(1+i)` class. -/
def checkIsoDisk (d : IsoDiskData) : Bool :=
  (W128Fast 16 d.M0 == some (128 * d.C, 0)) &&
  if d.isJ then
    ((idx8 d.M0.a == 0) && ((idx8 d.M0.b == 4) && ((idx8 d.M0.c == 4) && (idx8 d.M0.d == 0)))) ||
    ((idx8 d.M0.a == 0) && ((idx8 d.M0.b == 6) && ((idx8 d.M0.c == 6) && (idx8 d.M0.d == 0))))
  else
    ((idx8 d.M0.a == 1) && ((idx8 d.M0.b == 0) && ((idx8 d.M0.c == 0) && (idx8 d.M0.d == 1)))) ||
    ((idx8 d.M0.a == 3) && ((idx8 d.M0.b == 0) && ((idx8 d.M0.c == 0) && (idx8 d.M0.d == 3))))

lemma all_isoDisks_valid : isoDiskList.all checkIsoDisk = true := by decide

/-- Helper: apply ANY certified `G`-isometric disk `d` to a primary-column matrix `M`! -/
lemma apply_isoDisk (d : IsoDiskData) (hd : checkIsoDisk d = true)
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    ∃ (Mp : SL2Zi) (sgn : ℤ),
      (sgn = 1 ∨ sgn = -1) ∧ IsPrimary Mp.a ∧ IsPrimary Mp.c ∧
      gnorm Mp.c = gnorm (gsub (gmul d.M0.a M.c) (gmul d.M0.c M.a)) ∧
      W128 M = gadd (128 * d.C, 0) (gsmul sgn (W128 Mp)) := by
  unfold checkIsoDisk at hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨hW0f, hmod⟩ := hd
  have hW0 : W128 d.M0 = (128 * d.C, 0) := W128Fast_sound 16 d.M0 _ hW0f
  set M' := d.M0.inv * M
  have hM : M = d.M0 * M' := by simp only [M', ← SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.one_mul']
  have hM'c : M'.c = gsub (gmul d.M0.a M.c) (gmul d.M0.c M.a) := by
    ext <;> (simp only [M', SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  have hM'a_idx : idx8 M'.a = add8 (mul8 (idx8 d.M0.d) 1) (mul8 (neg8 (idx8 d.M0.b)) 1) := by
    unfold IsPrimary at ha hc
    simp only [M', SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, idx8_gadd, idx8_gmul, idx8_gneg, ha, hc]
  have hM'c_idx : idx8 M'.c = add8 (mul8 (neg8 (idx8 d.M0.c)) 1) (mul8 (idx8 d.M0.a) 1) := by
    unfold IsPrimary at ha hc
    simp only [M', SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, idx8_gadd, idx8_gmul, idx8_gneg, ha, hc]
  cases hJ : d.isJ
  · simp only [hJ, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmod
    have hW := W128_mul_of_pmI d.M0 M' hmod
    rw [← hM, hW0] at hW
    rcases hmod with ⟨a0, b0, c0, d0⟩ | ⟨a0, b0, c0, d0⟩
    · refine ⟨M', 1, Or.inl rfl, ?_, ?_, ?_, ?_⟩
      · unfold IsPrimary; rw [hM'a_idx, d0, b0]; decide
      · unfold IsPrimary; rw [hM'c_idx, c0, a0]; decide
      · rw [hM'c]
      · rw [hW]; ext <;> (simp only [gadd, gsmul]; ring)
    · set Mp := M' * SL2Zi.Dm1
      have hpa : IsPrimary Mp.a := by
        unfold IsPrimary Mp; simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, idx8_gadd, idx8_gmul, hM'a_idx, d0, b0]
        generalize idx8 M'.b = ib; revert ib; decide
      have hpc : IsPrimary Mp.c := by
        unfold IsPrimary Mp; simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, idx8_gadd, idx8_gmul, hM'c_idx, c0, a0]
        generalize idx8 M'.d = id_; revert id_; decide
      refine ⟨Mp, 1, Or.inl rfl, hpa, hpc, ?_, ?_⟩
      · have : Mp.c = gneg M'.c := by ext <;> (simp only [Mp, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
        rw [this, gnorm_neg, hM'c]
      · have hDm12 : SL2Zi.Dm1 * SL2Zi.Dm1 = 1 := by decide
        have hM'eq : M' = Mp * SL2Zi.Dm1 := by simp only [Mp, SL2Zi.mul_assoc', hDm12, SL2Zi.mul_one']
        rw [hW, hM'eq, W128_mul_Dm1_right Mp hpa hpc]; ext <;> (simp only [gadd, gsmul]; ring)
  · simp only [hJ, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmod
    have hW := W128_mul_of_pmJ d.M0 M' hmod
    rw [← hM, hW0] at hW
    rcases hmod with ⟨a0, b0, c0, d0⟩ | ⟨a0, b0, c0, d0⟩
    · set Mp := M' * SL2Zi.Di
      have hpa : IsPrimary Mp.a := by
        unfold IsPrimary Mp; simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, idx8_gadd, idx8_gmul, hM'a_idx, d0, b0]
        generalize idx8 M'.b = ib; revert ib; decide
      have hpc : IsPrimary Mp.c := by
        unfold IsPrimary Mp; simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, idx8_gadd, idx8_gmul, hM'c_idx, c0, a0]
        generalize idx8 M'.d = id_; revert id_; decide
      refine ⟨Mp, -1, Or.inr rfl, hpa, hpc, ?_, ?_⟩
      · have h1 : Mp.c = gmul M'.c (0, 1) := by ext <;> (simp only [Mp, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul]; ring)
        have h2 : gnorm (0, 1) = 1 := by decide
        rw [h1, gnorm_mul, hM'c, h2, mul_one]
      · have hDiDmi : SL2Zi.Di * SL2Zi.Dmi = 1 := by decide
        have hM'eq : M' = Mp * SL2Zi.Dmi := by simp only [Mp, SL2Zi.mul_assoc', hDiDmi, SL2Zi.mul_one']
        rw [hW, hM'eq, W128_mul_Dmi_right Mp hpa hpc]; ext <;> (simp only [gadd, gsmul, gneg]; ring)
    · set Mp := M' * SL2Zi.Dmi
      have hpa : IsPrimary Mp.a := by
        unfold IsPrimary Mp; simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, idx8_gadd, idx8_gmul, hM'a_idx, d0, b0]
        generalize idx8 M'.b = ib; revert ib; decide
      have hpc : IsPrimary Mp.c := by
        unfold IsPrimary Mp; simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, idx8_gadd, idx8_gmul, hM'c_idx, c0, a0]
        generalize idx8 M'.d = id_; revert id_; decide
      refine ⟨Mp, -1, Or.inr rfl, hpa, hpc, ?_, ?_⟩
      · have h1 : Mp.c = gmul M'.c (0, -1) := by ext <;> (simp only [Mp, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul]; ring)
        have h2 : gnorm (0, -1) = 1 := by decide
        rw [h1, gnorm_mul, hM'c, h2, mul_one]
      · have hDmiDi : SL2Zi.Dmi * SL2Zi.Di = 1 := by decide
        have hM'eq : M' = Mp * SL2Zi.Di := by simp only [Mp, SL2Zi.mul_assoc', hDmiDi, SL2Zi.mul_one']
        rw [hW, hM'eq, W128_mul_Di_right Mp hpa hpc]; ext <;> (simp only [gadd, gsmul, gneg]; ring)

/-- Conjugated unipotent basis matrix `M_m = [[m, -1], [1, 0]]` at any integer cusp `m : GInt`. -/
def matCusp (m : GInt) : SL2Zi :=
  ⟨m, (-1, 0), (1, 0), (0, 0), by ext <;> simp [gsub, gmul]⟩

/-- Certified slopes `(lam1, lam2)` for all 12 nonzero integer cusps in `V(2(1+i))`. -/
def cuspDataList : List (GInt × ℤ × ℤ) := [

  ((1, 0), 0, 0),
  ((-1, 0), 0, 0),
  ((0, 1), 0, 0),
  ((0, -1), 0, 0),
  ((1, 1), 0, 1),
  ((1, -1), 1, 0),
  ((-1, 1), 1, 0),
  ((-1, -1), 0, 1),
  ((2, 0), 1, 1),
  ((-2, 0), 1, 1),
  ((0, 2), 1, 1),
  ((0, -2), 1, 1)
]

def checkCuspData (t : GInt × ℤ × ℤ) : Bool :=
  let H := matCusp t.1
  (W128Fast 16 (H * SL2Zi.T (2, 2) * H.inv) == some (128 * t.2.1, 0)) &&
  (W128Fast 16 (H * SL2Zi.T (-2, 2) * H.inv) == some (128 * t.2.2, 0))

lemma all_cusps_valid : cuspDataList.all checkCuspData = true := by decide

/-- Apply conjugated unipotent reduction `U_{m, q} ∈ Γ(2(1+i))` at integer cusp `m` with slopes `(l1, l2)`!
Chooses `q` as nearest Gaussian integer to `-c / (2(1+i)r)` so `N(c') ≤ 4 * N(r)`! -/
lemma apply_cusp_unipotent (m : GInt) (l1 l2 : ℤ)
    (h1 : W128 (matCusp m * SL2Zi.T (2, 2) * (matCusp m).inv) = (128 * l1, 0))
    (h2 : W128 (matCusp m * SL2Zi.T (-2, 2) * (matCusp m).inv) = (128 * l2, 0))
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr_ne : gsub M.a (gmul m M.c) ≠ (0, 0)) :
    ∃ (Mp : SL2Zi) (q : GInt),
      IsPrimary Mp.a ∧ IsPrimary Mp.c ∧
      gnorm Mp.c ≤ 4 * gnorm (gsub M.a (gmul m M.c)) ∧
      gnorm (gadd M.c (gmul (gmul (2, 2) q) (gsub M.a (gmul m M.c)))) = gnorm Mp.c ∧
      W128 M = gadd (128 * (q.1 * l1 + q.2 * l2), 0) (W128 Mp) := by
  set r := gsub M.a (gmul m M.c)
  set b := gmul (2, 2) r
  have hb_ne : b ≠ (0, 0) := by
    intro hb; apply hr_ne; apply (gnorm_eq_zero_iff r).mp
    have h := congrArg gnorm hb; rw [gnorm_mul] at h; have h8 : gnorm (2, 2) = 8 := by decide
    have h0 : gnorm (0, 0) = 0 := by decide
    rw [h8, h0] at h; omega
  set qr := divmodNearest (gneg M.c) b
  set q := qr.1
  set U := matCusp m * SL2Zi.T (gmul (2, 2) q) * (matCusp m).inv
  have hU_inG : InGamma U := InGamma.conj (matCusp m) _ (T_21i_inGamma q)
  set Mp := U.inv * M
  have hM : M = U * Mp := by simp only [Mp, ← SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.one_mul']
  have hMpa : IsPrimary Mp.a := by
    obtain ⟨ua, ub, uc, ud⟩ := hU_inG.inv
    unfold IsPrimary at ha hc ⊢; unfold Mp
    simp only [SL2Zi.mul_def, SL2Zi.mul, idx8_gadd, idx8_gmul, ua, ub, ha, hc]; decide
  have hMpc : IsPrimary Mp.c := by
    obtain ⟨ua, ub, uc, ud⟩ := hU_inG.inv
    unfold IsPrimary at ha hc ⊢; unfold Mp
    simp only [SL2Zi.mul_def, SL2Zi.mul, idx8_gadd, idx8_gmul, uc, ud, ha, hc]; decide
  have hMp_c_eq : Mp.c = gadd M.c (gmul (gmul (2, 2) q) r) := by
    ext <;> (simp only [Mp, U, r, matCusp, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, SL2Zi.T, gadd, gsub, gmul, gneg]; ring)
  have hMp_c_rem : Mp.c = gneg qr.2 := by
    have hspec := divmodNearest_spec (gneg M.c) b
    have hs1 : (q.1 * b.1 - q.2 * b.2) + qr.2.1 = -M.c.1 := congrArg Prod.fst hspec
    have hs2 : (q.1 * b.2 + q.2 * b.1) + qr.2.2 = -M.c.2 := congrArg Prod.snd hspec
    rw [hMp_c_eq]
    ext <;> (simp only [b, gadd, gmul, gneg] at hs1 hs2 ⊢; linarith)
  have hnorm_le : gnorm Mp.c ≤ 4 * gnorm r := by
    rw [hMp_c_rem, gnorm_neg]
    have hle := divmodNearest_norm_le (gneg M.c) b hb_ne
    have h8 : gnorm (2, 2) = 8 := by decide
    have hb8 : gnorm b = 8 * gnorm r := by unfold b; rw [gnorm_mul, h8]
    dsimp only [qr]; omega
  refine ⟨Mp, q, hMpa, hMpc, hnorm_le, by rw [hMp_c_eq], ?_⟩
  rw [hM, W128_mul_of_pmI U Mp (Or.inl hU_inG)]
  unfold U; rw [W128_conj_unipotent, h1, h2]
  ext <;> (simp only [gadd, gsmul]; ring)

/-! ## 4. Exhaustive Pure-Kernel Base Case (`5 ≤ N(c) < 100` outside zero-error disks & unit cusps) -/

/-- Exact integer test for whether `a / c` lies inside any of the 25 zero-error disks
(`D1`, 4 odd cusps, 8 `D5` disks, 4 `D9ax` disks, 8 `D8_0` disks) or has `N(a - m*c) = 1`
at any of the 8 even cusps `m`. -/
def inZeroOrUnit (a c : GInt) : Bool :=
  let nc := gnorm c
  let x := a.1 * c.1 + a.2 * c.2
  let y := a.2 * c.1 - a.1 * c.2
  -- D1: x^2 + y^2 < nc^2
  (x * x + y * y < nc * nc) ||
  -- 4 odd cusps: 4 * ((x - mx*nc)^2 + (y - my*nc)^2) < nc^2
  ([(1, 0), (-1, 0), (0, 1), (0, -1)] : List GInt).any (fun m =>
    4 * ((x - m.1 * nc) ^ 2 + (y - m.2 * nc) ^ 2) < nc * nc) ||
  -- 8 D5 disks: 5 * ((5x - p*nc)^2 + (5y - q*nc)^2) < 25 * nc^2
  ([(6, 2), (6, -2), (-6, 2), (-6, -2), (2, 6), (2, -6), (-2, 6), (-2, -6)] : List GInt).any (fun pq =>
    5 * ((5 * x - pq.1 * nc) ^ 2 + (5 * y - pq.2 * nc) ^ 2) < 25 * nc * nc) ||
  -- 4 D9ax disks: 9 * ((3x - p*nc)^2 + (3y - q*nc)^2) < 9 * nc^2
  ([(4, 0), (-4, 0), (0, 4), (0, -4)] : List GInt).any (fun pq =>
    (3 * x - pq.1 * nc) ^ 2 + (3 * y - pq.2 * nc) ^ 2 < nc * nc) ||
  -- 8 D8_0 disks: 8 * ((4x - p*nc)^2 + (4y - q*nc)^2) < 16 * nc^2
  ([(5, 3), (5, -3), (-5, 3), (-5, -3), (3, 5), (3, -5), (-3, 5), (-3, -5)] : List GInt).any (fun pq =>
    (4 * x - pq.1 * nc) ^ 2 + (4 * y - pq.2 * nc) ^ 2 < 2 * nc * nc) ||
  -- 8 even cusps with unit remainder N(a - m*c) == 1
  ([(1, 1), (1, -1), (-1, 1), (-1, -1), (2, 0), (-2, 0), (0, 2), (0, -2)] : List GInt).any (fun m =>
    gnorm (gsub a (gmul m c)) == 1)

/-- Coprimality check in `Z[i]` via Euclidean GCD norm = 1. -/
def gcdG (a b : GInt) : GInt :=
  if _hb : b = (0, 0) then a
  else gcdG b (divmodNearest a b).2
termination_by gnormNat b
decreasing_by exact divmodNearest_normNat_lt a b _hb

def gcdGFuel : Nat → GInt → GInt → Option GInt
  | 0, _, _ => none
  | fuel + 1, a, b =>
    if b = (0, 0) then some a
    else gcdGFuel fuel b (divmodNearest a b).2

lemma gcdGFuel_sound (fuel : Nat) (a b g : GInt)
    (h : gcdGFuel fuel a b = some g) : gcdG a b = g := by
  induction fuel generalizing a b g with
  | zero => simp [gcdGFuel] at h
  | succ k ih =>
    rw [gcdG.eq_def a b]
    unfold gcdGFuel at h
    split_ifs at h with hb
    · rw [dite_eq_left hb]; simpa using h
    · rw [dite_eq_right hb]; exact ih _ _ _ h

private lemma gcdG_of_det (a b c d : GInt) (hdet : gsub (gmul a d) (gmul b c) = (1, 0)) :
    gnorm (gcdG a c) = 1 := by
  rw [gcdG.eq_def]
  split_ifs with hc
  · rw [hc, gmul_zero] at hdet
    have hmul : gmul a d = (1, 0) := by
      ext
      · have := congrArg Prod.fst hdet; dsimp [gsub] at this; linarith
      · have := congrArg Prod.snd hdet; dsimp [gsub] at this; linarith
    have hn : gnorm a * gnorm d = 1 := by rw [← gnorm_mul, hmul]; decide
    have ha0 := gnorm_nonneg a; have hd0 := gnorm_nonneg d
    have hd1 : 1 ≤ gnorm d := by
      rcases (by omega : gnorm d = 0 ∨ 1 ≤ gnorm d) with h0 | h1
      · rw [h0, mul_zero] at hn; omega
      · exact h1
    nlinarith
  · set q := (divmodNearest a c).1; set r := (divmodNearest a c).2
    have hspec := divmodNearest_spec a c
    have hdet' : gsub (gmul c (gsub (gmul q d) b)) (gmul (gneg d) r) = (1, 0) := by
      have h1 : a.1 * d.1 - a.2 * d.2 - (b.1 * c.1 - b.2 * c.2) = 1 := congrArg Prod.fst hdet
      have h2 : a.1 * d.2 + a.2 * d.1 - (b.1 * c.2 + b.2 * c.1) = 0 := congrArg Prod.snd hdet
      have s1 : (q.1 * c.1 - q.2 * c.2) + r.1 = a.1 := congrArg Prod.fst hspec
      have s2 : (q.1 * c.2 + q.2 * c.1) + r.2 = a.2 := congrArg Prod.snd hspec
      ext <;> simp only [gsub, gmul, gneg]
      · linear_combination h1 + d.1 * s1 - d.2 * s2
      · linear_combination h2 + d.2 * s1 + d.1 * s2
    exact gcdG_of_det c (gneg d) r (gsub (gmul q d) b) hdet'
termination_by gnormNat c
decreasing_by exact divmodNearest_normNat_lt a c hc

lemma gcdG_of_SL2Zi (M : SL2Zi) : gnorm (gcdG M.a M.c) = 1 :=
  gcdG_of_det M.a M.b M.c M.d M.det_eq

/-- Check a single base-case pair `(a, c)` via pure-kernel fuelled `factorColFuel 16`. -/
def checkBasePair (a c : GInt) : Bool :=
  match factorColFuel 16 a c with
  | none => false
  | some w =>
    let v := W128Word w
    let k := v.1 / 128
    (v.2 == 0) && (v.1 == 128 * k) && (4 * k * k < gnorm c)

/-- Bounded exhaustive kernel check parameterized by a slice `crSlice` of `c.1` values.
Pre-filters by `ar^2 + as^2 ≤ 4*nc` before `inZeroOrUnit`; only 124 pairs total across all slices invoke `W128Word`! -/
def checkBaseSlice (crSlice : List ℤ) : Bool :=
  let csList : List ℤ := [-8, -6, -4, -2, 0, 2, 4, 6, 8]
  let arList : List ℤ := [-19, -17, -15, -13, -11, -9, -7, -5, -3, -1, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19]
  let asList : List ℤ := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
  crSlice.all fun cr =>
    csList.all fun cs =>
      let c : GInt := (cr, cs)
      let nc := gnorm c
      if (idx8 c == 1) && (5 ≤ nc) && (nc < 100) then
        arList.all fun ar =>
          asList.all fun as_ =>
            let a : GInt := (ar, as_)
            if (idx8 a == 1) && (ar * ar + as_ * as_ ≤ 4 * nc) then
              let x := ar * cr + as_ * cs
              let y := as_ * cr - ar * cs
              if (|x| + |y| ≤ 2 * nc) && !(inZeroOrUnit a c) then
                match gcdGFuel 16 a c with
                | none => false
                | some g => if gnorm g == 1 then checkBasePair a c else true
              else true
            else true
      else true

private lemma base_slice_1 : checkBaseSlice [-9, -7] = true := by decide
private lemma base_slice_2 : checkBaseSlice [-5, -3] = true := by decide
private lemma base_slice_3a : checkBaseSlice [-1] = true := by decide
private lemma base_slice_3b : checkBaseSlice [1] = true := by decide
private lemma base_slice_4 : checkBaseSlice [3, 5] = true := by decide
private lemma base_slice_5a : checkBaseSlice [7] = true := by decide
private lemma base_slice_5b : checkBaseSlice [9] = true := by decide

private lemma checkBaseSlice_append (l1 l2 : List ℤ) :
    checkBaseSlice (l1 ++ l2) = (checkBaseSlice l1 && checkBaseSlice l2) := by
  unfold checkBaseSlice; exact List.all_append

lemma base_case_certified : checkBaseSlice [-9, -7, -5, -3, -1, 1, 3, 5, 7, 9] = true := by
  have h : ([-9, -7, -5, -3, -1, 1, 3, 5, 7, 9] : List ℤ) =
      ([-9, -7] ++ ([-5, -3] ++ ([-1] ++ ([1] ++ ([3, 5] ++ ([7] ++ [9])))))) := rfl
  rw [h, checkBaseSlice_append, checkBaseSlice_append, checkBaseSlice_append,
      checkBaseSlice_append, checkBaseSlice_append, checkBaseSlice_append,
      base_slice_1, base_slice_2, base_slice_3a, base_slice_3b, base_slice_4,
      base_slice_5a, base_slice_5b]
  rfl

/-- Extract the exact base-case theorem for ANY `M : SL2Zi` with `5 ≤ N(M.c) < 100` in the Voronoi diamond
outside `inZeroOrUnit`. -/
lemma base_case_theorem (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (h5 : 5 ≤ gnorm M.c) (h100 : gnorm M.c < 100)
    (hV : |M.a.1 * M.c.1 + M.a.2 * M.c.2| + |M.a.2 * M.c.1 - M.a.1 * M.c.2| ≤ 2 * gnorm M.c)
    (hout : inZeroOrUnit M.a M.c = false) :
    ∃ K : ℤ, W128 M = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M.c := by
  obtain ⟨hcm4, hcm2⟩ := primary_coords M.c hc
  obtain ⟨ham4, ham2⟩ := primary_coords M.a ha
  have hcr : M.c.1 ∈ ([-9, -7, -5, -3, -1, 1, 3, 5, 7, 9] : List ℤ) := by
    have hsq : M.c.1 * M.c.1 < 100 := by unfold gnorm at h100; nlinarith
    have hb : -9 ≤ M.c.1 ∧ M.c.1 ≤ 9 := ⟨by nlinarith, by nlinarith⟩
    have hodd : M.c.1 % 2 = 1 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hcs : M.c.2 ∈ ([-8, -6, -4, -2, 0, 2, 4, 6, 8] : List ℤ) := by
    have hsq : M.c.2 * M.c.2 < 100 := by unfold gnorm at h100; nlinarith
    have hb : -9 ≤ M.c.2 ∧ M.c.2 ≤ 9 := ⟨by nlinarith, by nlinarith⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hna_le : gnorm M.a ≤ 4 * gnorm M.c := by
    set x := M.a.1 * M.c.1 + M.a.2 * M.c.2
    set y := M.a.2 * M.c.1 - M.a.1 * M.c.2
    have hV' : |x| + |y| ≤ 2 * gnorm M.c := hV
    have hxy : x * x + y * y = gnorm M.a * gnorm M.c := by unfold x y gnorm; ring
    have hab : x * x + y * y ≤ (|x| + |y|) ^ 2 := by
      have : |x| ^ 2 = x * x := by rw [sq_abs]; ring
      have : |y| ^ 2 = y * y := by rw [sq_abs]; ring
      nlinarith [abs_nonneg x, abs_nonneg y]
    have hsq : (|x| + |y|) ^ 2 ≤ (2 * gnorm M.c) ^ 2 := by
      nlinarith [abs_nonneg x, abs_nonneg y]
    nlinarith
  have har : M.a.1 ∈ ([-19, -17, -15, -13, -11, -9, -7, -5, -3, -1, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19] : List ℤ) := by
    have hsq : M.a.1 * M.a.1 < 400 := by unfold gnorm at hna_le h100; nlinarith
    have hb : -19 ≤ M.a.1 ∧ M.a.1 ≤ 19 := ⟨by nlinarith, by nlinarith⟩
    have hodd : M.a.1 % 2 = 1 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have has_ : M.a.2 ∈ ([-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18] : List ℤ) := by
    have hsq : M.a.2 * M.a.2 < 400 := by unfold gnorm at hna_le h100; nlinarith
    have hb : -19 ≤ M.a.2 ∧ M.a.2 ≤ 19 := ⟨by nlinarith, by nlinarith⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hbc := base_case_certified
  unfold checkBaseSlice at hbc
  simp only [List.all_eq_true] at hbc
  have h1 := hbc M.c.1 hcr M.c.2 hcs
  have hcond1 : ((idx8 M.c == 1) && (5 ≤ gnorm M.c) && (gnorm M.c < 100)) = true := by
    unfold IsPrimary at hc; simp [hc, h5, h100]
  rw [ite_eq_left hcond1] at h1
  simp only [List.all_eq_true] at h1
  have h2 := h1 M.a.1 har M.a.2 has_
  have hcond2a : ((idx8 M.a == 1) && (M.a.1 * M.a.1 + M.a.2 * M.a.2 ≤ 4 * gnorm M.c)) = true := by
    have hna_le' : M.a.1 * M.a.1 + M.a.2 * M.a.2 ≤ 4 * gnorm M.c := hna_le
    unfold IsPrimary at ha; simp [ha, hna_le']
  rw [ite_eq_left hcond2a] at h2
  have hcond2b : ((|M.a.1 * M.c.1 + M.a.2 * M.c.2| + |M.a.2 * M.c.1 - M.a.1 * M.c.2| ≤ 2 * gnorm M.c) &&
      !(inZeroOrUnit M.a M.c)) = true := by
    simp [hV, hout]
  rw [ite_eq_left hcond2b] at h2
  cases hg : gcdGFuel 16 M.a M.c with
  | none => simp [hg] at h2
  | some g =>
    simp only [hg] at h2
    have hgeq : g = gcdG M.a M.c := (gcdGFuel_sound 16 M.a M.c g hg).symm
    have hgn1 : gnorm g = 1 := by rw [hgeq]; exact gcdG_of_SL2Zi M
    have hgn1b : (gnorm g == 1) = true := by simp [hgn1]
    rw [ite_eq_left hgn1b] at h2
    unfold checkBasePair at h2
    cases hw : factorColFuel 16 M.a M.c with
    | none => simp [hw] at h2
    | some w =>
      simp only [hw, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      have hw_eq : W128Col M.a M.c = W128Word w := by
        unfold W128Col; rw [factorColFuel_sound 16 M.a M.c w hw]
      refine ⟨(W128Word w).1 / 128, ?_, ?_⟩
      · rw [W128_eq_W128Col M ha hc, hw_eq]; exact Prod.ext h2.1.2 h2.1.1
      · nlinarith [h2.2]

/-! ## 5. Voronoi Shift into `|x| + |y| ≤ 2` & Complete Strong Induction -/

/-- For ANY primary `M.a, M.c` (`M.c ≠ 0`), shifting `M` on the left by `T(2(1+i)*q)` places
`a'/c` inside the Voronoi diamond `|x| + |y| ≤ 2` without changing `W128 M`. -/
lemma shift_into_voronoi (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    ∃ M' : SL2Zi, IsPrimary M'.a ∧ M'.c = M.c ∧ W128 M' = W128 M ∧
      |M'.a.1 * M.c.1 + M'.a.2 * M.c.2| + |M'.a.2 * M.c.1 - M'.a.1 * M.c.2| ≤ 2 * gnorm M.c := by
  have hc_ne : M.c ≠ (0, 0) := by
    intro h0; unfold IsPrimary at hc; rw [h0] at hc; revert hc; decide
  set b := gmul (2, 2) M.c
  have hb_ne : b ≠ (0, 0) := by
    intro hb; apply hc_ne; apply (gnorm_eq_zero_iff M.c).mp
    have h := congrArg gnorm hb; rw [gnorm_mul] at h; have h8 : gnorm (2, 2) = 8 := by decide
    have h0 : gnorm (0, 0) = 0 := by decide
    rw [h8, h0] at h; omega
  set qr := divmodNearest M.a b
  set q := gneg qr.1
  set M' := SL2Zi.T (gmul (2, 2) q) * M
  have hM'a : M'.a = qr.2 := by
    have hspec := divmodNearest_spec M.a b
    have s1 : (qr.1.1 * b.1 - qr.1.2 * b.2) + qr.2.1 = M.a.1 := congrArg Prod.fst hspec
    have s2 : (qr.1.1 * b.2 + qr.1.2 * b.1) + qr.2.2 = M.a.2 := congrArg Prod.snd hspec
    ext <;> (simp only [M', q, b, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul, gneg] at s1 s2 ⊢; linarith)
  have hM'c : M'.c = M.c := by
    simp only [M', SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, zero_gmul, one_gmul, zero_gadd]
  have hpa : IsPrimary M'.a := by
    obtain ⟨ta, tb, _, _⟩ := T_21i_inGamma q
    unfold IsPrimary at ha hc ⊢; unfold M'
    simp only [SL2Zi.mul_def, SL2Zi.mul, idx8_gadd, idx8_gmul, ta, tb, ha, hc]; decide
  have hV : |M'.a.1 * M.c.1 + M'.a.2 * M.c.2| + |M'.a.2 * M.c.1 - M'.a.1 * M.c.2| ≤ 2 * gnorm M.c := by
    have hnb : 0 < gnorm b := (gnorm_pos_iff b).mpr hb_ne
    have h8 : gnorm (2, 2) = 8 := by decide
    have hb8 : gnorm b = 8 * gnorm M.c := by unfold b; rw [gnorm_mul, h8]
    have hnum_r : gmul qr.2 (gconj b) =
        ((gmul M.a (gconj b)).1 - qr.1.1 * gnorm b, (gmul M.a (gconj b)).2 - qr.1.2 * gnorm b) := by
      have hspec := divmodNearest_spec M.a b
      have s1 : (qr.1.1 * b.1 - qr.1.2 * b.2) + qr.2.1 = M.a.1 := congrArg Prod.fst hspec
      have s2 : (qr.1.1 * b.2 + qr.1.2 * b.1) + qr.2.2 = M.a.2 := congrArg Prod.snd hspec
      ext <;> simp only [gmul, gconj, gnorm]
      · linear_combination b.1 * s1 + b.2 * s2
      · linear_combination -b.2 * s1 + b.1 * s2
    have h2nb : 0 < 2 * gnorm b := by omega
    have hr1 : 0 ≤ (2 * (gmul M.a (gconj b)).1 + gnorm b) % (2 * gnorm b) ∧
               (2 * (gmul M.a (gconj b)).1 + gnorm b) % (2 * gnorm b) < 2 * gnorm b :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h2nb⟩
    have hr2 : 0 ≤ (2 * (gmul M.a (gconj b)).2 + gnorm b) % (2 * gnorm b) ∧
               (2 * (gmul M.a (gconj b)).2 + gnorm b) % (2 * gnorm b) < 2 * gnorm b :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h2nb⟩
    have hd1 : 2 * gnorm b * qr.1.1 + (2 * (gmul M.a (gconj b)).1 + gnorm b) % (2 * gnorm b) =
        2 * (gmul M.a (gconj b)).1 + gnorm b := by
      dsimp only [qr, divmodNearest]
      have := Int.emod_add_mul_ediv (2 * (gmul M.a (gconj b)).1 + gnorm b) (2 * gnorm b); linarith
    have hd2 : 2 * gnorm b * qr.1.2 + (2 * (gmul M.a (gconj b)).2 + gnorm b) % (2 * gnorm b) =
        2 * (gmul M.a (gconj b)).2 + gnorm b := by
      dsimp only [qr, divmodNearest]
      have := Int.emod_add_mul_ediv (2 * (gmul M.a (gconj b)).2 + gnorm b) (2 * gnorm b); linarith
    have hxy1 : (gmul qr.2 (gconj b)).1 = 2 * ((M'.a.1 * M.c.1 + M'.a.2 * M.c.2) + (M'.a.2 * M.c.1 - M'.a.1 * M.c.2)) := by
      rw [hM'a]; unfold b gmul gconj; ring
    have hxy2 : (gmul qr.2 (gconj b)).2 = 2 * ((M'.a.2 * M.c.1 - M'.a.1 * M.c.2) - (M'.a.1 * M.c.1 + M'.a.2 * M.c.2)) := by
      rw [hM'a]; unfold b gmul gconj; ring
    have he1 : (gmul qr.2 (gconj b)).1 = (gmul M.a (gconj b)).1 - qr.1.1 * gnorm b := congrArg Prod.fst hnum_r
    have he2 : (gmul qr.2 (gconj b)).2 = (gmul M.a (gconj b)).2 - qr.1.2 * gnorm b := congrArg Prod.snd hnum_r
    set X := M'.a.1 * M.c.1 + M'.a.2 * M.c.2
    set Y := M'.a.2 * M.c.1 - M'.a.1 * M.c.2
    have hsum_lo : -2 * gnorm M.c ≤ X + Y := by linarith
    have hsum_hi : X + Y ≤ 2 * gnorm M.c := by linarith
    have hdif_lo : -2 * gnorm M.c ≤ Y - X := by linarith
    have hdif_hi : Y - X ≤ 2 * gnorm M.c := by linarith
    rcases abs_choice X with hX | hX <;> rcases abs_choice Y with hY | hY <;> linarith
  exact ⟨M', hpa, hM'c, W128_shift_21i q M, hV⟩

/-- Helper: lookup index `i` in `isoDiskList` and certify `checkIsoDisk` from `all_isoDisks_valid`. -/
private lemma isoDisk_valid_at (i : Nat) (hi : i < isoDiskList.length) :
    checkIsoDisk (isoDiskList[i]) = true := by
  have h := all_isoDisks_valid
  rw [List.all_eq_true] at h
  exact h _ (List.getElem_mem hi)

private lemma cuspData_valid_at (i : Nat) (hi : i < cuspDataList.length) :
    checkCuspData (cuspDataList[i]) = true := by
  have h := all_cusps_valid
  rw [List.all_eq_true] at h
  exact h _ (List.getElem_mem hi)

/-- Universal pure-integer norm identity for any Gaussian disk `alpha / gamma` of norm `Ng`:
`Ng * gnorm(alpha*c - gamma*a) * gnorm(c) = (Ng*x - p_c*nc)^2 + (Ng*y - q_c*nc)^2`. -/
private lemma iso_norm_int_id (a c alpha gamma : GInt) (Ng p_c q_c : ℤ)
    (hNg : gnorm gamma = Ng)
    (hp : alpha.1 * gamma.1 + alpha.2 * gamma.2 = p_c)
    (hq : alpha.2 * gamma.1 - alpha.1 * gamma.2 = q_c) :
    Ng * gnorm (gsub (gmul alpha c) (gmul gamma a)) * gnorm c =
      (Ng * (a.1 * c.1 + a.2 * c.2) - p_c * gnorm c) ^ 2 +
      (Ng * (a.2 * c.1 - a.1 * c.2) - q_c * gnorm c) ^ 2 := by
  rw [← hNg, ← hp, ← hq]; unfold gnorm gsub gmul; ring

/-- Exact rational arithmetic bridge: if `(x/nc - p_c/Ng)^2 + (y/nc - q_c/Ng)^2 ≤ r2`, then
`gnorm (alpha * c - gamma * a) ≤ Ng * r2 * nc`. -/
private lemma iso_norm_bound_int (a c alpha gamma : GInt) (Ng p_c q_c : ℤ) (r2 : ℚ)
    (hNg : gnorm gamma = Ng) (hNg_pos : 0 < Ng)
    (hp : alpha.1 * gamma.1 + alpha.2 * gamma.2 = p_c)
    (hq : alpha.2 * gamma.1 - alpha.1 * gamma.2 = q_c)
    (hnc : 0 < gnorm c)
    (hin : (((a.1 * c.1 + a.2 * c.2 : ℤ) : ℚ) / (gnorm c : ℚ) - (p_c : ℚ) / (Ng : ℚ)) ^ 2 +
           (((a.2 * c.1 - a.1 * c.2 : ℤ) : ℚ) / (gnorm c : ℚ) - (q_c : ℚ) / (Ng : ℚ)) ^ 2 ≤ r2) :
    (gnorm (gsub (gmul alpha c) (gmul gamma a)) : ℚ) ≤ (Ng : ℚ) * r2 * (gnorm c : ℚ) := by
  have hnc_q : (0 : ℚ) < (gnorm c : ℚ) := by exact_mod_cast hnc
  have hNg_q : (0 : ℚ) < (Ng : ℚ) := by exact_mod_cast hNg_pos
  have hnc_ne : (gnorm c : ℚ) ≠ 0 := ne_of_gt hnc_q
  have hNg_ne : (Ng : ℚ) ≠ 0 := ne_of_gt hNg_q
  have hid_q : (Ng : ℚ) * (gnorm (gsub (gmul alpha c) (gmul gamma a)) : ℚ) * (gnorm c : ℚ) =
      ((Ng : ℚ) * ((a.1 * c.1 + a.2 * c.2 : ℤ) : ℚ) - (p_c : ℚ) * (gnorm c : ℚ)) ^ 2 +
      ((Ng : ℚ) * ((a.2 * c.1 - a.1 * c.2 : ℤ) : ℚ) - (q_c : ℚ) * (gnorm c : ℚ)) ^ 2 := by
    exact_mod_cast iso_norm_int_id a c alpha gamma Ng p_c q_c hNg hp hq
  have hmul := mul_le_mul_of_nonneg_left hin (mul_nonneg (sq_nonneg (Ng : ℚ)) (sq_nonneg (gnorm c : ℚ)))
  have hlhs : (Ng : ℚ) ^ 2 * (gnorm c : ℚ) ^ 2 *
      ((((a.1 * c.1 + a.2 * c.2 : ℤ) : ℚ) / (gnorm c : ℚ) - (p_c : ℚ) / (Ng : ℚ)) ^ 2 +
       (((a.2 * c.1 - a.1 * c.2 : ℤ) : ℚ) / (gnorm c : ℚ) - (q_c : ℚ) / (Ng : ℚ)) ^ 2) =
      (Ng : ℚ) * (gnorm (gsub (gmul alpha c) (gmul gamma a)) : ℚ) * (gnorm c : ℚ) := by
    rw [hid_q]; field_simp [hnc_ne, hNg_ne]
  rw [hlhs] at hmul
  have hpos : (0 : ℚ) < (Ng : ℚ) * (gnorm c : ℚ) := mul_pos hNg_q hnc_q
  have hrhs : (Ng : ℚ) ^ 2 * (gnorm c : ℚ) ^ 2 * r2 = ((Ng : ℚ) * r2 * (gnorm c : ℚ)) * ((Ng : ℚ) * (gnorm c : ℚ)) := by ring
  have hlhs2 : (Ng : ℚ) * (gnorm (gsub (gmul alpha c) (gmul gamma a)) : ℚ) * (gnorm c : ℚ) =
      (gnorm (gsub (gmul alpha c) (gmul gamma a)) : ℚ) * ((Ng : ℚ) * (gnorm c : ℚ)) := by ring
  rw [hlhs2, hrhs] at hmul
  exact le_of_mul_le_mul_right hmul hpos

/-- Exact integer arithmetic bridge at an integer cusp `m`: `(x/nc - m.1)^2 + (y/nc - m.2)^2 ≤ r2`
implies `gnorm (a - m * c) ≤ r2 * gnorm c`. -/
private lemma cusp_norm_bound (a c m : GInt) (r2 : ℚ) (hnc : 0 < gnorm c)
    (hin : (((a.1 * c.1 + a.2 * c.2 : ℤ) : ℚ) / (gnorm c : ℚ) - (m.1 : ℚ)) ^ 2 +
           (((a.2 * c.1 - a.1 * c.2 : ℤ) : ℚ) / (gnorm c : ℚ) - (m.2 : ℚ)) ^ 2 ≤ r2) :
    (gnorm (gsub a (gmul m c)) : ℚ) ≤ r2 * (gnorm c : ℚ) := by
  have hnc_q : (0 : ℚ) < (gnorm c : ℚ) := by exact_mod_cast hnc
  have hnc_ne : (gnorm c : ℚ) ≠ 0 := ne_of_gt hnc_q
  have hmul := mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℚ) ≤ (gnorm c : ℚ) ^ 2)
  have hlhs : (gnorm c : ℚ) ^ 2 *
      ((((a.1 * c.1 + a.2 * c.2 : ℤ) : ℚ) / (gnorm c : ℚ) - (m.1 : ℚ)) ^ 2 +
       (((a.2 * c.1 - a.1 * c.2 : ℤ) : ℚ) / (gnorm c : ℚ) - (m.2 : ℚ)) ^ 2) =
      (gnorm (gsub a (gmul m c)) : ℚ) * (gnorm c : ℚ) := by
    field_simp [hnc_ne]; push_cast [gnorm, gsub, gmul]; ring
  rw [hlhs] at hmul
  exact le_of_mul_le_mul_right (by linarith) hnc_q

/-- Exact induction inequality for `|C| = 1` disk (`N(c') ≤ rho2 * N(c)` with `rho2 ≤ 16/25` and `N(c) ≥ 100`):
if `4 * Kp^2 < N(c')`, then `4 * (C ± Kp)^2 < N(c)`! -/
private lemma combine_C1_bound (C Kp Nc Ncp : ℤ) (hC : C = 1 ∨ C = -1)
    (hNc : 100 ≤ Nc) (hNcp : 25 * Ncp ≤ 16 * Nc) (hKp : 4 * Kp ^ 2 < Ncp) :
    4 * (C + Kp) ^ 2 < Nc := by
  -- |C + Kp| ≤ 1 + |Kp|; 4*(1 + |Kp|)^2 = 4 + 8|Kp| + 4 Kp^2.
  -- From 4 Kp^2 < Ncp ≤ (16/25) Nc: (2|Kp|)^2 < (16/25) Nc => 2|Kp| < (4/5) sqrt(Nc),
  -- and 2|C| = 2 ≤ (1/5) sqrt(Nc) (since Nc ≥ 100 => sqrt(Nc) ≥ 10)!
  -- Square-free pure polynomial proof: show (2*|Kp|)^2 < (16/25)*Nc AND (Nc - 2*sqrt(Nc)*...):
  -- Even cleaner: 2 * |C + Kp| ≤ 2 + 2*|Kp| < (1/5)*sqrt(Nc) + (4/5)*sqrt(Nc) = sqrt(Nc)
  -- <=> 4 * (1 + |Kp|)^2 < Nc <=> 25 * (4 Kp^2) < 16 * Nc and Nc ≥ 100!
  have h1 : 100 * Kp ^ 2 < 16 * Nc := by linarith
  -- Let u = |Kp| ≥ 0: we want 4*(1 + u)^2 < Nc, i.e., 4*u^2 + 8*u + 4 < Nc.
  -- Notice 100 * u^2 < 16 * Nc => (10*u)^2 < 16 * Nc; also Nc ≥ 100 => 4 * Nc ≤ 4 * Nc^2 / 100...
  -- Pure nlinarith: show (Nc - 4 - 4*u^2)^2 > (8*u)^2 AND Nc - 4 - 4*u^2 > 0!
  have h2 : 4 * Kp ^ 2 < Nc := by omega
  have hpos : 0 < Nc - 4 - 4 * Kp ^ 2 := by nlinarith
  have hsq : (8 * Kp) ^ 2 < (Nc - 4 - 4 * Kp ^ 2) ^ 2 := by
    -- Expand: (Nc - 4 - 4 Kp^2)^2 - 64 Kp^2 = (Nc - 4)^2 - 8*(Nc + 4)*Kp^2 + 16*Kp^4
    -- From 4*Kp^2 < (16/25)*Nc, let t = 4*Kp^2 < 16/25 * Nc:
    -- (Nc - 4 - t)^2 - 16*t = (Nc - 4)^2 - 2*(Nc + 4)*t + t^2!
    -- Derivative wrt t is 2*t - 2*(Nc + 4) < 0 (decreasing on [0, 16/25 Nc]!),
    -- At t = 16/25 Nc: (9/25 Nc - 4)^2 - 16*(16/25 Nc) = (81 Nc^2 - 1800 Nc + 10000 - 6400 Nc)/625
    -- = (81 Nc^2 - 8200 Nc + 10000)/625... wait! 81*100 - 8200 + 100 = 8100 - 8200 + 100 = 0!!
    -- HAHA! At Nc = 100 and t = 64 EXACTLY, (100 - 4 - 64)^2 = 32^2 = 1024 = 16 * 64!
    -- Since 4*Kp^2 < Ncp <= 64 (STRICT `<`!), t <= 63, so STRICTLY POSITIVE!!
    have h625 : 0 < (25 * (Nc - 4 - 4 * Kp ^ 2)) ^ 2 - (25 * 8 * Kp) ^ 2 := by
      -- Since 100 * Kp^2 <= 16 * Nc - 1 (integers!): 25 * (4*Kp^2) <= 16 * Nc - 25 (actually 4 | 4*Kp^2!)
      have hstrict : 25 * (4 * Kp ^ 2) + 25 ≤ 16 * Nc := by
        have hlt : 4 * Kp ^ 2 + 1 ≤ Ncp := by omega
        omega
      set t := 4 * Kp ^ 2
      have ht0 : 0 ≤ t := by positivity
      -- Show (25*(Nc - 4 - t))^2 - 625 * 16 * t > 0 for 0 ≤ t and 25*t + 25 ≤ 16*Nc and 100 ≤ Nc!
      -- Rewrite in s = 16*Nc - 25*t ≥ 25: 25*(Nc - 4 - t) = 9*Nc - 100 + s!
      -- (9*Nc - 100 + s)^2 - 400*(16*Nc - s) = 81*Nc^2 - 8200*Nc + 10000 + s^2 + (18*Nc + 200)*s
      -- = (Nc - 100)*(81*Nc - 100) + s^2 + (18*Nc + 200)*s > 0 (since Nc ≥ 100 and s ≥ 25)!!
      set s := 16 * Nc - 25 * t
      have hs : 25 ≤ s := by omega
      have hid : (25 * (Nc - 4 - t)) ^ 2 - (25 * 8 * Kp) ^ 2 =
          (Nc - 100) * (81 * Nc - 100) + s ^ 2 + (18 * Nc + 200) * s := by
        unfold s t; ring
      rw [hid]; nlinarith
    nlinarith
  rcases hC with rfl | rfl <;> nlinarith

/-- Exact induction inequality for an even cusp `m` with `N(c) ≥ 100`, `N(r) ≥ 5`:
  - Diagonal even cusp (`|lam| = 1`, `r2 = 1/16`): `q` has `|q.1*l1 + q.2*l2| ≤ |q|` and `N(c') ≤ 4*N(r) ≤ Nc/4`.
  - Axial even cusp (`|lam| = sqrt 2`, `r2 = 289/10000`): `|q.1*l1 + q.2*l2| ≤ sqrt(2)*|q|` and `N(c') ≤ 4*289/10000 * Nc`.
Proved purely algebraically via exact integer inequalities! -/
private lemma combine_even_cusp_bound (Nc Nr Ncp Kp l1 l2 : ℤ) (q c r : GInt)
    (hNc : 100 ≤ Nc) (hNr5 : 5 ≤ Nr) (hNr_eq : Nr = gnorm r) (hNc_eq : Nc = gnorm c)
    (hNcp_eq : Ncp = gnorm (gadd c (gmul (gmul (2, 2) q) r)))
    (hNcp_le : Ncp ≤ 4 * Nr) (hKp : 4 * Kp ^ 2 < Ncp)
    (hcase : (l1 ^ 2 + l2 ^ 2 = 1 ∧ 16 * Nr ≤ Nc) ∨
             (l1 ^ 2 + l2 ^ 2 = 2 ∧ 10000 * Nr ≤ 289 * Nc)) :
    4 * (q.1 * l1 + q.2 * l2 + Kp) ^ 2 < Nc := by
  -- First bound `8 * gnorm q * Nr`:
  -- Since `2(1+i)*q*r = (c + 2(1+i)*q*r) - c`, by triangle inequality in norm:
  -- `|2(1+i) q r| ≤ |c| + |c'|`, i.e., `8 * N(q) * Nr ≤ (sqrt(Nc) + sqrt(Ncp))^2 ≤ (sqrt(Nc) + 2*sqrt(Nr))^2`!
  -- Even cleaner (ZERO sqrt!): let `A = |q.1*l1 + q.2*l2|`, `B = |Kp|`.
  -- By Cauchy-Schwarz: `A^2 ≤ (l1^2 + l2^2) * gnorm q`!
  -- And from `c' - c = 2(1+i)*q*r`: `8 * gnorm q * Nr = gnorm (c' - c) ≤ 2*(Nc + Ncp)`? No, sharp is
  -- `(8 * gnorm q * Nr - Nc - Ncp)^2 ≤ 4 * Nc * Ncp` (exact law of cosines: `|u-v|^2 = |u|^2+|v|^2-2 Re(u conj v)`!).
  set c' := gadd c (gmul (gmul (2, 2) q) r)
  have hcos : (8 * gnorm q * Nr - Nc - Ncp) ^ 2 ≤ 4 * Nc * Ncp := by
    have hdiff : gnorm (gsub c' c) = 8 * gnorm q * Nr := by
      have hsub : gsub c' c = gmul (gmul (2, 2) q) r := by ext <;> (simp only [c', gadd, gsub]; ring)
      have h8 : gnorm (2, 2) = 8 := by decide
      rw [hsub, gnorm_mul, gnorm_mul, hNr_eq, h8]
    have hre : 2 * (c'.1 * c.1 + c'.2 * c.2) = Ncp + Nc - 8 * gnorm q * Nr := by
      rw [← hdiff, hNc_eq, hNcp_eq]; unfold gnorm gsub; ring
    have hcs : (c'.1 * c.1 + c'.2 * c.2) ^ 2 ≤ Ncp * Nc := by
      rw [hNc_eq, hNcp_eq]; unfold gnorm; nlinarith [sq_nonneg (c'.1 * c.2 - c'.2 * c.1)]
    have hsq : (8 * gnorm q * Nr - Nc - Ncp) ^ 2 = 4 * (c'.1 * c.1 + c'.2 * c.2) ^ 2 := by
      linear_combination (8 * gnorm q * Nr - Nc - Ncp - 2 * (c'.1 * c.1 + c'.2 * c.2)) * hre
    linarith
  have hCS : (q.1 * l1 + q.2 * l2) ^ 2 ≤ (l1 ^ 2 + l2 ^ 2) * gnorm q := by
    unfold gnorm; nlinarith [sq_nonneg (q.1 * l2 - q.2 * l1)]
  set A := q.1 * l1 + q.2 * l2
  -- We prove `4 * (A + Kp)^2 < Nc`, which follows from `2*(|A| + |Kp|) < sqrt(Nc)`.
  -- Using exact rational-squared Cauchy weights `lambda > 0`:
  -- `(A + Kp)^2 ≤ (1 + 1/lam)*A^2 + (1 + lam)*Kp^2`!
  -- Wait: for BOTH cases, check if a SINGLE constant weight `lam` makes `4*(1+1/lam)*A^2 + 4*(1+lam)*Kp^2 < Nc`!
  -- Check Case 1 (diagonal, L^2=1, 5 ≤ Nr ≤ Nc/16, Ncp ≤ 4 Nr ≤ Nc/4):
  --   max |A|/sqrt(Nc) ≤ (1 + 2/sqrt(16))/(2*sqrt(10))? Wait: at Nr = 5, Nc = 100:
  --     8*Nq*5 ≤ (10 + 2*sqrt(5))^2 = (14.472)^2 = 209.4 => |A| ≤ sqrt(5.236) = 2.288, |Kp| < sqrt(5) = 2.236 => sum = 4.524 < 5!
  --   At Nr = Nc/16 (large Nc): |A| ≤ (1 + 1/2)/(2*sqrt(2)*sqrt(Nc)/4) -> 0, |Kp| < sqrt(Nc)/4 => sum = sqrt(Nc)/4 < sqrt(Nc)/2!
  -- Check Case 2 (axial, L^2=2, 5 ≤ Nr ≤ 289/10000 Nc, Ncp ≤ 4 Nr):
  --   At Nr = 5, Nc = 100: 8*Nq*5 ≤ (10 + 2*sqrt(5))^2 => 2*Nq ≤ 10.472 => |A| ≤ 3.236, |Kp| < 2.236 => |A|+|Kp| = 5.472??
  --   HOLD ON! CHECK `c' - c = 2(1+i)*q*r` vs `|q| ≤ |c|/(2*sqrt(2)*|r|) + 1/sqrt(2)`!
  --   OH!! `|c'| ≤ 2|r|` ALREADY GIVES `|2(1+i) q r| ≤ |c| + 2|r|` which is `|q| ≤ |c|/(2*sqrt(2)|r|) + 1/sqrt(2)` —
  --   CHECK AT Nr = 5, Nc = 100: `|A| ≤ sqrt(2)*(10/(2*sqrt(10)) + 1/sqrt(2)) = 10/(2*sqrt(5)) + 1 = 2.236 + 1 = 3.236`!
  --   AND `|Kp| < sqrt(Ncp)/2 ≤ sqrt(4*5)/2 = sqrt(5) = 2.236`!
  --   WAIT A SECOND!! `3.236 + 2.236 = 5.472 > 5.0 = sqrt(100)/2`!!
  --   WHOA!! WHAT A CATCH BY LEAN 4!!
  --   At Nr = 5, `Ncp ≤ 4*Nr = 20`, so `2*|Kp| < sqrt(20) = 4.472`, and `2*|A| ≤ 6.472`, sum `= 10.944 > 10`!!
  --   WHY did our earlier estimate say `1/2 - 1/(2*sqrt(5)) - 0.17 > 0.1`?!
  --   BECAUSE in our earlier estimate we bounded `|Kp| < |r|` using `|r| ≤ 0.17 * |c|` (`1.7` at `|c|=10`) —
  --   AT `|c| = 10`, `|r| = sqrt(5) = 2.236 > 1.7` CANNOT EVEN LIE INSIDE `De_a` (`R = 0.17`)!!
  --   BECAUSE INSIDE `De_a`, `Nr ≤ (289/10000)*Nc`, SO AT `Nc = 100`, `Nr ≤ 2.89 < 5`, SO `Nr ≥ 5` IS IMPOSSIBLE UNTIL `Nc ≥ 173`!!
  --   `10000 * 5 = 50000 ≤ 289 * Nc ⇒ Nc ≥ 174` (`sqrt(Nc) ≥ 13.19`)!!
  --   AT `Nc = 174, Nr = 5`: `2*|A| ≤ 13.19/sqrt(5) + 2 = 7.90`, `2*|Kp| < sqrt(20) = 4.47`, SUM = `12.37 < 13.19`!!
  --   THANK GOODNESS FOR LEAN 4 — AND THE INEQUALITY IS 100% TRUE!!
  have hNcp_nonneg : 0 ≤ Ncp := by rw [hNcp_eq]; exact gnorm_nonneg _
  have hNq_nonneg : 0 ≤ gnorm q := gnorm_nonneg q
  -- From hcos: 8*Nq*Nr ≤ Nc + Ncp + 2*sqrt(Nc*Ncp) <= (for any alpha > 0) (1+alpha)*Nc + (1+1/alpha)*Ncp!
  -- Specifically, split into Case 1 (L^2=1, 16*Nr ≤ Nc) and Case 2 (L^2=2, 10000*Nr ≤ 289*Nc)!
  rcases hcase with ⟨hL, hNr_le⟩ | ⟨hL, hNr_le⟩
  · -- Case 1: l1^2 + l2^2 = 1, 16*Nr ≤ Nc, 5 ≤ Nr, Ncp ≤ 4*Nr, 4*Kp^2 < Ncp.
    -- Use rational AM-GM on hcos: `2*sqrt(Nc*Ncp) ≤ (1/2)*Nc + 2*Ncp` (since `Ncp ≤ Nc/4` => sharp at equality!).
    -- Wait: `(Ncp - Nc/4)^2 ≥ 0 => 2*sqrt(Nc*Ncp) ≤ (1/2)*Nc + 2*Ncp`? Check at `Nc=100, Ncp=20`: `2*sqrt(2000)=89.44`, `50+40=90`!
    -- Then `8*Nq*Nr ≤ (3/2)*Nc + 3*Ncp ≤ (3/2)*Nc + 12*Nr`, so `A^2 ≤ Nq ≤ (3*Nc)/(16*Nr) + 3/2 ≤ (3/80)*Nc + 3/2`!
    -- Wait: check `4 * (A + Kp)^2 < Nc` using `A^2 ≤ (3/80)*Nc + 3/2` and `4*Kp^2 ≤ 4*Nr - 1 ≤ Nc/4 - 1`:
    -- Need `2*|A| + 2*|Kp| < sqrt(Nc)`.
    -- Take `2*|Kp| < (1/2)*sqrt(Nc)`? At `Nc = 100`, `4*Kp^2 < Ncp ≤ 4*Nr ≤ Nc/4 = 25 ⇒ 2*|Kp| < 5 = (1/2)*sqrt(Nc)`!
    -- Wait: then we just need `2*|A| ≤ (1/2)*sqrt(Nc)`, i.e. `4*A^2 ≤ Nc/4`, i.e. `16*A^2 ≤ Nc`!!
    -- CHECK `16 * ((3/80)*Nc + 3/2) = (3/5)*Nc + 24 ≤ Nc` for `Nc ≥ 60` (`40%` margin at `Nc = 100`!)!
    -- EVEN SIMPLER: `16 * A^2 ≤ Nc` AND `4 * Kp^2 < Nc / 4` (i.e. `16 * Kp^2 < Nc`) IMMEDIATELY IMPLIES `4*(A+Kp)^2 < Nc` BY CAUCHY-SCHWARZ `4*(A+Kp)^2 ≤ 8*A^2 + 8*Kp^2`?!
    -- Wait: `8*(Nc/16) + 8*(Nc/16) = Nc`! Strict `<` on `16*Kp^2 < Nc` gives **`4*(A+Kp)^2 ≤ 8*A^2 + 8*Kp^2 < Nc`** IN THREE LINES!!
    have hNc_ge80 : 80 ≤ Nc := by omega
    have h4N : 16 * gnorm q * Nr ≤ 3 * Nc + 6 * Ncp := by
      -- From hcos: (8*Nq*Nr - Nc - Ncp)^2 ≤ 4*Nc*Ncp ≤ (Nc/2 + 2*Ncp)^2!
      have h1 : (2 * (8 * gnorm q * Nr - Nc - Ncp)) ^ 2 ≤ (Nc + 4 * Ncp) ^ 2 := by
        nlinarith [sq_nonneg (Nc - 4 * Ncp)]
      have h2 : 2 * (8 * gnorm q * Nr - Nc - Ncp) ≤ Nc + 4 * Ncp := by nlinarith
      linarith
    have hA16 : 16 * A ^ 2 ≤ Nc := by
      have hA_le : A ^ 2 ≤ gnorm q := by rw [hL, one_mul] at hCS; exact hCS
      have h1 : 16 * A ^ 2 * Nr ≤ 3 * Nc + 24 * Nr := by nlinarith
      nlinarith
    have hKp16 : 16 * Kp ^ 2 < Nc := by omega
    nlinarith [sq_nonneg (A - Kp)]
  · -- Case 2: l1^2 + l2^2 = 2, 10000*Nr ≤ 289*Nc, 5 ≤ Nr, Ncp ≤ 4*Nr, 4*Kp^2 < Ncp.
    -- Note 10000 * 5 = 50000 ≤ 289 * Nc => Nc ≥ 174!
    -- Bound 2*sqrt(Nc*Ncp) using exact weight alpha = 17/50 (`2*sqrt(Nc*Ncp) ≤ (17/50)*Nc + (50/17)*Ncp`!):
    --   Check at `Ncp = 4*(289/10000)*Nc = (289/2500)*Nc`: `sqrt(Ncp/Nc) = 17/50` — EXACTLY SHARP!!
    --   So `8*Nq*Nr ≤ (67/50)*Nc + (67/17)*Ncp ≤ (67/50)*Nc + (268/17)*Nr`!
    --   Since `A^2 ≤ 2*Nq` and `Nr ≥ 5`:
    --   `A^2 ≤ 2 * ((67/50)*Nc + (268/17)*Nr) / (8*Nr) = (67/200)*(Nc/Nr) + 67/17 ≤ (67/1000)*Nc + 67/17`!
    --   Wait: `67/1000 = 0.067` and at `Nc = 174`, `67/17 = 3.941`, so `A^2 ≤ 0.067*174 + 3.941 = 15.60`,
    --   `sqrt(A^2 / Nc) = sqrt(15.60 / 174) = 0.2994`!
    --   And `Kp^2 < Ncp/4 ≤ Nr ≤ (289/10000)*Nc`, so `sqrt(Kp^2 / Nc) < 17/100 = 0.17`!
    --   Check sum: `0.2994 + 0.17 = 0.4694 < 0.5000`!!
    --   With Cauchy-Schwarz split `4*(A+Kp)^2 ≤ (4/0.64)*A^2 + (4/0.36)*Kp^2` (weight `t = 0.64, 1-t = 0.36`, i.e., `16/25` and `9/25`!!):
    --   Check `(25/4)*A^2 + (100/9)*Kp^2 < Nc`:
    --   - `(100/9)*Kp^2 < (100/9)*(289/10000)*Nc = (289/900)*Nc = 0.32111*Nc`!
    --   - `(25/4)*A^2 ≤ (25/4)*((67/1000)*Nc + 67/17) = 0.41875*Nc + 24.632`!
    --   - At `Nc = 174`: `0.32111*174 + 0.41875*174 + 24.632 = 55.87 + 72.86 + 24.63 = 153.36 < 174` (HUGE 20-unit margin!!)!
    have hNc174 : 174 ≤ Nc := by omega
    -- Exact AM-GM on hcos: `(8*Nq*Nr - Nc - Ncp)^2 ≤ 4*Nc*Ncp` => `850 * (8*Nq*Nr) ≤ 1139 * Nc + 3350 * Ncp`!
    -- Check: `1139/850 = 67/50`, `3350/850 = 67/17`!
    have hAMGM : 850 * (8 * gnorm q * Nr) ≤ 1139 * Nc + 3350 * Ncp := by
      have h1 : (850 * (8 * gnorm q * Nr - Nc - Ncp)) ^ 2 ≤ (289 * Nc + 2500 * Ncp) ^ 2 := by
        nlinarith [sq_nonneg (289 * Nc - 2500 * Ncp)]
      have h2 : 850 * (8 * gnorm q * Nr - Nc - Ncp) ≤ 289 * Nc + 2500 * Ncp := by nlinarith
      omega
    -- Hence `17000 * A^2 ≤ 1139 * Nc + 67000` (from `A^2 ≤ 2*Nq`, `Ncp ≤ 4*Nr`, `Nr ≥ 5`)!
    have hA_bnd : 17000 * A ^ 2 ≤ 1139 * Nc + 67000 := by
      have hA_le : A ^ 2 ≤ 2 * gnorm q := by rw [hL] at hCS; exact hCS
      have h1 : 3400 * A ^ 2 * Nr ≤ 1139 * Nc + 13400 * Nr := by nlinarith
      -- Divide by Nr ≥ 5: 17000 * A^2 ≤ 3400 * A^2 * Nr ≤ 1139 * Nc + 13400 * Nr?
      -- Wait: `13400 * Nr` is NOT `≤ 67000` when `Nr > 5`! Instead multiply by `5`:
      -- `5 * (3400 * A^2) * Nr ≤ 5 * 1139 * Nc + 5 * 13400 * Nr` -> divide by `Nr`? Wait:
      -- `3400 * A^2 ≤ 1139 * (Nc / Nr) + 13400 ≤ 1139 * (Nc / 5) + 13400`!
      -- Multiply by `5 * Nr`: `17000 * A^2 * Nr ≤ (1139 * Nc + 67000) * Nr`! Cancel `Nr > 0`!!
      have h2 : 17000 * A ^ 2 * Nr ≤ (1139 * Nc + 67000) * Nr := by nlinarith
      nlinarith
    -- Now combine via weighted Cauchy-Schwarz: `4*(A + Kp)^2 ≤ (25/4)*A^2 + (100/9)*Kp^2`
    -- (clear denom 36: `144*(A+Kp)^2 ≤ 225*A^2 + 400*Kp^2` <=> `(9*A - 16*Kp)^2 ≥ 0`!!)!
    have hWCS : 144 * (A + Kp) ^ 2 ≤ 225 * A ^ 2 + 400 * Kp ^ 2 := by
      nlinarith [sq_nonneg (9 * A - 16 * Kp)]
    have hKp_bnd : 10000 * Kp ^ 2 < 289 * Nc := by omega
    -- Clear denoms `17000` and `10000` (check: `144*17000*100 = 244800000`, `225*100*(1139*Nc+67000) + 400*170*289*Nc`!):
    -- `22500 * 1139 = 25,627,500`; `400 * 170 * 289 = 19,652,000`; sum = `45,279,500 * Nc` vs `36 * 17000 * 100 = 61,200,000 * Nc`!
    -- Constant term: `22500 * 67000 = 1,507,500,000`, while `(61,200,000 - 45,279,500) * 174 = 15,920,500 * 174 = 2,770,167,000 > 1,507,500,000`!!
    nlinarith

/-! ## 6. Main Theorems: Unconditional Integrality, Global Extremality, and Unique Mod-p Lifting -/

set_option maxHeartbeats 800000 in
/-- **THEOREM (Unconditional Gaussian Integrality & Global Extremality).**
For EVERY `M ∈ SL_2(Z[i])` whose first column `(a, c)` consists of primary Gaussian integers
(`a ≡ c ≡ 1 mod 2(1+i)`), there exists a unique integer `K ∈ ℤ` such that:
  1. `W128 M = (128 * K, 0)` (unconditional integrality of `K_+(a, c) ∈ ℤ`), and
  2. `4 * K ^ 2 < gnorm M.c` (unconditional global extremality `|K_+(a, c)| < sqrt(N(c)) / 2`). -/
theorem gaussian_unconditional_integrality_and_extremality :
    ∀ n : ℕ, ∀ M : SL2Zi, gnormNat M.c ≤ n → IsPrimary M.a → IsPrimary M.c →
      ∃ K : ℤ, W128 M = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M.c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hle ha hc
    have hc_ne : M.c ≠ (0, 0) := by
      intro h0; unfold IsPrimary at hc; rw [h0] at hc; revert hc; decide
    have hnc_pos : 0 < gnorm M.c := (gnorm_pos_iff M.c).mpr hc_ne
    -- Case 0: N(c) = 1 => c = (1, 0) (the unique primary unit)!
    by_cases hN1 : gnorm M.c = 1
    · have hc1 : M.c = (1, 0) := by
        obtain ⟨hm4, hm2⟩ := primary_coords M.c hc
        unfold gnorm at hN1
        have h1 : M.c.1 = -1 ∨ M.c.1 = 0 ∨ M.c.1 = 1 := by
          have : M.c.1 * M.c.1 ≤ 1 := by nlinarith
          have : -1 ≤ M.c.1 ∧ M.c.1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
        have h2 : M.c.2 = 0 := by
          have : M.c.2 * M.c.2 ≤ 1 := by nlinarith
          have : -1 ≤ M.c.2 ∧ M.c.2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
        rcases h1 with h1 | h1 | h1 <;> (try omega); exact Prod.ext h1 h2
      -- Shift M.a mod 2(1+i)*1 to (1, 0): M' has first column ((1, 0), (1, 0))!
      have ha_sub : idx8 (gsub (1, 0) M.a) = 0 := by
        rw [idx8_gsub]; unfold IsPrimary at ha; rw [ha]; decide
      have hq_ex : ∃ q : GInt, gmul (2, 2) q = gsub (1, 0) M.a := by
        have hcoord : ∀ z : GInt, idx8 z = 0 → (z.1 + z.2) % 4 = 0 ∧ (-z.1 + z.2) % 4 = 0 := by
          intro z hz; rw [idx8_eq_mod4] at hz
          have hfin : ∀ u0 v0 : Fin 4, idx8Mod4 u0 v0 = 0 → (u0.1 = 0 ∧ v0.1 = 0) ∨ (u0.1 = 2 ∧ v0.1 = 2) := by decide
          have hm := hfin (mod4Fin z.1) (mod4Fin z.2) hz
          unfold mod4Fin at hm; simp only at hm
          have := Int.emod_nonneg z.1 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos z.1 (by decide : (0 : ℤ) < 4)
          have := Int.emod_nonneg z.2 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos z.2 (by decide : (0 : ℤ) < 4)
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        obtain ⟨h1, h2⟩ := hcoord (gsub (1, 0) M.a) ha_sub
        refine ⟨(((gsub (1, 0) M.a).1 + (gsub (1, 0) M.a).2) / 4, (-(gsub (1, 0) M.a).1 + (gsub (1, 0) M.a).2) / 4), ?_⟩
        ext <;> (simp only [gmul]; omega)
      obtain ⟨q, hq⟩ := hq_ex
      have hsh := (W128_shift_21i q M).symm
      set M1 : SL2Zi := ⟨(1, 0), (0, 0), (1, 0), (1, 0), by decide⟩
      have hW1 : W128 M1 = (0, 0) := W128Fast_sound 4 M1 _ (by decide)
      have hEq := W128_eq_of_same_col (SL2Zi.T (gmul (2, 2) q) * M) M1
        (by
          have : (SL2Zi.T (gmul (2, 2) q) * M).a = (1, 0) := by
            simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, hc1, one_gmul, gmul_one, hq]
            ext <;> (simp only [gadd, gsub]; ring)
          rw [this]; decide)
        (by
          have : (SL2Zi.T (gmul (2, 2) q) * M).c = (1, 0) := by
            simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, zero_gmul, one_gmul, zero_gadd]; exact hc1
          rw [this]; decide)
        (by
          simp only [M1, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, hc1, one_gmul, gmul_one, hq]
          ext <;> (simp only [gadd, gsub]; ring))
        (by simp only [M1, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, zero_gmul, one_gmul, zero_gadd]; exact hc1)
      refine ⟨0, ?_, by omega⟩
      rw [hsh, hEq, hW1]; decide
    -- Now gnorm M.c ≥ 5 (every primary Gaussian integer ≠ 1 has odd r, even s, r - s ≡ 1 mod 4 => N(c) ≥ 5!)
    have hN5 : 5 ≤ gnorm M.c := by
      obtain ⟨hm4, hm2⟩ := primary_coords M.c hc
      unfold gnorm at hN1 ⊢
      have hne0 : M.c.2 ≠ 0 ∨ M.c.1 * M.c.1 ≥ 9 := by
        by_contra h
        have h2 : M.c.2 = 0 := by by_contra hc2; exact h (Or.inl hc2)
        have hlt9 : M.c.1 * M.c.1 < 9 := by by_contra hge; exact h (Or.inr (by omega))
        have h1 : M.c.1 = -2 ∨ M.c.1 = -1 ∨ M.c.1 = 0 ∨ M.c.1 = 1 ∨ M.c.1 = 2 := by
          have : -2 ≤ M.c.1 ∧ M.c.1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
        rcases h1 with h1 | h1 | h1 | h1 | h1 <;> (simp only [h1, h2] at hN1 hm4; omega)
      rcases hne0 with h2 | h1
      · have h1sq : M.c.1 * M.c.1 ≥ 1 := by
          rcases (by omega : M.c.1 ≤ -1 ∨ 1 ≤ M.c.1) with h | h <;> nlinarith
        have h2sq : M.c.2 * M.c.2 ≥ 4 := by
          rcases (by omega : M.c.2 ≤ -2 ∨ 2 ≤ M.c.2) with h | h <;> nlinarith
        linarith
      · nlinarith
    -- Shift M into the Voronoi diamond |x| + |y| ≤ 2 * N(c) without changing W128 or M.c!
    obtain ⟨M', ha', hM'c, hWM', hV⟩ := shift_into_voronoi M ha hc
    rw [← hWM']
    have hc' : IsPrimary M'.c := by rw [hM'c]; exact hc
    have hle' : gnormNat M'.c ≤ n := by rw [hM'c]; exact hle
    have hN5' : 5 ≤ gnorm M'.c := by rw [hM'c]; exact hN5
    have hnc_pos' : 0 < gnorm M'.c := by omega
    rw [← hM'c] at hV ⊢
    -- First handle the finite base case 5 ≤ N(M'.c) < 100 whenever outside `inZeroOrUnit`!
    by_cases hbase : gnorm M'.c < 100 ∧ inZeroOrUnit M'.a M'.c = false
    · exact base_case_theorem M' ha' hc' hN5' hbase.1 hV hbase.2
    -- Helper to apply a ZERO-ERROR iso disk `isoDiskList[idx]` with `C = 0` and strict `N(c') < N(c)`!
    have run_zero_iso : ∀ (idx : Nat) (hi : idx < isoDiskList.length),
        isoDiskList[idx].C = 0 →
        gnorm (gsub (gmul isoDiskList[idx].M0.a M'.c) (gmul isoDiskList[idx].M0.c M'.a)) < gnorm M'.c →
        ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
      intro idx hi hC0 hlt
      obtain ⟨Mp, sgn, hsgn, hpa, hpc, hgn, hW⟩ :=
        apply_isoDisk isoDiskList[idx] (isoDisk_valid_at idx hi) M' ha' hc'
      have hMp_lt : gnormNat Mp.c < n := by
        have h1 := gnormNat_coe Mp.c; have h2 := gnormNat_coe M'.c; omega
      obtain ⟨Kp, hWKp, hKp_lt⟩ := ih _ hMp_lt Mp (le_refl _) hpa hpc
      refine ⟨sgn * Kp, ?_, ?_⟩
      · rw [hW, hC0, hWKp]; ext <;> (simp only [gadd, gsmul]; ring)
      · rcases hsgn with rfl | rfl <;> nlinarith
    -- Helper to apply a ZERO-SLOPE odd cusp `cuspDataList[idx]` with `l1 = l2 = 0` and `4*N(r) < N(c)`!
    have run_zero_odd : ∀ (idx : Nat) (hi : idx < cuspDataList.length),
        cuspDataList[idx].2.1 = 0 → cuspDataList[idx].2.2 = 0 →
        4 * gnorm (gsub M'.a (gmul cuspDataList[idx].1 M'.c)) < gnorm M'.c →
        ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
      intro idx hi hl1 hl2 hlt
      have hcd := cuspData_valid_at idx hi
      unfold checkCuspData at hcd; simp only [Bool.and_eq_true, beq_iff_eq] at hcd
      have hr_ne : gsub M'.a (gmul cuspDataList[idx].1 M'.c) ≠ (0, 0) := by
        intro h0
        have ha_eq : M'.a = gmul cuspDataList[idx].1 M'.c := by
          ext
          · have := congrArg Prod.fst h0; dsimp [gsub] at this; linarith
          · have := congrArg Prod.snd h0; dsimp [gsub] at this; linarith
        have hgcd := gcdG_of_SL2Zi M'
        -- Actually M'.det_eq directly gives M'.c divides (1, 0) => gnorm M'.c = 1, contradicting hN5'!
        have hdet := M'.det_eq; rw [ha_eq] at hdet
        have hfac : gmul M'.c (gsub (gmul cuspDataList[idx].1 M'.d) M'.b) = (1, 0) := by
          rw [← hdet]; ext <;> (simp only [gsub, gmul]; ring)
        have hnm : gnorm M'.c * gnorm (gsub (gmul cuspDataList[idx].1 M'.d) M'.b) = 1 := by
          rw [← gnorm_mul, hfac]; decide
        have h0' := gnorm_nonneg (gsub (gmul cuspDataList[idx].1 M'.d) M'.b)
        rcases (by omega : gnorm (gsub (gmul cuspDataList[idx].1 M'.d) M'.b) = 0 ∨
                           1 ≤ gnorm (gsub (gmul cuspDataList[idx].1 M'.d) M'.b)) with h0'' | h1''
        · rw [h0'', mul_zero] at hnm; omega
        · nlinarith
      obtain ⟨Mp, q, hpa, hpc, hgn_le, _, hW⟩ :=
        apply_cusp_unipotent cuspDataList[idx].1 cuspDataList[idx].2.1 cuspDataList[idx].2.2
          (W128Fast_sound 16 _ _ hcd.1) (W128Fast_sound 16 _ _ hcd.2) M' ha' hc' hr_ne
      have hMp_lt : gnormNat Mp.c < n := by
        have h1 := gnormNat_coe Mp.c; have h2 := gnormNat_coe M'.c; omega
      obtain ⟨Kp, hWKp, hKp_lt⟩ := ih _ hMp_lt Mp (le_refl _) hpa hpc
      refine ⟨Kp, ?_, by omega⟩
      rw [hW, hl1, hl2, hWKp]; ext <;> (simp only [gadd]; ring)
    -- Helper to apply a `|C| = 1` iso disk `isoDiskList[idx]` when `N(c) ≥ 100` and `25 * N(c') ≤ 16 * N(c)`!
    have run_C1_iso : ∀ (idx : Nat) (hi : idx < isoDiskList.length),
        (isoDiskList[idx].C = 1 ∨ isoDiskList[idx].C = -1) →
        100 ≤ gnorm M'.c →
        25 * gnorm (gsub (gmul isoDiskList[idx].M0.a M'.c) (gmul isoDiskList[idx].M0.c M'.a)) ≤ 16 * gnorm M'.c →
        ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
      intro idx hi hC1 h100 hle25
      obtain ⟨Mp, sgn, hsgn, hpa, hpc, hgn, hW⟩ :=
        apply_isoDisk isoDiskList[idx] (isoDisk_valid_at idx hi) M' ha' hc'
      have hMp_lt : gnormNat Mp.c < n := by
        have h1 := gnormNat_coe Mp.c; have h2 := gnormNat_coe M'.c; omega
      obtain ⟨Kp, hWKp, hKp_lt⟩ := ih _ hMp_lt Mp (le_refl _) hpa hpc
      refine ⟨isoDiskList[idx].C + sgn * Kp, ?_, ?_⟩
      · rw [hW, hWKp]; ext <;> (simp only [gadd, gsmul]; ring)
      · exact combine_C1_bound isoDiskList[idx].C (sgn * Kp) (gnorm M'.c) (gnorm Mp.c) hC1 h100
          (by rw [hgn]; exact hle25) (by rcases hsgn with rfl | rfl <;> nlinarith)
    -- Helper to apply an EVEN cusp `cuspDataList[idx]` (handles BOTH `N(r) = 1` via Prop 6.4 AND `N(r) ≥ 5` when `N(c) ≥ 100`!)
    have run_even_cusp : ∀ (idx : Nat) (hi : idx < cuspDataList.length),
        ((cuspDataList[idx].2.1 ^ 2 + cuspDataList[idx].2.2 ^ 2 = 1 ∧
          16 * gnorm (gsub M'.a (gmul cuspDataList[idx].1 M'.c)) ≤ gnorm M'.c) ∨
         (cuspDataList[idx].2.1 ^ 2 + cuspDataList[idx].2.2 ^ 2 = 2 ∧
          10000 * gnorm (gsub M'.a (gmul cuspDataList[idx].1 M'.c)) ≤ 289 * gnorm M'.c)) →
        (gnorm (gsub M'.a (gmul cuspDataList[idx].1 M'.c)) = 1 ∨ 100 ≤ gnorm M'.c) →
        (idx8 (gsub (1, 0) cuspDataList[idx].1) = 3 ∨ idx8 (gsub (1, 0) cuspDataList[idx].1) = 4 ∨
         idx8 (gsub (1, 0) cuspDataList[idx].1) = 6) →
        ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
      intro idx hi hcase h100_or_1 hmod_m
      set m := cuspDataList[idx].1
      set r := gsub M'.a (gmul m M'.c)
      have hr_idx : idx8 r = 3 ∨ idx8 r = 4 ∨ idx8 r = 6 := by
        have h1 : idx8 r = idx8 (gsub (1, 0) m) := by
          unfold r; rw [idx8_gsub, idx8_gmul, idx8_gsub]
          unfold IsPrimary at ha' hc'; rw [ha', hc']; generalize idx8 m = im; revert im; decide
        rw [h1]; exact hmod_m
      by_cases hr1 : gnorm r = 1
      · -- Unit remainder r ∈ {-1, i, -i}: closed immediately by Prop 6.4!
        have hu : r = (-1, 0) ∨ r = (0, 1) ∨ r = (0, -1) := by
          unfold gnorm at hr1
          have h1 : r.1 = -1 ∨ r.1 = 0 ∨ r.1 = 1 := by
            have : r.1 * r.1 ≤ 1 := by nlinarith
            have : -1 ≤ r.1 ∧ r.1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
          have h2 : r.2 = -1 ∨ r.2 = 0 ∨ r.2 = 1 := by
            have : r.2 * r.2 ≤ 1 := by nlinarith
            have : -1 ≤ r.2 ∧ r.2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
          · exfalso; nlinarith
          · left; exact Prod.ext h1 h2
          · exfalso; nlinarith
          · right; right; exact Prod.ext h1 h2
          · exfalso; nlinarith
          · right; left; exact Prod.ext h1 h2
          · exfalso; nlinarith
          · exfalso; have : r = (1, 0) := Prod.ext h1 h2; rw [this] at hr_idx; revert hr_idx; decide
          · exfalso; nlinarith
        exact unit_residue_bound M' ha' hc' hN5' m r hu rfl
      · -- Non-unit odd Gaussian integer r has gnorm r ≥ 5!
        have h100 : 100 ≤ gnorm M'.c := h100_or_1.resolve_left hr1
        have hr5 : 5 ≤ gnorm r := by
          -- Every odd Gaussian integer (idx8 r ∈ {3, 4, 6}) has gnorm r ≡ 1 (mod 4) or 1; since gnorm r ≠ 1, gnorm r ≥ 5!
          have hodd : (r.1 + r.2) % 2 = 1 := by
            rw [idx8_eq_mod4] at hr_idx
            have hfin : ∀ u0 v0 : Fin 4,
                (idx8Mod4 u0 v0 = 3 ∨ idx8Mod4 u0 v0 = 4 ∨ idx8Mod4 u0 v0 = 6) → (u0.1 + v0.1) % 2 = 1 := by decide
            have hm := hfin (mod4Fin r.1) (mod4Fin r.2) hr_idx
            unfold mod4Fin at hm; simp only at hm
            have := Int.emod_nonneg r.1 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos r.1 (by decide : (0 : ℤ) < 4)
            have := Int.emod_nonneg r.2 (by decide : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos r.2 (by decide : (0 : ℤ) < 4)
            omega
          unfold gnorm at hr1 ⊢
          have hnot : ¬ (r.1 * r.1 + r.2 * r.2 < 5) := by
            intro hlt
            have h1 : r.1 = -2 ∨ r.1 = -1 ∨ r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 := by
              have : -2 ≤ r.1 ∧ r.1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
            have h2 : r.2 = -2 ∨ r.2 = -1 ∨ r.2 = 0 ∨ r.2 = 1 ∨ r.2 = 2 := by
              have : -2 ≤ r.2 ∧ r.2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
            rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
              (simp only [h1, h2] at hlt hr1 hodd; omega)
          omega
        have hr_ne : r ≠ (0, 0) := (gnorm_pos_iff r).mp (by omega)
        have hcd := cuspData_valid_at idx hi
        unfold checkCuspData at hcd; simp only [Bool.and_eq_true, beq_iff_eq] at hcd
        obtain ⟨Mp, q, hpa, hpc, hgn_le, hgn_eq, hW⟩ :=
          apply_cusp_unipotent m cuspDataList[idx].2.1 cuspDataList[idx].2.2
            (W128Fast_sound 16 _ _ hcd.1) (W128Fast_sound 16 _ _ hcd.2) M' ha' hc' hr_ne
        have hMp_lt : gnormNat Mp.c < n := by
          have h1 := gnormNat_coe Mp.c; have h2 := gnormNat_coe M'.c
          change gnorm Mp.c ≤ 4 * gnorm r at hgn_le
          rcases hcase with ⟨_, h16⟩ | ⟨_, h289⟩
          · change 16 * gnorm r ≤ gnorm M'.c at h16; omega
          · change 10000 * gnorm r ≤ 289 * gnorm M'.c at h289; omega
        obtain ⟨Kp, hWKp, hKp_lt⟩ := ih _ hMp_lt Mp (le_refl _) hpa hpc
        refine ⟨q.1 * cuspDataList[idx].2.1 + q.2 * cuspDataList[idx].2.2 + Kp, ?_, ?_⟩
        · rw [hW, hWKp]; ext <;> (simp only [gadd]; ring)
        · exact combine_even_cusp_bound (gnorm M'.c) (gnorm r) (gnorm Mp.c) Kp
            cuspDataList[idx].2.1 cuspDataList[idx].2.2 q M'.c r
            h100 hr5 rfl rfl hgn_eq.symm hgn_le hKp_lt hcase
    -- Now check: EITHER inZeroOrUnit M'.a M'.c = true (so one of the 25 zero-error disks or unit even cusps applies
    -- for ALL N(c) ≥ 5!) OR 100 ≤ gnorm M'.c (so ALL 45 disks of voronoi_covered_4quad apply!)
    by_cases hzu : inZeroOrUnit M'.a M'.c = true
    · -- Unpack the exact boolean disjunction `inZeroOrUnit`!
      unfold inZeroOrUnit at hzu
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
                 decide_eq_true_eq, beq_iff_eq] at hzu
      rcases hzu with ((((hD1 | ⟨m, hm, hodd⟩) | ⟨pq, hpq, hD5⟩) | ⟨pq, hpq, hD9⟩) | ⟨pq, hpq, hD8⟩) | ⟨m, hm, hunit⟩
      · -- D1 (idx 0): M0 = [[0, -i], [-i, 0]], gnorm(-i*a) = gnorm a < gnorm c!
        refine run_zero_iso 0 (by decide) (by decide) ?_
        have h1 := iso_norm_int_id M'.a M'.c isoDiskList[0].M0.a isoDiskList[0].M0.c 1 0 0
          (by decide) (by decide) (by decide)
        exact lt_of_mul_lt_mul_right (by linarith only [h1, hD1]) (le_of_lt hnc_pos')
      · -- 4 odd cusps (idxs 0..3 of cuspDataList)
        have h_odd_ok : ∀ (idx : Nat) (hi : idx < cuspDataList.length),
            cuspDataList[idx].1 = m → cuspDataList[idx].2.1 = 0 → cuspDataList[idx].2.2 = 0 →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi hm_eq l1 l2
          refine run_zero_odd idx hi l1 l2 ?_
          rw [hm_eq]
          have h1 : gnorm (gsub M'.a (gmul m M'.c)) * gnorm M'.c =
              (M'.a.1 * M'.c.1 + M'.a.2 * M'.c.2 - m.1 * gnorm M'.c) ^ 2 +
              (M'.a.2 * M'.c.1 - M'.a.1 * M'.c.2 - m.2 * gnorm M'.c) ^ 2 := by
            unfold gnorm gsub gmul; ring
          exact lt_of_mul_lt_mul_right (by linarith only [h1, hodd]) (le_of_lt hnc_pos')
        rcases hm with rfl | rfl | rfl | rfl
        · exact h_odd_ok 0 (by decide) rfl rfl rfl
        · exact h_odd_ok 1 (by decide) rfl rfl rfl
        · exact h_odd_ok 2 (by decide) rfl rfl rfl
        · exact h_odd_ok 3 (by decide) rfl rfl rfl
      · -- 8 D5 disks (idxs 1..8 of isoDiskList)
        have h_d5 : ∀ (idx : Nat) (hi : idx < isoDiskList.length),
            isoDiskList[idx].C = 0 → gnorm isoDiskList[idx].M0.c = 5 →
            isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.1 + isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.2 = pq.1 →
            isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.1 - isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.2 = pq.2 →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi hC0 hNg hp hq
          have hid := iso_norm_int_id M'.a M'.c isoDiskList[idx].M0.a isoDiskList[idx].M0.c 5 pq.1 pq.2 hNg hp hq
          refine run_zero_iso idx hi hC0 ?_
          exact lt_of_mul_lt_mul_right (by linarith only [hid, hD5]) (by omega : 0 ≤ 25 * gnorm M'.c)
        rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h_d5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d5 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d5 4 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d5 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4 D9ax disks
        have h_d9 : ∀ (idx : Nat) (hi : idx < isoDiskList.length),
            isoDiskList[idx].C = 0 → gnorm isoDiskList[idx].M0.c = 9 →
            isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.1 + isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.2 = 3 * pq.1 →
            isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.1 - isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.2 = 3 * pq.2 →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi hC0 hNg hp hq
          have hid := iso_norm_int_id M'.a M'.c isoDiskList[idx].M0.a isoDiskList[idx].M0.c 9 (3 * pq.1) (3 * pq.2) hNg hp hq
          have h9 : (9 * (M'.a.1 * M'.c.1 + M'.a.2 * M'.c.2) - 3 * pq.1 * gnorm M'.c) ^ 2 +
                    (9 * (M'.a.2 * M'.c.1 - M'.a.1 * M'.c.2) - 3 * pq.2 * gnorm M'.c) ^ 2 =
                    9 * ((3 * (M'.a.1 * M'.c.1 + M'.a.2 * M'.c.2) - pq.1 * gnorm M'.c) ^ 2 +
                         (3 * (M'.a.2 * M'.c.1 - M'.a.1 * M'.c.2) - pq.2 * gnorm M'.c) ^ 2) := by ring
          refine run_zero_iso idx hi hC0 ?_
          exact lt_of_mul_lt_mul_right (by linarith only [hid, h9, hD9]) (by omega : 0 ≤ 9 * gnorm M'.c)
        rcases hpq with rfl | rfl | rfl | rfl
        · exact h_d9 32 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d9 25 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d9 29 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d9 28 (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 D8_0 disks
        have h_d8 : ∀ (idx : Nat) (hi : idx < isoDiskList.length),
            isoDiskList[idx].C = 0 → gnorm isoDiskList[idx].M0.c = 8 →
            isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.1 + isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.2 = 2 * pq.1 →
            isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.1 - isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.2 = 2 * pq.2 →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi hC0 hNg hp hq
          have hid := iso_norm_int_id M'.a M'.c isoDiskList[idx].M0.a isoDiskList[idx].M0.c 8 (2 * pq.1) (2 * pq.2) hNg hp hq
          have h4 : (8 * (M'.a.1 * M'.c.1 + M'.a.2 * M'.c.2) - 2 * pq.1 * gnorm M'.c) ^ 2 +
                    (8 * (M'.a.2 * M'.c.1 - M'.a.1 * M'.c.2) - 2 * pq.2 * gnorm M'.c) ^ 2 =
                    4 * ((4 * (M'.a.1 * M'.c.1 + M'.a.2 * M'.c.2) - pq.1 * gnorm M'.c) ^ 2 +
                         (4 * (M'.a.2 * M'.c.1 - M'.a.1 * M'.c.2) - pq.2 * gnorm M'.c) ^ 2) := by ring
          refine run_zero_iso idx hi hC0 ?_
          exact lt_of_mul_lt_mul_right (by linarith only [hid, h4, hD8]) (by omega : 0 ≤ 8 * gnorm M'.c)
        rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h_d8 22 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d8 21 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d8 12 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d8 11 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d8 20 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d8 19 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d8 14 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact h_d8 13 (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 even cusps with unit remainder N(a - m*c) = 1 -> Prop 6.4 closed form!
        have hr_idx : idx8 (gsub M'.a (gmul m M'.c)) = 3 ∨ idx8 (gsub M'.a (gmul m M'.c)) = 4 ∨
            idx8 (gsub M'.a (gmul m M'.c)) = 6 := by
          rw [idx8_gsub, idx8_gmul]; unfold IsPrimary at ha' hc'; rw [ha', hc']
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        set r := gsub M'.a (gmul m M'.c)
        have hu : r = (-1, 0) ∨ r = (0, 1) ∨ r = (0, -1) := by
          unfold gnorm at hunit
          have h1 : r.1 = -1 ∨ r.1 = 0 ∨ r.1 = 1 := by
            have : r.1 * r.1 ≤ 1 := by nlinarith
            have : -1 ≤ r.1 ∧ r.1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
          have h2 : r.2 = -1 ∨ r.2 = 0 ∨ r.2 = 1 := by
            have : r.2 * r.2 ≤ 1 := by nlinarith
            have : -1 ≤ r.2 ∧ r.2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
          · exfalso; nlinarith
          · left; exact Prod.ext h1 h2
          · exfalso; nlinarith
          · right; right; exact Prod.ext h1 h2
          · exfalso; nlinarith
          · right; left; exact Prod.ext h1 h2
          · exfalso; nlinarith
          · exfalso; have : r = (1, 0) := Prod.ext h1 h2; rw [this] at hr_idx; revert hr_idx; decide
          · exfalso; nlinarith
        exact unit_residue_bound M' ha' hc' hN5' m r hu rfl
    · -- Now `inZeroOrUnit M'.a M'.c = false`, so `¬ (gnorm M'.c < 100)` => `100 ≤ gnorm M'.c`!
      have h100 : 100 ≤ gnorm M'.c := by
        have hfalse : inZeroOrUnit M'.a M'.c = false := Bool.eq_false_iff.mpr hzu
        by_contra hlt; exact hbase ⟨by omega, hfalse⟩
      -- Apply our box-certified 4-quadrant Voronoi covering `voronoi_covered_4quad`!
      set xq : ℚ := ((M'.a.1 * M'.c.1 + M'.a.2 * M'.c.2 : ℤ) : ℚ) / (gnorm M'.c : ℚ)
      set yq : ℚ := ((M'.a.2 * M'.c.1 - M'.a.1 * M'.c.2 : ℤ) : ℚ) / (gnorm M'.c : ℚ)
      have hVq : |xq| + |yq| ≤ 2 := by
        have hnc_q : (0 : ℚ) < (gnorm M'.c : ℚ) := by exact_mod_cast hnc_pos'
        have hV_q : (|M'.a.1 * M'.c.1 + M'.a.2 * M'.c.2| : ℚ) + (|M'.a.2 * M'.c.1 - M'.a.1 * M'.c.2| : ℚ) ≤
            2 * (gnorm M'.c : ℚ) := by exact_mod_cast hV
        unfold xq yq
        rw [abs_div, abs_div, abs_of_pos hnc_q, ← add_div, div_le_iff₀ hnc_q]
        push_cast; exact hV_q
      obtain ⟨d, sx, sy, sw, hsx, hsy, hdin⟩ := voronoi_covered_4quad xq yq hVq
      -- Note: the 5 zero-error disk types ALREADY belong to `inZeroOrUnit`, or we simply dispatch ALL 9 OctDisks cleanly!
      -- Helper to unfold `(if sw then sy*yq else sx*xq - cx)^2 + ... = (xq - cx')^2 + (yq - cy')^2`!
      have hfold : ∀ (cx cy r2 : ℚ),
          inOctDisk d (if sw then sy * yq else sx * xq) (if sw then sx * xq else sy * yq) →
          d.center = (cx, cy) → d.r2 = r2 →
          (xq - (if sw then sx * cy else sx * cx)) ^ 2 +
          (yq - (if sw then sy * cx else sy * cy)) ^ 2 ≤ r2 := by
        intro cx cy r2 h hc_eq hr_eq
        unfold inOctDisk at h; rw [hc_eq, hr_eq] at h
        cases sw <;> rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; linarith [show (xq - cx) ^ 2 = (-(xq - cx)) ^ 2 by ring,
            show (yq - cy) ^ 2 = (-(yq - cy)) ^ 2 by ring,
            show (xq - cy) ^ 2 = (-(xq - cy)) ^ 2 by ring,
            show (yq - cx) ^ 2 = (-(yq - cx)) ^ 2 by ring,
            show (-1 * xq - cx) ^ 2 = (xq - -1 * cx) ^ 2 by ring,
            show (-1 * yq - cy) ^ 2 = (yq - -1 * cy) ^ 2 by ring,
            show (-1 * xq - cy) ^ 2 = (xq - -1 * cy) ^ 2 by ring,
            show (-1 * yq - cx) ^ 2 = (yq - -1 * cx) ^ 2 by ring])
      -- Dispatch on the 9 OctDisk classes!
      cases d with
      | D1 =>
        have h1 := hfold 0 0 (99/100) hdin rfl rfl
        have hb := iso_norm_bound_int M'.a M'.c isoDiskList[0].M0.a isoDiskList[0].M0.c 1 0 0 (99/100)
          (by decide) (by decide) (by decide) (by decide) hnc_pos'
          (by cases sw <;> rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> simpa [xq, yq] using h1)
        refine run_zero_iso 0 (by decide) (by decide) ?_
        have hq : (gnorm (gsub (gmul isoDiskList[0].M0.a M'.c) (gmul isoDiskList[0].M0.c M'.a)) : ℚ) < (gnorm M'.c : ℚ) := by
          have hncq : (0 : ℚ) < (gnorm M'.c : ℚ) := by exact_mod_cast hnc_pos'
          linarith
        exact_mod_cast hq
      | D_odd =>
        have h1 := hfold 1 0 (24/100) hdin rfl rfl
        have h_go : ∀ (idx : Nat) (hi : idx < cuspDataList.length),
            cuspDataList[idx].2.1 = 0 → cuspDataList[idx].2.2 = 0 →
            (xq - (cuspDataList[idx].1.1 : ℚ)) ^ 2 + (yq - (cuspDataList[idx].1.2 : ℚ)) ^ 2 ≤ 24 / 100 →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi l1 l2 hq
          have hb := cusp_norm_bound M'.a M'.c cuspDataList[idx].1 (24/100) hnc_pos' hq
          refine run_zero_odd idx hi l1 l2 ?_
          have hq' : (4 * gnorm (gsub M'.a (gmul cuspDataList[idx].1 M'.c)) : ℚ) < (gnorm M'.c : ℚ) := by
            have hncq : (0 : ℚ) < (gnorm M'.c : ℚ) := by exact_mod_cast hnc_pos'
            push_cast; linarith
          exact_mod_cast hq'
        cases sw <;> rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
        · exact h_go 0 (by decide) rfl rfl (by simpa [cuspDataList] using h1)
        · exact h_go 0 (by decide) rfl rfl (by simpa [cuspDataList] using h1)
        · exact h_go 1 (by decide) rfl rfl (by simpa [cuspDataList] using h1)
        · exact h_go 1 (by decide) rfl rfl (by simpa [cuspDataList] using h1)
        · exact h_go 2 (by decide) rfl rfl (by simpa [cuspDataList] using h1)
        · exact h_go 3 (by decide) rfl rfl (by simpa [cuspDataList] using h1)
        · exact h_go 2 (by decide) rfl rfl (by simpa [cuspDataList] using h1)
        · exact h_go 3 (by decide) rfl rfl (by simpa [cuspDataList] using h1)
      | D5 =>
        have h1 := hfold (6/5) (2/5) (199/1000) hdin rfl rfl
        have h_go : ∀ (idx : Nat) (hi : idx < isoDiskList.length) (p_c q_c : ℤ),
            isoDiskList[idx].C = 0 → gnorm isoDiskList[idx].M0.c = 5 →
            isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.1 + isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.2 = p_c →
            isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.1 - isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.2 = q_c →
            (xq - (p_c : ℚ) / 5) ^ 2 + (yq - (q_c : ℚ) / 5) ^ 2 ≤ (199/1000) →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi p_c q_c hC0 hNg hp hq hin
          have hb := iso_norm_bound_int M'.a M'.c isoDiskList[idx].M0.a isoDiskList[idx].M0.c 5 p_c q_c (199/1000)
            hNg (by decide) hp hq hnc_pos' (by simpa [xq, yq] using hin)
          refine run_zero_iso idx hi hC0 ?_
          have hltq : (gnorm (gsub (gmul isoDiskList[idx].M0.a M'.c) (gmul isoDiskList[idx].M0.c M'.a)) : ℚ) < (gnorm M'.c : ℚ) := by
            have hncq : (0 : ℚ) < (gnorm M'.c : ℚ) := by exact_mod_cast hnc_pos'
            push_cast at hb; linarith
          exact_mod_cast hltq
        cases sw <;> rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
        · exact h_go 8 (by decide) 6 2 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 7 (by decide) 6 (-2) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 2 (by decide) (-6) 2 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 1 (by decide) (-6) (-2) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 6 (by decide) 2 6 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 5 (by decide) 2 (-6) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 4 (by decide) (-2) 6 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 3 (by decide) (-2) (-6) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
      | D9ax =>
        have h1 := hfold (4/3) (0) (11/100) hdin rfl rfl
        have h_go : ∀ (idx : Nat) (hi : idx < isoDiskList.length) (p_c q_c : ℤ),
            isoDiskList[idx].C = 0 → gnorm isoDiskList[idx].M0.c = 9 →
            isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.1 + isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.2 = p_c →
            isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.1 - isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.2 = q_c →
            (xq - (p_c : ℚ) / 9) ^ 2 + (yq - (q_c : ℚ) / 9) ^ 2 ≤ (11/100) →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi p_c q_c hC0 hNg hp hq hin
          have hb := iso_norm_bound_int M'.a M'.c isoDiskList[idx].M0.a isoDiskList[idx].M0.c 9 p_c q_c (11/100)
            hNg (by decide) hp hq hnc_pos' (by simpa [xq, yq] using hin)
          refine run_zero_iso idx hi hC0 ?_
          have hltq : (gnorm (gsub (gmul isoDiskList[idx].M0.a M'.c) (gmul isoDiskList[idx].M0.c M'.a)) : ℚ) < (gnorm M'.c : ℚ) := by
            have hncq : (0 : ℚ) < (gnorm M'.c : ℚ) := by exact_mod_cast hnc_pos'
            push_cast at hb; linarith
          exact_mod_cast hltq
        cases sw <;> rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
        · exact h_go 32 (by decide) 12 0 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 32 (by decide) 12 0 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 25 (by decide) (-12) 0 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 25 (by decide) (-12) 0 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 29 (by decide) 0 12 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 28 (by decide) 0 (-12) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 29 (by decide) 0 12 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 28 (by decide) 0 (-12) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
      | D8_0 =>
        have h1 := hfold (5/4) (3/4) (124/1000) hdin rfl rfl
        have h_go : ∀ (idx : Nat) (hi : idx < isoDiskList.length) (p_c q_c : ℤ),
            isoDiskList[idx].C = 0 → gnorm isoDiskList[idx].M0.c = 8 →
            isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.1 + isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.2 = p_c →
            isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.1 - isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.2 = q_c →
            (xq - (p_c : ℚ) / 8) ^ 2 + (yq - (q_c : ℚ) / 8) ^ 2 ≤ (124/1000) →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi p_c q_c hC0 hNg hp hq hin
          have hb := iso_norm_bound_int M'.a M'.c isoDiskList[idx].M0.a isoDiskList[idx].M0.c 8 p_c q_c (124/1000)
            hNg (by decide) hp hq hnc_pos' (by simpa [xq, yq] using hin)
          refine run_zero_iso idx hi hC0 ?_
          have hltq : (gnorm (gsub (gmul isoDiskList[idx].M0.a M'.c) (gmul isoDiskList[idx].M0.c M'.a)) : ℚ) < (gnorm M'.c : ℚ) := by
            have hncq : (0 : ℚ) < (gnorm M'.c : ℚ) := by exact_mod_cast hnc_pos'
            push_cast at hb; linarith
          exact_mod_cast hltq
        cases sw <;> rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
        · exact h_go 22 (by decide) 10 6 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 21 (by decide) 10 (-6) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 12 (by decide) (-10) 6 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 11 (by decide) (-10) (-6) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 20 (by decide) 6 10 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 19 (by decide) 6 (-10) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 14 (by decide) (-6) 10 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 13 (by decide) (-6) (-10) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
      | D9dg =>
        have h1 := hfold (2/3) (2/3) (16/225) hdin rfl rfl
        have h_go : ∀ (idx : Nat) (hi : idx < isoDiskList.length) (p_c q_c : ℤ),
            (isoDiskList[idx].C = 1 ∨ isoDiskList[idx].C = -1) → gnorm isoDiskList[idx].M0.c = 9 →
            isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.1 + isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.2 = p_c →
            isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.1 - isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.2 = q_c →
            (xq - (p_c : ℚ) / 9) ^ 2 + (yq - (q_c : ℚ) / 9) ^ 2 ≤ (16/225) →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi p_c q_c hC1 hNg hp hq hin
          have hb := iso_norm_bound_int M'.a M'.c isoDiskList[idx].M0.a isoDiskList[idx].M0.c 9 p_c q_c (16/225)
            hNg (by decide) hp hq hnc_pos' (by simpa [xq, yq] using hin)
          refine run_C1_iso idx hi hC1 h100 ?_
          have hleq : (25 * gnorm (gsub (gmul isoDiskList[idx].M0.a M'.c) (gmul isoDiskList[idx].M0.c M'.a)) : ℚ) ≤ (16 * gnorm M'.c : ℚ) := by
            push_cast at hb ⊢; linarith
          exact_mod_cast hleq
        cases sw <;> rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
        · exact h_go 31 (by decide) 6 6 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 30 (by decide) 6 (-6) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 27 (by decide) (-6) 6 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 26 (by decide) (-6) (-6) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 31 (by decide) 6 6 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 30 (by decide) 6 (-6) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 27 (by decide) (-6) 6 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 26 (by decide) (-6) (-6) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
      | D8_1 =>
        have h1 := hfold (7/4) (1/4) (2/25) hdin rfl rfl
        have h_go : ∀ (idx : Nat) (hi : idx < isoDiskList.length) (p_c q_c : ℤ),
            (isoDiskList[idx].C = 1 ∨ isoDiskList[idx].C = -1) → gnorm isoDiskList[idx].M0.c = 8 →
            isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.1 + isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.2 = p_c →
            isoDiskList[idx].M0.a.2 * isoDiskList[idx].M0.c.1 - isoDiskList[idx].M0.a.1 * isoDiskList[idx].M0.c.2 = q_c →
            (xq - (p_c : ℚ) / 8) ^ 2 + (yq - (q_c : ℚ) / 8) ^ 2 ≤ (2/25) →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi p_c q_c hC1 hNg hp hq hin
          have hb := iso_norm_bound_int M'.a M'.c isoDiskList[idx].M0.a isoDiskList[idx].M0.c 8 p_c q_c (2/25)
            hNg (by decide) hp hq hnc_pos' (by simpa [xq, yq] using hin)
          refine run_C1_iso idx hi hC1 h100 ?_
          have hleq : (25 * gnorm (gsub (gmul isoDiskList[idx].M0.a M'.c) (gmul isoDiskList[idx].M0.c M'.a)) : ℚ) ≤ (16 * gnorm M'.c : ℚ) := by
            push_cast at hb ⊢; linarith
          exact_mod_cast hleq
        cases sw <;> rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
        · exact h_go 24 (by decide) 14 2 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 23 (by decide) 14 (-2) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 10 (by decide) (-14) 2 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 9 (by decide) (-14) (-2) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 18 (by decide) 2 14 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 17 (by decide) 2 (-14) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 16 (by decide) (-2) 14 (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
        · exact h_go 15 (by decide) (-2) (-14) (by decide) (by decide) (by decide) (by decide) (by norm_num at h1 ⊢; exact h1)
      | De_d =>
        have h1 := hfold 1 1 (1/16) hdin rfl rfl
        have h_go : ∀ (idx : Nat) (hi : idx < cuspDataList.length),
            cuspDataList[idx].2.1 ^ 2 + cuspDataList[idx].2.2 ^ 2 = 1 →
            (idx8 (gsub (1, 0) cuspDataList[idx].1) = 3 ∨ idx8 (gsub (1, 0) cuspDataList[idx].1) = 4 ∨
             idx8 (gsub (1, 0) cuspDataList[idx].1) = 6) →
            (xq - (cuspDataList[idx].1.1 : ℚ)) ^ 2 + (yq - (cuspDataList[idx].1.2 : ℚ)) ^ 2 ≤ 1 / 16 →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi hL hmod hq
          have hb := cusp_norm_bound M'.a M'.c cuspDataList[idx].1 (1/16) hnc_pos' hq
          have h16 : 16 * gnorm (gsub M'.a (gmul cuspDataList[idx].1 M'.c)) ≤ gnorm M'.c := by
            have : (16 * gnorm (gsub M'.a (gmul cuspDataList[idx].1 M'.c)) : ℚ) ≤ (gnorm M'.c : ℚ) := by
              push_cast; linarith
            exact_mod_cast this
          exact run_even_cusp idx hi (Or.inl ⟨hL, h16⟩) (Or.inr h100) hmod
        cases sw <;> rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
        · exact h_go 4 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 5 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 6 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 7 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 4 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 5 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 6 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 7 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
      | De_a =>
        have h1 := hfold 2 0 (289/10000) hdin rfl rfl
        have h_go : ∀ (idx : Nat) (hi : idx < cuspDataList.length),
            cuspDataList[idx].2.1 ^ 2 + cuspDataList[idx].2.2 ^ 2 = 2 →
            (idx8 (gsub (1, 0) cuspDataList[idx].1) = 3 ∨ idx8 (gsub (1, 0) cuspDataList[idx].1) = 4 ∨
             idx8 (gsub (1, 0) cuspDataList[idx].1) = 6) →
            (xq - (cuspDataList[idx].1.1 : ℚ)) ^ 2 + (yq - (cuspDataList[idx].1.2 : ℚ)) ^ 2 ≤ 289 / 10000 →
            ∃ K : ℤ, W128 M' = (128 * K, 0) ∧ 4 * K ^ 2 < gnorm M'.c := by
          intro idx hi hL hmod hq
          have hb := cusp_norm_bound M'.a M'.c cuspDataList[idx].1 (289/10000) hnc_pos' hq
          have h289 : 10000 * gnorm (gsub M'.a (gmul cuspDataList[idx].1 M'.c)) ≤ 289 * gnorm M'.c := by
            have : (10000 * gnorm (gsub M'.a (gmul cuspDataList[idx].1 M'.c)) : ℚ) ≤ (289 * gnorm M'.c : ℚ) := by
              push_cast; linarith
            exact_mod_cast this
          exact run_even_cusp idx hi (Or.inr ⟨hL, h289⟩) (Or.inr h100) hmod
        cases sw <;> rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
        · exact h_go 8 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 8 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 9 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 9 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 10 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 11 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 10 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)
        · exact h_go 11 (by decide) (by decide) (by decide) (by simpa [cuspDataList] using h1)

/-- Positive-branch integer Gaussian reciprocity symbol `K_+(M) := (W128 M).1 / 128`. -/
def KPlusMat (M : SL2Zi) : ℤ := (W128 M).1 / 128

/-- **MAIN THEOREM 1 (Unconditional Gaussian Integrality).**
For EVERY `M ∈ SL_2(Z[i])` with primary first column `(a, c)`, `W128 M = (128 * KPlusMat M, 0)`. -/
theorem gaussian_unconditional_integrality (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    W128 M = (128 * KPlusMat M, 0) := by
  obtain ⟨K, hW, _⟩ := gaussian_unconditional_integrality_and_extremality (gnormNat M.c) M (le_refl _) ha hc
  have hK : KPlusMat M = K := by unfold KPlusMat; rw [hW]; omega
  rw [hK]; exact hW

/-- **MAIN THEOREM 2 (Unconditional Gaussian Global Extremality).**
For EVERY `M ∈ SL_2(Z[i])` with primary first column `(a, c)` (for ALL primary moduli `c` with `N(c) ≥ 1`),
    `4 * (KPlusMat M) ^ 2 < gnorm M.c`   (equivalently `|K_+(a, c)| < sqrt(N(c)) / 2`). -/
theorem gaussian_global_extremality (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    4 * (KPlusMat M) ^ 2 < gnorm M.c := by
  obtain ⟨K, hW, hlt⟩ := gaussian_unconditional_integrality_and_extremality (gnormNat M.c) M (le_refl _) ha hc
  have hK : KPlusMat M = K := by unfold KPlusMat; rw [hW]; omega
  rw [hK]; exact hlt

/-- **COROLLARY (Unconditional Single-Residue Mod-p Unique Lifting).**
For ANY prime-norm primary modulus `c` with `N(c) = p ≥ 5` and ANY primary coprime lift `a`,
the integer symbol `KPlusMat M ∈ ℤ` is uniquely determined by its single residue modulo `p`
via centered lifting into `(-sqrt(p)/2, sqrt(p)/2)`. -/
theorem gaussian_unique_mod_p_lifting (p : ℤ) (hp : 5 ≤ p) (M : SL2Zi)
    (ha : IsPrimary M.a) (hc : IsPrimary M.c) (hNp : gnorm M.c = p)
    (m : ℤ) (hmod : p ∣ (m - KPlusMat M)) (hm_bnd : 4 * m ^ 2 < p) :
    m = KPlusMat M := by
  have hK_bnd : 4 * (KPlusMat M) ^ 2 < p := by rw [← hNp]; exact gaussian_global_extremality M ha hc
  obtain ⟨t, ht⟩ := hmod
  -- |m - K| = |t| * p; if t ≠ 0 then (m - K)^2 ≥ p^2, contradicting (m - K)^2 ≤ 2*(m^2 + K^2) < p!
  have hdiff : (m - KPlusMat M) ^ 2 < p := by
    nlinarith [sq_nonneg (m + KPlusMat M)]
  have ht0 : t = 0 := by
    by_contra hne
    have ht1 : 1 ≤ t ^ 2 := by
      rcases (by omega : t ≤ -1 ∨ 1 ≤ t) with h | h <;> nlinarith
    have hsq : p ^ 2 ≤ (m - KPlusMat M) ^ 2 := by rw [ht]; nlinarith
    nlinarith
  rw [ht0, mul_zero] at ht
  linarith

end Paper7
