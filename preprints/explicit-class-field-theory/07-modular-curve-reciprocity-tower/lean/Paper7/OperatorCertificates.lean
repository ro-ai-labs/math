import Mathlib.Tactic
import Paper3.UniversalSczech
import Paper7.GaussianExtremality
import Paper7.ModularCurveTower

/-!
# Paper 7 — Pure-Kernel Operator, Schreier, Birch–Stevens & Paper 03 Bridge Certificates

Proves end-to-end inside the pure Lean 4 kernel (`0` nonstandard axioms, zero `native_decide`):
1. **Cross-paper Paper 03 bridge:** links `Paper7.SL2Zi` matrix multiplication and cusp-conjugated
   unipotent shifts directly to `Paper2.HolomorphicReciprocity.m2mul` and
   `Paper3.UniversalSczech.gaussian_unipotent_shift_matrix_identities`, and instantiates
   `Paper3.UniversalSczech.universal_g2_star_terminal_cancellation` for the modular-curve tower;
2. **Schreier completeness:** certifies complete right-coset transversals of
   `Γ_0(14) \ SL_2(ℤ)` (`24` cosets) and `Γ_0(22) \ SL_2(ℤ)` (`36` cosets) via direct
   canonical `ℙ¹(ℤ/2Nℤ)` projection, proving every Schreier word `(R * G) * (R')⁻¹` (`G ∈ {S, T}`)
   lies in `Γ_0(2N)` and in `{I, -I} ∪ schreierGens ∪ schreierGens⁻¹`, with `Phi(-I) = 0`;
3. **Parabolic cusp conjugations:** proves all four cusp generators at levels `14` and `22` lie in
   `Γ_0(2N)` and equal `R * T^w * R⁻¹` at cusps `∞, 0, 1/2, 1/N` with exact widths `(1, 2N, N, 2)`;
4. **Atkin–Lehner conjugations:** proves the explicit Atkin–Lehner matrices `W_2, W_N, W_{2N}`
   satisfy `det(W_Q) = Q`, `Q ∣ a, d`, `2N ∣ c`, and `W_Q * γ = γ' * W_Q` with `γ' ∈ Γ_0(2N)` for
   every Schreier generator `γ` and its paired matrix `γ'` in `alConj*`;
5. **Hecke double-coset identities (all 1,980 matrices):** proves that every row of
   `heckeMats14_p*` (`p ∈ {3,5,11,13,17,19,23,29}`) and `heckeMats22_p*` (`p ∈ {3,5,7,13,17}`)
   satisfies `M_i * γ = γ'_i * M_{σ(i)}` with `γ'_i ∈ Γ_0(2N)` and a bijection `σ` on the
   standard `p + 1` upper-triangular determinant-`p` coset representatives `M_i`;
6. **Birch–Stevens lift & Kronecker certificates:** proves every `bsTerms*` list enumerates all
   coprime residues `a ∈ (ℤ/|D|ℤ)^×`, lifts `a / |D|` via `M.a = a ∧ M.c = |D|`, and weights by
   the exact Euler-criterion Jacobi/Kronecker symbol `χ_D(a)`.
-/

set_option maxRecDepth 2048

namespace Paper7

/-! ## 1. Cross-Paper Bridge to Paper 03 (`Paper3.UniversalSczech`) -/

/-- Exact entrywise embedding of `GInt` (`ℤ[i]`) into `ℂ` via `(r, s) ↦ r + s * I`. -/
noncomputable def gIntToComplex (z : GInt) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

lemma gIntToComplex_gadd (x y : GInt) :
    gIntToComplex (gadd x y) = gIntToComplex x + gIntToComplex y := by
  simp only [gIntToComplex, gadd, Int.cast_add]; ring

lemma gIntToComplex_gsub (x y : GInt) :
    gIntToComplex (gsub x y) = gIntToComplex x - gIntToComplex y := by
  simp only [gIntToComplex, gsub, Int.cast_sub]; ring

lemma gIntToComplex_gneg (x : GInt) :
    gIntToComplex (gneg x) = -gIntToComplex x := by
  simp only [gIntToComplex, gneg, Int.cast_neg]; ring

lemma gIntToComplex_gmul (x y : GInt) :
    gIntToComplex (gmul x y) = gIntToComplex x * gIntToComplex y := by
  simp only [gIntToComplex, gmul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -(x.2 : ℂ) * (y.2 : ℂ) * Complex.I_sq

/-- Entrywise `4`-tuple representation matching `Paper2.HolomorphicReciprocity.m2mul` / Paper 03. -/
noncomputable def sl2ZiToQuad (M : SL2Zi) : ℂ × ℂ × ℂ × ℂ :=
  (gIntToComplex M.a, gIntToComplex M.b, gIntToComplex M.c, gIntToComplex M.d)

/-- **THEOREM (Cross-Paper Matrix Algebra Bridge `Paper7.SL2Zi` ↔ `Paper2`/`Paper3.m2mul`):**
`Paper7.SL2Zi.mul` matches `Paper2.HolomorphicReciprocity.m2mul` entrywise under `ℤ[i] ↪ ℂ`. -/
theorem sl2Zi_mul_eq_paper2_m2mul (A B : SL2Zi) :
    sl2ZiToQuad (A * B) = Paper2.HolomorphicReciprocity.m2mul (sl2ZiToQuad A) (sl2ZiToQuad B) := by
  simp only [sl2ZiToQuad, SL2Zi.mul_def, SL2Zi.mul, Paper2.HolomorphicReciprocity.m2mul,
    gIntToComplex_gadd, gIntToComplex_gmul]

/-- **THEOREM (Cross-Paper Unipotent Shift Bridge `Paper7.matCusp` ↔ `Paper3.UniversalSczech`):**
For every Gaussian integer `r, q, c ∈ ℤ[i]`, Paper 07's conjugated unipotent matrix
`U = matCusp (1 - r) * T (-2(1+i)q) * (matCusp (1 - r))⁻¹` coincides entrywise in `ℂ` with
Paper 03's universal Gaussian unipotent shift matrix `N(r, q)` from
`Paper3.UniversalSczech.gaussian_unipotent_shift_matrix_identities`, inheriting its determinant,
additivity, and exact column-shift action. -/
theorem matCusp_unipotent_eq_paper3_shift (r q c : GInt) :
    let m : GInt := gsub (1, 0) r
    let tG : GInt := gmul (2, 2) q
    let U : SL2Zi := matCusp m * SL2Zi.T (gneg tG) * (matCusp m).inv
    let rc : ℂ := gIntToComplex r
    let qc : ℂ := gIntToComplex q
    let cc : ℂ := gIntToComplex c
    let tc : ℂ := 2 * (1 + Complex.I) * qc
    sl2ZiToQuad U = (1 + tc * (1 - rc), -(tc * (1 - rc) ^ 2), tc, 1 - tc * (1 - rc)) ∧
      (let a := rc + (1 - rc) * cc
       let c' := cc + tc * rc
       let a' := rc + (1 - rc) * c'
       (sl2ZiToQuad U).1 * a + (sl2ZiToQuad U).2.1 * cc = a' ∧
       (sl2ZiToQuad U).2.2.1 * a + (sl2ZiToQuad U).2.2.2 * cc = c') := by
  intro m tG U rc qc cc tc
  have h1 : gIntToComplex (1, 0) = 1 := by simp [gIntToComplex]
  have h0 : gIntToComplex (0, 0) = 0 := by simp [gIntToComplex]
  have hm1 : gIntToComplex (-1, 0) = -1 := by simp [gIntToComplex]
  have h22 : gIntToComplex (2, 2) = 2 * (1 + Complex.I) := by simp [gIntToComplex]; ring
  have hU : sl2ZiToQuad U = (1 + tc * (1 - rc), -(tc * (1 - rc) ^ 2), tc, 1 - tc * (1 - rc)) := by
    change sl2ZiToQuad (matCusp m * SL2Zi.T (gneg tG) * (matCusp m).inv) = _
    rw [sl2Zi_mul_eq_paper2_m2mul, sl2Zi_mul_eq_paper2_m2mul]
    simp only [m, tG, rc, qc, tc, sl2ZiToQuad, matCusp, SL2Zi.T, SL2Zi.inv,
      Paper2.HolomorphicReciprocity.m2mul, gIntToComplex_gneg, gIntToComplex_gsub,
      gIntToComplex_gmul, h1, h0, hm1, h22]
    ext <;> ring
  have hp3 := Paper3.UniversalSczech.gaussian_unipotent_shift_matrix_identities Complex.I rc qc qc cc
  refine ⟨hU, ?_⟩
  rw [hU]
  exact ⟨hp3.2.2.1, hp3.2.2.2⟩

/-- **THEOREM (Cross-Paper `G_2*`-Cancellation Bridge on Modular-Curve Tower):**
Instantiates `Paper3.UniversalSczech.universal_g2_star_terminal_cancellation` for the three
`2`-torsion residue weights `r₀ + r₁ + r₂ = 0` of the modular-curve Sczech cocycle `W_N`. -/
theorem tower_g2_star_cancellation {R : Type*} [CommRing R]
    {r0 r1 r2 dc dcb G2s : R} (hr : r0 + r1 + r2 = 0) :
    r0 * ((dc - dcb) * G2s) + r1 * ((dc - dcb) * G2s) + r2 * ((dc - dcb) * G2s) = 0 :=
  Paper3.UniversalSczech.universal_g2_star_terminal_cancellation hr


/-! ## 2. General `2×2` Integer Matrix & Operator Certification Engine -/

/-- General `2×2` integer matrix (arbitrary determinant, for Atkin–Lehner & Hecke cosets). -/
structure Mat2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

def Mat2Z.mul (A B : Mat2Z) : Mat2Z :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

def Mat2Z.det (A : Mat2Z) : ℤ := A.a * A.d - A.b * A.c

def SL2Z.toMat2Z (M : SL2Z) : Mat2Z := ⟨M.a, M.b, M.c, M.d⟩

/-- Standard `p + 1` upper-triangular right-coset representatives for Hecke operator `T_p`. -/
def heckeCosetReps (p : Nat) : List Mat2Z :=
  (List.range p).map (fun b => ⟨1, (b : ℤ), 0, (p : ℤ)⟩) ++ [⟨(p : ℤ), 0, 0, 1⟩]

lemma heckeCosetReps_length (p : Nat) : (heckeCosetReps p).length = p + 1 := by
  simp [heckeCosetReps]

lemma heckeCosetReps_det (p : Nat) :
    ∀ M ∈ heckeCosetReps p, M.det = (p : ℤ) := by
  intro M hM
  simp only [heckeCosetReps, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hM
  rcases hM with ⟨b, _, rfl⟩ | rfl <;> simp [Mat2Z.det]

/-- Direct `O(1)` lookup of the `j`-th standard upper-triangular Hecke representative `M_j`. -/
def heckeRepAt (p j : Nat) : Mat2Z :=
  if j < p then ⟨1, (j : ℤ), 0, (p : ℤ)⟩ else ⟨(p : ℤ), 0, 0, 1⟩

lemma heckeCosetReps_getElem?_eq (p j : Nat) (hj : j < p + 1) :
    (heckeCosetReps p)[j]? = some (heckeRepAt p j) := by
  unfold heckeCosetReps heckeRepAt
  by_cases h : j < p
  · simp [h, List.getElem?_append_left]
  · have hjeq : j = p := by omega
    subst hjeq
    simp

/-- Exact Atkin–Lehner conjugation proposition for a paired list `(γ, γ')`. -/
def IsALConjugated (W : Mat2Z) (lvl : ℤ) (gens conj : List SL2Z) : Prop :=
  gens.length = conj.length ∧
  ∀ p ∈ gens.zip conj, lvl ∣ p.2.c ∧ Mat2Z.mul W p.1.toMat2Z = Mat2Z.mul p.2.toMat2Z W

def checkALConjugated (W : Mat2Z) (lvl : ℤ) (gens conj : List SL2Z) : Bool :=
  (gens.length == conj.length) &&
  (gens.zip conj).all (fun p => (p.2.c % lvl == 0) && (Mat2Z.mul W p.1.toMat2Z == Mat2Z.mul p.2.toMat2Z W))

lemma checkALConjugated_sound (W : Mat2Z) (lvl : ℤ) (gens conj : List SL2Z)
    (h : checkALConjugated W lvl gens conj = true) :
    IsALConjugated W lvl gens conj := by
  unfold checkALConjugated at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun p hp => ?_⟩
  have hp' := h.2 p hp
  exact ⟨Int.dvd_of_emod_eq_zero hp'.1, hp'.2⟩

/-- Exact Hecke double-coset decomposition proposition for one generator `g` and its `p+1` matrices `ms`:
`ms.length = p + 1`, every `γ'_i ∈ Γ_0(lvl)`, and there exists a bijection `σ` on `{0, ..., p}`
such that `M_i * g = γ'_i * M_{σ(i)}` for every `i < p + 1`. -/
def IsHeckeDoubleCoset (p : Nat) (lvl : ℤ) (g : SL2Z) (ms : List SL2Z) : Prop :=
  ms.length = p + 1 ∧
  (∀ m ∈ ms, lvl ∣ m.c) ∧
  (∃ σ : Nat → Nat,
    (∀ i < p + 1, σ i < p + 1 ∧
      ∃ gp : SL2Z, ms[i]? = some gp ∧
        Mat2Z.mul (heckeRepAt p i) g.toMat2Z = Mat2Z.mul gp.toMat2Z (heckeRepAt p (σ i))) ∧
    (∀ j < p + 1, ∃ i < p + 1, σ i = j))

/-- Fast `O(1)` extraction of `σ(i)` from `gp⁻¹ * (M_i * g)` (linear total cost `O(p)` per row!). -/
def heckeSigmaStep (p : Nat) (g : SL2Z) (ms : List SL2Z) (i : Nat) : Nat :=
  match ms[i]? with
  | none => p + 1
  | some gp =>
    let q := Mat2Z.mul gp.inv.toMat2Z (Mat2Z.mul (heckeRepAt p i) g.toMat2Z)
    if q.a == 1 && q.c == 0 && q.d == (p : ℤ) && decide (0 ≤ q.b) && decide (q.b < (p : ℤ)) then
      q.b.toNat
    else if q.a == (p : ℤ) && q.b == 0 && q.c == 0 && q.d == 1 then
      p
    else p + 1

def checkHeckeRow (p : Nat) (lvl : ℤ) (g : SL2Z) (ms : List SL2Z) : Bool :=
  let n := p + 1
  let σ := heckeSigmaStep p g ms
  (ms.length == n) &&
  ms.all (fun m => m.c % lvl == 0) &&
  (List.range n).all (fun i =>
    let j := σ i
    (decide (j < n)) &&
    match ms[i]? with
    | some gp => Mat2Z.mul (heckeRepAt p i) g.toMat2Z == Mat2Z.mul gp.toMat2Z (heckeRepAt p j)
    | none => false) &&
  (List.range n).all (fun j => (List.range n).any (fun i => σ i == j))

lemma checkHeckeRow_sound (p : Nat) (lvl : ℤ) (g : SL2Z) (ms : List SL2Z)
    (h : checkHeckeRow p lvl g ms = true) :
    IsHeckeDoubleCoset p lvl g ms := by
  unfold checkHeckeRow at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range] at h
  refine ⟨h.1.1.1, fun m hm => Int.dvd_of_emod_eq_zero (h.1.1.2 m hm),
          heckeSigmaStep p g ms, ?_, ?_⟩
  · intro i hi
    have hrow := h.1.2 i hi
    refine ⟨hrow.1, ?_⟩
    cases hmi : ms[i]? with
    | none => simp [hmi] at hrow
    | some gp =>
      have heq := hrow.2
      simp only [hmi, beq_iff_eq] at heq
      exact ⟨gp, rfl, heq⟩
  · intro j hj
    exact h.2 j hj

def IsHeckeTableCertified (p : Nat) (lvl : ℤ) (gens : List SL2Z) (table : List (List SL2Z)) : Prop :=
  gens.length = table.length ∧
  ∀ pair ∈ gens.zip table, IsHeckeDoubleCoset p lvl pair.1 pair.2

def checkHeckeTable (p : Nat) (lvl : ℤ) (gens : List SL2Z) (table : List (List SL2Z)) : Bool :=
  (gens.length == table.length) &&
  (gens.zip table).all (fun pair => checkHeckeRow p lvl pair.1 pair.2)

lemma checkHeckeTable_sound (p : Nat) (lvl : ℤ) (gens : List SL2Z) (table : List (List SL2Z))
    (h : checkHeckeTable p lvl gens table = true) :
    IsHeckeTableCertified p lvl gens table := by
  unfold checkHeckeTable at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun pair hp => checkHeckeRow_sound p lvl pair.1 pair.2 (h.2 pair hp)⟩


/-! ## 3. Canonical `ℙ¹(ℤ/Mℤ)` Projection & Schreier Completeness for `Γ_0(14)` and `Γ_0(22)` -/

/-- Lexicographic minimum `(u·c mod M, u·d mod M)` over `u ∈ (ℤ/Mℤ)^×`: exact canonical key in `ℙ¹(ℤ/Mℤ)`. -/
def p1Key (M : Nat) (units : List Nat) (c d : ℤ) : Nat × Nat :=
  let cm := (c % (M : ℤ) + (M : ℤ)).toNat % M
  let dm := (d % (M : ℤ) + (M : ℤ)).toNat % M
  units.foldl (fun best u =>
    let cand := ((u * cm) % M, (u * dm) % M)
    if cand.1 < best.1 || (cand.1 == best.1 && cand.2 < best.2) then cand else best)
    (M, M)

def units14 : List Nat := [1, 3, 5, 9, 11, 13]
def units22 : List Nat := [1, 3, 5, 7, 9, 13, 15, 17, 19, 21]

def projP1_14_of_SL2Z (M : SL2Z) : Nat × Nat := p1Key 14 units14 M.c M.d
def projP1_22_of_SL2Z (M : SL2Z) : Nat × Nat := p1Key 22 units22 M.c M.d

def negI : SL2Z := ⟨-1, 0, 0, -1, by decide⟩

/-- Complete `24`-element right-coset transversal of `Γ_0(14) \ SL_2(ℤ)`. -/
def cosetReps14 : List SL2Z := [

  ⟨1, 0, 0, 1, by decide⟩,
  ⟨0, -1, 1, 0, by decide⟩,
  ⟨0, -1, 1, 1, by decide⟩,
  ⟨0, -1, 1, 2, by decide⟩,
  ⟨0, -1, 1, 3, by decide⟩,
  ⟨0, -1, 1, 4, by decide⟩,
  ⟨-1, 0, -3, -1, by decide⟩,
  ⟨-1, -1, -3, -4, by decide⟩,
  ⟨-1, 2, 3, -7, by decide⟩,
  ⟨-1, 1, 3, -4, by decide⟩,
  ⟨-1, 0, 3, -1, by decide⟩,
  ⟨0, -1, 1, -4, by decide⟩,
  ⟨0, -1, 1, -3, by decide⟩,
  ⟨0, -1, 1, -2, by decide⟩,
  ⟨0, -1, 1, -1, by decide⟩,
  ⟨-1, 0, -2, -1, by decide⟩,
  ⟨-1, -1, -2, -3, by decide⟩,
  ⟨-1, -2, -2, -5, by decide⟩,
  ⟨-1, 3, 2, -7, by decide⟩,
  ⟨-1, 2, 2, -5, by decide⟩,
  ⟨-1, 1, 2, -3, by decide⟩,
  ⟨-1, 0, 2, -1, by decide⟩,
  ⟨2, 1, -7, -3, by decide⟩,
  ⟨3, 1, -7, -2, by decide⟩

]

def isAllowedSchreier14 (g : SL2Z) : Bool :=
  (g == 1) || (g == negI) ||
  schreierGens14.any (fun s => (g == s) || (g == s.inv))

def findCosetRep14 (M : SL2Z) : Option SL2Z :=
  let k := projP1_14_of_SL2Z M
  cosetReps14.find? (fun R => projP1_14_of_SL2Z R == k)

def checkSchreierWord14 (R G : SL2Z) : Bool :=
  match findCosetRep14 (R * G) with
  | none => false
  | some R' =>
    let g := (R * G) * R'.inv
    (g.c % 14 == 0) && isAllowedSchreier14 g

/-- **THEOREM (Complete Schreier Transversal & Generating Set Certificate for `Γ_0(14)`):**
1. `cosetReps14` has `24` elements with distinct `ℙ¹(ℤ/14ℤ)` keys (`List.Nodup`);
2. `1 ∈ cosetReps14`;
3. For EVERY `R ∈ cosetReps14` and EVERY generator `G ∈ {S, T}`, the Schreier element
   `γ = (R * G) * (R')⁻¹` satisfies `14 ∣ γ.c` (`γ ∈ Γ_0(14)`) and lies in
   `{I, -I} ∪ schreierGens14 ∪ schreierGens14⁻¹`;
4. `PhiE14a1 (-I) = 0`. -/
theorem schreier14_complete_transversal :
    cosetReps14.length = 24 ∧
    (cosetReps14.map projP1_14_of_SL2Z).Nodup ∧
    (1 : SL2Z) ∈ cosetReps14 ∧
    cosetReps14.all (fun R => checkSchreierWord14 R SL2Z.S && checkSchreierWord14 R (SL2Z.T 1)) = true ∧
    PhiE14a1 negI = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, PhiE14a1Fast_sound 16 negI 0 (by decide)⟩

/-- Helper: pure-kernel soundness for minimal positive cusp width `w` at `R ∈ SL_2(ℤ)` modulo `lvl`. -/
lemma minimal_cusp_width_sound (lvl : ℤ) (R : SL2Z) (w : Nat)
    (h : (List.range' 1 (w - 1)).all (fun k => (R * SL2Z.T (k : ℤ) * R.inv).c % lvl != 0) = true) :
    ∀ k : Nat, 0 < k → k < w → ¬ (lvl ∣ (R * SL2Z.T (k : ℤ) * R.inv).c) := by
  intro k hk0 hkw hdvd
  rw [List.all_eq_true] at h
  have hmem : k ∈ List.range' 1 (w - 1) := by
    rw [List.mem_range']
    exact ⟨k - 1, by omega, by omega⟩
  have hne := h k hmem
  simp only [bne_iff_ne, ne_eq] at hne
  exact hne (Int.emod_eq_zero_of_dvd hdvd)

/-- **THEOREM (Exact Parabolic Cusp Conjugations & Minimal Widths for All 4 Cusps of `Γ_0(14)`):**
Proves all four cusp generators lie in `Γ_0(14)`, equal exact `SL_2(ℤ)`-conjugates
`R * T^w * R⁻¹` at cusps `∞, 0, 1/2, 1/7`, and that `w ∈ {1, 14, 7, 2}` are the exact minimal
positive widths in `Γ_0(14)`. -/
theorem cusps14_parabolic_conjugation :
    ((14 : ℤ) ∣ cusp14_infty.c ∧ cusp14_infty = (1 : SL2Z) * SL2Z.T 1 * (1 : SL2Z).inv ∧
      ∀ k : Nat, 0 < k → k < 1 → ¬ ((14 : ℤ) ∣ ((1 : SL2Z) * SL2Z.T (k : ℤ) * (1 : SL2Z).inv).c)) ∧
    ((14 : ℤ) ∣ cusp14_0.c ∧ cusp14_0 = SL2Z.S * SL2Z.T 14 * SL2Z.S.inv ∧
      ∀ k : Nat, 0 < k → k < 14 → ¬ ((14 : ℤ) ∣ (SL2Z.S * SL2Z.T (k : ℤ) * SL2Z.S.inv).c)) ∧
    ((14 : ℤ) ∣ cusp14_1_2.c ∧
      let R : SL2Z := ⟨1, 0, 2, 1, by decide⟩
      cusp14_1_2 = R * SL2Z.T 7 * R.inv ∧
      ∀ k : Nat, 0 < k → k < 7 → ¬ ((14 : ℤ) ∣ (R * SL2Z.T (k : ℤ) * R.inv).c)) ∧
    ((14 : ℤ) ∣ cusp14_1_7.c ∧
      let R : SL2Z := ⟨1, 0, 7, 1, by decide⟩
      cusp14_1_7 = R * SL2Z.T 2 * R.inv ∧
      ∀ k : Nat, 0 < k → k < 2 → ¬ ((14 : ℤ) ∣ (R * SL2Z.T (k : ℤ) * R.inv).c)) := by
  refine ⟨⟨⟨0, by decide⟩, by decide, minimal_cusp_width_sound 14 1 1 (by decide)⟩,
          ⟨⟨-1, by decide⟩, by decide, minimal_cusp_width_sound 14 SL2Z.S 14 (by decide)⟩,
          ⟨⟨-2, by decide⟩, by decide, minimal_cusp_width_sound 14 ⟨1, 0, 2, 1, by decide⟩ 7 (by decide)⟩,
          ⟨⟨-7, by decide⟩, by decide, minimal_cusp_width_sound 14 ⟨1, 0, 7, 1, by decide⟩ 2 (by decide)⟩⟩

/-- Canonical Atkin–Lehner matrices `W_2, W_7, W_14` for `Γ_0(14)`. -/
def matW14_2  : Mat2Z := ⟨8, 1, 14, 2⟩
def matW14_7  : Mat2Z := ⟨7, 3, 14, 7⟩
def matW14_14 : Mat2Z := ⟨0, -1, 14, 0⟩

/-- **THEOREM (Formal Atkin–Lehner Matrix, Divisibility & Conjugation Certificates on `Γ_0(14)`):**
Proves `det(W_Q) = Q`, all defining Atkin–Lehner divisibilities (`Q ∣ a, d` and `14 ∣ c`), and
`W_Q * γ = γ' * W_Q` with `γ' ∈ Γ_0(14)` for every Schreier generator `γ ∈ schreierGens14`. -/
theorem atkin_lehner14_conjugation_certified :
    (matW14_2.det = 2 ∧ (2 : ℤ) ∣ matW14_2.a ∧ (2 : ℤ) ∣ matW14_2.d ∧ (14 : ℤ) ∣ matW14_2.c ∧
      IsALConjugated matW14_2 14 schreierGens14 alConj14_W2) ∧
    (matW14_7.det = 7 ∧ (7 : ℤ) ∣ matW14_7.a ∧ (7 : ℤ) ∣ matW14_7.d ∧ (14 : ℤ) ∣ matW14_7.c ∧
      IsALConjugated matW14_7 14 schreierGens14 alConj14_W7) ∧
    (matW14_14.det = 14 ∧ (14 : ℤ) ∣ matW14_14.a ∧ (14 : ℤ) ∣ matW14_14.d ∧ (14 : ℤ) ∣ matW14_14.c ∧
      IsALConjugated matW14_14 14 schreierGens14 alConj14_W14) := by
  refine ⟨⟨by decide, ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, checkALConjugated_sound _ _ _ _ (by decide)⟩,
          ⟨by decide, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, checkALConjugated_sound _ _ _ _ (by decide)⟩,
          ⟨by decide, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, checkALConjugated_sound _ _ _ _ (by decide)⟩⟩

/-- **THEOREM (Formal Hecke Double-Coset Certificates for All 8 Primes on `Γ_0(14)`):**
Certifies all `1,280` matrices across `p ∈ {3, 5, 11, 13, 17, 19, 23, 29}` × `10` Schreier
generators of `Γ_0(14)` directly against the standard `p + 1` upper-triangular coset reps. -/
theorem hecke14_double_coset_certified :
    IsHeckeTableCertified 3  14 schreierGens14 heckeMats14_p3 ∧
    IsHeckeTableCertified 5  14 schreierGens14 heckeMats14_p5 ∧
    IsHeckeTableCertified 11 14 schreierGens14 heckeMats14_p11 ∧
    IsHeckeTableCertified 13 14 schreierGens14 heckeMats14_p13 ∧
    IsHeckeTableCertified 17 14 schreierGens14 heckeMats14_p17 ∧
    IsHeckeTableCertified 19 14 schreierGens14 heckeMats14_p19 ∧
    IsHeckeTableCertified 23 14 schreierGens14 heckeMats14_p23 ∧
    IsHeckeTableCertified 29 14 schreierGens14 heckeMats14_p29 := by
  refine ⟨checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide)⟩


/-! ## 4. Schreier Completeness, Cusps, Atkin–Lehner & Hecke Certificates for `Γ_0(22)` -/

/-- Complete `36`-element right-coset transversal of `Γ_0(22) \ SL_2(ℤ)`. -/
def cosetReps22 : List SL2Z := [

  ⟨1, 0, 0, 1, by decide⟩,
  ⟨0, -1, 1, 0, by decide⟩,
  ⟨0, -1, 1, 1, by decide⟩,
  ⟨0, -1, 1, 2, by decide⟩,
  ⟨0, -1, 1, 3, by decide⟩,
  ⟨0, -1, 1, 4, by decide⟩,
  ⟨0, -1, 1, 5, by decide⟩,
  ⟨-1, 1, 3, -4, by decide⟩,
  ⟨-1, 0, 3, -1, by decide⟩,
  ⟨1, 1, -3, -2, by decide⟩,
  ⟨1, 2, -3, -5, by decide⟩,
  ⟨1, 3, -3, -8, by decide⟩,
  ⟨1, 4, -3, -11, by decide⟩,
  ⟨-1, 1, 5, -6, by decide⟩,
  ⟨-1, 0, 5, -1, by decide⟩,
  ⟨-1, 1, -3, 2, by decide⟩,
  ⟨-1, 0, -3, -1, by decide⟩,
  ⟨-1, -1, -3, -4, by decide⟩,
  ⟨0, -1, 1, -5, by decide⟩,
  ⟨0, -1, 1, -4, by decide⟩,
  ⟨0, -1, 1, -3, by decide⟩,
  ⟨0, -1, 1, -2, by decide⟩,
  ⟨0, -1, 1, -1, by decide⟩,
  ⟨-1, 0, -2, -1, by decide⟩,
  ⟨-1, -1, -2, -3, by decide⟩,
  ⟨-1, 0, 4, -1, by decide⟩,
  ⟨1, 1, -4, -3, by decide⟩,
  ⟨1, 2, -4, -7, by decide⟩,
  ⟨-1, 5, 2, -11, by decide⟩,
  ⟨-1, 4, 2, -9, by decide⟩,
  ⟨-1, 3, 2, -7, by decide⟩,
  ⟨-1, 2, 2, -5, by decide⟩,
  ⟨-1, 1, 2, -3, by decide⟩,
  ⟨-1, 0, 2, -1, by decide⟩,
  ⟨4, -1, -11, 3, by decide⟩,
  ⟨5, 1, -11, -2, by decide⟩

]

def isAllowedSchreier22 (g : SL2Z) : Bool :=
  (g == 1) || (g == negI) ||
  schreierGens22.any (fun s => (g == s) || (g == s.inv))

def findCosetRep22 (M : SL2Z) : Option SL2Z :=
  let k := projP1_22_of_SL2Z M
  cosetReps22.find? (fun R => projP1_22_of_SL2Z R == k)

def checkSchreierWord22 (R G : SL2Z) : Bool :=
  match findCosetRep22 (R * G) with
  | none => false
  | some R' =>
    let g := (R * G) * R'.inv
    (g.c % 22 == 0) && isAllowedSchreier22 g

/-- **THEOREM (Complete Schreier Transversal & Generating Set Certificate for `Γ_0(22)`):**
Certifies all `36` coset representatives of `Γ_0(22) \ SL_2(ℤ)`, all `72` Schreier words, and
`PhiE11a1 (-I) = 0`. -/
theorem schreier22_complete_transversal :
    cosetReps22.length = 36 ∧
    (cosetReps22.map projP1_22_of_SL2Z).Nodup ∧
    (1 : SL2Z) ∈ cosetReps22 ∧
    cosetReps22.all (fun R => checkSchreierWord22 R SL2Z.S && checkSchreierWord22 R (SL2Z.T 1)) = true ∧
    PhiE11a1 negI = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, PhiE11a1Fast_sound 16 negI 0 (by decide)⟩

/-- **THEOREM (Exact Parabolic Cusp Conjugations & Minimal Widths for All 4 Cusps of `Γ_0(22)`):**
Proves all four cusp generators lie in `Γ_0(22)`, equal exact `SL_2(ℤ)`-conjugates
`R * T^w * R⁻¹` at cusps `∞, 0, 1/2, 1/11`, and that `w ∈ {1, 22, 11, 2}` are the exact minimal
positive widths in `Γ_0(22)`. -/
theorem cusps22_parabolic_conjugation :
    ((22 : ℤ) ∣ cusp22_infty.c ∧ cusp22_infty = (1 : SL2Z) * SL2Z.T 1 * (1 : SL2Z).inv ∧
      ∀ k : Nat, 0 < k → k < 1 → ¬ ((22 : ℤ) ∣ ((1 : SL2Z) * SL2Z.T (k : ℤ) * (1 : SL2Z).inv).c)) ∧
    ((22 : ℤ) ∣ cusp22_0.c ∧ cusp22_0 = SL2Z.S * SL2Z.T 22 * SL2Z.S.inv ∧
      ∀ k : Nat, 0 < k → k < 22 → ¬ ((22 : ℤ) ∣ (SL2Z.S * SL2Z.T (k : ℤ) * SL2Z.S.inv).c)) ∧
    ((22 : ℤ) ∣ cusp22_1_2.c ∧
      let R : SL2Z := ⟨1, 0, 2, 1, by decide⟩
      cusp22_1_2 = R * SL2Z.T 11 * R.inv ∧
      ∀ k : Nat, 0 < k → k < 11 → ¬ ((22 : ℤ) ∣ (R * SL2Z.T (k : ℤ) * R.inv).c)) ∧
    ((22 : ℤ) ∣ cusp22_1_11.c ∧
      let R : SL2Z := ⟨1, 0, 11, 1, by decide⟩
      cusp22_1_11 = R * SL2Z.T 2 * R.inv ∧
      ∀ k : Nat, 0 < k → k < 2 → ¬ ((22 : ℤ) ∣ (R * SL2Z.T (k : ℤ) * R.inv).c)) := by
  refine ⟨⟨⟨0, by decide⟩, by decide, minimal_cusp_width_sound 22 1 1 (by decide)⟩,
          ⟨⟨-1, by decide⟩, by decide, minimal_cusp_width_sound 22 SL2Z.S 22 (by decide)⟩,
          ⟨⟨-2, by decide⟩, by decide, minimal_cusp_width_sound 22 ⟨1, 0, 2, 1, by decide⟩ 11 (by decide)⟩,
          ⟨⟨-11, by decide⟩, by decide, minimal_cusp_width_sound 22 ⟨1, 0, 11, 1, by decide⟩ 2 (by decide)⟩⟩

/-- Canonical Atkin–Lehner matrices `W_2, W_11, W_22` for `Γ_0(22)`. -/
def matW22_2  : Mat2Z := ⟨12, 1, 22, 2⟩
def matW22_11 : Mat2Z := ⟨11, 5, 22, 11⟩
def matW22_22 : Mat2Z := ⟨0, -1, 22, 0⟩

/-- **THEOREM (Formal Atkin–Lehner Matrix, Divisibility & Conjugation Certificates on `Γ_0(22)`):** -/
theorem atkin_lehner22_conjugation_certified :
    (matW22_2.det = 2 ∧ (2 : ℤ) ∣ matW22_2.a ∧ (2 : ℤ) ∣ matW22_2.d ∧ (22 : ℤ) ∣ matW22_2.c ∧
      IsALConjugated matW22_2 22 schreierGens22 alConj22_W2) ∧
    (matW22_11.det = 11 ∧ (11 : ℤ) ∣ matW22_11.a ∧ (11 : ℤ) ∣ matW22_11.d ∧ (22 : ℤ) ∣ matW22_11.c ∧
      IsALConjugated matW22_11 22 schreierGens22 alConj22_W11) ∧
    (matW22_22.det = 22 ∧ (22 : ℤ) ∣ matW22_22.a ∧ (22 : ℤ) ∣ matW22_22.d ∧ (22 : ℤ) ∣ matW22_22.c ∧
      IsALConjugated matW22_22 22 schreierGens22 alConj22_W22) := by
  refine ⟨⟨by decide, ⟨6, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, checkALConjugated_sound _ _ _ _ (by decide)⟩,
          ⟨by decide, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, checkALConjugated_sound _ _ _ _ (by decide)⟩,
          ⟨by decide, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, checkALConjugated_sound _ _ _ _ (by decide)⟩⟩

/-- **THEOREM (Formal Hecke Double-Coset Certificates for All 5 Primes on `Γ_0(22)`):**
Certifies all `700` matrices across `p ∈ {3, 5, 7, 13, 17}` × `14` Schreier generators of
`Γ_0(22)` directly against the standard `p + 1` upper-triangular coset reps. -/
theorem hecke22_double_coset_certified :
    IsHeckeTableCertified 3  22 schreierGens22 heckeMats22_p3 ∧
    IsHeckeTableCertified 5  22 schreierGens22 heckeMats22_p5 ∧
    IsHeckeTableCertified 7  22 schreierGens22 heckeMats22_p7 ∧
    IsHeckeTableCertified 13 22 schreierGens22 heckeMats22_p13 ∧
    IsHeckeTableCertified 17 22 schreierGens22 heckeMats22_p17 := by
  refine ⟨checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide),
          checkHeckeTable_sound _ _ _ _ (by decide)⟩


/-! ## 5. Formal Birch–Stevens Kronecker Symbol & Cusp-Lift Certificates -/

/-- Exact modular exponentiation for pure-kernel Euler-criterion Legendre symbol `(a / p)`. -/
def powModNat (a e m : Nat) : Nat :=
  match e with
  | 0 => 1 % m
  | e' + 1 => (a * powModNat a e' m) % m

/-- Legendre symbol `(a / p)` via Euler's criterion for odd prime `p` with `p ∤ a`. -/
def legendreOddPrime (a p : Nat) : ℤ :=
  if powModNat (a % p) ((p - 1) / 2) p == 1 then 1 else -1

/-- For an odd squarefree `d ≡ 3 (mod 4)` with prime factors `ps`, by quadratic reciprocity
the Kronecker character `χ_{-d}(a) = (-d / a)` equals the Jacobi symbol `(a / d) = ∏_{p ∈ ps} (a / p)`
for every positive `a` coprime to `d`. -/
def kroneckerNegOddSqfree (ps : List Nat) (a : Nat) : ℤ :=
  ps.foldl (fun acc p => acc * legendreOddPrime a p) 1

/-- Exact certification predicate for a Birch–Stevens term list at negative fundamental
discriminant `D = -d` (`d = ∏ ps` odd squarefree `≡ 3 mod 4`). -/
def IsCertifiedBSTerms (d : Nat) (ps : List Nat) (terms : List (ℤ × SL2Z)) : Prop :=
  let units := (List.range d).filter (fun a => Nat.gcd a d == 1)
  terms.length = units.length ∧
  ∀ pair ∈ terms.zip units,
    pair.1.2.a = (pair.2 : ℤ) ∧
    pair.1.2.c = (d : ℤ) ∧
    pair.1.1 = kroneckerNegOddSqfree ps pair.2

def checkBSTerms (d : Nat) (ps : List Nat) (terms : List (ℤ × SL2Z)) : Bool :=
  let units := (List.range d).filter (fun a => Nat.gcd a d == 1)
  (terms.length == units.length) &&
  (terms.zip units).all (fun pair =>
    (pair.1.2.a == (pair.2 : ℤ)) &&
    (pair.1.2.c == (d : ℤ)) &&
    (pair.1.1 == kroneckerNegOddSqfree ps pair.2))

lemma checkBSTerms_sound (d : Nat) (ps : List Nat) (terms : List (ℤ × SL2Z))
    (h : checkBSTerms d ps terms = true) :
    IsCertifiedBSTerms d ps terms := by
  unfold checkBSTerms at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun pair hp => ?_⟩
  have hp' := h.2 pair hp
  exact ⟨hp'.1.1, hp'.1.2, hp'.2⟩

/-- **THEOREM (Formal Birch–Stevens Cusp-Lift & Kronecker Symbol Certificates for `E_14a1`):**
Certifies all six fundamental discriminants `D ∈ {-3, -15, -19, -23, -39, -59}`: exact
enumeration of `(ℤ/|D|ℤ)^×`, exact `SL_2(ℤ)` lifts of `a/|D|`, and exact Kronecker weights. -/
theorem birch_stevens14_terms_certified :
    IsCertifiedBSTerms 3  [3]     bsTerms14_m3 ∧
    IsCertifiedBSTerms 15 [3, 5]  bsTerms14_m15 ∧
    IsCertifiedBSTerms 19 [19]    bsTerms14_m19 ∧
    IsCertifiedBSTerms 23 [23]    bsTerms14_m23 ∧
    IsCertifiedBSTerms 39 [3, 13] bsTerms14_m39 ∧
    IsCertifiedBSTerms 59 [59]    bsTerms14_m59 := by
  refine ⟨checkBSTerms_sound _ _ _ (by decide),
          checkBSTerms_sound _ _ _ (by decide),
          checkBSTerms_sound _ _ _ (by decide),
          checkBSTerms_sound _ _ _ (by decide),
          checkBSTerms_sound _ _ _ (by decide),
          checkBSTerms_sound _ _ _ (by decide)⟩

/-- **THEOREM (Formal Birch–Stevens Cusp-Lift & Kronecker Symbol Certificates for `E_11a1`):**
Certifies all five fundamental discriminants `D ∈ {-3, -15, -23, -31, -47}`. -/
theorem birch_stevens22_terms_certified :
    IsCertifiedBSTerms 3  [3]    bsTerms22_m3 ∧
    IsCertifiedBSTerms 15 [3, 5] bsTerms22_m15 ∧
    IsCertifiedBSTerms 23 [23]   bsTerms22_m23 ∧
    IsCertifiedBSTerms 31 [31]   bsTerms22_m31 ∧
    IsCertifiedBSTerms 47 [47]   bsTerms22_m47 := by
  refine ⟨checkBSTerms_sound _ _ _ (by decide),
          checkBSTerms_sound _ _ _ (by decide),
          checkBSTerms_sound _ _ _ (by decide),
          checkBSTerms_sound _ _ _ (by decide),
          checkBSTerms_sound _ _ _ (by decide)⟩

end Paper7
