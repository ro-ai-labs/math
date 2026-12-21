import Mathlib.Tactic
import Paper7.ModularCurveTower

/-!
# Paper 08, Module 1: `Γ_0(22) → Γ_0(11)` Sczech Trace Descent, Farey-Symbol Certificates,
# Traceless Atkin–Lehner Involutions, and Pollack–Stevens Rational-Function Intertwining

Proves inside the pure Lean 4.36.0 kernel (`0` sorry, `0` nonstandard axioms, zero `native_decide`):
1. **Cross-Paper `Γ_0(22) → Γ_0(11)` Corestriction Descent directly from `Paper7.u22`:**
   defines the exact 3-to-1 fiber lift `lifts22Of11 : Fin 12 → Fin 36 × Fin 36 × Fin 36`,
   certifies canonical projective compatibility with `Paper7.projP1_22` across all `360` valid
   `Paper7` states (`lifts22Of11_matches_paper7_projP1_22`), and proves that summing `Paper7.u22`
   over each fiber produces the primitive odd Manin symbol `u11 : Fin 12 → ℤ` satisfying the
   exact 2-term, 3-term (`U = S * T`), and odd-involution Manin relations on `ℙ¹(ℤ/11ℤ)`.
2. **Farey-Symbol Arithmetic Certificates for `Γ_0(11)` and `Γ_0(14)`:**
   certifies unimodularity (`det = 1`) of all Farey arcs, side-pairing matrices `γ_r ∈ Γ_0(M)`
   (`det = 1`, `M ∣ c`), and reversed-orientation endpoint mappings `γ_r(e_i) = -e_j` (the
   hyperbolic-area index / Kulkarni free-group generation deduction sits on paper).
3. **Traceless Atkin–Lehner Involutions (`W_11`, `W_7`):**
   proves `det(W_p) = p`, `tr(W_p) = 0`, `W_p^2 = -p · I`, and exact `Γ_0(M)` conjugation
   divisibility for `W_11 = ((0, -1), (11, 0))` and `W_7 = ((7, -4), (14, -7))`.
4. **Universal Pollack–Stevens Rational-Function Identities Over Any Field `K`:**
   proves left-action associativity `mobPS (A * B) z = mobPS B (mobPS A z)`, the exact
   intertwining `mobPS (γ⁻¹) z = -mobStd γ (-z)`, and the Cauchy-kernel transformation identity
   `1 / (mobStd g t - τ) = c / (a - c τ) + (1 / (a - c τ)^2) * (1 / (t - mobStd (g⁻¹) τ))`
   (measure-theoretic extension to `ℙ¹(ℚ_p)` sits on paper).
5. **Signed six-class identities.** The additive Frobenius calculation, universal
   six-term sign relations and removal of two-torsion by odd reduction.
-/

namespace Paper8

/-! ## 1. Cross-Paper `Γ_0(22) → Γ_0(11)` Sczech Trace Descent from `Paper7.u22` -/

/-- Exact 3-element fiber in `ℙ¹(ℤ/22ℤ)` (indexed by `Fin 36` matching `Paper7.u22`)
lying above each point `x ∈ ℙ¹(ℤ/11ℤ)` (`Fin 12`). -/
def lifts22Of11 (x : Fin 12) : Fin 36 × Fin 36 × Fin 36 :=
  match x.1 with
  | 0 => (⟨0, by decide⟩, ⟨34, by decide⟩, ⟨35, by decide⟩)
  | 1 => (⟨1, by decide⟩, ⟨12, by decide⟩, ⟨28, by decide⟩)
  | 2 => (⟨2, by decide⟩, ⟨13, by decide⟩, ⟨29, by decide⟩)
  | 3 => (⟨3, by decide⟩, ⟨14, by decide⟩, ⟨30, by decide⟩)
  | 4 => (⟨4, by decide⟩, ⟨15, by decide⟩, ⟨31, by decide⟩)
  | 5 => (⟨5, by decide⟩, ⟨16, by decide⟩, ⟨32, by decide⟩)
  | 6 => (⟨6, by decide⟩, ⟨17, by decide⟩, ⟨33, by decide⟩)
  | 7 => (⟨7, by decide⟩, ⟨18, by decide⟩, ⟨23, by decide⟩)
  | 8 => (⟨8, by decide⟩, ⟨19, by decide⟩, ⟨24, by decide⟩)
  | 9 => (⟨9, by decide⟩, ⟨20, by decide⟩, ⟨25, by decide⟩)
  | 10 => (⟨10, by decide⟩, ⟨21, by decide⟩, ⟨26, by decide⟩)
  | _ => (⟨11, by decide⟩, ⟨22, by decide⟩, ⟨27, by decide⟩)

/-- Canonical `P^1(ℤ/11ℤ)` coordinates `(c, d)` for `Fin 12`. -/
def p1Coord11 (x : Fin 12) : ℤ × ℤ :=
  match x.1 with
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (1, 4)
  | 6 => (1, 5)
  | 7 => (1, 6)
  | 8 => (1, 7)
  | 9 => (1, 8)
  | 10 => (1, 9)
  | _ => (1, 10)

/-- Right action of `S = (0,-1; 1,0)`, `U = S*T = (0,-1; 1,1)`, and `J = diag(-1, 1)` on `ℙ¹(ℤ/11ℤ)`. -/
def p1S_11 (x : Fin 12) : Fin 12 :=
  match x.1 with
  | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨11, by decide⟩
  | 3 => ⟨6, by decide⟩ | 4 => ⟨8, by decide⟩ | 5 => ⟨9, by decide⟩
  | 6 => ⟨3, by decide⟩ | 7 => ⟨10, by decide⟩ | 8 => ⟨4, by decide⟩
  | 9 => ⟨5, by decide⟩ | 10 => ⟨7, by decide⟩ | _ => ⟨2, by decide⟩

def p1U_11 (x : Fin 12) : Fin 12 :=
  match x.1 with
  | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨1, by decide⟩
  | 3 => ⟨7, by decide⟩ | 4 => ⟨9, by decide⟩ | 5 => ⟨10, by decide⟩
  | 6 => ⟨4, by decide⟩ | 7 => ⟨11, by decide⟩ | 8 => ⟨5, by decide⟩
  | 9 => ⟨6, by decide⟩ | 10 => ⟨8, by decide⟩ | _ => ⟨3, by decide⟩

def p1J_11 (x : Fin 12) : Fin 12 :=
  match x.1 with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨11, by decide⟩
  | 3 => ⟨10, by decide⟩ | 4 => ⟨9, by decide⟩ | 5 => ⟨8, by decide⟩
  | 6 => ⟨7, by decide⟩ | 7 => ⟨6, by decide⟩ | 8 => ⟨5, by decide⟩
  | 9 => ⟨4, by decide⟩ | 10 => ⟨3, by decide⟩ | _ => ⟨2, by decide⟩

/-- Level-11 Sczech Manin symbol `u11` descended directly by corestriction trace from `Paper7.u22`. -/
def u11 (x : Fin 12) : ℤ :=
  let (a, b, c) := lifts22Of11 x
  Paper7.u22 a + Paper7.u22 b + Paper7.u22 c

/-- The 12 three-element fibers partition `Fin 36` cleanly (all 36 cosets distinct). -/
theorem lifts22Of11_partition :
    ((List.finRange 12).flatMap fun x =>
      let (a, b, c) := lifts22Of11 x
      [a.1, b.1, c.1]).Nodup ∧
    ((List.finRange 12).flatMap fun x =>
      let (a, b, c) := lifts22Of11 x
      [a.1, b.1, c.1]).length = 36 := by
  decide

/-- Canonical `ℙ¹(ℤ/22ℤ) → ℙ¹(ℤ/11ℤ)` index projection matching `lifts22Of11`. -/
def proj22To11 (k : Nat) : Fin 12 :=
  match k with
  | 0 | 34 | 35 => ⟨0, by decide⟩
  | 1 | 12 | 28 => ⟨1, by decide⟩
  | 2 | 13 | 29 => ⟨2, by decide⟩
  | 3 | 14 | 30 => ⟨3, by decide⟩
  | 4 | 15 | 31 => ⟨4, by decide⟩
  | 5 | 16 | 32 => ⟨5, by decide⟩
  | 6 | 17 | 33 => ⟨6, by decide⟩
  | 7 | 18 | 23 => ⟨7, by decide⟩
  | 8 | 19 | 24 => ⟨8, by decide⟩
  | 9 | 20 | 25 => ⟨9, by decide⟩
  | 10 | 21 | 26 => ⟨10, by decide⟩
  | _ => ⟨11, by decide⟩

/-- Every `k ∈ Fin 36` lies in the fiber `lifts22Of11 (proj22To11 k.1)`. -/
theorem lifts22Of11_fiber_mem (k : Fin 36) :
    let (a, b, c) := lifts22Of11 (proj22To11 k.1)
    k = a ∨ k = b ∨ k = c := by
  revert k; decide

/-- Exact canonical projection compatibility between `lifts22Of11` and `Paper7.projP1_22`:
for every valid `Paper7` torsion state `(p1, p2) ∈ (ℤ/2ℤ)^2 \ {(0,0)}`, `(q1, q2) ∈ (ℤ/11ℤ)^2 \ {(0,0)}`
(`3 × 120 = 360` states), `Paper7.projP1_22` lands in `Fin 36` and its projected fiber
`proj22To11 (Paper7.projP1_22 s)` has projective coordinate `(cx, dx)` proportional mod `11` to `(q1, q2)`. -/
theorem lifts22Of11_matches_paper7_projP1_22
    (p1 p2 : Fin 2) (q1 q2 : Fin 11)
    (hp : p1.1 ≠ 0 ∨ p2.1 ≠ 0) (hq : q1.1 ≠ 0 ∨ q2.1 ≠ 0) :
    let s := Paper7.encStateZ 11 (by decide) p1.1 p2.1 q1.1 q2.1
    let idx := Paper7.projP1_22 s
    let (cx, dx) := p1Coord11 (proj22To11 idx)
    idx < 36 ∧ (cx * (q2.1 : ℤ) - dx * (q1.1 : ℤ)) % 11 = 0 := by
  revert p1 p2 q1 q2; decide

/-- Exact projective compatibility of `p1S_11`, `p1U_11`, and `p1J_11` on `ℙ¹(ℤ/11ℤ)`:
`p1Coord11 (p1S_11 x)` is proportional mod 11 to `(d, -c)`,
`p1Coord11 (p1U_11 x)` to `(d, -c + d)`, and `p1Coord11 (p1J_11 x)` to `(-c, d)`. -/
theorem p1_actions_11_projective (x : Fin 12) :
    let (c, d) := p1Coord11 x
    let (cs, ds) := p1Coord11 (p1S_11 x)
    let (cu, du) := p1Coord11 (p1U_11 x)
    let (cj, dj) := p1Coord11 (p1J_11 x)
    (cs * (-c) - ds * d) % 11 = 0 ∧
    (cu * (-c + d) - du * d) % 11 = 0 ∧
    (cj * d - dj * (-c)) % 11 = 0 := by
  revert x; decide

/-- **THEOREM (Cross-Paper `Γ_0(22) → Γ_0(11)` Sczech Trace Descent):**
The trace-descended symbol `u11` defined directly from Paper 07's `Paper7.u22` satisfies the
exact 2-term, 3-term, and odd-conjugation Manin relations on all of `ℙ¹(ℤ/11ℤ)`, and is primitive. -/
theorem u11_manin_two_term (x : Fin 12) : u11 x + u11 (p1S_11 x) = 0 := by
  revert x; decide

theorem u11_manin_three_term (x : Fin 12) :
    u11 x + u11 (p1U_11 x) + u11 (p1U_11 (p1U_11 x)) = 0 := by
  revert x; decide

theorem u11_manin_odd (x : Fin 12) : u11 (p1J_11 x) = -u11 x := by
  revert x; decide

theorem u11_primitive_and_explicit :
    (List.finRange 12).map u11 = [0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0] := by
  decide

/-! ## 2. Exact `2 × 2` Integer Matrix Algebra, Torsion-Free Farey Symbols & Traceless `W_p` -/

/-- Exact `2 × 2` integer matrix (general determinant, supporting `Γ_0(M)`, `S_0(p)`, and `W_p`). -/
structure Mat2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

namespace Mat2Z

def mul (A B : Mat2Z) : Mat2Z :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

def det (A : Mat2Z) : ℤ := A.a * A.d - A.b * A.c

def tr (A : Mat2Z) : ℤ := A.a + A.d

def adj (A : Mat2Z) : Mat2Z := ⟨A.d, -A.b, -A.c, A.a⟩

def scale (k : ℤ) (A : Mat2Z) : Mat2Z := ⟨k * A.a, k * A.b, k * A.c, k * A.d⟩

def one : Mat2Z := ⟨1, 0, 0, 1⟩

/-- Fractional linear action on projective cusp `(p, q)` up to scalar multiple. -/
def actCuspEq (A : Mat2Z) (u v : ℤ × ℤ) : Prop :=
  (A.a * u.1 + A.b * u.2) * v.2 = (A.c * u.1 + A.d * u.2) * v.1

instance (A : Mat2Z) (u v : ℤ × ℤ) : Decidable (actCuspEq A u v) :=
  inferInstanceAs (Decidable (_ = _))

end Mat2Z

/-- Exact unimodular edge check `p1.1 * p0.2 - p0.1 * p1.2 = 1`. -/
def isUnimodularEdge (p0 p1 : ℤ × ℤ) : Prop :=
  p1.1 * p0.2 - p0.1 * p1.2 = 1

/-- Farey pairing matrices for torsion-free `Γ_0(11)` (`5` vertices, `2` paired edges). -/
def farey11_g1 : Mat2Z := ⟨7, -2, 11, -3⟩
def farey11_g2 : Mat2Z := ⟨8, -3, 11, -4⟩

/-- **THEOREM (Exact Torsion-Free Farey Symbol for `Γ_0(11)`):**
All four boundary arcs of `[0/1, 1/3, 1/2, 2/3, 1/1]` are unimodular, and `farey11_g1, farey11_g2 ∈ Γ_0(11)`
pair `(0/1 → 1/3) ↦ -(1/2 → 2/3)` and `(1/3 → 1/2) ↦ -(2/3 → 1/1)` with exact reversed orientation. -/
theorem farey_gamma0_11_certified :
    isUnimodularEdge (0, 1) (1, 3) ∧
    isUnimodularEdge (1, 3) (1, 2) ∧
    isUnimodularEdge (1, 2) (2, 3) ∧
    isUnimodularEdge (2, 3) (1, 1) ∧
    farey11_g1.det = 1 ∧ farey11_g1.c % 11 = 0 ∧
    farey11_g2.det = 1 ∧ farey11_g2.c % 11 = 0 ∧
    Mat2Z.actCuspEq farey11_g1 (0, 1) (2, 3) ∧
    Mat2Z.actCuspEq farey11_g1 (1, 3) (1, 2) ∧
    Mat2Z.actCuspEq farey11_g2 (1, 3) (1, 1) ∧
    Mat2Z.actCuspEq farey11_g2 (1, 2) (2, 3) := by
  unfold isUnimodularEdge farey11_g1 farey11_g2 Mat2Z.det Mat2Z.actCuspEq
  decide

/-- Farey pairing matrices for torsion-free `Γ_0(14)` (`9` vertices, `4` paired edges). -/
def farey14_g1 : Mat2Z := ⟨9, -2, 14, -3⟩
def farey14_g2 : Mat2Z := ⟨41, -11, 56, -15⟩
def farey14_g3 : Mat2Z := ⟨29, -9, 42, -13⟩
def farey14_g4 : Mat2Z := ⟨11, -4, 14, -5⟩

/-- **THEOREM (Exact Torsion-Free Farey Symbol for `Γ_0(14)`):**
All eight boundary arcs of `[0/1, 1/4, 2/7, 1/3, 1/2, 2/3, 5/7, 3/4, 1/1]` are unimodular,
and `farey14_g1..g4 ∈ Γ_0(14)` realize all four reversed-orientation edge pairings. -/
theorem farey_gamma0_14_certified :
    isUnimodularEdge (0, 1) (1, 4) ∧ isUnimodularEdge (1, 4) (2, 7) ∧
    isUnimodularEdge (2, 7) (1, 3) ∧ isUnimodularEdge (1, 3) (1, 2) ∧
    isUnimodularEdge (1, 2) (2, 3) ∧ isUnimodularEdge (2, 3) (5, 7) ∧
    isUnimodularEdge (5, 7) (3, 4) ∧ isUnimodularEdge (3, 4) (1, 1) ∧
    farey14_g1.det = 1 ∧ farey14_g1.c % 14 = 0 ∧
    farey14_g2.det = 1 ∧ farey14_g2.c % 14 = 0 ∧
    farey14_g3.det = 1 ∧ farey14_g3.c % 14 = 0 ∧
    farey14_g4.det = 1 ∧ farey14_g4.c % 14 = 0 ∧
    Mat2Z.actCuspEq farey14_g1 (0, 1) (2, 3) ∧ Mat2Z.actCuspEq farey14_g1 (1, 4) (1, 2) ∧
    Mat2Z.actCuspEq farey14_g2 (1, 4) (3, 4) ∧ Mat2Z.actCuspEq farey14_g2 (2, 7) (5, 7) ∧
    Mat2Z.actCuspEq farey14_g3 (2, 7) (5, 7) ∧ Mat2Z.actCuspEq farey14_g3 (1, 3) (2, 3) ∧
    Mat2Z.actCuspEq farey14_g4 (1, 3) (1, 1) ∧ Mat2Z.actCuspEq farey14_g4 (1, 2) (3, 4) := by
  unfold isUnimodularEdge farey14_g1 farey14_g2 farey14_g3 farey14_g4 Mat2Z.det Mat2Z.actCuspEq
  decide

/-- Traceless Atkin–Lehner involutions `W_11` (level 11) and `W_7` (level 14). -/
def W11 : Mat2Z := ⟨0, -1, 11, 0⟩
def W7  : Mat2Z := ⟨7, -4, 14, -7⟩

/-- **THEOREM (Traceless Atkin–Lehner Involution Law):**
Both `W_11` and `W_7` satisfy `det(W_p) = p`, `tr(W_p) = 0`, and `W_p^2 = -p · I`
(so `W_p⁻¹ = W_p` in `PGL_2(ℚ)`), and normalize `Γ_0(11)` and `Γ_0(14)` respectively. -/
theorem traceless_atkin_lehner_involutions :
    W11.det = 11 ∧ W11.tr = 0 ∧ Mat2Z.mul W11 W11 = Mat2Z.scale (-11) Mat2Z.one ∧
    W7.det = 7 ∧ W7.tr = 0 ∧ Mat2Z.mul W7 W7 = Mat2Z.scale (-7) Mat2Z.one := by
  decide

theorem W7_normalizes_gamma0_14 (a b c d : ℤ) (hc : (14 : ℤ) ∣ c) :
    let γ : Mat2Z := ⟨a, b, c, d⟩
    let conj := Mat2Z.mul (Mat2Z.mul W7 γ) (Mat2Z.adj W7)
    (7 : ℤ) ∣ conj.a ∧ (7 : ℤ) ∣ conj.b ∧ (98 : ℤ) ∣ conj.c ∧ (7 : ℤ) ∣ conj.d := by
  rcases hc with ⟨k, rfl⟩
  dsimp only [W7, Mat2Z.mul, Mat2Z.adj]
  refine ⟨⟨-7 * a + 56 * k - 14 * b + 8 * d, by ring⟩,
          ⟨4 * (a - d) + 7 * b - 32 * k, by ring⟩,
          ⟨-a + 7 * k - 2 * b + d, by ring⟩,
          ⟨8 * a - 56 * k + 14 * b - 7 * d, by ring⟩⟩

theorem W11_normalizes_gamma0_11 (a b c d : ℤ) (hc : (11 : ℤ) ∣ c) :
    let γ : Mat2Z := ⟨a, b, c, d⟩
    let conj := Mat2Z.mul (Mat2Z.mul W11 γ) (Mat2Z.adj W11)
    (11 : ℤ) ∣ conj.a ∧ (11 : ℤ) ∣ conj.b ∧ (121 : ℤ) ∣ conj.c ∧ (11 : ℤ) ∣ conj.d := by
  rcases hc with ⟨k, rfl⟩
  dsimp only [W11, Mat2Z.mul, Mat2Z.adj]
  refine ⟨⟨d, by ring⟩, ⟨-k, by ring⟩, ⟨-b, by ring⟩, ⟨a, by ring⟩⟩

/-! ## 3. Universal Pollack–Stevens Semigroup Action, `t = -z` Intertwining & Cauchy Kernel Law -/

/-- Pollack–Stevens fractional-linear action `z ↦ (b + d z) / (a + c z)` over any field `K`. -/
def mobPS {K : Type*} [Field K] (a b c d z : K) : K :=
  (b + d * z) / (a + c * z)

/-- Standard Möbius action `t ↦ (a t + b) / (c t + d)` over any field `K`. -/
def mobStd {K : Type*} [Field K] (a b c d t : K) : K :=
  (a * t + b) / (c * t + d)

/-- **THEOREM (Universal Pollack–Stevens Left-Action Associativity):**
For any field `K` and matrices `γ_1 = (a_1, b_1; c_1, d_1)`, `γ_2 = (a_2, b_2; c_2, d_2)`,
`mobPS (γ_1 · γ_2) z = mobPS γ_2 (mobPS γ_1 z)` whenever the denominators are nonzero;
hence `(γ · f)(z) := f(mobPS γ z)` is an exact left semigroup action on `A(ℤ_p)`. -/
theorem pollack_stevens_left_action_assoc {K : Type*} [Field K]
    (a1 b1 c1 d1 a2 b2 c2 d2 z : K)
    (h1 : a1 + c1 * z ≠ 0)
    (h2 : a2 + c2 * mobPS a1 b1 c1 d1 z ≠ 0)
    (h12 : (a1 * a2 + b1 * c2) + (c1 * a2 + d1 * c2) * z ≠ 0) :
    mobPS (a1 * a2 + b1 * c2) (a1 * b2 + b1 * d2) (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2) z =
      mobPS a2 b2 c2 d2 (mobPS a1 b1 c1 d1 z) := by
  unfold mobPS at *
  have _ := h2
  have _ := h12
  field_simp [h1]
  ring

/-- **THEOREM (Exact `t = -z` Intertwining Between Pollack–Stevens and Standard Möbius Actions):**
For any `γ = (a, b; c, d)` over a field `K` with `γ⁻¹ = (d, -b; -c, a)` (in `SL_2(K)`),
`mobPS (γ⁻¹) z = -mobStd γ (-z)`. Thus `∫_{ℤ_p} g(t) dμ_D(t) := Ψ(D)(z ↦ g(-z))`
intertwines the right `Γ_0(p)`-invariance `Ψ(γ D) | γ = Ψ(D)` with `∫ g(t) dμ_{γ D}(t) = ∫ g(γ t) dμ_D(t)`. -/
theorem pollack_stevens_neg_intertwining {K : Type*} [Field K]
    (a b c d z : K) (h : d - c * z ≠ 0) :
    mobPS d (-b) (-c) a z = -mobStd a b c d (-z) := by
  unfold mobPS mobStd
  have h' : c * (-z) + d ≠ 0 := by
    convert h using 1; ring
  field_simp [h, h']
  ring

/-- **THEOREM (Exact Cauchy-Kernel Transformation Law for `ℙ¹(ℚ_p)` Harmonic Invariance):**
For any `g = (a, b; c, d)` with `a d - b c = 1` over a field `K` and any `t, τ ∈ K`,
`1 / (mobStd g t - τ) = c / (a - c τ) + (1 / (a - c τ)^2) * (1 / (t - mobStd (g⁻¹) τ))`.
Since a harmonic measure `μ_D` on `ℙ¹(ℚ_p)` has total measure zero, the constant term `c / (a - c τ)`
integrates to zero, yielding exact `Γ_0(N_0)`-invariance of Cauchy integrals. -/
theorem cauchy_kernel_mobius_law {K : Type*} [Field K]
    (a b c d t τ : K)
    (hdet : a * d - b * c = 1)
    (h1 : c * t + d ≠ 0)
    (h2 : a - c * τ ≠ 0)
    (h3 : mobStd a b c d t - τ ≠ 0)
    (h4 : t - mobStd d (-b) (-c) a τ ≠ 0) :
    1 / (mobStd a b c d t - τ) =
      c / (a - c * τ) + (1 / (a - c * τ) ^ 2) * (1 / (t - mobStd d (-b) (-c) a τ)) := by
  unfold mobStd at *
  have h2' : -c * τ + a ≠ 0 := by convert h2 using 1; ring
  set N : K := a * t + b - (c * t + d) * τ
  have hN : N ≠ 0 := by
    intro hz; apply h3; rw [div_sub' h1]; change N / (c * t + d) = 0; rw [hz, zero_div]
  have _ := h4
  have hrel : t * (-c * τ + a) - (d * τ + -b) = N := by simp only [N]; ring
  have hswap : -c * τ + a = a - c * τ := by ring
  rw [div_sub' h1, sub_div' h2', hrel, hswap, one_div_div, one_div_div]
  change (c * t + d) / N = c / (a - c * τ) + 1 / (a - c * τ) ^ 2 * ((a - c * τ) / N)
  field_simp [h2, hN]
  simp only [N]
  linear_combination hdet

/-! ## 4. Inversion and signed translation on a cyclic group of order six -/

/-- The six images under 1 - ρ of a signed orbit of three points.
Only the prescribed action on these points enters the calculation. -/
theorem signed_frobenius_six {A : Type*} [AddCommGroup A] (g ρ : A →+ A)
    (R₁ R₂ R₃ : A) (h₁ : g R₁ = -R₂) (h₂ : g R₂ = -R₃) (h₃ : g R₃ = -R₁)
    (f₁ : ρ R₁ = R₁) (f₂ : ρ R₂ = R₃) (f₃ : ρ R₃ = R₂) :
    let δ := fun x => x - ρ x
    let P₁ := R₃ - R₂
    [δ R₁, δ (g R₁), δ (g (g R₁)), δ (g (g (g R₁))),
      δ (g (g (g (g R₁)))), δ (g (g (g (g (g R₁)))))] =
      [0, P₁, P₁, 0, -P₁, -P₁] := by
  simp [h₁, h₂, h₃, f₁, f₂, f₃, sub_eq_add_neg, add_comm]

/-- In additive coordinates, inversion and translation by three determine
the entire table from its entries at 0 and 1. The first is killed by two. -/
theorem signed_ratio_six {A : Type*} [AddCommGroup A] (F : Fin 6 → A)
    (hinv : ∀ j, F (-j) = -F j) (hhalf : ∀ j, F (j + 3) = -F j) :
    F 0 + F 0 = 0 ∧ F = ![F 0, F 1, F 1, -F 0, -F 1, -F 1] := by
  have h₂ : F 2 = F 1 := by
    rw [show (2 : Fin 6) = -(1 + 3) by decide, hinv, hhalf, neg_neg]
  refine ⟨eq_neg_iff_add_eq_zero.mp (by simpa only [neg_zero] using hinv 0), ?_⟩
  funext j
  fin_cases j
  · rfl
  · rfl
  · exact h₂
  · exact hhalf 0
  · exact hhalf 1
  · exact (hhalf 2).trans (congrArg Neg.neg h₂)

/-- For every target A the universal signed quotient has a free generator u
and one independent generator t killed by two. -/
theorem signed_six_universal {A : Type*} [AddCommGroup A] (t u : A) :
    (∃! F : Fin 6 → A, F 0 = t ∧ F 1 = u ∧
        (∀ j, F (-j) = -F j) ∧ (∀ j, F (j + 3) = -F j)) ↔ t + t = 0 := by
  constructor
  · rintro ⟨F, ⟨rfl, _, h, k⟩, _⟩
    exact (signed_ratio_six F h k).1
  · intro ht
    have ht' := eq_neg_iff_add_eq_zero.mpr ht
    refine ⟨![t, u, u, -t, -u, -u], ⟨rfl, rfl, ?_, ?_⟩, ?_⟩
    · intro j
      fin_cases j
      · exact ht'
      · rfl
      · rfl
      · exact ht'.symm.trans (neg_neg t).symm
      · exact (neg_neg u).symm
      · exact (neg_neg u).symm
    · intro j
      fin_cases j
      · rfl
      · rfl
      · rfl
      · exact (neg_neg t).symm
      · exact (neg_neg u).symm
      · exact (neg_neg u).symm
    · rintro F ⟨h₀, h₁, h, k⟩
      simpa only [h₀, h₁] using (signed_ratio_six F h k).2

/-- At odd residue characteristic the only square root of one reducing to
one is one. This removes the exceptional entry in the multiplicative table. -/
theorem sign_determined_by_reduction {R k : Type*} [CommRing R] [IsDomain R]
    [Field k] (red : R →+* k) (hodd : (2 : k) ≠ 0)
    (t : R) (ht : t ^ 2 = 1) (hred : red t = 1) : t = 1 := by
  rcases sq_eq_one_iff.mp ht with h | h
  · exact h
  · rw [h, map_neg, map_one] at hred
    exact (hodd (by linear_combination -hred)).elim

end Paper8
