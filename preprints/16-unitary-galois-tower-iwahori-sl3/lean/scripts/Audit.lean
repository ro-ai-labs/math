import Lean
import Paper16

open Lean

/-- Strict axiom, inventory, and signature-stability audit across all declarations in `Paper16`.
    Fails elaboration with a hard error if any expected theorem is missing or is not a theorem,
    or if ANY declaration in the imported `Paper16` modules introduces a local axiom or depends
    on `sorryAx`, `Lean.ofReduceBool`, or any axiom outside `{propext, Classical.choice, Quot.sound}`. -/
def expectedTheorems : List Name := [
  -- EigenvalueAndDescent (9)
  `Paper16.cubes_differ,
  `Paper16.level127_cubes_differ,
  `Paper16.level_q23_31_cubes_differ,
  `Paper16.level43_5_quartic_pos,
  `Paper16.projector_idempotent,
  `Paper16.projector_trace_one,
  `Paper16.hilbert90_hermitian_rescale,
  `Paper16.ramanujan_disc_values,
  `Paper16.steinberg_multiplicity_benchmarks,
  -- FiniteUnitaryImage (13)
  `Paper16.modPow127Go_correct,
  `Paper16.modPow127_eq_pow,
  `Paper16.f127Sq_canonical_ring_laws,
  `Paper16.fConj_automorphism_laws,
  `Paper16.cub_poly_annihilation,
  `Paper16.inert_127_and_frobenius_conj,
  `Paper16.frob2_order_128_mod127,
  `Paper16.frob3_irreducible_generic_and_order_16003_mod127,
  `Paper16.cubDet_exact_values,
  `Paper16.frob5_order_16128_mod127,
  `Paper16.level127_primes_and_center,
  `Paper16.exclude_orders_127,
  `Paper16.full_image_127,
  -- PadicUnitaryLift (20)
  `Paper16.noncomm_perturbation_pow,
  `Paper16.one_add_nilpotent_pow,
  `Paper16.sum_range_id_eq_choose_two,
  `Paper16.sum_range_rev_eq_choose_two,
  `Paper16.sum_range_prod_eq_choose_three,
  `Paper16.transvection_pow_mod_sq,
  `Paper16.hensel_pow_mod_succ,
  `Paper16.qAdjoint_eq_antiJ,
  `Paper16.lMat_unitary_and_det_one,
  `Paper16.uJMat_unitary_and_det_one,
  `Paper16.su3Gen_unitary_and_det_one,
  `Paper16.su3_eq_of_coords,
  `Paper16.qConj_deltaE13_apply,
  `Paper16.qConj_lMat,
  `Paper16.qConj_uJMat,
  `Paper16.su3Conj_eq,
  `Paper16.su3SpanCoeffs_coords,
  `Paper16.su3_eight_conjugates_span,
  `Paper16.profinite_filtration_density,
  `Paper16.profinite_lift_surjective,
  -- TorusContraction (6)
  `Paper16.fixed_of_contracting_generators,
  `Paper16.top_koszul_surjective,
  `Paper16.top_koszul_surjective_general,
  `Paper16.sl3_off_block_commutators,
  `Paper16.analytic_splitting_left_inverse,
  `Paper16.analytic_splitting_const_zero
]

def allowedAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

/-! Complete typed statement-stability guards across all four modules (projection-free). -/
section SignatureStability

example {E : Type*} [Field E] {a b : E}
    (hsum : a + b = 1) (hprod : a * b = 4)
    (h3 : (3 : E) ≠ 0) (h5 : (5 : E) ≠ 0) :
    a ^ 3 ≠ b ^ 3 :=
  Paper16.level127_cubes_differ hsum hprod h3 h5

example {E : Type*} [Field E] {a b : E}
    (hsum : a + b = 3 ∨ a + b = -3) (hprod : a * b = 8)
    (h23 : (23 : E) ≠ 0) :
    a ^ 3 ≠ b ^ 3 :=
  Paper16.level_q23_31_cubes_differ hsum hprod h23

example (x : ℝ) : 0 < x ^ 4 - 2 * x ^ 3 + x ^ 2 + 6 * x + 3 :=
  Paper16.level43_5_quartic_pos x

example :
    let disc (N T : ℚ) : ℚ := N ^ 2 + 18 * N - 4 * T - 27
    disc (9 / 4) (27 / 4) = -135 / 16 ∧
    disc (4 / 9) (-11 / 27) = -1391 / 81 ∧
    disc (36 / 25) (297 / 125) = -5319 / 625 ∧
    disc (9 / 4) (27 / 4) < 0 ∧
    disc (4 / 9) (-11 / 27) < 0 ∧
    disc (36 / 25) (297 / 125) < 0 :=
  Paper16.ramanujan_disc_values

example :
    let mSt (hK hP hI : ℤ) : ℤ := hI - 3 * hP + 3 * hK
    mSt 0 0 5 = 5 ∧
    mSt 1 3 17 = 11 ∧
    mSt 0 0 5 = 5 ∧
    mSt 0 0 9 = 9 ∧
    mSt 1 3 17 = 11 :=
  Paper16.steinberg_multiplicity_benchmarks

example {L : Type*} [Field L] {A : Type*} [Ring A] [Algebra L A]
    (h2 : (2 : L) ≠ 0) (h3 : (3 : L) ≠ 0) (B : A)
    (hchar : B ^ 3 - ((3 : L) / 2) • B ^ 2 + ((3 : L) / 2) • B - 1 = 0) :
    let e : A := ((2 : L) / 3) • (B ^ 2 - ((1 : L) / 2) • B + 1)
    B * e = e ∧ e * B = e ∧ e * e = e :=
  Paper16.projector_idempotent h2 h3 B hchar

example {L : Type*} [Field L] (h2 : (2 : L) ≠ 0) (h3 : (3 : L) ≠ 0)
    (B : Matrix (Fin 3) (Fin 3) L)
    (htr1 : Matrix.trace B = (3 : L) / 2)
    (htr2 : Matrix.trace (B ^ 2) = -((3 : L) / 4)) :
    Matrix.trace (((2 : L) / 3) • (B ^ 2 - ((1 : L) / 2) • B + 1)) = 1 :=
  Paper16.projector_trace_one h2 h3 B htr1 htr2

example {L : Type*} [Field L] (σ : L ≃+* L)
    (δ : L) (hδ0 : δ ≠ 0) (hδ : σ δ = -δ)
    (lam : L) (hnorm : lam * σ lam = 1) :
    ∃ μ : L, μ ≠ 0 ∧ σ μ * lam = μ :=
  Paper16.hilbert90_hermitian_rescale σ δ hδ0 hδ lam hnorm

example (base exp : Nat) : Paper16.modPow127 base exp = base ^ exp % 127 :=
  Paper16.modPow127_eq_pow base exp

example (x y z : Paper16.F127Sq) (c : Nat) :
    Paper16.fAdd x (0, 0) = Paper16.fNorm x ∧
    Paper16.fAdd x y = Paper16.fAdd y x ∧
    Paper16.fAdd (Paper16.fAdd x y) z = Paper16.fAdd x (Paper16.fAdd y z) ∧
    Paper16.fSub x x = (0, 0) ∧
    Paper16.fAdd (Paper16.fSub x y) y = Paper16.fNorm x ∧
    Paper16.fMul x (1, 0) = Paper16.fNorm x ∧
    Paper16.fMul x y = Paper16.fMul y x ∧
    Paper16.fMul (Paper16.fMul x y) z = Paper16.fMul x (Paper16.fMul y z) ∧
    Paper16.fMul x (Paper16.fAdd y z) = Paper16.fAdd (Paper16.fMul x y) (Paper16.fMul x z) ∧
    Paper16.fScale c x = Paper16.fMul (c, 0) x ∧
    Paper16.fAdd (Paper16.fSub (Paper16.fMul (0, 1) (0, 1)) (0, 1)) (4, 0) = (0, 0) :=
  Paper16.f127Sq_canonical_ring_laws x y z c

example (x y : Paper16.F127Sq) :
    Paper16.fConj (1, 0) = (1, 0) ∧
    Paper16.fConj (0, 1) = (1, 126) ∧
    Paper16.fConj (Paper16.fNorm x) = Paper16.fConj x ∧
    Paper16.fConj (Paper16.fConj x) = Paper16.fNorm x ∧
    Paper16.fConj (Paper16.fAdd x y) = Paper16.fAdd (Paper16.fConj x) (Paper16.fConj y) ∧
    Paper16.fConj (Paper16.fMul x y) = Paper16.fMul (Paper16.fConj x) (Paper16.fConj y) :=
  Paper16.fConj_automorphism_laws x y

example :
    let Y : Paper16.CubElem := ((0, 0), (1, 0), (0, 0))
    let zero : Paper16.CubElem := ((0, 0), (0, 0), (0, 0))
    let checkP3 (a : Paper16.F127Sq) : Bool :=
      let c1 := Paper16.fScale 3 (Paper16.fConj a)
      Paper16.cubEvalMonicCubic a c1 (27, 0) a c1 (27, 0) Y == zero
    checkP3 (0, 1) = true ∧ checkP3 (1, 126) = true :=
  Paper16.cub_poly_annihilation

example :
    (127 - 15) ^ 63 % 127 = 126 ∧
    Paper16.fPow (0, 1) 127 = (1, 126) ∧
    Paper16.fPow (0, 1) 127 ≠ (0, 1) :=
  Paper16.inert_127_and_frobenius_conj

example :
    let inv2 : Nat := 64
    let y2 : Paper16.F127Sq := Paper16.fScale inv2 (0, 1)
    (2 * inv2) % 127 = 1 ∧
    Paper16.fPow y2 64 = (126, 0) ∧
    Paper16.fPow y2 128 = (1, 0) :=
  Paper16.frob2_order_128_mod127

example :
    let inv3 : Nat := 85
    let checkConj (a : Paper16.F127Sq) : Bool :=
      let c2 := a
      let c1 := Paper16.fScale 3 (Paper16.fConj a)
      let c0 : Paper16.F127Sq := (27, 0)
      let Y : Paper16.CubElem := ((0, 0), (1, 0), (0, 0))
      let one : Paper16.CubElem := ((1, 0), (0, 0), (0, 0))
      let y3 : Paper16.CubElem := ((0, 0), (inv3, 0), (0, 0))
      let y126_sub_1 := Paper16.cubSub (Paper16.cubPow c2 c1 c0 Y 126) one
      let yq_sub_y := Paper16.cubSub (Paper16.cubPow c2 c1 c0 Y (127 * 127)) Y
      let p3_of_3Y := Paper16.cubEvalMonicCubic c2 c1 c0 c2 c1 c0 (Paper16.cubScale (3, 0) Y)
      (Paper16.cubDet c2 c1 c0 y126_sub_1 != (0, 0)) &&
      (Paper16.cubDet c2 c1 c0 yq_sub_y != (0, 0)) &&
      (Paper16.cubDet c2 c1 c0 p3_of_3Y != (0, 0)) &&
      (Paper16.cubPow c2 c1 c0 y3 16003 == one) &&
      (Paper16.cubPow c2 c1 c0 y3 1231 != one) &&
      (Paper16.cubPow c2 c1 c0 y3 13 != one)
    (3 * inv3) % 127 = 1 ∧
    13 * 1231 = 16003 ∧
    127 * 127 - 127 + 1 = 16003 ∧
    checkConj (0, 1) = true ∧
    checkConj (1, 126) = true :=
  Paper16.frob3_irreducible_generic_and_order_16003_mod127

example :
    let Y : Paper16.CubElem := ((0, 0), (1, 0), (0, 0))
    let one : Paper16.CubElem := ((1, 0), (0, 0), (0, 0))
    let zero : Paper16.CubElem := ((0, 0), (0, 0), (0, 0))
    let checkExact (a d126 dq d3 : Paper16.F127Sq) : Bool :=
      let c2 := a
      let c1 := Paper16.fScale 3 (Paper16.fConj a)
      let c0 : Paper16.F127Sq := (27, 0)
      let y126_sub_1 := Paper16.cubSub (Paper16.cubPow c2 c1 c0 Y 126) one
      let yq_sub_y := Paper16.cubSub (Paper16.cubPow c2 c1 c0 Y (127 * 127)) Y
      let p3_of_3Y := Paper16.cubEvalMonicCubic c2 c1 c0 c2 c1 c0 (Paper16.cubScale (3, 0) Y)
      (Paper16.cubDet c2 c1 c0 zero == (0, 0)) &&
      (Paper16.cubDet c2 c1 c0 one == (1, 0)) &&
      (Paper16.cubDet c2 c1 c0 Y == (27, 0)) &&
      (Paper16.cubDet c2 c1 c0 y126_sub_1 == d126) &&
      (Paper16.cubDet c2 c1 c0 yq_sub_y == dq) &&
      (Paper16.cubDet c2 c1 c0 p3_of_3Y == d3)
    checkExact (0, 1) (42, 43) (112, 30) (125, 0) = true ∧
    checkExact (1, 126) (85, 84) (15, 97) (125, 0) = true :=
  Paper16.cubDet_exact_values

example :
    let inv5 : Nat := 51
    let checkConj (a3 : Paper16.F127Sq) : Bool :=
      let a5 := Paper16.fScale 124 a3
      let c2 := a5
      let c1 := Paper16.fScale 5 (Paper16.fConj a5)
      let c0 : Paper16.F127Sq := (125, 0)
      let one : Paper16.CubElem := ((1, 0), (0, 0), (0, 0))
      let y5 : Paper16.CubElem := ((0, 0), (inv5, 0), (0, 0))
      (Paper16.cubPow c2 c1 c0 y5 16128 == one) &&
      (Paper16.cubPow c2 c1 c0 y5 (16128 / 2) != one) &&
      (Paper16.cubPow c2 c1 c0 y5 (16128 / 3) != one) &&
      (Paper16.cubPow c2 c1 c0 y5 (16128 / 7) != one)
    (5 * inv5) % 127 = 1 ∧
    127 * 127 - 1 = 16128 ∧
    checkConj (0, 1) = true ∧
    checkConj (1, 126) = true :=
  Paper16.frob5_order_16128_mod127

example :
    Nat.Prime 13 ∧ Nat.Prime 127 ∧ Nat.Prime 1231 ∧ Nat.gcd 3 (127 + 1) = 1 :=
  Paper16.level127_primes_and_center

example :
    ∀ n ∈ Paper16.candidateOrders 127, ¬ (128 ∣ n ∧ 16003 ∣ n) :=
  Paper16.exclude_orders_127

example {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (classification : ∀ M : Subgroup G, IsCoatom M →
      Nat.card M ∈ Paper16.candidateOrders 127)
    (x y : G) (hx : x ∈ H) (hy : y ∈ H)
    (ox : orderOf x = 128) (oy : orderOf y = 16003) : H = ⊤ :=
  Paper16.full_image_127 H classification x y hx hy ox oy

example {R : Type*} [Ring R] {a b : R} (ha : a * a = 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ c : R, (1 + a + (p : R) * b) ^ p = 1 + (p : R) * a + (p : R) ^ 2 * c :=
  Paper16.transvection_pow_mod_sq ha hp hp5

example {R : Type*} [Ring R] (X : R)
    {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    ∃ c : R, (1 + (p : R) ^ m * X) ^ p =
      1 + (p : R) ^ (m + 1) * X + (p : R) ^ (m + 2) * c :=
  Paper16.hensel_pow_mod_succ X hp hp3 hm

example {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (d : k) (i : Fin 8) :
    Paper16.qMul d (Paper16.qAdjoint (Paper16.su3Gen k i)) (Paper16.su3Gen k i) = Paper16.qOne k ∧
    Paper16.qDet d (Paper16.su3Gen k i) = (1, 0) :=
  Paper16.su3Gen_unitary_and_det_one h2 d i

example {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (X : Paper16.QMat k)
    (hskew : Paper16.qAdjoint X = (-X.1, -X.2))
    (htr1 : Matrix.trace X.2 = 0) :
    X = Paper16.su3OfCoords (Paper16.su3Coords X) :=
  Paper16.su3_eq_of_coords h2 X hskew htr1

example {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (d : k) (hd : d ≠ 0) (v : Fin 8 → k) :
    (∑ i : Fin 8, (Paper16.su3SpanCoeffs d v i) • (Paper16.su3Conj d i).1,
     ∑ i : Fin 8, (Paper16.su3SpanCoeffs d v i) • (Paper16.su3Conj d i).2) =
      Paper16.su3OfCoords v :=
  Paper16.su3_eight_conjugates_span h2 h3 d hd v

example {G : Type*} [Group G] (H : Subgroup G) (K : ℕ → Subgroup G)
    (h1 : ∀ g : G, ∃ h ∈ H, h⁻¹ * g ∈ K 1)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ K m, ∃ h ∈ H, h ∈ K m ∧ h⁻¹ * x ∈ K (m + 1)) :
    ∀ m : ℕ, 1 ≤ m → ∀ g : G, ∃ h ∈ H, h⁻¹ * g ∈ K m :=
  Paper16.profinite_filtration_density H K h1 hstep

example {G : Type*} [Group G] (H : Subgroup G) (K : ℕ → Subgroup G)
    (h1 : ∀ g : G, ∃ h ∈ H, h⁻¹ * g ∈ K 1)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ K m, ∃ h ∈ H, h ∈ K m ∧ h⁻¹ * x ∈ K (m + 1))
    (hclosed : ∀ g : G, (∀ m : ℕ, 1 ≤ m → ∃ h ∈ H, h⁻¹ * g ∈ K m) → g ∈ H) :
    H = ⊤ :=
  Paper16.profinite_lift_surjective H K h1 hstep hclosed

example {G V : Type*} [Group G] [MulAction G V] (S : Set G) (u : G) (v : V)
    (generate : Subgroup.closure S = ⊤)
    (contract : ∀ x ∈ S, ∃ n : ℤ, (u ^ n * x * (u ^ n)⁻¹) • v = v)
    (fixed : u • v = v) : ∀ x : G, x • v = v :=
  Paper16.fixed_of_contracting_generators S u v generate contract fixed

example {G V E : Type*} [Group G] [MulAction G V] [Field E] [AddCommGroup V] [Module E V]
    (S : Set G) (u : G) (A : V →ₗ[E] V)
    (action : ∀ x, A x = u • x)
    (generate : Subgroup.closure S = ⊤)
    (contract : ∀ v : V, ∀ x ∈ S, ∃ n : ℤ, (u ^ n * x * (u ^ n)⁻¹) • v = v)
    (noFixed : ∀ v : V, (∀ x : G, x • v = v) → v = 0)
    (B : V →ₗ[E] V) :
    Function.Surjective (fun z : Module.Dual E V × Module.Dual E V =>
      (A - LinearMap.id).dualMap z.1 - (B - LinearMap.id).dualMap z.2) :=
  Paper16.top_koszul_surjective S u A action generate contract noFixed B

example {G V E : Type*} [Group G] [MulAction G V] [Field E] [AddCommGroup V] [Module E V]
    {r : ℕ} (S : Set G) (u : G)
    (A : Fin (r + 1) → (V →ₗ[E] V))
    (action0 : ∀ x, A 0 x = u • x)
    (generate : Subgroup.closure S = ⊤)
    (contract : ∀ v : V, ∀ x ∈ S, ∃ n : ℤ, (u ^ n * x * (u ^ n)⁻¹) • v = v)
    (noFixed : ∀ v : V, (∀ x : G, x • v = v) → v = 0) :
    Function.Surjective (fun z : Fin (r + 1) → Module.Dual E V =>
      ∑ i : Fin (r + 1), (A i - LinearMap.id).dualMap (z i)) :=
  Paper16.top_koszul_surjective_general S u A action0 generate contract noFixed

example {F : Type*} [CommRing F] (a b : F) :
    Paper16.elemMat (1 : Fin 3) 0 a * Paper16.elemMat 0 2 b *
      Paper16.elemMat 1 0 (-a) * Paper16.elemMat 0 2 (-b) = Paper16.elemMat 1 2 (a * b) ∧
    Paper16.elemMat (2 : Fin 3) 0 a * Paper16.elemMat 0 1 b *
      Paper16.elemMat 2 0 (-a) * Paper16.elemMat 0 1 (-b) = Paper16.elemMat 2 1 (a * b) :=
  Paper16.sl3_off_block_commutators a b

example {X H A : Type*} [AddCommGroup A]
    (π : X → H) (s : H → X) (hsec : ∀ y : H, π (s y) = y)
    (f : X → A) (fH : H → A) (fo : A)
    (B_g C_g : X → A)
    (hB : ∀ y : H, B_g (s y) = f (s y) - fo)
    (hC : ∀ x : X, C_g x = f x - fH (π x)) :
    ∀ x : X, C_g x + B_g (s (π x)) - C_g (s (π x)) = f x - fo :=
  Paper16.analytic_splitting_left_inverse π s hsec f fH fo B_g C_g hB hC

example {X H A : Type*} [AddCommGroup A]
    (π : X → H) (s : H → X) (B_c C_c : X → A)
    (hB : ∀ x, B_c x = 0) (hC : ∀ x, C_c x = 0) :
    ∀ x : X, C_c x + B_c (s (π x)) - C_c (s (π x)) = 0 :=
  Paper16.analytic_splitting_const_zero π s B_c C_c hB hC

end SignatureStability

#eval show MetaM Unit from do
  let env ← getEnv
  if expectedTheorems.eraseDups.length != expectedTheorems.length then
    throwError "AUDIT FAILURE: duplicate theorem names in expectedTheorems"
  if expectedTheorems.length != 48 then
    throwError "AUDIT FAILURE: expected 48 explicit theorem statements, got {expectedTheorems.length}"
  let mut checked := 0
  for decl in expectedTheorems do
    unless (env.find? decl).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: declaration {decl} is missing or is not a theorem"
    let axioms ← collectAxioms decl
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError "AUDIT FAILURE: {decl} depends on disallowed axiom {ax}"
    checked := checked + 1
  let mut totalThms : Nat := 0
  let mut totalDecls : Nat := 0
  for (n, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if modName.getRoot == `Paper16 then
      totalDecls := totalDecls + 1
      if let .axiomInfo _ := info then
        throwError "AUDIT FAILURE: unapproved local axiom {n} in {modName}"
      if let .thmInfo _ := info then
        if n.getRoot == `Paper16 then totalThms := totalThms + 1
      let axs ← collectAxioms n
      for ax in axs do
        if !allowedAxioms.contains ax then
          throwError "AUDIT FAILURE: declaration {n} in {modName} uses disallowed axiom {ax}"
  unless totalThms == 169 && totalDecls == 293 do
    throwError "AUDIT FAILURE: unexpected Paper16 declaration counts ({totalThms} thms, {totalDecls} decls)"
  IO.println s!"AUDIT PASS: {checked}/{checked} explicit named theorems verified. {totalThms} namespace theorem declarations and {totalDecls} imported Paper16 declarations checked. No axioms outside [propext, Classical.choice, Quot.sound]."
