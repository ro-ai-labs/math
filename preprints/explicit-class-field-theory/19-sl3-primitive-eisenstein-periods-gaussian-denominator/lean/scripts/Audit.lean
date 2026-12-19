import Lean
import Paper19

open Lean

/-- Strict axiom, inventory, public-definition pinning, and 100% typed signature-stability
    audit across all declarations in `Paper19`.
    Run via `scripts/run_audit.sh` (which executes both `lake build` and
    `lake env lean scripts/Audit.lean` under `set -euo pipefail`, and prints the definitive
    `AUDIT PASS` banner ONLY after both Lean processes exit with status 0). -/
def expectedTheorems : List Name := [
  -- CharactersAndBernoulli (18)
  `Paper19.chi11_three,
  `Paper19.chi11_odd,
  `Paper19.chi11_mul,
  `Paper19.chi13_two,
  `Paper19.chi13_three,
  `Paper19.chi13_odd,
  `Paper19.chi13_mul,
  `Paper19.bernoulli3_chi11_exact,
  `Paper19.bernoulli3_chi13_exact,
  `Paper19.bernoulli3_chi13_pole_identity,
  `Paper19.gaussian_prime_of_norm_prime,
  `Paper19.varpi13_norm,
  `Paper19.varpi13_prime,
  `Paper19.varpi13Conj_prime,
  `Paper19.varpi13_mul_conj,
  `Paper19.chi13_cube_equiv_one_mod_varpi13,
  `Paper19.chi13_cube_sum_div_conj,
  `Paper19.c2_smoothing_factorization,
  -- DivisorHeckeAndTrace (8)
  `Paper19.hecke_zero_divisor_identity,
  `Paper19.hecke_line_divisor_identity,
  `Paper19.trace_thirteen_lines_identity,
  `Paper19.stabilized_eisenstein_eigen_and_trace_zero,
  `Paper19.eigenline_ratio_from_nonvanishing_period,
  `Paper19.level11_cusp_ratio,
  `Paper19.level13_cusp_ratio_identity,
  `Paper19.level13_bernoulli_to_cusp_period_identity,
  -- BernoulliDistributionAndPeriod (12)
  `Paper19.B3Real_hasDerivAt,
  `Paper19.B2Real_hasDerivAt,
  `Paper19.B1Real_hasDerivAt,
  `Paper19.B3Poly_symm,
  `Paper19.B3Poly_endpoints,
  `Paper19.B2Poly_endpoints,
  `Paper19.B1Poly_jump,
  `Paper19.bernoulli1_distribution,
  `Paper19.bernoulli2_distribution,
  `Paper19.bernoulli3_distribution,
  `Paper19.unipotent_cusp_period_factor,
  `Paper19.kappa_chi11_cusp_period,
  -- LatticeSaturationAndContent (6)
  `Paper19.ker_saturated_of_torsionFree,
  `Paper19.quotient_torsionFree_of_range_eq_ker,
  `Paper19.piTwo_norm,
  `Paper19.piTwo_pow_seven,
  `Paper19.norm_eight_plus_eight_i,
  `Paper19.eight_plus_eight_i_assoc_piTwo_pow7
]

def expectedPublicDefs : List Name := [
  `Paper19.chi11,
  `Paper19.chi13,
  `Paper19.varpi13,
  `Paper19.varpi13Conj,
  `Paper19.ActiveT9,
  `Paper19.heckeImage,
  `Paper19.inZeroT3,
  `Paper19.inLineT3,
  `Paper19.inLineActiveT9,
  `Paper19.inPullbackNZActiveT9,
  `Paper19.heckeZeroMult,
  `Paper19.heckeLineMult,
  `Paper19.pp2Lines,
  `Paper19.B1Poly,
  `Paper19.B2Poly,
  `Paper19.B3Poly,
  `Paper19.B1Real,
  `Paper19.B2Real,
  `Paper19.B3Real,
  `Paper19.piTwo
]

def allowedAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

section SignatureStability

local notation "ℤ[i]" => GaussianInt

-- === Public Mathematical Definition Pinning (20/20) ===

example (a : ZMod 11) :
    Paper19.chi11 a =
      (match a.val with
      | 1 | 3 | 4 | 5 | 9 => 1
      | 2 | 6 | 7 | 8 | 10 => -1
      | _ => 0) := rfl

example (a : ZMod 13) :
    Paper19.chi13 a =
      (match a.val with
      | 1 | 3 | 9 => ⟨1, 0⟩
      | 2 | 5 | 6 => ⟨0, 1⟩
      | 4 | 10 | 12 => ⟨-1, 0⟩
      | 7 | 8 | 11 => ⟨0, -1⟩
      | _ => 0) := rfl

example : Paper19.varpi13 = (⟨2, -3⟩ : ℤ[i]) := rfl
example : Paper19.varpi13Conj = (⟨2, 3⟩ : ℤ[i]) := rfl
example : Paper19.ActiveT9 = (ZMod 9 × ZMod 3 × ZMod 3) := rfl

example (a b : ZMod 3) (p : Paper19.ActiveT9) :
    Paper19.heckeImage a b p =
      (⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩,
       ⟨(3 + p.2.1.val - (a.val * (p.1.val % 3)) % 3) % 3, Nat.mod_lt _ (by decide)⟩,
       ⟨(3 + p.2.2.val - (b.val * (p.1.val % 3)) % 3) % 3, Nat.mod_lt _ (by decide)⟩) := rfl

example (q : ZMod 3 × ZMod 3 × ZMod 3) :
    Paper19.inZeroT3 q = (q.1 = 0 && q.2.1 = 0 && q.2.2 = 0) := rfl

example (q : ZMod 3 × ZMod 3 × ZMod 3) :
    Paper19.inLineT3 q = (q.2.1 = 0 && q.2.2 = 0) := rfl

example (p : Paper19.ActiveT9) :
    Paper19.inLineActiveT9 p =
      (if p.1.val % 3 == 0 && p.2.1 == 0 && p.2.2 == 0 then 1 else 0) := rfl

example (p : Paper19.ActiveT9) :
    Paper19.inPullbackNZActiveT9 p = (if p.1.val % 3 != 0 then 1 else 0) := rfl

example (p : Paper19.ActiveT9) :
    Paper19.heckeZeroMult p =
      ∑ a : ZMod 3, ∑ b : ZMod 3, if Paper19.inZeroT3 (Paper19.heckeImage a b p) then 1 else 0 := rfl

example (p : Paper19.ActiveT9) :
    Paper19.heckeLineMult p =
      ∑ a : ZMod 3, ∑ b : ZMod 3, if Paper19.inLineT3 (Paper19.heckeImage a b p) then 1 else 0 := rfl

example (i : Fin 13) :
    Paper19.pp2Lines i =
      let v : ZMod 3 × ZMod 3 × ZMod 3 :=
        match i.val with
        | 0 => (1, 0, 0)
        | 1 => (0, 1, 0) | 2 => (1, 1, 0) | 3 => (2, 1, 0)
        | 4 => (0, 0, 1) | 5 => (1, 0, 1) | 6 => (2, 0, 1)
        | 7 => (0, 1, 1) | 8 => (1, 1, 1) | 9 => (2, 1, 1)
        | 10 => (0, 2, 1) | 11 => (1, 2, 1) | _ => (2, 2, 1)
      [ (0, 0, 0), v, (2 * v.1, 2 * v.2.1, 2 * v.2.2) ] := rfl

example (x : ℚ) : Paper19.B1Poly x = x - 1 / 2 := rfl
example (x : ℚ) : Paper19.B2Poly x = x ^ 2 - x + 1 / 6 := rfl
example (x : ℚ) : Paper19.B3Poly x = x ^ 3 - (3 / 2) * x ^ 2 + (1 / 2) * x := rfl
example (x : ℝ) : Paper19.B1Real x = x - 1 / 2 := rfl
example (x : ℝ) : Paper19.B2Real x = x ^ 2 - x + 1 / 6 := rfl
example (x : ℝ) : Paper19.B3Real x = x ^ 3 - (3 / 2) * x ^ 2 + (1 / 2) * x := rfl
example : Paper19.piTwo = (⟨1, 1⟩ : ℤ[i]) := rfl

-- === Typed Theorem Signature Stability Checks (44/44) ===

-- CharactersAndBernoulli (18)
example : Paper19.chi11 3 = 1 := Paper19.chi11_three
example (a : ZMod 11) : Paper19.chi11 (-a) = -Paper19.chi11 a := Paper19.chi11_odd a
example (a b : ZMod 11) : Paper19.chi11 (a * b) = Paper19.chi11 a * Paper19.chi11 b := Paper19.chi11_mul a b
example : Paper19.chi13 2 = ⟨0, 1⟩ := Paper19.chi13_two
example : Paper19.chi13 3 = 1 := Paper19.chi13_three
example (a : ZMod 13) : Paper19.chi13 (-a) = -Paper19.chi13 a := Paper19.chi13_odd a
example (a b : ZMod 13) : Paper19.chi13 (a * b) = Paper19.chi13 a * Paper19.chi13 b := Paper19.chi13_mul a b

example :
    (∑ a : Fin 11,
      (2 * (a.val : ℤ) ^ 3 * Paper19.chi11 a.val
      - 33 * (a.val : ℤ) ^ 2 * Paper19.chi11 a.val
      + 121 * (a.val : ℤ) * Paper19.chi11 a.val)) = 396 :=
  Paper19.bernoulli3_chi11_exact

example :
    (∑ a : Fin 13,
      ((2 * (a.val : ℤ) ^ 3 - 39 * (a.val : ℤ) ^ 2 + 169 * (a.val : ℤ) : ℤ) : ℤ[i]) *
        Paper19.chi13 a.val) = ⟨324, 720⟩ :=
  Paper19.bernoulli3_chi13_exact

example :
    (⟨162, 360⟩ : ℤ[i]) * Paper19.varpi13 = ((13 * 18 : ℤ) : ℤ[i]) * ⟨6, 1⟩ :=
  Paper19.bernoulli3_chi13_pole_identity

example (x : ℤ[i]) (hp : x.norm.natAbs.Prime) : Prime x :=
  Paper19.gaussian_prime_of_norm_prime x hp

example : Paper19.varpi13.norm = 13 := Paper19.varpi13_norm
example : Prime Paper19.varpi13 := Paper19.varpi13_prime
example : Prime Paper19.varpi13Conj := Paper19.varpi13Conj_prime
example : Paper19.varpi13 * Paper19.varpi13Conj = (13 : ℤ[i]) := Paper19.varpi13_mul_conj

example :
    ∀ a : Fin 13, a.val ≠ 0 →
      Paper19.varpi13 ∣ (Paper19.chi13 a.val * ((a.val : ℤ) : ℤ[i]) ^ 3 - 1) :=
  Paper19.chi13_cube_equiv_one_mod_varpi13

example :
    Paper19.varpi13Conj ∣ (∑ a : Fin 13, Paper19.chi13 a.val * ((a.val : ℤ) : ℤ[i]) ^ 3) :=
  Paper19.chi13_cube_sum_div_conj

example :
    ((8 : ℤ[i]) - ⟨0, -1⟩) = Paper19.varpi13 * ⟨1, 2⟩ :=
  Paper19.c2_smoothing_factorization

-- DivisorHeckeAndTrace (8)
example : ∀ p : Paper19.ActiveT9, Paper19.heckeZeroMult p = 9 * Paper19.inLineActiveT9 p :=
  Paper19.hecke_zero_divisor_identity

example :
    ∀ p : Paper19.ActiveT9,
      Paper19.heckeLineMult p = 9 * Paper19.inLineActiveT9 p + Paper19.inPullbackNZActiveT9 p :=
  Paper19.hecke_line_divisor_identity

example :
    ∀ q : ZMod 3 × ZMod 3 × ZMod 3,
      (∑ i : Fin 13, if q ∈ Paper19.pp2Lines i then (1 : ℕ) else 0) =
        if q = (0, 0, 0) then 13 else 1 :=
  Paper19.trace_thirteen_lines_identity

example {H : Type*} [AddCommGroup H] [Module ℚ H]
    (U Tr : H →ₗ[ℚ] H) (E₀ E₁ : H)
    (hU0 : U E₀ = (9 : ℚ) • E₁)
    (hU1 : U E₁ = (10 : ℚ) • E₁ - E₀)
    (hTr : Tr E₁ = Tr E₀) :
    let κ := E₁ - E₀
    U κ = κ ∧ Tr κ = 0 :=
  Paper19.stabilized_eisenstein_eigen_and_trace_zero U Tr E₀ E₁ hU0 hU1 hTr

example {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (Z : H →ₗ[K] K) (κ φ : H) (c : K)
    (hprop : φ = c • κ) (hZκ : Z κ ≠ 0) :
    c = Z φ / Z κ :=
  Paper19.eigenline_ratio_from_nonvanishing_period Z κ φ c hprop hZκ

example : (-24 : ℚ) / (-48 : ℚ) = 1 / 2 := Paper19.level11_cusp_ratio

example : ((2 : ℤ[i]) * ⟨-144, -24⟩) = (-48 : ℤ[i]) * ⟨6, 1⟩ :=
  Paper19.level13_cusp_ratio_identity

example :
    (-8 : ℤ[i]) * ⟨162, 360⟩ * Paper19.varpi13 =
      ((3 * 13 : ℤ) : ℤ[i]) * ((2 : ℤ[i]) * ⟨-144, -24⟩) :=
  Paper19.level13_bernoulli_to_cusp_period_identity

-- BernoulliDistributionAndPeriod (12)
example (x : ℝ) : HasDerivAt Paper19.B3Real (3 * Paper19.B2Real x) x := Paper19.B3Real_hasDerivAt x
example (x : ℝ) : HasDerivAt Paper19.B2Real (2 * Paper19.B1Real x) x := Paper19.B2Real_hasDerivAt x
example (x : ℝ) : HasDerivAt Paper19.B1Real 1 x := Paper19.B1Real_hasDerivAt x
example (x : ℚ) : Paper19.B3Poly (1 - x) = -Paper19.B3Poly x := Paper19.B3Poly_symm x
example : Paper19.B3Poly 0 = 0 ∧ Paper19.B3Poly 1 = 0 := Paper19.B3Poly_endpoints
example : Paper19.B2Poly 0 = 1 / 6 ∧ Paper19.B2Poly 1 = 1 / 6 := Paper19.B2Poly_endpoints
example : Paper19.B1Poly 0 - Paper19.B1Poly 1 = -1 := Paper19.B1Poly_jump

example (m : ℕ) (hm : m ≠ 0) (x : ℚ) :
    (∑ j ∈ Finset.range m, Paper19.B1Poly ((x + j) / m)) = Paper19.B1Poly x :=
  Paper19.bernoulli1_distribution m hm x

example (m : ℕ) (hm : m ≠ 0) (x : ℚ) :
    (m : ℚ) * (∑ j ∈ Finset.range m, Paper19.B2Poly ((x + j) / m)) = Paper19.B2Poly x :=
  Paper19.bernoulli2_distribution m hm x

example (m : ℕ) (hm : m ≠ 0) (x : ℚ) :
    (m : ℚ) ^ 2 * (∑ j ∈ Finset.range m, Paper19.B3Poly ((x + j) / m)) = Paper19.B3Poly x :=
  Paper19.bernoulli3_distribution m hm x

example : (1 / 3 : ℚ) - 9 * (1 / 3 : ℚ) = -(8 / 3) := Paper19.unipotent_cusp_period_factor
example : -(8 / 3 : ℚ) * 18 = -48 := Paper19.kappa_chi11_cusp_period

-- LatticeSaturationAndContent (6)
example {N Q : Type*} [AddCommGroup N] [AddCommGroup Q] [Module.IsTorsionFree ℤ Q]
    (π : N →+ Q) {k : ℤ} (hk : k ≠ 0) {y : N} (hky : π (k • y) = 0) :
    π y = 0 :=
  Paper19.ker_saturated_of_torsionFree π hk hky

example {M N Q : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q] [Module.IsTorsionFree ℤ Q]
    (f : M →+ N) (π : N →+ Q)
    (hker : ∀ y : N, (∃ x : M, f x = y) ↔ π y = 0)
    {k : ℤ} (hk : k ≠ 0) {y : N} (hky : ∃ x : M, f x = k • y) :
    ∃ x : M, f x = y :=
  Paper19.quotient_torsionFree_of_range_eq_ker f π hker hk hky

example : Paper19.piTwo.norm = 2 := Paper19.piTwo_norm
example : Paper19.piTwo ^ 7 = ⟨8, -8⟩ := Paper19.piTwo_pow_seven
example : (⟨8, 8⟩ : ℤ[i]).norm = 128 := Paper19.norm_eight_plus_eight_i
example : (⟨0, 1⟩ : ℤ[i]) * Paper19.piTwo ^ 7 = ⟨8, 8⟩ := Paper19.eight_plus_eight_i_assoc_piTwo_pow7

end SignatureStability

def expectedCompilerAuxDefs : List Name := [
  `Paper19.chi11.match_1,
  `Paper19.chi13.match_1,
  `Paper19.pp2Lines.match_1
]

def expectedCompilerAuxThms : List Name := [
  `Paper19.B1Poly.eq_1
]

#eval show MetaM Unit from do
  let env ← getEnv
  if expectedTheorems.eraseDups.length != expectedTheorems.length then
    throwError "AUDIT FAILURE: duplicate theorem names in expectedTheorems"
  if expectedTheorems.length != 44 then
    throwError "AUDIT FAILURE: expected 44 explicit theorem statements, got {expectedTheorems.length}"
  if expectedPublicDefs.eraseDups.length != expectedPublicDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedPublicDefs"
  if expectedPublicDefs.length != 20 then
    throwError "AUDIT FAILURE: expected 20 public definitions, got {expectedPublicDefs.length}"
  if expectedCompilerAuxDefs.eraseDups.length != expectedCompilerAuxDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedCompilerAuxDefs"
  if expectedCompilerAuxDefs.length != 3 then
    throwError "AUDIT FAILURE: expected 3 compiler auxiliary definitions, got {expectedCompilerAuxDefs.length}"
  if expectedCompilerAuxThms.eraseDups.length != expectedCompilerAuxThms.length then
    throwError "AUDIT FAILURE: duplicate names in expectedCompilerAuxThms"
  if expectedCompilerAuxThms.length != 1 then
    throwError "AUDIT FAILURE: expected 1 compiler auxiliary theorem, got {expectedCompilerAuxThms.length}"
  let mut checked := 0
  for decl in expectedTheorems do
    unless (env.find? decl).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: declaration {decl} is missing or is not a theorem"
    let axioms ← collectAxioms decl
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError "AUDIT FAILURE: {decl} depends on disallowed axiom {ax}"
    checked := checked + 1
  for dname in expectedPublicDefs do
    unless (env.find? dname).any (fun c => c matches .defnInfo _) do
      throwError "AUDIT FAILURE: public definition {dname} is missing or is not a def"
  for aname in expectedCompilerAuxDefs do
    unless (env.find? aname).any (fun c => c matches .defnInfo _) do
      throwError "AUDIT FAILURE: expected compiler auxiliary {aname} is missing"
  for atname in expectedCompilerAuxThms do
    unless (env.find? atname).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: expected compiler auxiliary theorem {atname} is missing"
  let mut totalThms : Nat := 0
  let mut totalDecls : Nat := 0
  let mut unpinnedDefs : List Name := []
  let mut unlistedPublicThms : List Name := []
  for (n, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if modName.getRoot == `Paper19 then
      totalDecls := totalDecls + 1
      if let .axiomInfo _ := info then
        throwError "AUDIT FAILURE: unapproved local axiom {n} in {modName}"
      if let .thmInfo _ := info then
        if n.getRoot == `Paper19 then
          totalThms := totalThms + 1
          if !isPrivateName n && !n.isInternal && !expectedTheorems.contains n && !expectedCompilerAuxThms.contains n then
            unlistedPublicThms := n :: unlistedPublicThms
      if let .defnInfo _ := info then
        if n.getRoot == `Paper19 && !isPrivateName n && !env.isProjectionFn n &&
           !n.isInternal && !expectedPublicDefs.contains n && !expectedCompilerAuxDefs.contains n then
          unpinnedDefs := n :: unpinnedDefs
      let axs ← collectAxioms n
      for ax in axs do
        if !allowedAxioms.contains ax then
          throwError "AUDIT FAILURE: declaration {n} in {modName} uses disallowed axiom {ax}"
  if !unpinnedDefs.isEmpty then
    throwError "AUDIT FAILURE: unpinned public definitions in Paper19: {unpinnedDefs}"
  if !unlistedPublicThms.isEmpty then
    throwError "AUDIT FAILURE: unlisted public theorems in Paper19: {unlistedPublicThms}"
  if totalThms != 58 then
    throwError "AUDIT FAILURE: expected 58 namespace theorems in Paper19, got {totalThms} (totalDecls={totalDecls})"
  if totalDecls != 95 then
    throwError "AUDIT FAILURE: expected 95 imported Paper19 declarations, got {totalDecls}"
  IO.println s!"AUDIT INVENTORY OK: {checked}/{checked} explicit named theorems, {expectedPublicDefs.length}/{expectedPublicDefs.length} pinned public definitions, {expectedCompilerAuxDefs.length}/{expectedCompilerAuxDefs.length} enumerated compiler auxiliaries ({totalThms} namespace theorems, {totalDecls} imported Paper19 declarations; axioms subset of [propext, Classical.choice, Quot.sound])."
