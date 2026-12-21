import Paper3
import Lean.Util.CollectAxioms

/-! Audit the theorem statements at the public interface and the axiom
dependencies of every declaration in all Paper 03 proof modules, including
the elliptic-function modules shared with Paper 20. -/

open Paper3 in
example (L : PeriodPair) (P Q : Matrix.SpecialLinearGroup (Fin 2) (endRing L))
    (x y : ℂ ⧸ L.lattice) :
    shifted (P*Q) (x,y) = shifted P (x,y) +
      shifted Q (P 0 0 • x + P 1 0 • y, P 0 1 • x + P 1 1 • y) :=
  shifted_cocycle P Q (x,y)

open Paper3 in
example (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    Z L (proj L z) = Paper20.cmZeta L z + G L*z -
      (Real.pi : ℂ)/(|L.ω₁.re*L.ω₂.im - L.ω₁.im*L.ω₂.re| : ℝ) * star z := by
  rw [Z_proj,completed L z hz,area_coordinates]

open Paper3 in
example (L : PeriodPair) (m : endRing L) (hm : m ≠ 0) :
    (∑ t ∈ fib L m 0, wpStar L t) = ((m:ℂ)*star (m:ℂ) - (m:ℂ)^2) * G L :=
  sum_kernel_wp L m hm

open Paper3 in
example (L : PeriodPair) (n : Ideal (endRing L)) (a c : endRing L)
    (T : Fin 3 → Torus L) (U : Torus L) (r : Fin 3 → ℂ)
    (ht : ∀ j, (2 : endRing L) • T j = 0) (hu : ∀ t ∈ n, t • U = 0)
    (P Q : principal (Ideal.span {(2 : endRing L)} ⊓ n)) :
    weighted a c T U r (P*Q).val = weighted a c T U r P.val + weighted a c T U r Q.val :=
  weighted_character n a c T U r ht hu P Q

open Paper3 in
example :
    let τ := (1 + (Real.sqrt 7:ℂ)*Complex.I)/2
    ∃ L : PeriodPair, L.ω₂ = τ*L.ω₁ ∧ L.g₂ = 140 ∧ L.g₃ = -392 ∧ G L = 1 :=
  seven_model

open Paper3 Filter in
open scoped Topology in
example (L : PeriodPair) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (j : Fin 3) (t : ℂ)
    (hp : proj L t = T j) :
    residue T U j ≠ 0 ∧ Tendsto (fun z : ℂ => (z-t) * (logDerivative U (proj L z))⁻¹)
      (𝓝[≠] t) (𝓝 (residue T U j)) :=
  residue_spec ht U hu j t hp

open Paper3 in
example (L : PeriodPair) (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hp : Admissible P U) :
    weighted (P 0 0) (P 1 0) T U (residue T U) P =
      ratioSum (P 0 0) (P 1 0) U / (P 1 0 : ℂ) :=
  weighted_ratio P T U ht hu hp

open Paper3 in
open scoped Classical in
example (L : PeriodPair) (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator (P 1 0) U) :
    weighted (P 0 0) (P 1 0) T U (residue T U) P =
      ratioSum (P 0 0) (P 1 0) U / (P 1 0 : ℂ) + (P 1 1 : ℂ) / (P 1 0 : ℂ) *
        (if P 0 0 • U = U ∨ P 0 0 • U = -U then 0 else if P 0 0 • U = 0 then 3 else 1) :=
  weighted_ratio_general P T U ht hu hc

open Paper3 in
example (L : PeriodPair) (P Q : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator (P 1 0) U)
    (ha : Q 0 0 = P 0 0) (hc' : Q 1 0 = P 1 0) :
    weighted (P 0 0) (P 1 0) T U (residue T U) Q =
      weighted (P 0 0) (P 1 0) T U (residue T U) P ↔
      Q = P ∨ P 0 0 • U = U ∨ P 0 0 • U = -U :=
  weighted_completion_eq_iff P Q T U ht hu hc ha hc'

open Paper3 in
example (L : PeriodPair) (T : Fin 3 → Torus L) (U : Torus L) (c : endRing L)
    (S : Finset (Torus L)) (P : Torus L → SL L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator c U)
    (hs : ∀ z, z ∈ S ↔ ∃ a : endRing L, a • U = z)
    (hp : ∀ z ∈ S, P z 1 0 = c ∧ P z 0 0 • U = z) (F : ℂ → ℂ) :
    ∑ z ∈ S, F (shearChange (P z) T U) =
      2 * F 0 + ((S.card:ℂ)-3) * F 1 + F 3 :=
  shear_distribution ht hu hc hs hp F

open Paper3 in
example (L : PeriodPair) (U : Torus L) (P : SL L) (n : Ideal (endRing L))
    (hu : U+U ≠ 0) (hn : ∀ t ∈ n, t • U = 0) (hn' : n ≠ ⊥)
    (hc : GoodDenominator (P 1 0) U) :
    let K := fun M : SL L => ratioSum (M 0 0) (M 1 0) U / (M 1 0 : ℂ)
    let D := fun Q : principal (level n) => K (Q.val * P) - K P
    (∀ A B : principal (level n), D (A*B) = D A + D B) ↔
      P 0 0 • U = U ∨ P 0 0 • U = -U :=
  ratio_character_iff P hu hn hn' hc

open Paper3 in
example (L : PeriodPair) (P Q : Torus L) (hp : P+P ≠ 0) (hq : Q+Q ≠ 0)
    (hp4 : (P+P)+(P+P) = 0) (hq4 : (Q+Q)+(Q+Q) = 0) (hne : P+P ≠ Q+Q) :
    fourthSign P Q ^ 2 = -1 ∧
    4 * Z L P * Z L Q = fourthSign P Q * (wpStar L P - wpStar L Q) +
      (wpStar L (P+Q) - wpStar L (P-Q))/2 ∧
    fourthSign Q P = -fourthSign P Q ∧ fourthSign P (P+Q) = fourthSign P Q := by
  obtain ⟨hj,hm,_⟩ := fourth_mixed P Q hp hq hp4 hq4 hne
  exact ⟨hj,hm,fourth_sign_changes P Q hp hq hp4 hq4 hne⟩

open Paper3 in
example (L : PeriodPair) (τ : endRing L) (ht : (τ:ℂ)^2 = (τ:ℂ)-2)
    (hs : L.ω₂ = (τ:ℂ)*L.ω₁) (h₂ : L.g₂ = 140) (h₃ : L.g₃ = -392) (n : ℕ) :
    Z L (sevenU L) * Z L (sevenV L) = (20 + 2*(τ:ℂ))/8 ∧
    ((∀ (j : Fin 3) (P Q : Torus L), P ∈ fib L (2*τ) 0 → Q ∈ fib L (2*τ) 0 →
      let c := (n : ℂ) * residue (sevenT L) (sevenU L) j
      inSeven τ (c * G L) ∧ inSeven τ (c * wpStar L P) ∧ inSeven τ (c * F₂ L P) ∧
        inSeven τ (c * (Z L P * Z L Q))) ↔ 224 ∣ n) := by
  have hg := seven_G L τ ht hs h₂ h₃
  exact ⟨(seven_products L τ ht hs hg).2.2.1,seven_denominator_iff τ ht hs hg n⟩

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `Paper3.UniversalSczech, `Paper3.CMAddition, `Paper3.CMAdditionAnalytic,
    `Paper3.CMCompletion, `Paper3.CMDuplication, `Paper3.CMFiber, `Paper3.CMGerm,
    `Paper3.CMIndex, `Paper3.CMSurjective, `Paper3.CMZetaSeries,
    `Paper3.TorusBasic, `Paper3.TorusKernel, `Paper3.Torus, `Paper3.Distribution,
    `Paper3.Legendre, `Paper3.FTrace, `Paper3.Functions, `Paper3.AnalyticKernel,
    `Paper3.Kernel, `Paper3.Triple, `Paper3.Symbol, `Paper3.Regular,
    `Paper3.Triangular, `Paper3.Shifted, `Paper3.Characters,
    `Paper3.RatioDefs, `Paper3.RatioAnalytic, `Paper3.RatioAnalyticResidue,
    `Paper3.Interpolation, `Paper3.HalfPeriods, `Paper3.Endpoint,
    `Paper3.Admissible, `Paper3.RatioSum, `Paper3.RatioIdentity,
    `Paper3.Completions, `Paper3.Lifts, `Paper3.ShearDistribution,
    `Paper3.ColumnLevel, `Paper3.RatioDifference, `Paper3.TestMatrices,
    `Paper3.RatioCharacter, `Paper3.Seven, `Paper3.SevenPeriods,
    `Paper3.FourthDivision, `Paper3.FourthShift, `Paper3.FourthRectangle,
    `Paper3.FourthAlgebra, `Paper3.FourthMixed, `Paper3.SevenPoints,
    `Paper3.SevenSupport, `Paper3.SevenAbscissae, `Paper3.SevenDenominators,
    `Paper3.SevenValues, `Paper3.SevenClearing]
  for n in targets do
    unless env.header.moduleNames.contains n do throwError "Missing proof module {n}"
  let mut theorems : Nat := 0
  -- Lean can generate the same equation lemma in two separate modules.
  -- Audit every occurrence and count each kernel name only once.
  let mut seen : Std.HashSet Name := {}
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless modName.getRoot == `Paper3 do continue
    unless modName == `Paper3 || targets.contains modName do throwError "Unlisted proof module {modName}"
    for info in env.header.moduleData[i]!.constants do
      if info.isAxiom then throwError "Project axiom {info.name} declared in {modName}"
      let unexpected := (← collectAxioms info.name).filter fun ax => !allowed.contains ax
      unless unexpected.isEmpty do
        throwError "{info.name} in {modName} depends on nonstandard axioms: {unexpected}"
      if seen.contains info.name then continue
      seen := seen.insert info.name
      if info.isTheorem then theorems := theorems + 1
  if theorems == 0 then throwError "No theorems found in Paper 03"
  logInfo m!"[OK] Paper 03: audited {theorems} theorem declarations ({seen.size} distinct declarations) across {targets.size} proof modules: 0 nonstandard axioms, 0 sorryAx."
