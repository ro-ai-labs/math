/-
  Paper19.DivisorHeckeAndTrace

  Exact finite divisor-preimage identities for the `U_3''` Hecke correspondence (`9` cosets
  `A_{a,b} = [[3, 0, 0], [-3a, 1, 0], [-3b, 0, 1]]`) and `Tr_3''` trace operator (`13` lines
  of `ℙ²(𝔽₃)`), together with the abstract 2D Hecke/trace eigenline theorem (`U κ = κ`,
  `Tr κ = 0`) and 1D proportionality law yielding the Paper 19 eigenline ratios `1/2` and
  `(2 - 3i)/2` from the exact cusp periods.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic
import Paper19.CharactersAndBernoulli

namespace Paper19

local notation "ℤ[i]" => GaussianInt

/-- Active support `T₉^act := ℤ/9ℤ × ℤ/3ℤ × ℤ/3ℤ` representing points `(x/9, y'/3, z'/3) ∈ T[9]`
    satisfying the `3`-integrality congruence `y, z ∈ 3ℤ`. Every point outside `T₉^act` has
    zero multiplicity under both `[A_{a,b}]^*` (`y, z ∉ 3ℤ`) and `[3]^*(D_1 - D_0)` (`3y, 3z ≠ 0`). -/
abbrev ActiveT9 := ZMod 9 × ZMod 3 × ZMod 3

/-- Reduction `A_{a,b}(x/9, y'/3, z'/3) mod 1` in `(1/3)ℤ³/ℤ³ ≅ (ℤ/3ℤ)³`. -/
def heckeImage (a b : ZMod 3) (p : ActiveT9) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(3 + p.2.1.val - (a.val * (p.1.val % 3)) % 3) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(3 + p.2.2.val - (b.val * (p.1.val % 3)) % 3) % 3, Nat.mod_lt _ (by decide)⟩)

/-- Indicator of `[0] ⊂ T[3]`. -/
def inZeroT3 (q : ZMod 3 × ZMod 3 × ZMod 3) : Bool :=
  q.1 = 0 && q.2.1 = 0 && q.2.2 = 0

/-- Indicator of the distinguished `3`-torsion line `L = ⟨(1/3, 0, 0)⟩ ⊂ T[3]`. -/
def inLineT3 (q : ZMod 3 × ZMod 3 × ZMod 3) : Bool :=
  q.2.1 = 0 && q.2.2 = 0

/-- Indicator of `L ⊂ T[9]` (`x ∈ 3(ℤ/9ℤ)`, `y' = z' = 0`). -/
def inLineActiveT9 (p : ActiveT9) : ℕ :=
  if p.1.val % 3 == 0 && p.2.1 == 0 && p.2.2 == 0 then 1 else 0

/-- Indicator of `[3]^*(L \ {0})` on `ActiveT9` (`3 ∤ x`). -/
def inPullbackNZActiveT9 (p : ActiveT9) : ℕ :=
  if p.1.val % 3 != 0 then 1 else 0

/-- Number of Hecke cosets `(a, b) ∈ (ℤ/3ℤ)²` mapping `p ∈ ActiveT9` into `[0]`. -/
def heckeZeroMult (p : ActiveT9) : ℕ :=
  ∑ a : ZMod 3, ∑ b : ZMod 3, if inZeroT3 (heckeImage a b p) then 1 else 0

/-- Number of Hecke cosets `(a, b) ∈ (ℤ/3ℤ)²` mapping `p ∈ ActiveT9` into `L`. -/
def heckeLineMult (p : ActiveT9) : ℕ :=
  ∑ a : ZMod 3, ∑ b : ZMod 3, if inLineT3 (heckeImage a b p) then 1 else 0

/-- Divisor identity for `U E_0 = 9 E_1`: `∑_{a,b} A_{a,b}^*[0] = 9 [L]` on all `81` points of `ActiveT9`. -/
theorem hecke_zero_divisor_identity :
    ∀ p : ActiveT9, heckeZeroMult p = 9 * inLineActiveT9 p := by
  decide

/-- Divisor identity for `U E_1 = 10 E_1 - E_0`:
    `∑_{a,b} A_{a,b}^*[L] = 9 [L] + [3]^*([L] - [0])` on all `81` points of `ActiveT9`. -/
theorem hecke_line_divisor_identity :
    ∀ p : ActiveT9, heckeLineMult p = 9 * inLineActiveT9 p + inPullbackNZActiveT9 p := by
  decide

/-- The `13` lines in `ℙ²(𝔽₃)` given by explicit nonzero representatives `L_0, ..., L_{12}`. -/
def pp2Lines (i : Fin 13) : List (ZMod 3 × ZMod 3 × ZMod 3) :=
  let v : ZMod 3 × ZMod 3 × ZMod 3 :=
    match i.val with
    | 0 => (1, 0, 0)
    | 1 => (0, 1, 0) | 2 => (1, 1, 0) | 3 => (2, 1, 0)
    | 4 => (0, 0, 1) | 5 => (1, 0, 1) | 6 => (2, 0, 1)
    | 7 => (0, 1, 1) | 8 => (1, 1, 1) | 9 => (2, 1, 1)
    | 10 => (0, 2, 1) | 11 => (1, 2, 1) | _ => (2, 2, 1)
  [ (0, 0, 0), v, (2 * v.1, 2 * v.2.1, 2 * v.2.2) ]

/-- Trace line covering identity: across all `27` points `q ∈ 𝔽₃³`, the `13` projective lines
    cover `(0, 0, 0)` with multiplicity `13` and every nonzero vector with multiplicity `1`,
    giving `∑_{L ∈ ℙ²(𝔽₃)} [L] = 12 [0] + ∑_{q ∈ 𝔽₃³} [q]`. -/
theorem trace_thirteen_lines_identity :
    ∀ q : ZMod 3 × ZMod 3 × ZMod 3,
      (∑ i : Fin 13, if q ∈ pp2Lines i then (1 : ℕ) else 0) =
        if q = (0, 0, 0) then 13 else 1 := by
  decide

/-- **Abstract Hecke & Trace Eigenline Construction:**
    Given ambient `E₀, E₁` in a `ℚ`-module with `U E₀ = 9 E₁`, `U E₁ = 10 E₁ - E₀`,
    and `Tr E₁ = Tr E₀`, their difference `κ := E₁ - E₀` is a trace-zero `U = 1` eigenclass. -/
theorem stabilized_eisenstein_eigen_and_trace_zero
    {H : Type*} [AddCommGroup H] [Module ℚ H]
    (U Tr : H →ₗ[ℚ] H) (E₀ E₁ : H)
    (hU0 : U E₀ = (9 : ℚ) • E₁)
    (hU1 : U E₁ = (10 : ℚ) • E₁ - E₀)
    (hTr : Tr E₁ = Tr E₀) :
    let κ := E₁ - E₀
    U κ = κ ∧ Tr κ = 0 := by
  intro κ
  refine ⟨?_, ?_⟩
  · dsimp [κ]
    rw [map_sub, hU1, hU0]
    module
  · dsimp [κ]
    rw [map_sub, hTr, sub_self]

/-- **One-Dimensional Eigenline Proportionality:**
    If `φ` is proportional to a nonzero element `κ` (`φ = c • κ`) and a linear functional `Z`
    satisfies `Z κ ≠ 0`, then the proportionality scalar is uniquely determined as `c = Z φ / Z κ`. -/
theorem eigenline_ratio_from_nonvanishing_period
    {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (Z : H →ₗ[K] K) (κ φ : H) (c : K)
    (hprop : φ = c • κ) (hZκ : Z κ ≠ 0) :
    c = Z φ / Z κ := by
  have hZ : Z φ = c * Z κ := by
    rw [hprop, map_smul, smul_eq_mul]
  rw [hZ, mul_div_cancel_right₀ c hZκ]

/-- Exact Level-11 period ratio: `-24 / (-48) = 1/2`. -/
theorem level11_cusp_ratio : (-24 : ℚ) / (-48 : ℚ) = 1 / 2 := by norm_num

/-- Exact Level-13 cleared-denominator period ratio identity:
    with `Φ_{13}^prim` having cusp period `-144 - 24i` and `κ_χ` having cusp period
    `-8/3 * B_{3,χ_4} = -48 * (6 + i) / (2 - 3i)`, `Φ_{13}^prim = ((2 - 3i)/2) * κ_χ`
    corresponds to `2 * (-144 - 24i) = -48 * (6 + i) * 1` together with
    `(-8) * (162 + 360i) * (2 - 3i) = (3 * 13) * (2 * (-144 - 24i))`. -/
theorem level13_cusp_ratio_identity :
    ((2 : ℤ[i]) * ⟨-144, -24⟩) = (-48 : ℤ[i]) * ⟨6, 1⟩ := by
  decide

/-- Direct cleared-denominator identity linking `B_{3, χ_4} = (162 + 360i)/13` to the
    exact Level-13 cusp period `-144 - 24i`. -/
theorem level13_bernoulli_to_cusp_period_identity :
    (-8 : ℤ[i]) * ⟨162, 360⟩ * varpi13 =
      ((3 * 13 : ℤ) : ℤ[i]) * ((2 : ℤ[i]) * ⟨-144, -24⟩) := by
  decide

end Paper19
