import Mathlib.Tactic
import Paper14.ExactCertificates

/-!
# Kernel-Checked Degree-162 Unconditional Certificate (mod 9397) and `D = -23, 𝔮₅₉`

Purely kernel-checked (`decide`, zero `native_decide`, zero `sorry`) verification of:
1. Unconditional degree-162 certificate for `A₃ ∈ H₃` (`D = -31, 𝔮 = (11, θ - 9)`, `R = 81`):
   - `9397` is prime;
   - `θ ∈ {1596, 2898, 4903}` are the three roots of `θ³ + θ - 1 ≡ 0 (mod 9397)` with
     corresponding square roots `d` of `-2 - θ` in `𝔽₉₃₉₇`;
   - `100` has exact multiplicative order `81` modulo `9397`;
   - Decompressing `(T₂₇, b₂₇) mod 9397` directly from the compact `27 × 6` integer table
     and evaluating `A₃ = ((T₂₇ + b₂₇ d)/2)²` at all `162` embeddings modulo `9397` yields
     **162 pairwise distinct residues**, proving unconditionally that `[ℚ(A₃) : ℚ] = 162`,
     i.e., `ℚ(A₃) = H₃`!
2. Exact base anti-unit certificate for the companion inert-at-3 conductor `𝔮₅₉ = (59, β - 4)`
   on `D = -23` (`β³ - β - 1 = 0`), where `χ((3)) = +1` so `log₃ v ∈ ℚ₂₇`!
-/

namespace Paper14

/-- Companion inert-at-3 example on `D = -23` (`β³ - β - 1 = 0`, `𝔮₅₉ = (59, β - 4)`):
    `T = β - 2`, `δ = T² - 4 = β² - 4β`, `N(δ) = -59`, and `(3/59) = +1` (`3` splits in `H/K`). -/
theorem d23_q59_split3_base_unit :
    let m := cubicMul (-1) (-1) 0
    cubicSub (m ⟨-2, 1, 0⟩ ⟨-2, 1, 0⟩) ⟨0, -4, 1⟩ = ⟨4, 0, 0⟩ ∧
    cubicNorm (-1) (-1) 0 ⟨0, -4, 1⟩ = -59 ∧
    (4 ^ 3 - 4 - 1 : ℤ) % 59 = 0 ∧
    (3 ^ 29 : ℕ) % 59 = 1 := by
  decide

/-! ### Unconditional Degree-162 Certificate Modulo `p = 9397` -/

def p9397 : Nat := 9397

def modP (z : ℤ) : Nat := (z % (p9397 : ℤ)).toNat

/-- Simple exact exponentiation `a^e mod 9397` by recursion on `e` (for small exponents `e ≤ 81`). -/
def powSmallP (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (a * powSmallP a n) % p9397

/-- Compact `27 × 6` balanced coefficient table for `(T₂₇, b₂₇)` (preconditioned by `U`). -/
def deg162BalancedRows : List (List ℤ) := [
  [-1898304, 399650, -1525596, -2557718, 4278754, -1002694],
  [481802, 2929158, -2010264, 87138, 1247718, -1860358],
  [-1140528, 111285, -460384, -342770, 1660163, -484689],
  [-442462, 1087226, -302897, 167931, 369739, -792019],
  [1266206, -1339743, 2550308, 1896740, -1828091, -663163],
  [-780934, -3062568, 2552925, 267753, -1224767, 1391917],
  [1174969, -230611, 2322142, 923897, -1747064, 732825],
  [741813, -977292, -2275205, 597038, -611840, 380585],
  [599459, 939217, -2941176, -1445717, 2263722, -42171],
  [1011001, 2244315, -2138951, -288352, 499871, 186070],
  [-553664, -87007, -1754852, -1596174, 1543925, 957913],
  [1006677, -22096, 2048062, -730807, -21493, 193470],
  [-101443, -1591685, 1162948, 359821, -1530430, 778929],
  [-1517277, -843407, 2642763, 1366040, -2623163, 409706],
  [-424313, 629727, 2061156, 1603387, -2369820, -767731],
  [-973933, -515446, -1985467, -382500, 412030, -56965],
  [1432919, 1204390, -1655879, -1127348, 1122152, -757287],
  [823396, -563058, -1366282, -2147774, 2672554, -84388],
  [279041, 814235, -2380480, -681737, 532190, 324051],
  [1694075, -12904, 340721, -123774, -202732, -411865],
  [-591175, -1379281, 124500, 1305583, -2022910, 1382799],
  [656143, 251345, 1312156, 1395927, -3198302, 1442493],
  [1570438, -3592043, 2140571, 734625, -1764802, 1164920],
  [1919973, -2678956, -906707, -866818, 1154990, 706849],
  [2558790, 853864, -1967797, -667409, 714575, -330437],
  [816702, -1527568, -2099874, -1092124, 2606270, 71034],
  [1488599, 1235217, -2248997, -68770, 212409, -540876]]

/-- Compression exponents `h` for the inverse unit product in `ℤ[w]/(g₂₇)`
    (distinct from the 26 least-squares preconditioning exponents `e` used during reconstruction). -/
def deg162UnitExps : List ℤ := [
  -27, -23, 0, -25, -16, -1, -21, -15, 10,
  -17, -18, 2, -23, -21, 9, -24, -17, 0,
  -27, -18, 5, -24, -19, 2, -25, -26]

/-- Evaluate `A₃ = ((T₂₇ + b₂₇ d)/2)² mod 9397` directly at all 162 embeddings using the exact
    balanced decompression formula (working pointwise in `𝔽₉₃₉₇`!). -/
def all162ResiduesMod9397 : List Nat :=
  let zeta := 100
  let inv2 := 4699  -- 2 * 4699 = 9398 ≡ 1 (mod 9397)
  -- Precompute zeta^r mod 9397 for r = 0..80
  let zPows := (List.range 81).map (powSmallP zeta)
  let cAt (r : Nat) : Nat := (zPows.getD (r % 81) 0 + zPows.getD ((81 - r % 81) % 81) 0) % p9397
  -- Evaluate the inverse compression unit product pointwise in `𝔽₉₃₉₇` using Fermat's
  -- little theorem (`a^9395 ≡ a⁻¹ mod 9397` via binary exponentiation, `9395 = 0b10010010110011`).
  let invP (a : Nat) : Nat :=
    -- 9395 = 8192 + 1024 + 128 + 32 + 16 + 2 + 1 = 0b10010010110011
    let a1 := a % p9397
    let a2 := (a1 * a1) % p9397
    let a4 := (a2 * a2) % p9397
    let a8 := (a4 * a4) % p9397
    let a16 := (a8 * a8) % p9397
    let a32 := (a16 * a16) % p9397
    let a64 := (a32 * a32) % p9397
    let a128 := (a64 * a64) % p9397
    let a256 := (a128 * a128) % p9397
    let a512 := (a256 * a256) % p9397
    let a1024 := (a512 * a512) % p9397
    let a2048 := (a1024 * a1024) % p9397
    let a4096 := (a2048 * a2048) % p9397
    let a8192 := (a4096 * a4096) % p9397
    ((((((a8192 * a1024 % p9397) * a128 % p9397) * a32 % p9397) * a16 % p9397) * a2 % p9397) * a1) % p9397
  let thPairs : List (Nat × List Nat) := [(1596, [1267, 8130]), (2898, [4177, 5220]), (4903, [2297, 7100])]
  let rowsMod : List (List Nat) := deg162BalancedRows.map (fun r => r.map modP)
  -- For each j in 0..26 (embedding sigma^j):
  (List.range 27).flatMap fun j =>
    let p2j := (2 ^ j) % 81
    -- Compute invU_j = prod_{k=0}^{25} (cAt (p2j * 2^{k-1}))^{-E[k]} mod 9397
    -- Note: 2^{-1} = 41 mod 81!
    let invU := (deg162UnitExps.zip (List.range 26)).foldl (fun acc (h, k) =>
      let idx := if k == 0 then (p2j * 41) % 81 else (p2j * ((2 ^ (k - 1)) % 81)) % 81
      let z := cAt idx
      let base := if h > 0 then invP z else z
      let fac := powSmallP base h.natAbs
      (acc * fac) % p9397) 1
    -- Compute the 6 unscaled coordinates sum_{k=0}^{26} row[k][c] * c_k(w_j) mod 9397 (with c_0 = 1!)
    let cVals := 1 :: (List.range 26).map fun km1 => cAt ((km1 + 1) * p2j)
    let coords6 := (List.range 6).map fun col =>
      let raw := (rowsMod.zip cVals).foldl (fun acc (r, cv) =>
        (acc + r.getD col 0 * cv) % p9397) 0
      (raw * invU) % p9397
    let t0 := coords6.getD 0 0
    let t1 := coords6.getD 1 0
    let t2 := coords6.getD 2 0
    let b0 := coords6.getD 3 0
    let b1 := coords6.getD 4 0
    let b2 := coords6.getD 5 0
    thPairs.flatMap fun (th, ds) =>
      let th2 := (th * th) % p9397
      let Tv := (t0 + t1 * th + t2 * th2) % p9397
      let bv := (b0 + b1 * th + b2 * th2) % p9397
      ds.map fun d =>
        let V := ((Tv + bv * d) * inv2) % p9397
        (V * V) % p9397

/-- Purely structural insertion sort on `List Nat` (kernel-reducible with zero well-founded fix). -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def insSort : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (insSort xs)

theorem insertNat_perm (x : Nat) : ∀ l : List Nat, List.Perm (insertNat x l) (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertNat
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (insertNat_perm x ys)).trans (List.Perm.swap x y ys)

theorem insSort_perm : ∀ l : List Nat, List.Perm (insSort l) l
  | [] => List.Perm.refl _
  | x :: xs => (insertNat_perm x (insSort xs)).trans (List.Perm.cons x (insSort_perm xs))

/-- Fast linear-time strict-ascending predicate on `List Nat`. -/
def isStrictAsc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictAsc (b :: rest)

/-- Any strictly ascending list of naturals is `Pairwise (· < ·)`, hence `Nodup`. -/
theorem pairwise_lt_of_isStrictAsc : ∀ l : List Nat, isStrictAsc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictAsc (b :: rest) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    cases List.mem_cons.mp hx with
    | inl hxb => exact hxb ▸ h.1
    | inr hxrest =>
      have hbx : b < x := (List.pairwise_cons.mp ih).1 x hxrest
      exact Nat.lt_trans h.1 hbx

theorem nodup_of_sorted_strictAsc (l : List Nat)
    (h : isStrictAsc (insSort l) = true) : l.Nodup := by
  have hpw : (insSort l).Pairwise (· < ·) := pairwise_lt_of_isStrictAsc _ h
  have hnd : (insSort l).Nodup := hpw.imp (fun hlt => Nat.ne_of_lt hlt)
  exact (insSort_perm l).nodup_iff.mp hnd

set_option maxRecDepth 8192 in
/-- Finite residue certificate mod `9397` for Theorem 3.3(3):
    1. `9397` is prime;
    2. `100` has exact multiplicative order `81` in `(ℤ/9397ℤ)×`;
    3. `1596, 2898, 4903` are roots of `θ³ + θ - 1 ≡ 0 (mod 9397)` and `1267, 4177, 2297`
       satisfy `d² ≡ -2 - θ (mod 9397)` (the complementary roots are verified in
       `d31_complementary_roots`);
    4. `all162ResiduesMod9397` has length `162` and `Nodup`. -/
theorem d31_deg162_unconditional_certificate_mod9397 :
    Nat.Prime 9397 ∧
    powSmallP 100 81 = 1 ∧
    powSmallP 100 27 ≠ 1 ∧
    (1596 ^ 3 + 1596 - 1) % 9397 = 0 ∧
    (2898 ^ 3 + 2898 - 1) % 9397 = 0 ∧
    (4903 ^ 3 + 4903 - 1) % 9397 = 0 ∧
    (1267 ^ 2 + 1596 + 2) % 9397 = 0 ∧
    (4177 ^ 2 + 2898 + 2) % 9397 = 0 ∧
    (2297 ^ 2 + 4903 + 2) % 9397 = 0 ∧
    all162ResiduesMod9397.length = 162 ∧
    all162ResiduesMod9397.Nodup := by
  refine ⟨by norm_num, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_⟩
  exact nodup_of_sorted_strictAsc all162ResiduesMod9397 (by decide)

/-- Check the complementary square root in each pair, `2 * 4699 ≡ 1 (mod 9397)`,
    and the exact dimensions (`27 × 6` and `26`) of the compressed degree-162 table. -/
theorem d31_complementary_roots :
    (2 * 4699 : ℕ) % 9397 = 1 ∧
    (8130 ^ 2 + 1596 + 2 : ℕ) % 9397 = 0 ∧
    (5220 ^ 2 + 2898 + 2 : ℕ) % 9397 = 0 ∧
    (7100 ^ 2 + 4903 + 2 : ℕ) % 9397 = 0 ∧
    deg162BalancedRows.length = 27 ∧
    (deg162BalancedRows.all fun row => row.length == 6) = true ∧
    deg162UnitExps.length = 26 := by
  decide

end Paper14
