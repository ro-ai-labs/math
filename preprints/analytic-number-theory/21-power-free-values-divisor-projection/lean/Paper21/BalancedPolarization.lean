/-!
# Paper 21: Balanced Polarization and Reciprocal Projection — Universal Algebraic Core

Zero-dependency Lean 4.36.0 formalization of the universal combinatorial,
geometric-degree, and convexity inequalities underlying Paper 21:

1. Exact Chu–Vandermonde identities for proper finite, proper ruled, and ambient
   multidegree sums on `V_{d,k}` for ALL `h >= 1`, `d >= 2`.
2. Reciprocal spanning lower bounds `R_{d,h} >= C_h` and
   `R_{d,h} >= (d - h) * (2^h - 1 - h)` for ALL `1 <= h <= d`.
3. Curve balanced-degree bound `2 + d * (k - 1) >= 4 * k - 1` for ALL `d >= 5, k >= 2`.
4. Homogenized `T_0`-filtration tangent-line identity and positivity:
   `h * p^(h+1) + q^(h+1) - (h+1) * p^h * q = (p - q)^2 * sum_{j<h} (j+1) * p^j * q^(h-1-j) >= 0`
   for ALL `h : Nat` and ALL `p, q : Int` with `p >= 0, q >= 0`.
5. Central binomial lower bound `324 * h * C(2h - 1, h)^2 >= 25 * 16^h`
   (i.e. `C_h >= 4^h / (3.6 * sqrt(h))`) for ALL `h >= 9`.
6. Exact prime-size cancellation `a * k + (d - k * a) * 1 = d` at balanced polarization `(k, 1)`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry` and zero `native_decide`.
-/

namespace Paper21

/-- Binomial coefficient defined by Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Finite integer sum `∑_{i=0}^{n-1} f i`. -/
def sumRangeInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRangeInt f n + f n

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have hlt : n < k := Nat.lt_of_succ_lt_succ h
    have hlt1 : n < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
    simp [choose_succ_succ, choose_eq_zero_of_lt hlt, choose_eq_zero_of_lt hlt1]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [choose_succ_succ, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one_right : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    simp [choose_succ_succ, choose_zero_right, choose_one_right n]
    omega

theorem choose_symm : ∀ (n k : Nat), k ≤ n → choose n (n - k) = choose n k
  | 0, 0, _ => rfl
  | n + 1, 0, _ => by
    simp [choose_self, choose_zero_right]
  | n + 1, k + 1, h => by
    by_cases hk : k = n
    · subst hk
      simp [choose_self, choose_zero_right]
    · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ h) hk
      have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      have hsub1 : (n - (k + 1)) + 1 = n - k := by omega
      rw [hsub, choose_succ_succ, hsub1]
      rw [choose_symm n (k + 1) (by omega), choose_symm n k (by omega)]
      rw [choose_succ_succ]
      omega

theorem sumRange_congr {f g : Nat → Nat} :
    ∀ n : Nat, (∀ i, i < n → f i = g i) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))),
        h n (Nat.lt_succ_self n)]

theorem sumRange_le {f g : Nat → Nat} :
    ∀ n : Nat, (∀ i, i < n → f i ≤ g i) → sumRange f n ≤ sumRange g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    simp only [sumRange]
    exact Nat.add_le_add
      (sumRange_le n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (h n (Nat.lt_succ_self n))

theorem sumRange_add (f g : Nat → Nat) :
    ∀ n : Nat, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumRange, sumRange_add f g n]
    omega

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ n : Nat, sumRange (fun i => c * f i) n = c * sumRange f n
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, sumRange_mul_left c f n, Nat.mul_add]

theorem sumRange_shift (f : Nat → Nat) :
    ∀ n : Nat, sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n
  | 0 => by simp [sumRange]
  | n + 1 => by
    have ih := sumRange_shift f n
    change sumRange f (n + 1) + f (n + 1) = f 0 + (sumRange (fun i => f (i + 1)) n + f (n + 1))
    rw [ih]
    omega

theorem sumRange_zero : ∀ n : Nat, sumRange (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp [sumRange, sumRange_zero n]

/-- Standard binomial sum `∑_{i=0}^{n} C(n, i) = 2^n`. -/
theorem sum_choose_eq_pow_two : ∀ n : Nat, sumRange (fun i => choose n i) (n + 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [sumRange_shift]
    have h0 : choose (n + 1) 0 = 1 := choose_zero_right (n + 1)
    rw [h0]
    have hstep : sumRange (fun i => choose (n + 1) (i + 1)) (n + 1) =
        sumRange (fun i => choose n i) (n + 1) + sumRange (fun i => choose n (i + 1)) (n + 1) := by
      rw [← sumRange_add]
      exact sumRange_congr (n + 1) (fun i _ => choose_succ_succ n i)
    rw [hstep, sum_choose_eq_pow_two n]
    have htail : 1 + sumRange (fun i => choose n (i + 1)) (n + 1) = 2 ^ n := by
      have h1 : sumRange (fun i => choose n (i + 1)) (n + 1) =
          sumRange (fun i => choose n (i + 1)) n + choose n (n + 1) := rfl
      rw [h1, choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.add_zero]
      have h2 := sumRange_shift (fun i => choose n i) n
      rw [choose_zero_right] at h2
      rw [← h2, sum_choose_eq_pow_two n]
    rw [Nat.pow_succ]
    omega

/-- Chu–Vandermonde identity: `∑_{i=0}^{r} C(m, i) * C(n, r - i) = C(m + n, r)`. -/
theorem vandermonde_general :
    ∀ (m n r : Nat), sumRange (fun i => choose m i * choose n (r - i)) (r + 1) = choose (m + n) r
  | 0, n, r => by
    rw [sumRange_shift, choose_zero_right, Nat.one_mul, Nat.sub_zero, Nat.zero_add]
    have hz : sumRange (fun i => choose 0 (i + 1) * choose n (r - (i + 1))) r = 0 := by
      have hc : sumRange (fun i => choose 0 (i + 1) * choose n (r - (i + 1))) r =
          sumRange (fun _ => 0) r :=
        sumRange_congr r (fun i _ => by simp [choose_zero_succ])
      rw [hc, sumRange_zero]
    rw [hz, Nat.add_zero]
  | m + 1, n, 0 => by
    simp [sumRange, choose_zero_right]
  | m + 1, n, r + 1 => by
    rw [sumRange_shift, choose_zero_right, Nat.one_mul, Nat.sub_zero]
    have hsplit :
        sumRange (fun i => choose (m + 1) (i + 1) * choose n (r + 1 - (i + 1))) (r + 1) =
        sumRange (fun i => choose m i * choose n (r - i)) (r + 1) +
        sumRange (fun i => choose m (i + 1) * choose n (r - i)) (r + 1) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro i _
      have hsub : r + 1 - (i + 1) = r - i := by omega
      rw [hsub, choose_succ_succ, Nat.add_mul]
    rw [hsplit, vandermonde_general m n r]
    have hsecond :
        choose n (r + 1) + sumRange (fun i => choose m (i + 1) * choose n (r - i)) (r + 1) =
        choose (m + n) (r + 1) := by
      have hrec := vandermonde_general m n (r + 1)
      rw [sumRange_shift, choose_zero_right, Nat.one_mul, Nat.sub_zero] at hrec
      have hcongr :
          sumRange (fun i => choose m (i + 1) * choose n (r - i)) (r + 1) =
          sumRange (fun i => choose m (i + 1) * choose n (r + 1 - (i + 1))) (r + 1) := by
        apply sumRange_congr
        intro i _
        have hsub : r + 1 - (i + 1) = r - i := by omega
        rw [hsub]
      rw [hcongr, hrec]
    have hadd : m + 1 + n = (m + n) + 1 := by omega
    rw [hadd, choose_succ_succ]
    omega

/-- Proper finite-projection Vandermonde identity: `∑_{i=1}^{h} C(h, i) * C(h - 1, i - 1) = C(2h - 1, h)`. -/
theorem vandermonde_finite (h : Nat) (hh : 1 ≤ h) :
    sumRange (fun j => choose h (j + 1) * choose (h - 1) j) h = choose (2 * h - 1) h := by
  have h1 : sumRange (fun j => choose h (j + 1) * choose (h - 1) j) h =
      sumRange (fun j => choose h (j + 1) * choose (h - 1) (h - 1 - j)) h := by
    apply sumRange_congr
    intro j hj
    rw [choose_symm (h - 1) j (by omega)]
  have h2 : sumRange (fun i => choose h i * choose (h - 1) (h - i)) (h + 1) =
      choose (h + (h - 1)) h := vandermonde_general h (h - 1) h
  rw [sumRange_shift, choose_zero_right, Nat.one_mul, Nat.sub_zero,
      choose_eq_zero_of_lt (by omega : h - 1 < h), Nat.zero_add] at h2
  have h3 : sumRange (fun j => choose h (j + 1) * choose (h - 1) (h - 1 - j)) h =
      sumRange (fun i => choose h (i + 1) * choose (h - 1) (h - (i + 1))) h := by
    apply sumRange_congr
    intro i _
    have hs : h - 1 - i = h - (i + 1) := by omega
    rw [hs]
  have h4 : h + (h - 1) = 2 * h - 1 := by omega
  rw [h1, h3, h2, h4]

/-- Proper ruled-projection Vandermonde identity: `∑_{i=0}^{h-1} C(h, i) * C(h - 1, i) = C(2h - 1, h)`. -/
theorem vandermonde_ruled (h : Nat) (hh : 1 ≤ h) :
    sumRange (fun i => choose h i * choose (h - 1) i) h = choose (2 * h - 1) h := by
  have h1 : sumRange (fun i => choose h i * choose (h - 1) i) h =
      sumRange (fun i => choose h i * choose (h - 1) (h - 1 - i)) h := by
    apply sumRange_congr
    intro i hi
    rw [choose_symm (h - 1) i (by omega)]
  have h2 := vandermonde_general h (h - 1) (h - 1)
  have hlen : (h - 1) + 1 = h := by omega
  rw [hlen] at h2
  have h3 : choose (h + (h - 1)) (h - 1) = choose (2 * h - 1) h := by
    have ha : h + (h - 1) = 2 * h - 1 := by omega
    have hb : 2 * h - 1 - h = h - 1 := by omega
    rw [ha, ← hb, choose_symm (2 * h - 1) h (by omega)]
  rw [h1, h2, h3]

/-- Ambient `V_{d,k}` Vandermonde identity: `∑_{i=1}^{d-1} C(d, i) * C(d - 2, i - 1) = C(2d - 2, d - 1)`. -/
theorem vandermonde_ambient (d : Nat) (hd : 2 ≤ d) :
    sumRange (fun j => choose d (j + 1) * choose (d - 2) j) (d - 1) = choose (2 * d - 2) (d - 1) := by
  have h1 : sumRange (fun j => choose d (j + 1) * choose (d - 2) j) (d - 1) =
      sumRange (fun j => choose d (j + 1) * choose (d - 2) (d - 2 - j)) (d - 1) := by
    apply sumRange_congr
    intro j hj
    rw [choose_symm (d - 2) j (by omega)]
  have h2 := vandermonde_general d (d - 2) (d - 1)
  rw [sumRange_shift, choose_zero_right, Nat.one_mul, Nat.sub_zero,
      choose_eq_zero_of_lt (by omega : d - 2 < d - 1), Nat.zero_add] at h2
  have h3 : sumRange (fun j => choose d (j + 1) * choose (d - 2) (d - 2 - j)) (d - 1) =
      sumRange (fun i => choose d (i + 1) * choose (d - 2) (d - 1 - (i + 1))) (d - 1) := by
    apply sumRange_congr
    intro i _
    have hs : d - 2 - i = d - 1 - (i + 1) := by omega
    rw [hs]
  have h4 : d + (d - 2) = 2 * d - 2 := by omega
  rw [h1, h3, h2, h4]

/-- Reciprocal spanning degree sum `R_{d,h}` from Section 2. -/
def ruledSum (d h : Nat) : Nat :=
  h + sumRange (fun j => choose h (j + 2) * max (choose (h - 1) (j + 1)) (d - 2 - j)) (h - 1)

/-- Universal lower bound `R_{d,h} >= C(2h - 1, h)` for all `h >= 1`. -/
theorem ruled_sum_ge_central (d h : Nat) (hh : 1 ≤ h) :
    choose (2 * h - 1) h ≤ ruledSum d h := by
  rw [← vandermonde_finite h hh]
  have hsh : sumRange (fun j => choose h (j + 1) * choose (h - 1) j) h =
      h + sumRange (fun j => choose h (j + 2) * choose (h - 1) (j + 1)) (h - 1) := by
    have hs := sumRange_shift (fun j => choose h (j + 1) * choose (h - 1) j) (h - 1)
    have heq : (h - 1) + 1 = h := by omega
    rw [heq, choose_one_right, choose_zero_right, Nat.mul_one] at hs
    exact hs
  rw [hsh]
  unfold ruledSum
  apply Nat.add_le_add_left
  apply sumRange_le
  intro j _
  exact Nat.mul_le_mul_left _ (Nat.le_max_left _ _)

/-- Universal linear-in-`d` lower bound `R_{d,h} >= (d - h) * (2^h - 1 - h)` for all `1 <= h <= d`. -/
theorem ruled_sum_ge_linear (d h : Nat) (hh : 1 ≤ h) (hle : h ≤ d) :
    (d - h) * (2 ^ h - 1 - h) ≤ ruledSum d h := by
  have hpow : sumRange (fun j => choose h (j + 2)) (h - 1) = 2 ^ h - 1 - h := by
    have hs := sum_choose_eq_pow_two h
    have hs1 := sumRange_shift (fun i => choose h i) h
    rw [hs, choose_zero_right] at hs1
    have hs2 := sumRange_shift (fun i => choose h (i + 1)) (h - 1)
    have heq : (h - 1) + 1 = h := by omega
    rw [heq, choose_one_right] at hs2
    have hc : sumRange (fun i => choose h (i + 1 + 1)) (h - 1) =
        sumRange (fun j => choose h (j + 2)) (h - 1) :=
      sumRange_congr _ (fun _ _ => rfl)
    rw [hc] at hs2
    rw [hs2] at hs1
    omega
  have h1 : (d - h) * (2 ^ h - 1 - h) =
      sumRange (fun j => choose h (j + 2) * (d - h)) (h - 1) := by
    rw [← hpow, ← sumRange_mul_left]
    apply sumRange_congr
    intro j _
    exact Nat.mul_comm _ _
  rw [h1]
  unfold ruledSum
  apply Nat.le_trans _ (Nat.le_add_left _ h)
  apply sumRange_le
  intro j hj
  have hdh : d - h ≤ d - 2 - j := by omega
  exact Nat.mul_le_mul_left _ (Nat.le_trans hdh (Nat.le_max_right _ _))

/-- Curve balanced-degree inequality: `ceil(1 + d(k - 1)/2) >= 2k` for all `d >= 5, k >= 2`. -/
theorem curve_balanced_degree (d k : Nat) (hd : 5 ≤ d) (hk : 2 ≤ k) :
    4 * k - 1 ≤ 2 + d * (k - 1) := by
  have h1 : 5 * (k - 1) ≤ d * (k - 1) := Nat.mul_le_mul_right (k - 1) hd
  omega

/-- Quartic curve balanced-degree identity: `1 + 4(k - 1)/2 = 2k - 1` for all `k >= 2`. -/
theorem curve_balanced_degree_quartic (k : Nat) (hk : 2 ≤ k) :
    2 * (2 * k - 1) = 2 + 4 * (k - 1) := by
  omega

/-- Exact homogenized `T_0`-filtration tangent-line polynomial identity over `Int`. -/
theorem tangent_line_identity (p q : Int) :
    ∀ h : Nat,
      (h : Int) * p ^ (h + 1) + q ^ (h + 1) - ((h : Int) + 1) * p ^ h * q =
      (p - q) * (p - q) * sumRangeInt (fun j => ((j : Int) + 1) * p ^ j * q ^ (h - 1 - j)) h
  | 0 => by simp [sumRangeInt, Int.pow_one]
  | h + 1 => by
    -- All but the last summand of the new sum acquire a factor q.
    have shift (n : Nat) (hn : n ≤ h) :
        sumRangeInt (fun j => ((j : Int) + 1) * p ^ j * q ^ (h - j)) n =
        q * sumRangeInt (fun j => ((j : Int) + 1) * p ^ j * q ^ (h - 1 - j)) n := by
      induction n with
      | zero => simp [sumRangeInt]
      | succ i ih =>
        simp only [sumRangeInt, ih (Nat.le_of_succ_le hn), Int.mul_add]
        rw [show h - i = h - 1 - i + 1 by omega, Int.pow_succ]
        ac_rfl
    rw [Nat.add_sub_cancel, sumRangeInt, shift h (Nat.le_refl h),
        Nat.sub_self, Int.pow_zero, Int.mul_one, Int.mul_add,
        Int.mul_left_comm _ q, ← tangent_line_identity p q h]
    rw [Int.pow_succ p (h+1), Int.pow_succ p h, Int.pow_succ q (h+1),
        Int.natCast_add, Int.natCast_one]
    grind only

private theorem int_pow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n :=
  fun _ => Int.pow_nonneg ha

private theorem sumRangeInt_nonneg {f : Nat → Int} :
    ∀ n : Nat, (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumRangeInt f n
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    simp only [sumRangeInt]
    exact Int.add_nonneg
      (sumRangeInt_nonneg n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (h n (Nat.lt_succ_self n))

/-- The homogenized `T_0` tangent-line bound on the nonnegative quadrant. -/
theorem tangent_line_T0_nonneg (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : Nat) :
    ((h : Int) + 1) * p ^ h * q ≤ (h : Int) * p ^ (h + 1) + q ^ (h + 1) := by
  apply Int.sub_nonneg.mp
  rw [tangent_line_identity]
  apply Int.mul_nonneg
  · simpa only [Int.pow_succ (p - q) 1, Int.pow_one] using Int.sq_nonneg (p - q)
  · apply sumRangeInt_nonneg
    intro j _
    exact Int.mul_nonneg
      (Int.mul_nonneg (by omega) (int_pow_nonneg hp j))
      (int_pow_nonneg hq (h - 1 - j))

/-- Key absorption identity `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem succ_mul_choose_eq : ∀ (n k : Nat),
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose_zero_succ, choose_succ_succ]
  | n + 1, 0 => by simp [choose_one_right, choose_zero_right]
  | n + 1, k + 1 => by
    rw [choose_succ_succ (n + 1) (k + 1), Nat.mul_add]
    have h1 := succ_mul_choose_eq n k
    have h2 := succ_mul_choose_eq n (k + 1)
    have hstep1 : (k + 1 + 1) * choose (n + 1) (k + 1) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hstep1, h1, h2, choose_succ_succ n k]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega

/-- Exact central binomial recurrence `(h + 1) * C(2h + 1, h + 1) = 2 * (2h + 1) * C(2h - 1, h)` for `h >= 1`. -/
theorem central_binom_step (h : Nat) (hh : 1 ≤ h) :
    (h + 1) * choose (2 * h + 1) (h + 1) = 2 * (2 * h + 1) * choose (2 * h - 1) h := by
  have h1 := succ_mul_choose_eq (2 * h) h
  have h2 : choose (2 * h) h = 2 * choose (2 * h - 1) h := by
    have hpas := choose_succ_succ (2 * h - 1) (h - 1)
    have heq1 : (2 * h - 1) + 1 = 2 * h := by omega
    have heq2 : (h - 1) + 1 = h := by omega
    rw [heq1, heq2] at hpas
    have hsym : choose (2 * h - 1) (h - 1) = choose (2 * h - 1) h := by
      have hs : 2 * h - 1 - h = h - 1 := by omega
      rw [← hs, choose_symm (2 * h - 1) h (by omega)]
    rw [hpas, hsym]
    omega
  rw [h1, h2]
  ac_rfl

/-- Base case `h = 9`: `324 * 9 * C(17, 9)^2 >= 25 * 16^9`. -/
theorem central_binom_base9 :
    324 * 9 * choose 17 9 * choose 17 9 ≥ 25 * 16 ^ 9 := by
  decide

/-- Universal central binomial lower bound: `324 * h * C(2h - 1, h)^2 >= 25 * 16^h` for ALL `h >= 9`. -/
theorem central_binom_lower : ∀ h : Nat, 9 ≤ h →
    324 * h * choose (2 * h - 1) h * choose (2 * h - 1) h ≥ 25 * 16 ^ h
  | 0, hh => absurd hh (by omega)
  | 1, hh => absurd hh (by omega)
  | 2, hh => absurd hh (by omega)
  | 3, hh => absurd hh (by omega)
  | 4, hh => absurd hh (by omega)
  | 5, hh => absurd hh (by omega)
  | 6, hh => absurd hh (by omega)
  | 7, hh => absurd hh (by omega)
  | 8, hh => absurd hh (by omega)
  | 9, _ => central_binom_base9
  | h + 1, hh => by
    by_cases h9 : h < 9
    · have : h + 1 = 9 := by omega
      rw [this]
      exact central_binom_base9
    · have hge9 : 9 ≤ h := by omega
      have hh1 : 1 ≤ h := by omega
      have ih := central_binom_lower h hge9
      have hstep := central_binom_step h hh1
      have hidx : 2 * (h + 1) - 1 = 2 * h + 1 := by omega
      rw [hidx]
      have hpos : 0 < h * (h + 1) := Nat.mul_pos (by omega) (by omega)
      apply Nat.le_of_mul_le_mul_left _ hpos
      have hlhs :
          h * (h + 1) * (324 * (h + 1) * choose (2 * h + 1) (h + 1) * choose (2 * h + 1) (h + 1)) =
          (4 * (2 * h + 1) * (2 * h + 1)) * (324 * h * choose (2 * h - 1) h * choose (2 * h - 1) h) := by
        have e1 :
            h * (h + 1) * (324 * (h + 1) * choose (2 * h + 1) (h + 1) * choose (2 * h + 1) (h + 1)) =
            324 * h * ((h + 1) * choose (2 * h + 1) (h + 1)) * ((h + 1) * choose (2 * h + 1) (h + 1)) := by
          ac_rfl
        rw [e1, hstep]
        have e3 :
            324 * h * (2 * (2 * h + 1) * choose (2 * h - 1) h) * (2 * (2 * h + 1) * choose (2 * h - 1) h) =
            (2 * 2 * (2 * h + 1) * (2 * h + 1)) * (324 * h * choose (2 * h - 1) h * choose (2 * h - 1) h) := by
          ac_rfl
        rw [e3]
      have hcoeff : 16 * (h * (h + 1)) ≤ 4 * (2 * h + 1) * (2 * h + 1) := by
        have h4 : 4 * (2 * h + 1) = 8 * h + 4 := by omega
        have e1 : 4 * (2 * h + 1) * (2 * h + 1) = 16 * (h * h) + 16 * h + 4 := by
          calc
            4 * (2 * h + 1) * (2 * h + 1)
                = (8 * h + 4) * (2 * h + 1) := by rw [h4]
            _   = (8 * h) * (2 * h) + 8 * h + 4 * (2 * h) + 4 := by
                    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
                    omega
            _   = 16 * (h * h) + 16 * h + 4 := by
                    have hmul : (8 * h) * (2 * h) = 16 * (h * h) := by ac_rfl
                    omega
        have e2 : 16 * (h * (h + 1)) = 16 * (h * h) + 16 * h := by
          simp only [Nat.mul_add, Nat.mul_one]
        omega
      have hrhs :
          h * (h + 1) * (25 * 16 ^ (h + 1)) =
          (16 * (h * (h + 1))) * (25 * 16 ^ h) := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hlhs, hrhs]
      exact Nat.le_trans
        (Nat.mul_le_mul_right _ hcoeff)
        (Nat.mul_le_mul_left _ ih)

/-- Exact prime-size cancellation at balanced polarization `(k, 1)`. -/
theorem balanced_height_cancellation (a d k : Int) :
    a * k + (d - k * a) * 1 = d := by
  have hc : a * k = k * a := Int.mul_comm a k
  omega

end Paper21
