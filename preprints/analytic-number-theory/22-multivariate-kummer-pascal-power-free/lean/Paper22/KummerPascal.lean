/-!
# Paper 22: Multivariate Kummer–Schubert–Pascal Power-Free Values — Algebraic Core

Zero-dependency Lean 4.36.0 formalization of the universal algebraic, intersection-theoretic,
and combinatorial inequalities underlying Theorems A, 3, 4, and 5 of Paper 22:

1. `vandermonde_general` and `kummer_pascal_step`: Chu–Vandermonde and Pascal identities.
2. `blowup_two_term_ideal` and `blowup_two_term_quot`: exact Chow-ring blowup relation
   `(H + E)^(j + 1) ≡ H^(j + 1) + H^j * E (mod E * (H + E))` for all `j : Nat`.
3. `binomial_theorem_nat` and `kummer_dominant_binom_sum`: exact expansion of `(k + 1)^(m - r)`.
4. `general_position_pigeonhole` and `pigeonhole_ceil_ge_two`: universal compression
   `∑ f_i ≤ r - 1` and `k ≤ ∑ f_i * e_i` implies `∃ i, ⌈k/(r - 1)⌉ ≤ e_i`.
5. `projective_lattice_minima_lower` and `projective_lattice_endpoint_convexity`:
   congruence-lattice successive-minima lower bound and log-convex endpoint domination.
6. `binomial_entropy_nat`: zero-Stirling central binomial / multinomial entropy lower bound
   `N^N ≤ (N + 1) * choose N K * K^K * (N - K)^(N - K)` for all `K ≤ N`, `1 ≤ N`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry` and zero `native_decide`.
-/

namespace Paper22

/-- Binomial coefficient defined by Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Finite product `∏_{i=0}^{n-1} f i`. -/
def prodRange (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodRange f n * f n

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

theorem sumRange_mul_right (f : Nat → Nat) (c : Nat) :
    ∀ n : Nat, sumRange (fun i => f i * c) n = sumRange f n * c
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, sumRange_mul_right f c n, Nat.add_mul]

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

theorem sumRange_const (c : Nat) : ∀ n : Nat, sumRange (fun _ => c) n = n * c
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, sumRange_const c n]
    rw [Nat.add_mul, Nat.one_mul]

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

/-- Kummer–Pascal step used in the blowup induction of Theorem A(i). -/
theorem kummer_pascal_step (m r a : Nat) (hmr : r + 1 ≤ m) (ham : a + 2 ≤ m) :
    choose (m - r) (m - 1 - a) =
      choose (m - 1 - r) (m - 1 - a) + choose (m - 1 - r) (m - 2 - a) := by
  have h1 : m - r = (m - 1 - r) + 1 := by omega
  have h2 : m - 1 - a = (m - 2 - a) + 1 := by omega
  rw [h1, h2, choose_succ_succ]
  omega

/-- Exact blowup two-term ideal identity: `(H + E)^(j+1) - (H^(j+1) + H^j * E)` is in `(E*(H+E))`. -/
theorem blowup_two_term_ideal (H E : Int) :
    ∀ j : Nat, ∃ Q : Int, (H + E) ^ (j + 1) - (H ^ (j + 1) + H ^ j * E) = Q * (E * (H + E))
  | 0 => ⟨0, by simp [Int.pow_zero, Int.pow_one]⟩
  | j + 1 => by
    obtain ⟨Q, hQ⟩ := blowup_two_term_ideal H E j
    refine ⟨H ^ j + Q * (H + E), ?_⟩
    have hmul : (H + E) ^ (j + 1) = H ^ (j + 1) + H ^ j * E + Q * (E * (H + E)) := by omega
    calc (H + E) ^ (j + 1 + 1) - (H ^ (j + 1 + 1) + H ^ (j + 1) * E)
        = (H + E) ^ (j + 1) * (H + E) - (H ^ (j + 1) * H + H ^ (j + 1) * E) := by
            rw [Int.pow_succ (H + E) (j + 1), Int.pow_succ H (j + 1)]
      _ = (H ^ (j + 1) + H ^ j * E + Q * (E * (H + E))) * (H + E) -
            (H ^ (j + 1) * (H + E)) := by
            rw [hmul, ← Int.mul_add (H ^ (j + 1)) H E]
      _ = (H ^ j * E + Q * (E * (H + E))) * (H + E) := by
            rw [Int.add_assoc (H ^ (j + 1)), Int.add_mul,
                Int.add_comm (H ^ (j + 1) * (H + E)), Int.add_sub_cancel]
      _ = H ^ j * (E * (H + E)) + Q * (H + E) * (E * (H + E)) := by
            rw [Int.add_mul]
            have t1 : H ^ j * E * (H + E) = H ^ j * (E * (H + E)) := by ac_rfl
            have t2 : Q * (E * (H + E)) * (H + E) = Q * (H + E) * (E * (H + E)) := by ac_rfl
            rw [t1, t2]
      _ = (H ^ j + Q * (H + E)) * (E * (H + E)) := by
            rw [← Int.add_mul]

/-- Quotient corollary: whenever `E * (H + E) = 0`, `(H + E)^(j+1) = H^(j+1) + H^j * E`. -/
theorem blowup_two_term_quot (H E : Int) (hrel : E * (H + E) = 0) (j : Nat) :
    (H + E) ^ (j + 1) = H ^ (j + 1) + H ^ j * E := by
  obtain ⟨Q, hQ⟩ := blowup_two_term_ideal H E j
  rw [hrel, Int.mul_zero] at hQ
  omega

/-- Binomial theorem in `Nat`: `∑_{j=0}^n C(n, j) * a^j * b^(n-j) = (a + b)^n`. -/
theorem binomial_theorem_nat (a b : Nat) :
    ∀ n : Nat, sumRange (fun j => choose n j * a ^ j * b ^ (n - j)) (n + 1) = (a + b) ^ n
  | 0 => by simp [sumRange, choose_zero_right]
  | n + 1 => by
    have ih := binomial_theorem_nat a b n
    rw [Nat.pow_succ, ← ih, Nat.mul_add, Nat.add_comm _ (sumRange _ _ * b)]
    -- First expand `(sumRange ... ) * a` and `(sumRange ... ) * b`
    rw [sumRange_shift _ (n + 1), choose_zero_right, Nat.one_mul, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    have hsplit :
        sumRange (fun j => choose (n + 1) (j + 1) * a ^ (j + 1) * b ^ (n + 1 - (j + 1))) (n + 1) =
        sumRange (fun j => choose n j * a ^ (j + 1) * b ^ (n - j)) (n + 1) +
        sumRange (fun j => choose n (j + 1) * a ^ (j + 1) * b ^ (n - j)) (n + 1) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro j _
      have hsub : n + 1 - (j + 1) = n - j := by omega
      rw [hsub, choose_succ_succ, Nat.add_mul, Nat.add_mul]
    rw [hsplit]
    have htermA :
        sumRange (fun j => choose n j * a ^ (j + 1) * b ^ (n - j)) (n + 1) =
        sumRange (fun j => choose n j * a ^ j * b ^ (n - j)) (n + 1) * a := by
      rw [← sumRange_mul_right]
      apply sumRange_congr
      intro j _
      rw [Nat.pow_succ]
      ac_rfl
    have htermB :
        b ^ (n + 1) + sumRange (fun j => choose n (j + 1) * a ^ (j + 1) * b ^ (n - j)) (n + 1) =
        sumRange (fun j => choose n j * a ^ j * b ^ (n - j)) (n + 1) * b := by
      have hrec :
          sumRange (fun j => choose n j * a ^ j * b ^ (n - j)) (n + 1) * b =
          sumRange (fun j => choose n j * a ^ j * b ^ (n + 1 - j)) (n + 1) := by
        rw [← sumRange_mul_right]
        apply sumRange_congr
        intro j hj
        have hjle : j ≤ n := Nat.le_of_lt_succ hj
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        ac_rfl
      rw [hrec, sumRange_shift (fun j => choose n j * a ^ j * b ^ (n + 1 - j)) n]
      simp only [choose_zero_right, Nat.one_mul, Nat.pow_zero, Nat.sub_zero]
      have htail :
          sumRange (fun j => choose n (j + 1) * a ^ (j + 1) * b ^ (n + 1 - (j + 1))) n =
          sumRange (fun j => choose n (j + 1) * a ^ (j + 1) * b ^ (n - j)) (n + 1) := by
        have hp :
            sumRange (fun j => choose n (j + 1) * a ^ (j + 1) * b ^ (n - j)) (n + 1) =
            sumRange (fun j => choose n (j + 1) * a ^ (j + 1) * b ^ (n - j)) n +
            choose n (n + 1) * a ^ (n + 1) * b ^ (n - n) := rfl
        rw [hp, choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
        apply sumRange_congr
        intro j _
        have hsub : n + 1 - (j + 1) = n - j := by omega
        rw [hsub]
      rw [htail]
    rw [htermA, ← htermB]
    omega

/-- Kummer–Pascal dominant multinomial expansion of Theorem A(i): `∑ C(m-r, j) * k^j = (k+1)^(m-r)`. -/
theorem kummer_dominant_binom_sum (m r k : Nat) (_hmr : r ≤ m) :
    sumRange (fun j => choose (m - r) j * k ^ j) (m - r + 1) = (k + 1) ^ (m - r) := by
  have h := binomial_theorem_nat k 1 (m - r)
  have hcongr :
      sumRange (fun j => choose (m - r) j * k ^ j * 1 ^ (m - r - j)) (m - r + 1) =
      sumRange (fun j => choose (m - r) j * k ^ j) (m - r + 1) := by
    apply sumRange_congr
    intro j _
    rw [Nat.one_pow, Nat.mul_one]
  rwa [hcongr] at h

/-- Key auxiliary division bound for Pigeonhole ceiling `k' = (k + r - 2) / (r - 1)`. -/
private theorem div_ceil_pred_mul_lt (r k : Nat) (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (r - 1) * ((k + r - 2) / (r - 1) - 1) < k := by
  have hpos : 0 < r - 1 := by omega
  let m := r - 1
  let q := (k + m - 1) / m
  have hdm : k + m - 1 = m * q + (k + m - 1) % m := (Nat.div_add_mod (k + m - 1) m).symm
  have hmod : (k + m - 1) % m < m := Nat.mod_lt _ hpos
  have hkpos : 1 ≤ q := by
    change 1 ≤ (k + m - 1) / m
    rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]
    omega
  have hnum_eq : k + r - 2 = k + m - 1 := by omega
  rw [hnum_eq]
  change m * (q - 1) < k
  have hq : q = (q - 1) + 1 := by omega
  have hmul : m * q = m * (q - 1) + m := by
    calc m * q = m * ((q - 1) + 1) := congrArg (m * ·) hq
      _ = m * (q - 1) + m := by rw [Nat.mul_add, Nat.mul_one]
  omega

/--
**General-Position Pigeonhole Compression (Theorem 3):**
For any `s` unramified prime ideals over `p` with residue degrees `f_i` summing to at most `r - 1`
(`r >= 2`), if `∑ f_i * e_i >= k` (`k >= 1`), then at least one prime ideal divides `L(x)` to
exponent `e_i >= ⌈k / (r - 1)⌉ = (k + r - 2) / (r - 1)`.
-/
theorem general_position_pigeonhole (r k s : Nat) (f e : Nat → Nat)
    (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hsum_f : sumRange f s ≤ r - 1)
    (hsum_wt : k ≤ sumRange (fun i => f i * e i) s) :
    ∃ i, i < s ∧ (k + r - 2) / (r - 1) ≤ e i := by
  by_cases hex : ∃ i, i < s ∧ (k + r - 2) / (r - 1) ≤ e i
  · exact hex
  · exfalso
    have hle : ∀ i, i < s → e i ≤ (k + r - 2) / (r - 1) - 1 := by
      intro i hi
      have hnot : ¬ ((k + r - 2) / (r - 1) ≤ e i) := fun hge => hex ⟨i, hi, hge⟩
      omega
    have hsum_bd :
        sumRange (fun i => f i * e i) s ≤
          sumRange f s * ((k + r - 2) / (r - 1) - 1) := by
      rw [← sumRange_mul_right f ((k + r - 2) / (r - 1) - 1) s]
      apply sumRange_le
      intro i hi
      exact Nat.mul_le_mul_left (f i) (hle i hi)
    have hstep :
        sumRange f s * ((k + r - 2) / (r - 1) - 1) ≤
          (r - 1) * ((k + r - 2) / (r - 1) - 1) :=
      Nat.mul_le_mul_right _ hsum_f
    have hlt := div_ceil_pred_mul_lt r k hr hk
    omega

/-- Whenever `k >= r >= 2`, the Pigeonhole exponent `k' = ⌈k / (r - 1)⌉` satisfies `k' >= 2`. -/
theorem pigeonhole_ceil_ge_two (r k : Nat) (hr : 2 ≤ r) (hk : r ≤ k) :
    2 ≤ (k + r - 2) / (r - 1) := by
  have hpos : 0 < r - 1 := by omega
  rw [Nat.le_div_iff_mul_le hpos]
  omega

/-- Split `prodRange mu (s + 1) = prodRange mu m * prodRange (fun i => mu (m + i)) (s + 1 - m)`. -/
private theorem prodRange_split (mu : Nat → Nat) :
    ∀ (n m : Nat), m ≤ n →
      prodRange mu n = prodRange mu m * prodRange (fun i => mu (m + i)) (n - m)
  | 0, m, hmn => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp [prodRange]
  | n + 1, m, hmn => by
    by_cases hmeq : m = n + 1
    · subst hmeq
      simp [prodRange]
    · have hmle : m ≤ n := by omega
      have ih := prodRange_split mu n m hmle
      have hsub : n + 1 - m = (n - m) + 1 := by omega
      have hidx : m + (n - m) = n := by omega
      calc prodRange mu (n + 1)
          = prodRange mu n * mu n := rfl
        _ = (prodRange mu m * prodRange (fun i => mu (m + i)) (n - m)) * mu n := by rw [ih]
        _ = prodRange mu m * (prodRange (fun i => mu (m + i)) (n - m) * mu (m + (n - m))) := by
            rw [hidx, Nat.mul_assoc]
        _ = prodRange mu m * prodRange (fun i => mu (m + i)) (n + 1 - m) := by
            rw [hsub]; rfl

private theorem prodRange_le_pow (mu : Nat → Nat) (q : Nat) :
    ∀ (len : Nat), (∀ i, i < len → mu i ≤ q) → prodRange mu len ≤ q ^ len
  | 0, _ => by simp [prodRange]
  | len + 1, h => by
    simp only [prodRange, Nat.pow_succ]
    exact Nat.mul_le_mul
      (prodRange_le_pow mu q len (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self len))))
      (h len (Nat.lt_succ_self len))

/--
**Projective Congruence Lattice Minima Bound (Lemma 4.1):**
If `q * e_i ∈ Λ` forces every successive minimum `mu_j ≤ q` (`0 ≤ j ≤ s`) and Minkowski gives
`q^s ≤ C * ∏_{j=0}^s mu_j`, then for every `1 ≤ m ≤ s + 1`, `q^(m - 1) ≤ C * ∏_{j=0}^{m-1} mu_j`.
-/
theorem projective_lattice_minima_lower (s m q C : Nat) (mu : Nat → Nat)
    (hq : 1 ≤ q) (hm1 : 1 ≤ m) (hms : m ≤ s + 1)
    (hmu : ∀ j, j < s + 1 → mu j ≤ q)
    (hmink : q ^ s ≤ C * prodRange mu (s + 1)) :
    q ^ (m - 1) ≤ C * prodRange mu m := by
  have hsplit := prodRange_split mu (s + 1) m hms
  have htail_le : prodRange (fun i => mu (m + i)) (s + 1 - m) ≤ q ^ (s + 1 - m) := by
    apply prodRange_le_pow
    intro i hi
    exact hmu (m + i) (by omega)
  have hpow : q ^ (m - 1) * q ^ (s + 1 - m) = q ^ s := by
    rw [← Nat.pow_add]
    have hexp : m - 1 + (s + 1 - m) = s := by omega
    rw [hexp]
  have hcomb :
      q ^ (m - 1) * q ^ (s + 1 - m) ≤ C * prodRange mu m * q ^ (s + 1 - m) := by
    rw [hpow]
    calc q ^ s ≤ C * prodRange mu (s + 1) := hmink
      _ = C * (prodRange mu m * prodRange (fun i => mu (m + i)) (s + 1 - m)) := by rw [hsplit]
      _ = C * prodRange mu m * prodRange (fun i => mu (m + i)) (s + 1 - m) := by rw [Nat.mul_assoc]
      _ ≤ C * prodRange mu m * q ^ (s + 1 - m) := Nat.mul_le_mul_left _ htail_le
  have hqpos : 0 < q ^ (s + 1 - m) := Nat.pow_pos hq
  exact Nat.le_of_mul_le_mul_right hcomb hqpos

/-- Discrete log-convexity endpoint domination in Lemma 4.1 (`2 ≤ m ≤ s + 1`). -/
theorem projective_lattice_endpoint_convexity (P q s m : Nat) (hm2 : 2 ≤ m) (hms : m ≤ s + 1) :
    P ^ m * q ^ (s + 1 - m) ≤ max (P ^ 2 * q ^ (s - 1)) (P ^ (s + 1)) := by
  by_cases hPq : P ≤ q
  · apply Nat.le_trans _ (Nat.le_max_left _ _)
    have hexp_p : m = 2 + (m - 2) := by omega
    have hexp_q : s - 1 = (m - 2) + (s + 1 - m) := by omega
    have hpow_le : P ^ (m - 2) ≤ q ^ (m - 2) := Nat.pow_le_pow_left hPq (m - 2)
    calc P ^ m * q ^ (s + 1 - m)
        = (P ^ 2 * P ^ (m - 2)) * q ^ (s + 1 - m) := by rw [← Nat.pow_add, ← hexp_p]
      _ ≤ (P ^ 2 * q ^ (m - 2)) * q ^ (s + 1 - m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
      _ = P ^ 2 * (q ^ (m - 2) * q ^ (s + 1 - m)) := by rw [Nat.mul_assoc]
      _ = P ^ 2 * q ^ (s - 1) := by rw [← Nat.pow_add, ← hexp_q]
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have hqP : q ≤ P := by omega
    have hexp : s + 1 = m + (s + 1 - m) := by omega
    have hpow_le : q ^ (s + 1 - m) ≤ P ^ (s + 1 - m) := Nat.pow_le_pow_left hqP (s + 1 - m)
    calc P ^ m * q ^ (s + 1 - m)
        ≤ P ^ m * P ^ (s + 1 - m) := Nat.mul_le_mul_left _ hpow_le
      _ = P ^ (s + 1) := by rw [← Nat.pow_add, ← hexp]

/-- Helper `choose n 1 = n`. -/
private theorem choose_one_right : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    simp [choose_succ_succ, choose_zero_right, choose_one_right n]
    omega

/-- Key binomial absorption identity `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
private theorem succ_mul_choose_eq : ∀ (n k : Nat),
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

/-- Symmetric absorption `(j + 1) * choose n (j + 1) = (n - j) * choose n j` for `j ≤ n`. -/
private theorem choose_absorb_right : ∀ (n j : Nat), j ≤ n →
    (j + 1) * choose n (j + 1) = (n - j) * choose n j
  | 0, 0, _ => by simp [choose_zero_succ]
  | n + 1, 0, _ => by simp [choose_one_right, choose_zero_right]
  | n + 1, j + 1, hj => by
    have hj_le : j ≤ n := by omega
    have ih := choose_absorb_right n j hj_le
    rw [succ_mul_choose_eq n (j + 1)]
    have hsub : n + 1 - (j + 1) = n - j := by omega
    rw [hsub, choose_succ_succ n j, Nat.mul_add, ← ih]
    have hsum : (j + 1) * choose n (j + 1) + (n - j) * choose n (j + 1) =
        (j + 1 + (n - j)) * choose n (j + 1) := by rw [← Nat.add_mul (j + 1) (n - j)]
    have heq : j + 1 + (n - j) = n + 1 := by omega
    rw [hsum, heq]

private def binomTerm (N K j : Nat) : Nat :=
  choose N j * K ^ j * (N - K) ^ (N - j)

private theorem binomTerm_ratio (N K j : Nat) (_hK : K ≤ N) (hj : j < N) :
    (j + 1) * (N - K) * binomTerm N K (j + 1) = (N - j) * K * binomTerm N K j := by
  unfold binomTerm
  have hsub : N - j = (N - (j + 1)) + 1 := by omega
  have habs := choose_absorb_right N j (by omega)
  have hpowN : (N - K) * (N - K) ^ (N - (j + 1)) = (N - K) ^ (N - j) := by
    rw [hsub, Nat.pow_succ, Nat.mul_comm]
  calc (j + 1) * (N - K) * (choose N (j + 1) * K ^ (j + 1) * (N - K) ^ (N - (j + 1)))
      = ((j + 1) * choose N (j + 1)) * K ^ (j + 1) * ((N - K) * (N - K) ^ (N - (j + 1))) := by
        ac_rfl
    _ = ((N - j) * choose N j) * (K ^ j * K) * (N - K) ^ (N - j) := by
        rw [habs, Nat.pow_succ K j, hpowN]
    _ = (N - j) * K * (choose N j * K ^ j * (N - K) ^ (N - j)) := by
        ac_rfl

private theorem binomTerm_inc (N K j : Nat) (_hK1 : 1 ≤ K) (hKN : K + 1 ≤ N) (hjK : j < K) :
    binomTerm N K j ≤ binomTerm N K (j + 1) := by
  have hjN : j < N := by omega
  have hrat := binomTerm_ratio N K j (by omega) hjN
  have hineq : (j + 1) * (N - K) ≤ (N - j) * K := by
    have he1 : N - j = (N - K) + (K - j) := by omega
    have he2 : K = (j + 1) + (K - j - 1) := by omega
    calc (j + 1) * (N - K)
        = (N - K) * (j + 1) := Nat.mul_comm _ _
      _ ≤ (N - K) * (j + 1) + ((N - K) * (K - j - 1) + (K - j) * K) := Nat.le_add_right _ _
      _ = (N - K) * K + (K - j) * K := by
          have hk_mul : (N - K) * (j + 1) + (N - K) * (K - j - 1) = (N - K) * K := by
            rw [← Nat.mul_add, ← he2]
          omega
      _ = (N - j) * K := by rw [← Nat.add_mul, ← he1]
  have hpos : 0 < (j + 1) * (N - K) := Nat.mul_pos (Nat.succ_pos j) (by omega)
  have hmul : (j + 1) * (N - K) * binomTerm N K j ≤ (j + 1) * (N - K) * binomTerm N K (j + 1) := by
    rw [hrat]
    exact Nat.mul_le_mul_right _ hineq
  exact Nat.le_of_mul_le_mul_left hmul hpos

private theorem binomTerm_dec (N K j : Nat) (_hK1 : 1 ≤ K) (hKN : K + 1 ≤ N) (hKj : K ≤ j) (hjN : j < N) :
    binomTerm N K (j + 1) ≤ binomTerm N K j := by
  have hrat := binomTerm_ratio N K j (by omega) hjN
  have hineq : (N - j) * K ≤ (j + 1) * (N - K) := by
    rw [Nat.mul_comm (j + 1) (N - K)]
    exact Nat.mul_le_mul (by omega : N - j ≤ N - K) (by omega : K ≤ j + 1)
  have hpos : 0 < (j + 1) * (N - K) := Nat.mul_pos (Nat.succ_pos j) (by omega)
  have hmul : (j + 1) * (N - K) * binomTerm N K (j + 1) ≤ (j + 1) * (N - K) * binomTerm N K j := by
    rw [hrat]
    exact Nat.mul_le_mul_right _ hineq
  exact Nat.le_of_mul_le_mul_left hmul hpos

private theorem binomTerm_le_peak (N K : Nat) (hK1 : 1 ≤ K) (hKN : K + 1 ≤ N) :
    ∀ j : Nat, j ≤ N → binomTerm N K j ≤ binomTerm N K K := by
  intro j hj
  by_cases hjk : j ≤ K
  · have hstep : ∀ d : Nat, d ≤ K → binomTerm N K (K - d) ≤ binomTerm N K K := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hlt : K - (d + 1) < K := by omega
        have hsucc : (K - (d + 1)) + 1 = K - d := by omega
        have hle := binomTerm_inc N K (K - (d + 1)) hK1 hKN hlt
        rw [hsucc] at hle
        exact Nat.le_trans hle (ih (by omega))
    have hkd : K - (K - j) = j := by omega
    rw [← hkd]
    exact hstep (K - j) (by omega)
  · have hKj : K ≤ j := by omega
    have hstep : ∀ d : Nat, K + d ≤ N → binomTerm N K (K + d) ≤ binomTerm N K K := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hltN : K + d < N := by omega
        have hKkd : K ≤ K + d := by omega
        have hle := binomTerm_dec N K (K + d) hK1 hKN hKkd hltN
        rw [show K + (d + 1) = (K + d) + 1 by omega]
        exact Nat.le_trans hle (ih (by omega))
    have hkd : K + (j - K) = j := by omega
    rw [← hkd]
    exact hstep (j - K) (by omega)

/--
**Zero-Stirling Central Binomial / Multinomial Entropy Bound (Theorem 5):**
For ALL `N ≥ 1` and ALL `0 ≤ K ≤ N`, clearing exponentials yields the exact `Nat` bound
`N^N ≤ (N + 1) * choose N K * K^K * (N - K)^(N - K)`.
-/
theorem binomial_entropy_nat (N K : Nat) (hKN : K ≤ N) (hN : 1 ≤ N) :
    N ^ N ≤ (N + 1) * choose N K * K ^ K * (N - K) ^ (N - K) := by
  by_cases hK0 : K = 0
  · subst hK0
    simp only [choose_zero_right, Nat.mul_one, Nat.pow_zero, Nat.sub_zero]
    exact Nat.le_mul_of_pos_left (N ^ N) (Nat.succ_pos N)
  · by_cases hKeq : K = N
    · subst hKeq
      simp only [choose_self, Nat.mul_one, Nat.sub_self, Nat.pow_zero]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · have hK1 : 1 ≤ K := by omega
      have hKlt : K + 1 ≤ N := by omega
      have hbin := binomial_theorem_nat K (N - K) N
      have hadd : K + (N - K) = N := by omega
      rw [hadd] at hbin
      have hbd : sumRange (binomTerm N K) (N + 1) ≤ (N + 1) * binomTerm N K K := by
        rw [← sumRange_const (binomTerm N K K) (N + 1)]
        apply sumRange_le
        intro j hj
        exact binomTerm_le_peak N K hK1 hKlt j (Nat.le_of_lt_succ hj)
      have hsum_eq : sumRange (binomTerm N K) (N + 1) = N ^ N := hbin
      rw [hsum_eq] at hbd
      unfold binomTerm at hbd
      calc N ^ N
          ≤ (N + 1) * (choose N K * K ^ K * (N - K) ^ (N - K)) := hbd
        _ = (N + 1) * choose N K * K ^ K * (N - K) ^ (N - K) := by ac_rfl

end Paper22
