import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Target symmetry of unrestricted rational support histograms, in scalar coordinates. -/
namespace TraceCriterion.TargetHistogramSymmetry
variable {K : Type*} [Field K] {m : ℕ}

def admissible (x : Fin m → K) (q : K) : Prop :=
  (∀ i, x i ≠ 0 ∧ x i ≠ q ∧ x i ≠ -q) ∧
  ∀ i j, i ≠ j → x i ≠ x j ∧ x i ≠ -x j

noncomputable def signCount (x : Fin m → K) (q : K) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : Fin m → Bool =>
    (∑ i, if e i then x i else -x i) = q)).card

theorem signCount_scale (x : Fin m → K) (q u : K) (hu : u ≠ 0) :
    signCount (fun i => u*x i) (u*q) = signCount x q := by
  classical
  unfold signCount
  congr 1
  apply Finset.filter_congr
  intro e _
  simp_rw [← mul_neg, ← mul_ite, ← Finset.mul_sum]
  exact mul_right_inj' hu

/-- Even with each support held fixed, the multiplicity forgets the target sign. -/
theorem signCount_neg (x : Fin m → K) (q : K) : signCount x q = signCount x (-q) := by
  classical
  let flip (e : Fin m → Bool) := fun i => !(e i)
  have twice (e) : flip (flip e) = e := by funext i; simp [flip]
  let weight (e : Fin m → Bool) := ∑ i, if e i then x i else -x i
  have neg (e) : weight (flip e) = -weight e := by
    unfold weight
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : e i <;> simp [flip,h]
  unfold signCount
  apply Finset.card_bij' (fun e _ => flip e) (fun e _ => flip e)
  · intro e he
    simpa [weight] using (neg e).trans (congrArg Neg.neg (Finset.mem_filter.mp he).2)
  · intro e he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change weight (flip e) = q
    rw [neg, show weight e = -q from (Finset.mem_filter.mp he).2, neg_neg]
  · exact fun e _ => twice e
  · exact fun e _ => twice e

/-- Each multiplicity bin has the same size for any two nonzero targets. -/
theorem equal_bins (q r : K) (hq : q ≠ 0) (hr : r ≠ 0) (m j : ℕ) :
    Nat.card {x : Fin m → K // admissible x q ∧ signCount x q = j} =
    Nat.card {x : Fin m → K // admissible x r ∧ signCount x r = j} := by
  let u := r/q
  have hu : u ≠ 0 := div_ne_zero hr hq
  have h : u*q = r := div_mul_cancel₀ _ hq
  let e := Equiv.arrowCongr (Equiv.refl (Fin m)) (Equiv.mulLeft₀ u hu)
  apply Nat.card_congr (e.subtypeEquiv _)
  intro x
  change _ ↔ admissible (fun i => u*x i) r ∧ signCount (fun i => u*x i) r = j
  rw [← h, signCount_scale x q u hu]
  simp [admissible, ← mul_neg, hu]

/-- Double-count a uniform family by the distinguished abscissa on each support. -/
theorem marked_incidence {A : Type*} [DecidableEq A] (points : Finset A)
    (family : Finset (Finset A)) (k d : ℕ)
    (inside : ∀ t ∈ family, t ⊆ points) (size : ∀ t ∈ family, t.card = k)
    (degree : ∀ a ∈ points, (family.filter (fun t => a ∈ t)).card = d) :
    points.card*d = family.card*k := by
  classical
  calc
    points.card*d = ∑ a ∈ points, (family.filter (fun t => a ∈ t)).card := by
      rw [Finset.sum_congr rfl degree]; simp
    _ = ∑ t ∈ family, ∑ a ∈ points, if a ∈ t then 1 else 0 := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    _ = ∑ _t ∈ family, k := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← Finset.card_filter]
        have eq : points.filter (fun a => a ∈ t) = t := by
          ext a
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun ha => ⟨inside t ht ha,ha⟩⟩
        rw [eq,size t ht]
    _ = family.card*k := by simp

/-- The factored bins obtained from the six-point formulas, over the rationals. -/
theorem five_bin_polynomials (n : ℚ) :
    let v := (n-1)/2
    let l := v*(v-2)/3
    let d := l*(l-1)/2-v*(v-2)*(v-3)/2+v*(v-1)/2-v
    let z := (n^5-36*n^4+490*n^3-3060*n^2+8149*n-5544)/720
    let b₂ := (n-11)^2*(n-7)/24
    let b₁ := (n-14)*(n-13)*(n-11)*(n-7)/120
    let b₀ := (n-19)*(n-17)*(n-13)*(n-11)*(n-7)/3840
    v*b₂ = 6*d ∧ v*(b₁+2*b₂) = 3*z ∧
      b₀+b₁+b₂ = (v-1)*(v-2)*(v-3)*(v-4)*(v-5)/120 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- Union bound on the four-dimensional fixed-sum space. -/
theorem avoiding_slices {A I : Type*} [Fintype A] [DecidableEq A]
    (indices : Finset I) (bad : I → Finset A) (n : ℕ)
    (space : Fintype.card A = n^4) (large : 75 < n)
    (number : indices.card ≤ 75) (slice : ∀ i ∈ indices, (bad i).card ≤ n^3) :
    ∃ a : A, ∀ i ∈ indices, a ∉ bad i := by
  classical
  have bound : (indices.biUnion bad).card ≤ 75*n^3 := calc
    _ ≤ ∑ i ∈ indices, (bad i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ indices, n^3 := Finset.sum_le_sum slice
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (n^3) number
  have strict : 75*n^3 < n^4 := by
    rw [show n^4 = n*n^3 by ring]
    have hn : 0 < n := by omega
    exact Nat.mul_lt_mul_of_pos_right large (pow_pos hn _)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := (Finset.univ : Finset A)) (by simpa [space] using bound.trans_lt strict)
  exact ⟨a, fun i hi h => ha (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)⟩

/-- Distinct binary response sets, with at most k positive targets per test. -/
theorem sparse_separation_bound {I : Type*} [DecidableEq I]
    (tests : Finset I) (codes : Finset (Finset I)) (k : ℕ)
    (inside : ∀ c ∈ codes, c ⊆ tests)
    (capacity : ∀ i ∈ tests, (codes.filter (fun c => i ∈ c)).card ≤ k) :
    2*codes.card ≤ (k+1)*tests.card + 2 := by
  classical
  have mass : (∑ c ∈ codes, c.card) ≤ tests.card*k := calc
    _ = ∑ c ∈ codes, ∑ i ∈ tests, if i ∈ c then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨inside c hc h,h⟩,And.right⟩
    _ = ∑ i ∈ tests, (codes.filter (fun c => i ∈ c)).card := by
      rw [Finset.sum_comm]; simp only [Finset.card_filter]
    _ ≤ ∑ _i ∈ tests, k := Finset.sum_le_sum capacity
    _ = _ := by simp
  have point (c : Finset I) (hc : c ∈ codes) :
      2 ≤ c.card + (if c = ∅ then 2 else 0) +
        ∑ i ∈ tests, (if c = {i} then 1 else 0) := by
    by_cases h : c = ∅
    · simp [h]
    · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      by_cases one : c.card = 1
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
        have hi := inside _ hc (Finset.mem_singleton_self i)
        simp [hi]
      · omega
  have low := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at low
  have empty : (∑ c ∈ codes, if c = ∅ then 2 else 0 : ℕ) ≤ 2 := by simp; split <;> omega
  have singles : (∑ c ∈ codes, ∑ i ∈ tests, if c = {i} then 1 else 0 : ℕ) ≤ tests.card := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i ∈ tests, 1 := Finset.sum_le_sum (fun i _ => by simp; split <;> omega)
      _ = _ := by simp
  change codes.card * 2 ≤ _ at low
  rw [Nat.add_mul,one_mul,mul_comm k]
  omega

/-- The two subtrees may choose different subsequent tests. A leaf outputs
one class. Count only classes identified correctly, allowing erroneous guesses. -/
inductive AdaptiveCount (k : ℕ) : ℕ → ℕ → Prop where
  | leaf (d c : ℕ) (h : c ≤ 1) : AdaptiveCount k d c
  | query {d yes no : ℕ} (cap : yes ≤ k)
      (left : AdaptiveCount k d yes) (right : AdaptiveCount k d no) :
      AdaptiveCount k (d+1) (yes+no)

theorem adaptive_count_bound {k d c : ℕ} (h : AdaptiveCount k d c) :
    c ≤ k*d+1 := by
  induction h with
  | leaf d c hc => omega
  | query cap _ _ _ ih => rw [Nat.mul_add, Nat.mul_one]; omega

/-- Clearing a coordinate denominator in a monomial of bounded multidegree. -/
theorem cleared_factor_degree (a b : Polynomial K) {e m d : ℕ} (he : e ≤ m)
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    (a^e * b^(m-e)).natDegree ≤ m*d := calc
  _ ≤ (a^e).natDegree + (b^(m-e)).natDegree := Polynomial.natDegree_mul_le
  _ ≤ e*d + (m-e)*d := Nat.add_le_add
    (Polynomial.natDegree_pow_le_of_le _ ha) (Polynomial.natDegree_pow_le_of_le _ hb)
  _ = _ := by rw [← Nat.add_mul]; congr 1; omega

/-- Count distinct roots after clearing all six denominators. Each term in
the expansion has six factors of degrees bounded by the coordinate budgets. -/
theorem six_coordinate_root_bound {J : Type*} (terms : Finset J)
    (factor : J → Fin 6 → Polynomial K) (coeff : J → K) (d : Fin 6 → ℕ)
    (bound : ∀ j ∈ terms, ∀ i, (factor j i).natDegree ≤ 16*d i)
    (P : Polynomial K) (expand : P = ∑ j ∈ terms, Polynomial.C (coeff j) * ∏ i, factor j i)
    (nonzero : P ≠ 0) (targets : Finset K) (roots : ∀ x ∈ targets, P.eval x = 0) :
    targets.card ≤ 16 * ∑ i, d i := by
  apply (Polynomial.card_le_degree_of_subset_roots (p := P) (Z := targets)
    (fun x hx => (Polynomial.mem_roots nonzero).mpr (roots x hx))).trans
  rw [expand, Finset.mul_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_prod_le (s := Finset.univ) (f := factor j)).trans
    (Finset.sum_le_sum (fun i _ => bound j hj i)))

/-- The two fixed coefficient patterns used to read a public coordinate bit.
For the second, even a common sign change cannot yield a unit coefficient. -/
theorem public_bit_templates :
    (2-3+4+5-7 : ℤ) = 1 ∧
    ∀ a b c d e : ℤ, (a=2 ∨ a= -2) → (b=3 ∨ b= -3) →
      (c=4 ∨ c= -4) → (d=5 ∨ d= -5) → (e=20 ∨ e= -20) →
      6 ≤ |a+b+c+d+e| ∧ |a+b+c+d+e| ≤ 34 := by
  constructor
  · decide
  · intro a b c d e ha hb hc hd he
    rw [le_abs, abs_le]
    omega

/-- Unfold a terminating adaptive run after fixing its input and random tape.
Each node charges its own selection or terminal work. -/
inductive SupportRun (S A : Type) where
  | done (output : A) (cost : ℕ)
  | ask (support : S) (selection : ℕ) (next : Bool → SupportRun S A)

def SupportRun.execute {S A : Type} (test : S → Bool × ℕ) :
    SupportRun S A → A × ℕ
  | .done output cost => (output, cost)
  | .ask support selection next =>
    let (answer, cost) := test support
    let (output, rest) := (next answer).execute test
    (output, selection + cost + rest)

/-- Equal answers and implementation charges preserve output and total work
even when earlier answers choose the later supports. -/
theorem support_run_inline {S A : Type} (run : SupportRun S A)
    (call body : S → Bool × ℕ) (h : ∀ s, call s = body s) :
    run.execute call = run.execute body := by
  rw [show call = body from funext h]

end TraceCriterion.TargetHistogramSymmetry
