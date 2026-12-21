import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Prod

/-!
# Splitting a relaxed local image and recovering cyclic lengths

In the pair removal step of Paper 07, duality gives a self-annihilating
image in a sum of two isotropic modules. Cyclicity of the second projection
and vanishing of the diagonal cross term then force the image to split.
Duality and cyclicity are inputs. In residue characteristic two the
diagonal condition is supplied separately by quadratic reciprocity.

Given the length change at every precision, successive differences recover
the change in the list of positive elementary lengths up to permutation.
-/

namespace HeegnerLengths

section Splitting

variable {R F U T : Type*} [CommSemiring R]
  [AddCommMonoid F] [AddCommMonoid U] [AddCommMonoid T]
  [Module R F] [Module R U] [Module R T]

/-- Quadratic isotropy suffices even with 2-torsion in the target. -/
theorem split_of_quadratic_cyclic_projection (B : F →ₗ[R] U →ₗ[R] T)
    (A : Submodule R (F × U)) (isotropic : ∀ x ∈ A, B x.1 x.2 = 0)
    (self : ∀ x : F × U, x ∈ A ↔ ∀ y ∈ A, B x.1 y.2 + B y.1 x.2 = 0)
    (cyclic : (A.map (LinearMap.snd R F U)).IsPrincipal) :
    A = (A.comap (LinearMap.inl R F U)).prod (A.comap (LinearMap.inr R F U)) := by
  obtain ⟨u, hu⟩ := (Submodule.isPrincipal_iff _).mp cyclic
  have mem : u ∈ A.map (LinearMap.snd R F U) := by
    rw [hu]
    exact Submodule.mem_span_singleton_self u
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp mem
  simp only [LinearMap.snd_apply] at hu
  have gen (x : F × U) (hx : x ∈ A) : ∃ r : R, r • g.2 = x.2 := by
    apply Submodule.mem_span_singleton.mp
    rw [← hu]
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have diag := isotropic g hg
  have left : (g.1, 0) ∈ A := by
    apply (self _).mpr
    intro x hx
    obtain ⟨r, hr⟩ := gen x hx
    simp [← hr, diag]
  have right : (0, g.2) ∈ A := by
    apply (self _).mpr
    intro x hx
    have h := (self _).mp left x hx
    simp at h
    simpa [h] using (self g).mp hg x hx
  apply Submodule.ext
  rintro ⟨f, v⟩
  change (f, v) ∈ A ↔ (f, 0) ∈ A ∧ (0, v) ∈ A
  constructor
  · intro hfv
    obtain ⟨r, hr⟩ := gen (f, v) hfv
    have hv : (0, v) ∈ A := by simpa [hr] using A.smul_mem r right
    refine ⟨(self _).mpr ?_, hv⟩
    intro x hx
    have h := (self _).mp hv x hx
    simp at h
    simpa [h] using (self _).mp hfv x hx
  · rintro ⟨hf, hv⟩
    simpa using A.add_mem hf hv

/-- At odd primes bilinear self-annihilation gives the diagonal condition. -/
theorem split_of_cyclic_projection (B : F →ₗ[R] U →ₗ[R] T) (A : Submodule R (F × U))
    (two : ∀ t : T, t + t = 0 → t = 0)
    (self : ∀ x : F × U, x ∈ A ↔ ∀ y ∈ A, B x.1 y.2 + B y.1 x.2 = 0)
    (cyclic : (A.map (LinearMap.snd R F U)).IsPrincipal) :
    A = (A.comap (LinearMap.inl R F U)).prod (A.comap (LinearMap.inr R F U)) :=
  split_of_quadratic_cyclic_projection B A (fun x hx => two _ ((self x).mp hx x hx)) self cyclic

end Splitting

/-- Total length at precision r of cyclic factors with lengths in L. -/
def truncatedLength (L : List ℕ) (r : ℕ) : ℕ :=
  (L.map (min r)).sum

/-- Increasing the precision by one counts the factors longer than r. -/
theorem truncatedLength_succ (L : List ℕ) (r : ℕ) :
    truncatedLength L (r + 1) = truncatedLength L r + L.countP (fun m => r < m) := by
  induction L with
  | nil => simp [truncatedLength]
  | cons m L ih =>
    simp only [truncatedLength, List.map_cons, List.sum_cons, List.countP_cons,
      decide_eq_true_eq] at *
    split <;> omega

/-- Two consecutive counts recover the multiplicity of length r + 1. -/
theorem count_longer (L : List ℕ) (r : ℕ) :
    L.countP (fun m => r < m) = L.count (r + 1) + L.countP (fun m => r + 1 < m) := by
  induction L with
  | nil => simp
  | cons m L ih =>
    simp only [List.count_cons, List.countP_cons, decide_eq_true_eq, beq_iff_eq]
    split_ifs <;> omega

/-- Lengths through precision N determine the positive elementary lengths
of a module killed at level N, including the multiplicity of N itself. -/
theorem perm_of_truncatedLength_eq {L K : List ℕ} {N : ℕ}
    (hL : ∀ m ∈ L, 0 < m ∧ m ≤ N) (hK : ∀ m ∈ K, 0 < m ∧ m ≤ N)
    (eq : ∀ r, 1 ≤ r → r ≤ N → truncatedLength L r = truncatedLength K r) :
    L.Perm K := by
  have equal (r : ℕ) (hr : r ≤ N) : truncatedLength L r = truncatedLength K r := by
    cases r with
    | zero =>
      have base (S : List ℕ) : truncatedLength S 0 = 0 := by
        induction S with
        | nil => rfl
        | cons m S ih => simpa [truncatedLength] using ih
      rw [base, base]
    | succ r => exact eq _ (Nat.succ_pos r) hr
  have above (r : ℕ) : L.countP (fun m => r < m) = K.countP (fun m => r < m) := by
    by_cases hr : r < N
    · have h := equal (r + 1) hr
      rw [truncatedLength_succ, truncatedLength_succ, equal r hr.le] at h
      exact Nat.add_left_cancel h
    have zero (S : List ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ≤ N) :
        S.countP (fun m => r < m) = 0 := by
      apply List.countP_eq_zero.mpr
      intro m hm
      simp only [decide_eq_true_eq]
      exact fun lt => hr (lt.trans_le (hS m hm).2)
    rw [zero L hL, zero K hK]
  apply List.perm_iff_count.mpr
  rintro (_ | r)
  · rw [List.count_eq_zero_of_not_mem (fun h => (hL 0 h).1.false),
        List.count_eq_zero_of_not_mem (fun h => (hK 0 h).1.false)]
  · have h := above r
    rw [count_longer L, count_longer K, above (r + 1)] at h
    exact Nat.add_right_cancel h

/-- A drop of twice min(r,m) at each precision removes exactly two factors
of length m when m is positive. -/
theorem remove_pair {L K : List ℕ} {m N : ℕ}
    (hL : ∀ n ∈ L, 0 < n ∧ n ≤ N) (hK : ∀ n ∈ K, 0 < n ∧ n ≤ N)
    (hm : 0 < m ∧ m ≤ N)
    (drop : ∀ r, 1 ≤ r → r ≤ N → truncatedLength L r = truncatedLength K r + 2 * min r m) :
    L.Perm (m :: m :: K) := by
  apply perm_of_truncatedLength_eq hL
  · simpa only [List.forall_mem_cons] using And.intro hm (And.intro hm hK)
  · intro r pos hr
    rw [drop r pos hr]
    simp only [truncatedLength, List.map_cons, List.sum_cons]
    omega

#print axioms split_of_quadratic_cyclic_projection
#print axioms split_of_cyclic_projection
#print axioms truncatedLength_succ
#print axioms count_longer
#print axioms perm_of_truncatedLength_eq
#print axioms remove_pair

end HeegnerLengths
