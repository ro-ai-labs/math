import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

/-!
# Independence from one trace

In characteristic p, a family equivariant under a finite p-group is
independent if its sum is nonzero. The argument works without assuming
that the group is cyclic. In Paper 07 it applies to the images of the
CM points modulo the prime dividing the class number.
-/

namespace HeegnerOrbit

variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module (ZMod p) V]

/-- Every nonzero translation-stable space of functions contains a
nonzero constant function. -/
theorem constant_relation (hG : IsPGroup p G)
    (K : Submodule (ZMod p) (G → ZMod p))
    (stable : ∀ (g : G) (f : K), (fun i => f.val (g⁻¹ * i)) ∈ K)
    [Nontrivial K] : ∃ a : ZMod p, a ≠ 0 ∧ (fun _ : G => a) ∈ K := by
  classical
  let _ : MulAction G K :=
    { smul := fun g f => ⟨_, stable g f⟩
      one_smul := by
        intro f
        exact Subtype.ext (funext fun i => by
          change f.val (1⁻¹ * i) = f.val i
          simp)
      mul_smul := by
        intro g h f
        exact Subtype.ext (funext fun i => by
          change f.val ((g * h)⁻¹ * i) = f.val (h⁻¹ * (g⁻¹ * i))
          simp [mul_assoc]) }
  have hd : p ∣ Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := K)).ne'
  have hz : (0 : K) ∈ MulAction.fixedPoints G K := by
    intro g
    exact Subtype.ext (funext fun _ => rfl)
  obtain ⟨b, hb, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hd hz
  have heq : (fun _ : G => b.val 1) = b.val := by
    funext g
    have h := congrArg (fun f : K => f.val g) (hb g)
    change b.val (g⁻¹ * g) = b.val g at h
    simpa using h
  refine ⟨b.val 1, ?_, by rw [heq]; exact b.property⟩
  intro h
  apply hne
  apply Subtype.ext
  funext g
  exact h.symm.trans (congrFun heq g)

/-- The nonzero trace detects the entire regular orbit. -/
theorem independent_of_trace (hG : IsPGroup p G) (Q : G → V)
    (act : ∀ g : G, ∃ A : V →ₗ[ZMod p] V, ∀ i, A (Q i) = Q (g * i))
    (trace : ∑ i, Q i ≠ 0) : LinearIndependent (ZMod p) Q := by
  classical
  let K : Submodule (ZMod p) (G → ZMod p) :=
    { carrier := {f | ∑ i, f i • Q i = 0}
      zero_mem' := by simp
      add_mem' := by
        intro f g hf hg
        simp only [Set.mem_ofPred_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib] at *
        rw [hf, hg, zero_add]
      smul_mem' := by
        intro a f hf
        change ∑ i, (a * f i) • Q i = 0
        simp_rw [mul_smul]
        rw [← Finset.smul_sum, show ∑ i, f i • Q i = 0 from hf, smul_zero] }
  have stable : ∀ (g : G) (f : K), (fun i => f.val (g⁻¹ * i)) ∈ K := by
    intro g f
    obtain ⟨A, hA⟩ := act g
    change ∑ i, f.val (g⁻¹ * i) • Q i = 0
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    have h := congrArg A (show ∑ i, f.val i • Q i = 0 from f.property)
    simpa [map_sum, hA] using h
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  by_contra hne
  let _ : Nontrivial K := ⟨⟨⟨f, hf⟩, 0, fun h => hne (congrArg (fun v : K => v.val i) h)⟩⟩
  obtain ⟨a, ha, hc⟩ := constant_relation hG K stable
  change ∑ i, a • Q i = 0 at hc
  rw [← Finset.smul_sum] at hc
  exact smul_ne_zero ha trace hc

#print axioms constant_relation
#print axioms independent_of_trace

end HeegnerOrbit
