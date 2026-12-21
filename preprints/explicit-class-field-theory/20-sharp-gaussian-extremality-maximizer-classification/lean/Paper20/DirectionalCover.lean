import Paper20.DirectionalGrid
import Paper20.DirectionalFilter

/-! Completeness of the finite reduction in the upper half-plane. -/
namespace Paper20
open Paper7

private def disks : List (GInt × ℕ) :=
  dirWork 0 ++ dirWork 1 ++ dirWork 2 ++ dirWork 3 ++ dirWork 4 ++ dirWork 5

private def fits (c : GInt) (k : ℕ) : Bool :=
  decide (gnorm c < dirCut k ∧ 20*(k:ℤ) ≤ dirTarget c ∧
    (20*(k:ℤ)-16)^2 < 20*gnorm c)

private def covered (c : GInt) : Bool :=
  (decide (32 < gnorm c) && (List.range 17).any (fits c)) ||
  (decide (gnorm c ≤ 2025) && disks.any fun p => p.1 == c)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private lemma cover_table : ∀ i : Fin 90, ∀ j : Fin 45,
    let c : GInt := (2*(i:ℤ)-89,2*(j:ℤ))
    IsPrimary c → 5 < gnorm c → gnorm c < 8100 → covered c = true := by
  decide +kernel

/-- Either a comparison of the two remainders suffices downstream,
or the modulus occurs in a checked disk. -/
theorem dir_cover (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (hu : gnorm c < 8100) (hy : 0 ≤ c.2) :
    (32 < gnorm c ∧ ∃ k : ℤ, 1 ≤ k ∧ k ≤ 16 ∧ gnorm c < dirCut k ∧
      20*k ≤ dirTarget c ∧ (20*k-16)^2 < 20*gnorm c) ∨
    (gnorm c ≤ 2025 ∧ ∃ i : ℕ, i < 6 ∧ ∃ n : ℕ, (c,n) ∈ dirWork i) := by
  obtain ⟨hr,hs⟩ := primary_coords c hc
  have hrs : -89 ≤ c.1 ∧ c.1 ≤ 89 := by unfold gnorm at hu; constructor <;> nlinarith
  have hss : c.2 ≤ 89 := by unfold gnorm at hu; nlinarith
  let i : Fin 90 := ⟨((c.1+89)/2).toNat, by omega⟩
  let j : Fin 45 := ⟨(c.2/2).toNat, by omega⟩
  have he : (((2*(i:ℤ)-89),2*(j:ℤ)) : GInt) = c := by ext <;> simp only [i,j] <;> omega
  have ht := cover_table i j
  dsimp only at ht
  rw [he] at ht
  have h := ht hc hN hu
  simp only [covered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, fits, beq_iff_eq] at h
  rcases h with ⟨hn,k,hk,hz,hb,hd⟩ | ⟨hn,⟨c',n⟩,hp,hc'⟩
  · have hp : (1:ℤ) ≤ k := by
      by_contra! h
      rw [show (k:ℤ) = 0 by omega, show dirCut 0 = 25 by decide] at hz
      omega
    exact .inl ⟨hn,k,hp,by omega,hz,hb,hd⟩
  · apply Or.inr
    refine ⟨hn,?_⟩
    change c' = c at hc'
    subst c'
    simp only [disks, List.mem_append] at hp
    rcases hp with ((((h|h)|h)|h)|h)|h
    · exact ⟨0,by decide,n,h⟩
    · exact ⟨1,by decide,n,h⟩
    · exact ⟨2,by decide,n,h⟩
    · exact ⟨3,by decide,n,h⟩
    · exact ⟨4,by decide,n,h⟩
    · exact ⟨5,by decide,n,h⟩

end Paper20
