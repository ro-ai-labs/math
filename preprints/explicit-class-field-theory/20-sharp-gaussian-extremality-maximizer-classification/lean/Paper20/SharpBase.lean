import Paper20.NormalizedRemainder

/-! Exact witnesses for the twelve entries of the small-norm table. -/
namespace Paper20
open Paper7

/-- `F4N_base_le_20` is sharp at each positive Gaussian norm up to 20.
For norms 8 through 20, a word `S T(x) S` suffices except at norm 13,
where we append a second translation and inversion. -/
theorem F4N_base_attained (n : ℤ)
    (hn : n ∈ ([1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20] : List ℤ)) :
    ∃ g : SL2Mod8, ∃ P : SL2Zi, gnorm P.c = n ∧ (F4N g P) ^ 2 = baseBoundSq n := by
  obtain ⟨h1, h2, h4, h5⟩ := F4N_sharp_attained_N1_N2_N4_N5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | hn
  · obtain ⟨g, P, h, k, _⟩ := h1
    exact ⟨g, P, h, k⟩
  · obtain ⟨g, P, h, k, _⟩ := h2
    exact ⟨g, P, h, k⟩
  · obtain ⟨g, P, h, k, _⟩ := h4
    exact ⟨g, P, h, k⟩
  · obtain ⟨g, P, h, k, _⟩ := h5
    exact ⟨g, P, h, k⟩
  let witness : ℤ → SL2Mod8 × List SL2Zi.Gen
    | 8  => (⟨0, 1, 3, 2, by decide⟩, [.S, .T (-2, -2), .S])
    | 9  => (⟨0, 1, 3, 2, by decide⟩, [.S, .T ( 0, -3), .S])
    | 10 => (⟨1, 2, 1, 3, by decide⟩, [.S, .T (-1, -3), .S])
    | 13 => (⟨1, 6, 7, 6, by decide⟩, [.S, .T (-1, 1), .S, .T (-1, -3), .S])
    | 16 => (⟨0, 1, 3, 2, by decide⟩, [.S, .T ( 0, -4), .S])
    | 17 => (⟨1, 2, 5, 1, by decide⟩, [.S, .T (-1, -4), .S])
    | 18 => (⟨1, 1, 1, 2, by decide⟩, [.S, .T (-3, -3), .S])
    | _  => (⟨1, 2, 6, 3, by decide⟩, [.S, .T (-2, -4), .S]) -- n = 20
  refine ⟨(witness n).1, SL2Zi.wordMat (witness n).2, ?_⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [witness, F4N, SL2Zi.wordMat, SL2Zi.genMat, W4g_mul, W4g_S, W4g_T, W4g_one_mat] <;>
    decide

end Paper20
