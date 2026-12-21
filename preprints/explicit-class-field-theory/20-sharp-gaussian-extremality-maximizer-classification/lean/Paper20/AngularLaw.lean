import Paper20.AngularFive
import Paper20.AngularCut
import Paper20.AngularUpper
import Paper20.AngularTableProfiles

/-! Uniform approximation of the second maximum by the twelve profiles. -/
namespace Paper20
open Paper7

theorem disk_small_split (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : 5 < gnorm M.c) (ho : ¬ InS5 M.a M.c) (hu : P.c ≠ (0,0))
    (hd : (P.inv * M).c ≠ (0,0)) (h4 : gnorm P.c * gnorm (P.inv * M).c ≤ 4) :
    |(KPlusMat M : ℝ)| ≤ |(M.c.2:ℝ)|/4 + 1 := by
  have hh := (dir_small M P ha hc hn ho hu hd h4).1
  unfold dirBase eps4 at hh
  have ht : 4 * |KPlusMat M| ≤ |M.c.2| + 4 := by have := abs_nonneg M.c.2; split at hh <;> omega
  have hr : 4 * |(KPlusMat M:ℝ)| ≤ |(M.c.2:ℝ)| + 4 := by exact_mod_cast ht
  linarith

/-- The angular estimate at every primary multiple of five of length above 14.
The left hand side uses the original matrix supremum. -/
theorem angular_error (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2)
    (hN : 196 < gnorm c) :
    |diskMax c - (angularProfileValue (angularProfileIndex (angularMask (angularFold c)))
      |(c.1:ℝ)| |(c.2:ℝ)|)| ≤ 3/4*(1+Real.sqrt 37) := by
  rw [← angular_support_profile]
  have h37 : 6 ≤ Real.sqrt 37 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hn : 5 < gnorm c := by omega
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add, add_comm, disk_le_iff c hc hn]
    rintro M ha rfl ho
    have hz : M.c ≠ (0,0) := (gnorm_pos_iff M.c).mp (by omega)
    obtain ⟨P, hnz, hs⟩ := exists_short_gaussian_vector M.a M.c hz
    obtain ⟨hu, hd⟩ := short_vector_both_nonzero M P (by omega) hnz hs
    have hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
    rw [← hQ] at hd hs
    by_cases h4 : gnorm P.c * gnorm (P.inv * M).c ≤ 4

    · exact (disk_small_split M P ha hc hn ho hu hd h4).trans
        (add_le_add (angular_B_le _) (by linarith))
    by_cases h37' : 37 < gnorm P.c * gnorm (P.inv * M).c
    · exact (angular_cut M P ha hc hr hi hu hd h37' hs).trans (by linarith)
    exact angular_upper M P ha hc hr hi (by omega) (by omega)
  rw [sub_le_iff_le_add, add_comm]
  apply angularSupport_le _ _ (angular_five _ hc hr hi hN)
    (by linarith [disk_base c hc hn])
  intro w hw hd
  have hw' : gnorm w = 5 ∨ gnorm w = 9 ∨ gnorm w = 13 ∨ gnorm w = 17 ∨ gnorm w = 37 := by
    simp only [angularDirect, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact (disk_direct _ _ hc hN hw' hd).trans (by linarith)

end Paper20
