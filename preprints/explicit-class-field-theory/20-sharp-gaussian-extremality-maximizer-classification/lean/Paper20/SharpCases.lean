import Paper20.SharpGrid
import Paper20.SharpReal

/-! The filter leaves 56 primary moduli. Each pair below gives a modulus and
a radius whose integer square contains the nearest-division disk. The kernel
checks both that the list covers the requested region and that every reduced
column passes. The batches distribute the reduction work across proof tasks. -/

namespace Paper20
open Paper7

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private abbrev Cell := GInt × ℕ
private def checkCell (p : Cell) : Bool :=
  grid p.1 p.2 && decide (gnorm p.1 < 2 * ((p.2:ℤ)+1)^2)

private def batch1 : List Cell :=
  [((37, 0), 26)]

private def batch2 : List Cell :=
  [((29, 0), 20), ((9, 4), 6)]

private def batch3 : List Cell :=
  [((27, -2), 19), ((11, -2), 7), ((7, 6), 6)]

private def batch4 : List Cell :=
  [((27, 2), 19), ((11, 2), 7), ((9, 0), 6)]

private def batch5 : List Cell :=
  [((-27, 0), 19), ((-11, 4), 8), ((7, 2), 5)]

private def batch6 : List Cell :=
  [((25, 0), 17), ((-13, 2), 9), ((-7, -8), 7), ((5, 4), 4)]

private def batch7 : List Cell :=
  [((23, -2), 16), ((13, 4), 9), ((-11, -4), 8), ((-9, 2), 6)]

private def batch8 : List Cell :=
  [((23, 2), 16), ((-13, -2), 9), ((9, -8), 8), ((-9, -2), 6)]

private def batch9 : List Cell :=
  [((-23, 0), 16), ((13, -4), 9), ((9, 8), 8), ((7, -2), 5), ((5, 0), 3)]

private def batch10 : List Cell :=
  [((21, -4), 15), ((15, 2), 10), ((11, 6), 8), ((5, -8), 6)]

private def batch11 : List Cell :=
  [((21, 4), 15), ((-15, 0), 10), ((11, -6), 8), ((9, -4), 6)]

private def batch12 : List Cell :=
  [((-21, -2), 14), ((17, 0), 12), ((-11, 0), 7), ((7, -6), 6)]

private def batch13 : List Cell :=
  [((-21, 2), 14), ((15, -2), 10), ((13, 0), 9), ((5, 8), 6)]

private def batch14 : List Cell :=
  [((21, 0), 14), ((-19, 0), 13), ((-7, 8), 7)]

private def batch15 : List Cell :=
  [((19, -6), 14), ((19, -2), 13), ((-9, -6), 7), ((-7, 0), 4)]

private def batch16 : List Cell :=
  [((19, 6), 14), ((19, 2), 13), ((-9, 6), 7), ((5, -4), 4)]

private def cells :=
  batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++
  batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16

private lemma covered (c : GInt) (hc : IsPrimary c)
    (hl : 1 ≤ MVal c) (hu : MVal c ≤ 11) (hz : gridCut (MVal c) ≤ gnorm c) :
    ∃ p ∈ cells, p.1 = c := by
  have table : ∀ i : Fin 89, ∀ j : Fin 45,
      let z : GInt := ((i:ℤ)-43,(j:ℤ)-22)
      IsPrimary z → 1 ≤ MVal z → MVal z ≤ 11 → gridCut (MVal z) ≤ gnorm z →
      cells.any (fun p => p.1 == z) = true := by decide +kernel
  have h := hu
  unfold MVal at h
  obtain ⟨h4,h2⟩ := primary_coords c hc
  have hsa := le_abs_self c.2
  have hsb := neg_le_abs c.2
  have hxa := le_abs_self (c.1-c.2-1)
  have hxb := neg_le_abs (c.1-c.2-1)
  have hya := le_abs_self (-c.1-c.2+1)
  have hyb := neg_le_abs (-c.1-c.2+1)
  let i : Fin 89 := ⟨(c.1+43).toNat, by omega⟩
  let j : Fin 45 := ⟨(c.2+22).toNat, by omega⟩
  have he : (((i:ℤ)-43,(j:ℤ)-22) : GInt) = c := by ext <;> simp only [i,j] <;> omega
  have ht := table i j
  dsimp only at ht
  rw [he] at ht
  obtain ⟨p,hp,hpc⟩ := List.any_eq_true.mp (ht hc hl hu hz)
  exact ⟨p,hp,eq_of_beq hpc⟩

private theorem pass1 : batch1.all checkCell = true := by decide +kernel
private theorem pass2 : batch2.all checkCell = true := by decide +kernel
private theorem pass3 : batch3.all checkCell = true := by decide +kernel
private theorem pass4 : batch4.all checkCell = true := by decide +kernel
private theorem pass5 : batch5.all checkCell = true := by decide +kernel
private theorem pass6 : batch6.all checkCell = true := by decide +kernel
private theorem pass7 : batch7.all checkCell = true := by decide +kernel
private theorem pass8 : batch8.all checkCell = true := by decide +kernel
private theorem pass9 : batch9.all checkCell = true := by decide +kernel
private theorem pass10 : batch10.all checkCell = true := by decide +kernel
private theorem pass11 : batch11.all checkCell = true := by decide +kernel
private theorem pass12 : batch12.all checkCell = true := by decide +kernel
private theorem pass13 : batch13.all checkCell = true := by decide +kernel
private theorem pass14 : batch14.all checkCell = true := by decide +kernel
private theorem pass15 : batch15.all checkCell = true := by decide +kernel
private theorem pass16 : batch16.all checkCell = true := by decide +kernel

private theorem cells_ok : cells.all checkCell = true := by
  simp only [cells, List.all_append,
    pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10,
    pass11, pass12, pass13, pass14, pass15, pass16, Bool.and_self]

/-- Every residual modulus has a checked grid containing its reduced columns. -/
theorem sharp_cells (c : GInt) (hc : IsPrimary c)
    (hl : 1 ≤ MVal c) (hu : MVal c ≤ 11) (hz : gridCut (MVal c) ≤ gnorm c) :
    ∃ n : ℕ, gnorm c < 2 * ((n:ℤ)+1)^2 ∧ grid c n = true := by
  obtain ⟨p,hp,rfl⟩ := covered c hc hl hu hz
  have h := List.all_eq_true.mp cells_ok p hp
  simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨p.2,h.2,h.1⟩

end Paper20
