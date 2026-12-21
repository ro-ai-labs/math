import Paper20.OneBatch0
import Paper20.OneBatch1
import Paper20.OneBatch2
import Paper20.OneBatch3

/-! Each of the remaining 33 disks satisfies the exact one-prime target,
including the two signed exceptions. -/
namespace Paper20
open Paper7

def oneDisks : List (GInt × ℕ) := [
  ((-37,-26),31), ((-21,-18),19), ((-19,8),14), ((-11,-8),9), ((-9,-2),6), ((3,-6),4),
  ((43,14),31), ((27,6),19), ((13,-16),14), ((13,4),9), ((7,6),6), ((-3,-4),3),
  ((-39,-12),28), ((29,12),22), ((21,8),15), ((9,12),10), ((1,-12),8),
  ((33,24),28), ((-29,-2),20), ((17,16),16), ((19,2),13), ((-7,4),5), ((1,8),5),
  ((-29,-22),25), ((-27,-16),22), ((23,14),19), ((-13,-14),13), ((9,-8),8),
  ((-33,-14),25), ((31,18),25), ((-19,-12),15), ((-17,-6),12), ((11,-2),7)]

theorem one_disk_verified (x : GInt × ℕ) (hx : x ∈ oneDisks) :
    exactDisk x.1 x.2 (oneTarget x.1) = true := by
  have hall : (oneDisks.all fun y => exactDisk y.1 y.2 (oneTarget y.1)) = true := by
    simp only [oneDisks,List.all_cons,List.all_nil,Bool.and_eq_true]
    exact ⟨one_batch3.1, one_batch3.2.2.1, one_batch0.2.2.2.2.1,
      one_batch3.2.2.2.2.2.1, one_batch2.2.2.2.2.2.2.1, one_batch0.2.2.2.2.2.2.2.1,
      one_batch2.1, one_batch2.2.2.1, one_batch1.2.2.2.2.1,
      one_batch2.2.2.2.2.2.1, one_batch3.2.2.2.2.2.2.2, one_batch0.2.2.2.2.2.2.2.2,
      one_batch1.1, one_batch3.2.1, one_batch1.2.2.2.1,
      one_batch1.2.2.2.2.2.1, one_batch3.2.2.2.2.2.2.1, one_batch0.1,
      one_batch0.2.2.1, one_batch0.2.2.2.1, one_batch3.2.2.2.2.1,
      one_batch2.2.2.2.2.2.2.2, one_batch1.2.2.2.2.2.2.2, one_batch0.2.1,
      one_batch1.2.2.1, one_batch3.2.2.2.1, one_batch2.2.2.2.2.1,
      one_batch1.2.2.2.2.2.2.1, one_batch1.2.1, one_batch2.2.1,
      one_batch2.2.2.2.1, one_batch0.2.2.2.2.2.1, one_batch0.2.2.2.2.2.2.1,
      trivial⟩
  exact List.all_eq_true.mp hall _ hx

end Paper20
