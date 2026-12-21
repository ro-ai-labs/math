import Paper20.ExactCover
import Paper20.ExactBatch0
import Paper20.ExactBatch1
import Paper20.ExactBatch2
import Paper20.ExactBatch3
import Paper20.ExactBatch4
import Paper20.ExactBatch5
import Paper20.ExactBatch6

/-! Membership in the residual table gives a verified upper bound. -/
namespace Paper20
open Paper7

theorem list_disk_verified (c : GInt) (k : ℤ) (n : ℕ) (h : (c,k,n) ∈ listDisks) :
    exactDisk c n (20*k) = true := by
  have hall : (listDisks.all fun t => exactDisk t.1 t.2.2 (20*t.2.1)) = true := by
    simp only [listDisks,List.all_cons,List.all_nil,Bool.and_eq_true]
    exact ⟨exact_batch0.1,exact_batch0.2.1,exact_batch0.2.2,
      exact_batch1.1,exact_batch1.2.1,exact_batch1.2.2,
      exact_batch2.1,exact_batch2.2.1,exact_batch2.2.2,
      exact_batch3.1,exact_batch3.2.1,exact_batch3.2.2,
      exact_batch4.1,exact_batch4.2.1,exact_batch4.2.2,
      exact_batch5.1,exact_batch5.2.1,exact_batch5.2.2,
      exact_batch6,trivial⟩
  exact List.all_eq_true.mp hall _ h

end Paper20
