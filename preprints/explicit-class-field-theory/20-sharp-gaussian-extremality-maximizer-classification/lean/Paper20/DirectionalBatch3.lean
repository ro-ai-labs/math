import Paper20.DirectionalGrid

/-! Separate reductions keep the kernel's working memory bounded. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : dirDisk ((-23, 20), 21) = true := by decide +kernel
private lemma pass1 : dirDisk ((21, 20), 20) = true := by decide +kernel
private lemma pass2 : dirDisk ((-21, 18), 19) = true := by decide +kernel
private lemma pass3 : dirDisk ((27, 2), 19) = true := by decide +kernel
private lemma pass4 : dirDisk ((-21, 14), 17) = true := by decide +kernel
private lemma pass5 : dirDisk ((17, 16), 16) = true := by decide +kernel
private lemma pass6 : dirDisk ((-11, 20), 16) = true := by decide +kernel
private lemma pass7 : dirDisk ((-15, 16), 15) = true := by decide +kernel
private lemma pass8 : dirDisk ((-21, 2), 14) = true := by decide +kernel
private lemma pass9 : dirDisk ((5, 20), 14) = true := by decide +kernel
private lemma pass10 : dirDisk ((-17, 10), 13) = true := by decide +kernel
private lemma pass11 : dirDisk ((9, 16), 12) = true := by decide +kernel
private lemma pass12 : dirDisk ((15, 2), 10) = true := by decide +kernel
private lemma pass13 : dirDisk ((13, 4), 9) = true := by decide +kernel
private lemma pass14 : dirDisk ((11, 6), 8) = true := by decide +kernel
private lemma pass15 : dirDisk ((-5, 10), 7) = true := by decide +kernel
private lemma pass16 : dirDisk ((3, 10), 7) = true := by decide +kernel
private lemma pass17 : dirDisk ((-7, 4), 5) = true := by decide +kernel
private lemma pass18 : dirDisk ((-7, 0), 4) = true := by decide +kernel

theorem dir_batch_3 : (dirWork 3).all dirDisk = true := by
  simp only [dirWork, show (3:ℕ) ≠ 0 by decide, show (3:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 2 by decide, ite_false, ite_true, List.all_cons, List.all_nil,
    pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, Bool.and_self]

end Paper20
