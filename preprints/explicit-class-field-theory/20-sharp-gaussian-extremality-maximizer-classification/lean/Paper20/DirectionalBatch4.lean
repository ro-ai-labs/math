import Paper20.DirectionalGrid

/-! Separate reductions keep the kernel's working memory bounded. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : dirDisk ((-27, 12), 20) = true := by decide +kernel
private lemma pass1 : dirDisk ((19, 22), 20) = true := by decide +kernel
private lemma pass2 : dirDisk ((-17, 22), 19) = true := by decide +kernel
private lemma pass3 : dirDisk ((-27, 4), 19) = true := by decide +kernel
private lemma pass4 : dirDisk ((23, 14), 19) = true := by decide +kernel
private lemma pass5 : dirDisk ((23, 2), 16) = true := by decide +kernel
private lemma pass6 : dirDisk ((-13, 18), 15) = true := by decide +kernel
private lemma pass7 : dirDisk ((-21, 6), 15) = true := by decide +kernel
private lemma pass8 : dirDisk ((21, 0), 14) = true := by decide +kernel
private lemma pass9 : dirDisk ((-3, 20), 14) = true := by decide +kernel
private lemma pass10 : dirDisk ((1, 20), 14) = true := by decide +kernel
private lemma pass11 : dirDisk ((3, 18), 12) = true := by decide +kernel
private lemma pass12 : dirDisk ((9, 12), 10) = true := by decide +kernel
private lemma pass13 : dirDisk ((-11, 8), 9) = true := by decide +kernel
private lemma pass14 : dirDisk ((13, 0), 9) = true := by decide +kernel
private lemma pass15 : dirDisk ((11, 2), 7) = true := by decide +kernel
private lemma pass16 : dirDisk ((-1, 10), 7) = true := by decide +kernel
private lemma pass17 : dirDisk ((1, 8), 5) = true := by decide +kernel
private lemma pass18 : dirDisk ((3, 6), 4) = true := by decide +kernel

theorem dir_batch_4 : (dirWork 4).all dirDisk = true := by
  simp only [dirWork, show (4:ℕ) ≠ 0 by decide, show (4:ℕ) ≠ 1 by decide, show (4:ℕ) ≠ 2 by decide, show (4:ℕ) ≠ 3 by decide, ite_false, ite_true, List.all_cons, List.all_nil,
    pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, Bool.and_self]

end Paper20
