import Paper20.DirectionalGrid

/-! Separate reductions keep the kernel's working memory bounded. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : dirDisk ((-25, 26), 25) = true := by decide +kernel
private lemma pass1 : dirDisk ((-15, 24), 20) = true := by decide +kernel
private lemma pass2 : dirDisk ((-9, 26), 19) = true := by decide +kernel
private lemma pass3 : dirDisk ((7, 26), 19) = true := by decide +kernel
private lemma pass4 : dirDisk ((23, 6), 16) = true := by decide +kernel
private lemma pass5 : dirDisk ((-23, 0), 16) = true := by decide +kernel
private lemma pass6 : dirDisk ((3, 22), 15) = true := by decide +kernel
private lemma pass7 : dirDisk ((19, 10), 15) = true := by decide +kernel
private lemma pass8 : dirDisk ((17, 12), 14) = true := by decide +kernel
private lemma pass9 : dirDisk ((-9, 18), 14) = true := by decide +kernel
private lemma pass10 : dirDisk ((-19, 0), 13) = true := by decide +kernel
private lemma pass11 : dirDisk ((-1, 18), 12) = true := by decide +kernel
private lemma pass12 : dirDisk ((-1, 14), 9) = true := by decide +kernel
private lemma pass13 : dirDisk ((-13, 2), 9) = true := by decide +kernel
private lemma pass14 : dirDisk ((1, 12), 8) = true := by decide +kernel
private lemma pass15 : dirDisk ((-9, 6), 7) = true := by decide +kernel
private lemma pass16 : dirDisk ((-9, 2), 6) = true := by decide +kernel
private lemma pass17 : dirDisk ((-5, 6), 5) = true := by decide +kernel
private lemma pass18 : dirDisk ((5, 0), 3) = true := by decide +kernel
private lemma pass19 : dirDisk ((3, 2), 2) = true := by decide +kernel

theorem dir_batch_1 : (dirWork 1).all dirDisk = true := by
  simp only [dirWork, show (1:ℕ) ≠ 0 by decide, ite_false, ite_true, List.all_cons, List.all_nil,
    pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, Bool.and_self]

end Paper20
