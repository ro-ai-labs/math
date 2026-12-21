import Paper20.DirectionalGrid

/-! Separate reductions keep the kernel's working memory bounded. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : dirDisk ((17, 24), 20) = true := by decide +kernel
private lemma pass1 : dirDisk ((29, 4), 20) = true := by decide +kernel
private lemma pass2 : dirDisk ((25, 12), 19) = true := by decide +kernel
private lemma pass3 : dirDisk ((13, 24), 19) = true := by decide +kernel
private lemma pass4 : dirDisk ((-25, 6), 18) = true := by decide +kernel
private lemma pass5 : dirDisk ((19, 14), 16) = true := by decide +kernel
private lemma pass6 : dirDisk ((-19, 12), 15) = true := by decide +kernel
private lemma pass7 : dirDisk ((-17, 14), 15) = true := by decide +kernel
private lemma pass8 : dirDisk ((21, 4), 15) = true := by decide +kernel
private lemma pass9 : dirDisk ((15, 14), 14) = true := by decide +kernel
private lemma pass10 : dirDisk ((-11, 16), 13) = true := by decide +kernel
private lemma pass11 : dirDisk ((-5, 18), 13) = true := by decide +kernel
private lemma pass12 : dirDisk ((11, 10), 10) = true := by decide +kernel
private lemma pass13 : dirDisk ((-7, 12), 9) = true := by decide +kernel
private lemma pass14 : dirDisk ((-3, 12), 8) = true := by decide +kernel
private lemma pass15 : dirDisk ((-11, 4), 8) = true := by decide +kernel
private lemma pass16 : dirDisk ((9, 4), 6) = true := by decide +kernel
private lemma pass17 : dirDisk ((9, 0), 6) = true := by decide +kernel
private lemma pass18 : dirDisk ((-5, 2), 3) = true := by decide +kernel
private lemma pass19 : dirDisk ((-3, 0), 2) = true := by decide +kernel

theorem dir_batch_5 : (dirWork 5).all dirDisk = true := by
  simp only [dirWork, show (5:ℕ) ≠ 0 by decide, show (5:ℕ) ≠ 1 by decide, show (5:ℕ) ≠ 2 by decide, show (5:ℕ) ≠ 3 by decide, show (5:ℕ) ≠ 4 by decide, ite_false, ite_true, List.all_cons, List.all_nil,
    pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, Bool.and_self]

end Paper20
