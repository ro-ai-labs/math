import Paper20.DirectionalGrid

/-! Separate reductions keep the kernel's working memory bounded. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : dirDisk ((-31, 4), 22) = true := by decide +kernel
private lemma pass1 : dirDisk ((29, 0), 20) = true := by decide +kernel
private lemma pass2 : dirDisk ((27, 6), 19) = true := by decide +kernel
private lemma pass3 : dirDisk ((-27, 0), 19) = true := by decide +kernel
private lemma pass4 : dirDisk ((25, 0), 17) = true := by decide +kernel
private lemma pass5 : dirDisk ((7, 22), 16) = true := by decide +kernel
private lemma pass6 : dirDisk ((21, 8), 15) = true := by decide +kernel
private lemma pass7 : dirDisk ((9, 20), 15) = true := by decide +kernel
private lemma pass8 : dirDisk ((11, 18), 14) = true := by decide +kernel
private lemma pass9 : dirDisk ((13, 16), 14) = true := by decide +kernel
private lemma pass10 : dirDisk ((19, 2), 13) = true := by decide +kernel
private lemma pass11 : dirDisk ((17, 8), 13) = true := by decide +kernel
private lemma pass12 : dirDisk ((-13, 10), 11) = true := by decide +kernel
private lemma pass13 : dirDisk ((-9, 10), 9) = true := by decide +kernel
private lemma pass14 : dirDisk ((7, 10), 8) = true := by decide +kernel
private lemma pass15 : dirDisk ((-11, 0), 7) = true := by decide +kernel
private lemma pass16 : dirDisk ((5, 8), 6) = true := by decide +kernel
private lemma pass17 : dirDisk ((-3, 8), 6) = true := by decide +kernel
private lemma pass18 : dirDisk ((5, 4), 4) = true := by decide +kernel

theorem dir_batch_2 : (dirWork 2).all dirDisk = true := by
  simp only [dirWork, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide, ite_false, ite_true, List.all_cons, List.all_nil,
    pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, Bool.and_self]

end Paper20
