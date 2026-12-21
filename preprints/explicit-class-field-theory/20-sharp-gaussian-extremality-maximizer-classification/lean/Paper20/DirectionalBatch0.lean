import Paper20.DirectionalGrid

/-! Separate reductions keep the kernel's working memory bounded. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : dirDisk ((-43, 0), 30) = true := by decide +kernel
private lemma pass1 : dirDisk ((-19, 20), 19) = true := by decide +kernel
private lemma pass2 : dirDisk ((-25, 10), 19) = true := by decide +kernel
private lemma pass3 : dirDisk ((13, 20), 16) = true := by decide +kernel
private lemma pass4 : dirDisk ((15, 18), 16) = true := by decide +kernel
private lemma pass5 : dirDisk ((-5, 22), 15) = true := by decide +kernel
private lemma pass6 : dirDisk ((-1, 22), 15) = true := by decide +kernel
private lemma pass7 : dirDisk ((-7, 20), 14) = true := by decide +kernel
private lemma pass8 : dirDisk ((-19, 8), 14) = true := by decide +kernel
private lemma pass9 : dirDisk ((19, 6), 14) = true := by decide +kernel
private lemma pass10 : dirDisk ((-17, 6), 12) = true := by decide +kernel
private lemma pass11 : dirDisk ((15, 10), 12) = true := by decide +kernel
private lemma pass12 : dirDisk ((5, 12), 9) = true := by decide +kernel
private lemma pass13 : dirDisk ((9, 8), 8) = true := by decide +kernel
private lemma pass14 : dirDisk ((-7, 8), 7) = true := by decide +kernel
private lemma pass15 : dirDisk ((7, 6), 6) = true := by decide +kernel
private lemma pass16 : dirDisk ((7, 2), 5) = true := by decide +kernel
private lemma pass17 : dirDisk ((-3, 4), 3) = true := by decide +kernel
private lemma pass18 : dirDisk ((1, 4), 2) = true := by decide +kernel

theorem dir_batch_0 : (dirWork 0).all dirDisk = true := by
  simp only [dirWork, ite_true, List.all_cons, List.all_nil,
    pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, Bool.and_self]

end Paper20
