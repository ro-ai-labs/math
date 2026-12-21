import Paper20.OneFiniteGrid
import Paper20.OneDefs

/-! Exact disk checks for the one-prime formula. Separate checks let the
kernel release memory between moduli. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : exactDisk (33,24) 28 (oneTarget (33,24)) = true := by decide +kernel
private lemma pass1 : exactDisk (-29,-22) 25 (oneTarget (-29,-22)) = true := by decide +kernel
private lemma pass2 : exactDisk (-29,-2) 20 (oneTarget (-29,-2)) = true := by decide +kernel
private lemma pass3 : exactDisk (17,16) 16 (oneTarget (17,16)) = true := by decide +kernel
private lemma pass4 : exactDisk (-19,8) 14 (oneTarget (-19,8)) = true := by decide +kernel
private lemma pass5 : exactDisk (-17,-6) 12 (oneTarget (-17,-6)) = true := by decide +kernel
private lemma pass6 : exactDisk (11,-2) 7 (oneTarget (11,-2)) = true := by decide +kernel
private lemma pass7 : exactDisk (3,-6) 4 (oneTarget (3,-6)) = true := by decide +kernel
private lemma pass8 : exactDisk (-3,-4) 3 (oneTarget (-3,-4)) = true := by decide +kernel

theorem one_batch0 :
    exactDisk (33,24) 28 (oneTarget (33,24)) = true ∧
    exactDisk (-29,-22) 25 (oneTarget (-29,-22)) = true ∧
    exactDisk (-29,-2) 20 (oneTarget (-29,-2)) = true ∧
    exactDisk (17,16) 16 (oneTarget (17,16)) = true ∧
    exactDisk (-19,8) 14 (oneTarget (-19,8)) = true ∧
    exactDisk (-17,-6) 12 (oneTarget (-17,-6)) = true ∧
    exactDisk (11,-2) 7 (oneTarget (11,-2)) = true ∧
    exactDisk (3,-6) 4 (oneTarget (3,-6)) = true ∧
    exactDisk (-3,-4) 3 (oneTarget (-3,-4)) = true :=
  ⟨pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8⟩

end Paper20
