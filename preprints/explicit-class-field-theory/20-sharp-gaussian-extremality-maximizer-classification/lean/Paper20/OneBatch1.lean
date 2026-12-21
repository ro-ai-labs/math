import Paper20.OneFiniteGrid
import Paper20.OneDefs

/-! Exact disk checks for the one-prime formula. Separate checks let the
kernel release memory between moduli. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : exactDisk (-39,-12) 28 (oneTarget (-39,-12)) = true := by decide +kernel
private lemma pass1 : exactDisk (-33,-14) 25 (oneTarget (-33,-14)) = true := by decide +kernel
private lemma pass2 : exactDisk (-27,-16) 22 (oneTarget (-27,-16)) = true := by decide +kernel
private lemma pass3 : exactDisk (21,8) 15 (oneTarget (21,8)) = true := by decide +kernel
private lemma pass4 : exactDisk (13,-16) 14 (oneTarget (13,-16)) = true := by decide +kernel
private lemma pass5 : exactDisk (9,12) 10 (oneTarget (9,12)) = true := by decide +kernel
private lemma pass6 : exactDisk (9,-8) 8 (oneTarget (9,-8)) = true := by decide +kernel
private lemma pass7 : exactDisk (1,8) 5 (oneTarget (1,8)) = true := by decide +kernel

theorem one_batch1 :
    exactDisk (-39,-12) 28 (oneTarget (-39,-12)) = true ∧
    exactDisk (-33,-14) 25 (oneTarget (-33,-14)) = true ∧
    exactDisk (-27,-16) 22 (oneTarget (-27,-16)) = true ∧
    exactDisk (21,8) 15 (oneTarget (21,8)) = true ∧
    exactDisk (13,-16) 14 (oneTarget (13,-16)) = true ∧
    exactDisk (9,12) 10 (oneTarget (9,12)) = true ∧
    exactDisk (9,-8) 8 (oneTarget (9,-8)) = true ∧
    exactDisk (1,8) 5 (oneTarget (1,8)) = true :=
  ⟨pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7⟩

end Paper20
