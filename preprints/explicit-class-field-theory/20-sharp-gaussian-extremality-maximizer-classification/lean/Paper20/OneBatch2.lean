import Paper20.OneFiniteGrid
import Paper20.OneDefs

/-! Exact disk checks for the one-prime formula. Separate checks let the
kernel release memory between moduli. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : exactDisk (43,14) 31 (oneTarget (43,14)) = true := by decide +kernel
private lemma pass1 : exactDisk (31,18) 25 (oneTarget (31,18)) = true := by decide +kernel
private lemma pass2 : exactDisk (27,6) 19 (oneTarget (27,6)) = true := by decide +kernel
private lemma pass3 : exactDisk (-19,-12) 15 (oneTarget (-19,-12)) = true := by decide +kernel
private lemma pass4 : exactDisk (-13,-14) 13 (oneTarget (-13,-14)) = true := by decide +kernel
private lemma pass5 : exactDisk (13,4) 9 (oneTarget (13,4)) = true := by decide +kernel
private lemma pass6 : exactDisk (-9,-2) 6 (oneTarget (-9,-2)) = true := by decide +kernel
private lemma pass7 : exactDisk (-7,4) 5 (oneTarget (-7,4)) = true := by decide +kernel

theorem one_batch2 :
    exactDisk (43,14) 31 (oneTarget (43,14)) = true ∧
    exactDisk (31,18) 25 (oneTarget (31,18)) = true ∧
    exactDisk (27,6) 19 (oneTarget (27,6)) = true ∧
    exactDisk (-19,-12) 15 (oneTarget (-19,-12)) = true ∧
    exactDisk (-13,-14) 13 (oneTarget (-13,-14)) = true ∧
    exactDisk (13,4) 9 (oneTarget (13,4)) = true ∧
    exactDisk (-9,-2) 6 (oneTarget (-9,-2)) = true ∧
    exactDisk (-7,4) 5 (oneTarget (-7,4)) = true :=
  ⟨pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7⟩

end Paper20
