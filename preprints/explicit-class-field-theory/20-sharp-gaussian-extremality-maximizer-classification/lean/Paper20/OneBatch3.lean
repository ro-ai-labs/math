import Paper20.OneFiniteGrid
import Paper20.OneDefs

/-! Exact disk checks for the one-prime formula. Separate checks let the
kernel release memory between moduli. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : exactDisk (-37,-26) 31 (oneTarget (-37,-26)) = true := by decide +kernel
private lemma pass1 : exactDisk (29,12) 22 (oneTarget (29,12)) = true := by decide +kernel
private lemma pass2 : exactDisk (-21,-18) 19 (oneTarget (-21,-18)) = true := by decide +kernel
private lemma pass3 : exactDisk (23,14) 19 (oneTarget (23,14)) = true := by decide +kernel
private lemma pass4 : exactDisk (19,2) 13 (oneTarget (19,2)) = true := by decide +kernel
private lemma pass5 : exactDisk (-11,-8) 9 (oneTarget (-11,-8)) = true := by decide +kernel
private lemma pass6 : exactDisk (1,-12) 8 (oneTarget (1,-12)) = true := by decide +kernel
private lemma pass7 : exactDisk (7,6) 6 (oneTarget (7,6)) = true := by decide +kernel

theorem one_batch3 :
    exactDisk (-37,-26) 31 (oneTarget (-37,-26)) = true ∧
    exactDisk (29,12) 22 (oneTarget (29,12)) = true ∧
    exactDisk (-21,-18) 19 (oneTarget (-21,-18)) = true ∧
    exactDisk (23,14) 19 (oneTarget (23,14)) = true ∧
    exactDisk (19,2) 13 (oneTarget (19,2)) = true ∧
    exactDisk (-11,-8) 9 (oneTarget (-11,-8)) = true ∧
    exactDisk (1,-12) 8 (oneTarget (1,-12)) = true ∧
    exactDisk (7,6) 6 (oneTarget (7,6)) = true :=
  ⟨pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7⟩

end Paper20
