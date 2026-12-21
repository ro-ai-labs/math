import Paper20.OneFiniteGrid

/-! Residual checks at multiples of five. Each disk contains a nearest
representative of every residue class. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : exactDisk (-55,20) 41 140 = true := by decide +kernel
private lemma pass1 : exactDisk (45,0) 31 120 = true := by decide +kernel
private lemma pass2 : exactDisk (-15,20) 17 100 = true := by decide +kernel

theorem exact_batch5 :
    exactDisk (-55,20) 41 140 = true ∧
    exactDisk (45,0) 31 120 = true ∧
    exactDisk (-15,20) 17 100 = true :=
  ⟨pass0, pass1, pass2⟩

end Paper20
