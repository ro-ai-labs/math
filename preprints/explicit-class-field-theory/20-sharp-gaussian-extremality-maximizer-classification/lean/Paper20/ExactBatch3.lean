import Paper20.OneFiniteGrid

/-! Residual checks at multiples of five. Each disk contains a nearest
representative of every residue class. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : exactDisk (-65,10) 46 160 = true := by decide +kernel
private lemma pass1 : exactDisk (25,20) 22 100 = true := by decide +kernel
private lemma pass2 : exactDisk (25,0) 17 60 = true := by decide +kernel

theorem exact_batch3 :
    exactDisk (-65,10) 46 160 = true ∧
    exactDisk (25,20) 22 100 = true ∧
    exactDisk (25,0) 17 60 = true :=
  ⟨pass0, pass1, pass2⟩

end Paper20
