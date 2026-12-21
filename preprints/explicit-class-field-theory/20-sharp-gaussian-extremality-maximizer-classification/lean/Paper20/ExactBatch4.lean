import Paper20.OneFiniteGrid

/-! Residual checks at multiples of five. Each disk contains a nearest
representative of every residue class. -/
namespace Paper20
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private lemma pass0 : exactDisk (55,10) 39 140 = true := by decide +kernel
private lemma pass1 : exactDisk (-45,10) 32 100 = true := by decide +kernel
private lemma pass2 : exactDisk (-25,10) 19 80 = true := by decide +kernel

theorem exact_batch4 :
    exactDisk (55,10) 39 140 = true ∧
    exactDisk (-45,10) 32 100 = true ∧
    exactDisk (-25,10) 19 80 = true :=
  ⟨pass0, pass1, pass2⟩

end Paper20
