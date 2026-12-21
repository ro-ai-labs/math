import Paper20.OneFiniteGrid

/-! At the largest remaining modulus the comparison uses 121 rows.
Check eleven strips separately to bound the kernel's working memory. -/
namespace Paper20
open Paper7
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private def divides (c k : GInt) : Bool := (divmodNearest k c).2 == (0,0)

private def test (c k : GInt) (target : ℤ) : Bool :=
  if 2*gnorm k > gnorm c then true else
  match gridLong c k with
  | none => true
  | some v => 5 * |v| ≤ target ||
    divides c (gsub k (-1,0)) || divides c (gsub k (0,1)) || divides c (gsub k (0,-1)) ||
    divides c (gsub (gmul (0,2) k) (1,0)) || divides c (gsub (gmul (0,-2) k) (1,0))

private def axis (n : ℕ) := (List.range (2*n+1)).map fun i => (i:ℤ)-(n:ℤ)

private def row (c : GInt) (n : ℕ) (target i : ℤ) :=
  (axis n).all fun j => test c (i,j) target

private lemma by_rows (c : GInt) (n : ℕ) (target : ℤ)
    (h : gnorm c < 2 * ((n:ℤ)+1)^2) (hr : (axis n).all (row c n target) = true) :
    exactDisk c n target = true := by
  simp only [exactDisk,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨h,hr⟩

private abbrev line := row (85,0) 60 160

private lemma pass0 : [-60,-59,-58,-57,-56,-55,-54,-53,-52,-51,-50].all line = true := by decide +kernel
private lemma pass1 : [-49,-48,-47,-46,-45,-44,-43,-42,-41,-40,-39].all line = true := by decide +kernel
private lemma pass2 : [-38,-37,-36,-35,-34,-33,-32,-31,-30,-29,-28].all line = true := by decide +kernel
private lemma pass3 : [-27,-26,-25,-24,-23,-22,-21,-20,-19,-18,-17].all line = true := by decide +kernel
private lemma pass4 : [-16,-15,-14,-13,-12,-11,-10,-9,-8,-7,-6].all line = true := by decide +kernel
private lemma pass5 : [-5,-4,-3,-2,-1,0,1,2,3,4,5].all line = true := by decide +kernel
private lemma pass6 : [6,7,8,9,10,11,12,13,14,15,16].all line = true := by decide +kernel
private lemma pass7 : [17,18,19,20,21,22,23,24,25,26,27].all line = true := by decide +kernel
private lemma pass8 : [28,29,30,31,32,33,34,35,36,37,38].all line = true := by decide +kernel
private lemma pass9 : [39,40,41,42,43,44,45,46,47,48,49].all line = true := by decide +kernel
private lemma pass10 : [50,51,52,53,54,55,56,57,58,59,60].all line = true := by decide +kernel

theorem exact_batch6 :
    exactDisk (85,0) 60 160 = true := by
  apply by_rows _ _ _ (by decide)
  have he : axis 60 =
      [-60,-59,-58,-57,-56,-55,-54,-53,-52,-51,-50] ++
      [-49,-48,-47,-46,-45,-44,-43,-42,-41,-40,-39] ++
      [-38,-37,-36,-35,-34,-33,-32,-31,-30,-29,-28] ++
      [-27,-26,-25,-24,-23,-22,-21,-20,-19,-18,-17] ++
      [-16,-15,-14,-13,-12,-11,-10,-9,-8,-7,-6] ++
      [-5,-4,-3,-2,-1,0,1,2,3,4,5] ++
      [6,7,8,9,10,11,12,13,14,15,16] ++
      [17,18,19,20,21,22,23,24,25,26,27] ++
      [28,29,30,31,32,33,34,35,36,37,38] ++
      [39,40,41,42,43,44,45,46,47,48,49] ++
      [50,51,52,53,54,55,56,57,58,59,60] := by decide +kernel
  change (axis 60).all line = true
  rw [he]
  simp only [List.all_append,pass0,pass1,pass2,pass3,pass4,pass5,
    pass6,pass7,pass8,pass9,pass10,Bool.and_self]

end Paper20
