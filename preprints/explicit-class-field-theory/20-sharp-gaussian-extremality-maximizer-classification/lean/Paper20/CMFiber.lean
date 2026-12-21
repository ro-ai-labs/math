import Paper20.CMWord

namespace Paper20
open Paper7 Complex
open scoped PeriodPair

theorem cm_end_embed (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁) (a : GInt) :
    cmEnd L (cmEmbed a) := by
  intro t ht
  have hi := (cm_lattice_i L hs t).mpr ht
  have h := add_mem (L.lattice.smul_mem a.1 ht) (L.lattice.smul_mem a.2 hi)
  rw [zsmul_eq_mul,zsmul_eq_mul] at h
  simpa only [cmEmbed,add_mul,mul_assoc] using h

end Paper20
