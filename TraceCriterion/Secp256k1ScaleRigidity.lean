import TraceCriterion.NoncubeGroundRigidity
import TraceCriterion.Secp256k1MarkedReconstruction

/-! Equality of the ground counts detects equality of the entire tower for marked secp256k1 scales. -/
namespace TraceCriterion.Secp256k1ScaleRigidity

open MarkedScales Secp256k1 DegreeFiveWeilBridge WeilTraceReconstruction ArbitraryScaleReconstruction

/-- At every two nonsingular cubed scales, equality of the two prime-field counts
is equivalent to equality of their zeta series. Only the usual individual genus-two
Weil data are needed. -/
theorem zeta_iff_ground {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (cc : ∃ l : F, l^3=c) (cd : ∃ l : F, l^3=d)
    (wc : GenusTwoWeilRoots p (chartTrace (7:F) c)) (wd : GenusTwoWeilRoots p (chartTrace (7:F) d)) :
    ExtensionAgreement.zetaSeries p 1 7 c = ExtensionAgreement.zetaSeries p 1 7 d ↔
      sexticPoints (7:F) c = sexticPoints (7:F) d :=
  NoncubeGroundRigidity.zeta_iff_ground (by decide) (by decide)
    (by decide) hc hc1 (NoncubeGroundRigidity.noncube_ratio_of_cube (by decide)
      (fun ⟨x,h⟩ => seven_noncube x h) hc cc)
    (by decide) hd hd1 (NoncubeGroundRigidity.noncube_ratio_of_cube (by decide)
      (fun ⟨x,h⟩ => seven_noncube x h) hd cd) wc wd

end TraceCriterion.Secp256k1ScaleRigidity
