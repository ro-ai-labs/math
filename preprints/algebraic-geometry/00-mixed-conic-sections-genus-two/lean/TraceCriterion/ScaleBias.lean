import TraceCriterion.StandardCount

/-! Exact fixed-scale bias and the numerical threshold in Theorem 4.2. -/
namespace TraceCriterion.ScaleBias

open MarkedScales Secp256k1

private abbrev L : ℕ := (p-1)/3

noncomputable def bias (c : CubeOrbit F) : ℚ := (marked 7 c : ℚ)/L - 1/2

private theorem scale_count : Nat.card (CubeOrbit F) = L := by
  have h : 3 ∣ p-1 := ⟨(p-1)/3, by decide⟩
  have k : 3 ∣ Fintype.card F-1 := by simpa only [ZMod.card] using h
  exact (orbit_card (F:=F) k).trans (congrArg (fun z : ℕ => (z-1)/3) (ZMod.card p))

private theorem bias_algebra (v : ℕ) (e t : ℤ)
    (h : 6*(v:ℤ) = (p:ℤ)+e+t) :
    (v:ℚ)/L-1/2 = (1+(e:ℚ)+t)/(2*((p:ℚ)-1)) := by
  have hq : 6*(v:ℚ) = (p:ℚ)+e+t := by simpa only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast] using congrArg (Int.cast (R:=ℚ)) h
  have lq : 3*(L:ℚ)=(p:ℚ)-1 := by decide +kernel
  have l0 : (L:ℚ) ≠ 0 := by decide +kernel
  have num : 1+(e:ℚ)+t = 6*(v:ℚ)-3*(L:ℚ) := by linarith only [hq,lq]
  rw [num, ← lq]
  field_simp [l0]
  ring

/-- The signed rational probability bias, defined using the actual marked count. -/
theorem bias_trace (c : CubeOrbit F) : bias c =
    (1+((quadraticChar F (c.val:F):ℤ):ℚ)+(sexticTrace (7:F) (c.val:F):ℚ))/(2*((p:ℚ)-1)) := by
  have hn (u : CubeOrbit F) : 7+(u.val:F) ≠ 0 := by
    obtain ⟨z,hz⟩ := u.property
    change z^3 = u.val at hz
    rw [← hz, Units.val_pow_eq_pow_val]
    intro h; apply seven_noncube (-(z:F)); linear_combination -h
  have h : 3 ∣ p-1 := ⟨(p-1)/3, by decide⟩
  have k := six_mul_marked (7:F) c (by rw [ZMod.ringChar_zmod_n]; decide)
    (by simpa only [ZMod.card] using h) (by decide) hn
  exact bias_algebra _ _ _ (by simpa only [ZMod.card] using k)

/-- All scales have nonzero bias on the standard curve. -/
theorem bias_nonzero (c : CubeOrbit F) : bias c ≠ 0 := by
  intro he
  have hk := marked_ne_half (7:F) c (by simpa only [ZMod.card] using prime_mod_twelve)
  have heq : (marked 7 c:ℚ)/L = 1/2 := sub_eq_zero.mp he
  have he' := (div_eq_div_iff (by decide +kernel : (L:ℚ) ≠ 0) (by norm_num : (2:ℚ) ≠ 0)).mp heq
  rw [scale_count] at hk
  apply hk
  have q : 2*(marked 7 c:ℚ)=(L:ℚ) := by linarith
  exact_mod_cast q

private abbrev maxTrace : ℤ := 1178772696853720965536349822743068309267

/-- Exact rational conversion of the elliptic trace bound into the paper's
decimal bound. The input is the squared trace bound for this scale. -/
theorem bias_upper_of_trace_bound (c : CubeOrbit F)
    (ht : (sexticTrace (7:F) (c.val:F))^2 ≤ 12*(p:ℤ)) : |bias c| < (5091:ℚ)/10^42 := by
  let t := sexticTrace (7:F) (c.val:F)
  have m : 12*(p:ℤ)<maxTrace^2 := by decide +kernel
  have b : |t| < maxTrace := (abs_lt_of_sq_lt_sq (ht.trans_lt m) (by decide : 0 ≤ maxTrace))
  have b' : |(t:ℚ)| < (maxTrace:ℚ) := by exact_mod_cast b
  have den : (0:ℚ) < 2*((p:ℚ)-1) := by decide +kernel
  have finalBound : (2+(maxTrace:ℚ))/(2*((p:ℚ)-1)) < (5091:ℚ)/10^42 := by decide +kernel
  have hch := quadraticChar_dichotomy (show (c.val:F) ≠ 0 from c.val.ne_zero)
  rw [bias_trace, abs_div, abs_of_pos den]
  apply lt_trans _ finalBound
  apply (div_lt_div_iff_of_pos_right den).mpr
  change |1+((quadraticChar F (c.val:F):ℤ):ℚ)+(t:ℚ)| < _
  apply (abs_add_le ..).trans_lt
  apply add_lt_add_of_le_of_lt _ b'
  rcases hch with h | h <;> rw [h] <;> norm_num

end TraceCriterion.ScaleBias
