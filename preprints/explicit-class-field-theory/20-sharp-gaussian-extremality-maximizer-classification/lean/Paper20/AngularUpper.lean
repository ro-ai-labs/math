import Paper20.AngularUpperTable

/-!
Pass from a primitive matrix split to the angular table. Any divisor of
the modulus that divides one lower entry divides the other. Reflection
to the first quadrant preserves these conditions and changes the joint
linear form by at most a sign.
-/

namespace Paper20
open Paper7

private lemma split_lower (M P : SL2Zi) :
    (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
  ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)

private lemma split_divisors (M P : SL2Zi) (z : GInt) (hz : GDiv z M.c) :
    GDiv z P.c ↔ GDiv z (P.inv * M).c := by
  let Q := P.inv * M
  have hP : P.c = gsub (gmul Q.d M.c) (gmul Q.c M.d) := by
    have h : P = M * Q.inv := by
      have hM : P * Q = M := by
        simp only [Q, ← SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.one_mul']
      rw [← hM, SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.mul_one']
    rw [h]
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  obtain ⟨q,hq⟩ := hz
  have step (a b u : GInt) (h : GDiv z u) : GDiv z (gsub (gmul a M.c) (gmul u b)) := by
    obtain ⟨t,ht⟩ := h
    refine ⟨gsub (gmul a q) (gmul t b), ?_⟩
    rw [ht, hq]; ext <;> (simp only [gmul, gsub]; ring)
  constructor
  · intro hn; rw [split_lower]; exact step _ _ _ hn
  · intro hd; rw [hP]; exact step _ _ _ hd

private lemma folded_divisors (M P : SL2Zi) (z : GInt) (hz : z ≠ (0,0))
    (h : GDiv z (angularFold M.c)) :
    angularDivides z (angularReflect M.c P.c) =
      angularDivides z (angularReflect M.c (P.inv * M).c) := by
  have he := (angular_fold_div M.c (angularReflect M.c z)).mp
  rw [angular_reflect_twice] at he
  rw [Bool.eq_iff_iff, angular_divides_iff _ _ hz, angular_divides_iff _ _ hz,
    ← angular_reflect_div M.c z, angular_reflect_twice,
    ← angular_reflect_div M.c z, angular_reflect_twice]
  exact split_divisors M P _ (he h)

private lemma split_vector (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    let n := P.c
    let d := (P.inv * M).c
    let v := angularSplitVector n d
    L4 (mod8 P) (gmul M.c (gconj (gmul n d))) = M.c.1*v.1 + M.c.2*v.2 := by
  have he : idx8 (gadd P.c (P.inv * M).c) = idx8 P.a := by
    unfold IsPrimary at ha hc
    rw [split_lower, idx8_gadd, idx8_gsub, idx8_gmul, idx8_gmul, hc, ha]
    generalize idx8 P.a = i
    generalize idx8 P.c = j
    revert i j; decide
  simp only [angularSplitVector, he, L4, L1Val4, LiVal4, mod8, gmul, gconj]
  ring

private lemma reflect_vector (c n d : GInt) :
    let v := angularReflect c (angularSplitVector n d)
    let w := angularSplitVector (angularReflect c n) (angularReflect c d)
    w = v ∨ w = gneg v := by
  have table : ∀ a b : Fin 8, L4Col1 (conj8 a) (conj8 b) = gneg (gconj (L4Col1 a b)) := by
    decide
  unfold angularReflect
  split
  · exact Or.inl rfl
  · right
    have he : gadd (gconj n) (gconj d) = gconj (gadd n d) := by
      ext <;> simp [gadd, gconj, add_comm]
    simp only [angularSplitVector, he, idx8_gconj, table]
    ext <;> (simp only [gmul, gconj, gneg]; ring)

private lemma folded_value (c n d : GInt) (hp : 5 ≤ gnorm n * gnorm d) :
    let v := angularSplitVector n d
    let l := angularSplitLine (angularReflect c n) (angularReflect c d)
    |((c.1*v.1 + c.2*v.2 : ℤ) : ℝ)| / (4*((gnorm n * gnorm d : ℤ) : ℝ)) =
      |l.eval |(c.1 : ℝ)| (|(c.2 : ℝ)|)| := by
  have hpos : (0 : ℝ) < ((gnorm n * gnorm d : ℤ) : ℝ) :=
    by exact_mod_cast (show 0 < gnorm n * gnorm d by omega)
  simp only [AngularLine.eval, angularSplitLine, angular_reflect_norm]
  rw [angular_fold_dot, abs_div, Int.cast_mul (α := ℝ) (4 : ℤ), Int.cast_ofNat,
    abs_of_pos (by positivity : 0 < 4*((gnorm n * gnorm d : ℤ) : ℝ))]
  rcases reflect_vector c n d with h | h
  · rw [h]
  · rw [h]; simp only [gneg, Int.cast_neg, neg_mul, ← neg_add, abs_neg]

/-- A bound for the reflected rows satisfying simultaneous divisibility
transfers to a bound on the actual matrix symbol. -/
theorem angular_transfer (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) (t : ℝ)
    (h : ∀ n d : GInt, gnorm n * gnorm d = gnorm P.c * gnorm (P.inv * M).c →
      5 ≤ gnorm n * gnorm d → gnorm n * gnorm d ≤ 37 →
      (∀ z : GInt, z ≠ (0,0) → GDiv z (angularFold M.c) →
        angularDivides z n = angularDivides z d) →
      |(angularSplitLine n d).eval |(M.c.1 : ℝ)| (|(M.c.2 : ℝ)|)| ≤ t) :
    |(KPlusMat M : ℝ)| ≤ t + 3/4*(1+Real.sqrt 37) := by
  set Q := P.inv * M
  let n := angularReflect M.c P.c
  let d := angularReflect M.c Q.c
  have he : gnorm n * gnorm d = gnorm P.c * gnorm Q.c := by
    simp only [n, d, angular_reflect_norm]
  have hbound := h n d he (by rw [he]; exact hp) (by rw [he]; exact hu) (folded_divisors M P)
  have hn : P.c ≠ (0,0) := by
    intro h; rw [h, show gnorm (0,0) = 0 by decide, zero_mul] at hp; omega
  have hd : Q.c ≠ (0,0) := by
    intro h; rw [h, show gnorm (0,0) = 0 by decide, mul_zero] at hp; omega
  have hn' : (1 : ℝ) ≤ gnorm P.c := by exact_mod_cast (gnorm_pos_iff _).mpr hn
  have hd' : (1 : ℝ) ≤ gnorm Q.c := by exact_mod_cast (gnorm_pos_iff _).mpr hd
  let x := Real.sqrt (gnorm P.c : ℝ)
  let y := Real.sqrt (gnorm Q.c : ℝ)
  have hx : 1 ≤ x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hy : 1 ≤ y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hxy : x*y ≤ Real.sqrt 37 := by
    unfold x y
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hu)
  have hsum : x+y ≤ 1 + Real.sqrt 37 := by nlinarith
  have hf : |FReal SL2Mod8.one P| ≤ 3/4*x := FReal_three_quarters _ _ hn
  have hg : |FReal (mod8 P) Q| ≤ 3/4*y := FReal_three_quarters _ _ hd
  rw [KPlus_splitting_identity M P ha hc hn hd, split_vector M P ha hc]
  refine (abs_add_le _ _).trans ?_
  have hpos : (0 : ℝ) < 4 * (gnorm P.c : ℝ) * gnorm Q.c :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  rw [abs_div, abs_of_pos hpos, mul_assoc, ← Int.cast_mul, folded_value _ _ _ hp]
  rw [add_comm]
  exact add_le_add hbound ((abs_add_le _ _).trans (by linarith only [hf,hg,hsum]))


/-- Every short split of a primary multiple of five is controlled by its
angular profile, with the same uniform remainder throughout the list. -/
theorem angular_upper (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hs : 5 ∣ M.c.2)
    (hp : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) :
    |(KPlusMat M : ℝ)| ≤ angularSupport M.c + 3/4*(1+Real.sqrt 37) := by
  apply angular_transfer M P ha hc hp hu
  intro n d _ hlo hhi hd
  let m := angularMask (angularFold M.c)
  have h5 (z : GInt) (hz : gnorm z = 5) : angularDivides z n = angularDivides z d := by
    apply hd z (by intro h; rw [h] at hz; contradiction)
    obtain ⟨x,hx⟩ := (dvd_abs 5 _).mpr hr
    obtain ⟨y,hy⟩ := (dvd_abs 5 _).mpr hs
    refine ⟨gmul (x,y) (gconj z), ?_⟩
    rw [gmul_assoc, gmul_comm (gconj z), gmul_conj_self, hz]
    ext <;> simp [angularFold, gmul, hx, hy, mul_comm]
  have hm (i : Fin 7) (h : angularBit m i = true) :
      angularDivides (angularPrime i) n = angularDivides (angularPrime i) d := by
    have hz : angularPrime i ≠ (0,0) := by clear h; revert i; decide
    apply hd _ hz
    rwa [← angular_divides_iff _ _ hz, ← angular_mask_bit]
  exact angular_pair_bound n d m hlo hhi (h5 (1,2) rfl) (h5 (1,-2) rfl)
    hm _ _ (abs_nonneg _) (abs_nonneg _)

end Paper20
