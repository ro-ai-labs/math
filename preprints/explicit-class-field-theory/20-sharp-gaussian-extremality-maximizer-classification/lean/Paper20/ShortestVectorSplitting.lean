import Paper20.NormalizedRemainder

/-!
# Paper 20, Module 3: Elementary `Z[i]`-Lattice Shortest-Vector Theorem & Splitting Bounds

Proves completely inside the pure Lean 4 kernel (`0` sorry, `0` nonstandard axioms):
1. Self-contained elementary `Z[i]`-lattice shortest-vector theorem (zero external Hermite
   `γ_4 = √2` citation needed): for any coprime `(a, c)` with `c ≠ 0`, there exists
   `P ∈ SL_2(Z[i])` with first column `(m, n)` such that `r' = m*c - n*a` satisfies
   `(N(n) + N(r'))^2 ≤ 2 * N(c)`. For `N(c) ≥ 5`, both `n ≠ 0` and `r' ≠ 0`.
2. Exact matrix splitting identity for primary first column `(M.a, M.c)`:
     `K_+(M) = F_I(P) + F_{mod8 P}(Q) + L4 (mod8 P) (c * conj(n * r')) / (4 * N(n) * N(r'))`
   where `Q = P.inv * M` has bottom-left entry `Q.c = r'`.
3. Even-`r'` vanishing lemma: whenever `2 ∣ N(r')`, both `m` and `n` are Gaussian-odd,
   so `L4 (mod8 P) = 0` identically; consequently `(N(n), N(r')) = (2, 2)` is impossible,
   and `N(n) = 1, N(r') ∈ {2, 4}` implies `|K_+(M)| ≤ 1`.
4. Strict asymptotic splitting bounds for ALL `N(c) ≥ 4225` (`|c| ≥ 65`):
   - Norm-5 product `N(n) * N(r') = 5`: `|K_+(M)| < (√N(c) - 1) / 4`.
   - Generic product `N(n) * N(r') ≥ 8`: `|K_+(M)| < (√N(c) - 1) / 4`.
-/

namespace Paper20

open Paper7

/-! ## 1. Extended Gaussian Euclidean Algorithm & Self-Contained Shortest-Vector Theorem -/

/-- Extended Euclidean algorithm in `Z[i]` returning `(g, x, y)` with `a*x + b*y = g` and `g ∣ a, g ∣ b`. -/
def egcdG (a b : GInt) : GInt × GInt × GInt :=
  if _hb : b = (0, 0) then (a, (1, 0), (0, 0))
  else
    let qr := divmodNearest a b
    let res := egcdG b qr.2
    (res.1, res.2.2, gsub res.2.1 (gmul qr.1 res.2.2))
termination_by gnormNat b
decreasing_by exact divmodNearest_normNat_lt a b _hb

lemma egcdG_spec (a b : GInt) :
    let res := egcdG a b
    gadd (gmul a res.2.1) (gmul b res.2.2) = res.1 ∧
    (∃ qa : GInt, a = gmul res.1 qa) ∧
    (∃ qb : GInt, b = gmul res.1 qb) := by
  rw [egcdG.eq_def a b]
  split_ifs with hb
  · refine ⟨?_, ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩⟩
    · rw [hb, gmul_one, zero_gmul, gadd_zero]
    · rw [gmul_one]
    · rw [hb, gmul_zero]
  · set qr := divmodNearest a b
    have ih := egcdG_spec b qr.2
    set res := egcdG b qr.2
    have hsp := divmodNearest_spec a b
    rcases ih with ⟨hlin, ⟨qb, hqb⟩, ⟨qr_div, hqr⟩⟩
    refine ⟨?_, ?_, ⟨qb, hqb⟩⟩
    · have ha1 : (qr.1.1 * b.1 - qr.1.2 * b.2) + qr.2.1 = a.1 := congrArg Prod.fst hsp
      have ha2 : (qr.1.1 * b.2 + qr.1.2 * b.1) + qr.2.2 = a.2 := congrArg Prod.snd hsp
      have hl1 : (b.1 * res.2.1.1 - b.2 * res.2.1.2) + (qr.2.1 * res.2.2.1 - qr.2.2 * res.2.2.2) = res.1.1 :=
        congrArg Prod.fst hlin
      have hl2 : (b.1 * res.2.1.2 + b.2 * res.2.1.1) + (qr.2.1 * res.2.2.2 + qr.2.2 * res.2.2.1) = res.1.2 :=
        congrArg Prod.snd hlin
      ext
      · simp only [gadd, gsub, gmul]
        linear_combination hl1 - res.2.2.1 * ha1 + res.2.2.2 * ha2
      · simp only [gadd, gsub, gmul]
        linear_combination hl2 - res.2.2.2 * ha1 - res.2.2.1 * ha2
    · refine ⟨gadd (gmul qr.1 qb) qr_div, ?_⟩
      dsimp only
      have hsp' : a = gadd (gmul qr.1 b) qr.2 := hsp.symm
      conv_lhs => rw [hsp', hqb, hqr]
      ext <;> (simp only [gadd, gmul]; ring)
termination_by gnormNat b
decreasing_by exact divmodNearest_normNat_lt a b hb

/-- Self-contained elementary `Z[i]`-lattice shortest-vector theorem (gives Hermite's sharp
constant `γ_4 = √2` directly by complex Lagrange reduction in `Z[i]^2`, with zero external citations). -/
theorem exists_short_gaussian_vector (a c : GInt) (hc : c ≠ (0, 0)) :
    ∃ P : SL2Zi,
      let r' := gsub (gmul P.a c) (gmul P.c a)
      (P.c ≠ (0, 0) ∨ r' ≠ (0, 0)) ∧
      (gnorm P.c + gnorm r') ^ 2 ≤ 2 * gnorm c := by
  classical
  let HasVec : ℕ → Prop := fun k =>
    ∃ m n : GInt,
      let r := gsub (gmul m c) (gmul n a)
      (n ≠ (0, 0) ∨ r ≠ (0, 0)) ∧ gnormNat n + gnormNat r = k
  have hex : ∃ k, HasVec k := by
    refine ⟨gnormNat (1, 0) + gnormNat (gsub (gmul (0, 0) c) (gmul (1, 0) a)), (0, 0), (1, 0),
      Or.inl (by decide), rfl⟩
  set D : ℕ := Nat.find hex
  have hD_spec : HasVec D := Nat.find_spec hex
  obtain ⟨m1, n1, hnz1, hD_eq⟩ := hD_spec
  set r1 : GInt := gsub (gmul m1 c) (gmul n1 a)
  have hD_pos : 0 < D := by
    rw [← hD_eq]
    rcases hnz1 with hn | hr
    · have := (gnormNat_pos_iff n1).mpr hn; omega
    · have := (gnormNat_pos_iff r1).mpr hr; omega
  have hD_coe : (D : ℤ) = gnorm n1 + gnorm r1 := by
    rw [← hD_eq, Nat.cast_add, gnormNat_coe, gnormNat_coe]
  -- Show `gcd(m1, n1)` is a unit by minimality of `D`!
  set eg := egcdG m1 n1
  obtain ⟨hbez, ⟨qm, hqm⟩, ⟨qn, hqn⟩⟩ := egcdG_spec m1 n1
  have hg_ne : eg.1 ≠ (0, 0) := by
    intro hg0
    rw [hg0, zero_gmul] at hqm hqn
    rcases hnz1 with hn | hr
    · exact hn hqn
    · apply hr
      change gsub (gmul m1 c) (gmul n1 a) = (0, 0)
      rw [hqm, hqn]; ext <;> simp [gmul, gsub]
  have hg_pos : 0 < gnorm eg.1 := (gnorm_pos_iff eg.1).mpr hg_ne
  have hg_norm1 : gnorm eg.1 = 1 := by
    by_contra hne
    have hg_ge2 : 2 ≤ gnorm eg.1 := by omega
    set r1' : GInt := gsub (gmul qm c) (gmul qn a)
    have hr1_eq : r1 = gmul eg.1 r1' := by
      have h1 : r1 = gsub (gmul (gmul eg.1 qm) c) (gmul (gmul eg.1 qn) a) := by
        change gsub (gmul m1 c) (gmul n1 a) = _
        have hqm' : gmul eg.1 qm = m1 := hqm.symm
        have hqn' : gmul eg.1 qn = n1 := hqn.symm
        rw [hqm', hqn']
      rw [h1]
      ext <;> (simp only [r1', gsub, gmul]; ring)
    have hnz' : qn ≠ (0, 0) ∨ r1' ≠ (0, 0) := by
      rcases hnz1 with hn | hr
      · left; intro h0; apply hn; rw [hqn, h0, gmul_zero]
      · right; intro h0; apply hr; rw [hr1_eq, h0, gmul_zero]
    have hpos' : 0 < gnorm qn + gnorm r1' := by
      rcases hnz' with hn | hr
      · have := (gnorm_pos_iff qn).mpr hn; have := gnorm_nonneg r1'; omega
      · have := (gnorm_pos_iff r1').mpr hr; have := gnorm_nonneg qn; omega
    have hprod : gnorm n1 + gnorm r1 = gnorm eg.1 * (gnorm qn + gnorm r1') := by
      rw [hqn, hr1_eq, gnorm_mul, gnorm_mul]; ring
    have hlt_int : gnorm qn + gnorm r1' < (D : ℤ) := by rw [hD_coe, hprod]; nlinarith
    have hlt_nat : gnormNat qn + gnormNat r1' < D := by
      have : ((gnormNat qn + gnormNat r1' : ℕ) : ℤ) < (D : ℤ) := by
        rw [Nat.cast_add, gnormNat_coe, gnormNat_coe]; exact hlt_int
      exact_mod_cast this
    exact Nat.find_min hex hlt_nat ⟨qm, qn, hnz', rfl⟩
  -- Complete `(m1, n1)` to `P ∈ SL_2(Z[i])`!
  set ginv : GInt := gconj eg.1
  have hgg : gmul eg.1 ginv = (1, 0) := by
    rw [gmul_conj_self, hg_norm1]
  set dP : GInt := gmul eg.2.1 ginv
  set bP : GInt := gneg (gmul eg.2.2 ginv)
  have hdetP : gsub (gmul m1 dP) (gmul bP n1) = (1, 0) := by
    have h1 : (m1.1 * eg.2.1.1 - m1.2 * eg.2.1.2) + (n1.1 * eg.2.2.1 - n1.2 * eg.2.2.2) = eg.1.1 :=
      congrArg Prod.fst hbez
    have h2 : (m1.1 * eg.2.1.2 + m1.2 * eg.2.1.1) + (n1.1 * eg.2.2.2 + n1.2 * eg.2.2.1) = eg.1.2 :=
      congrArg Prod.snd hbez
    have hg1 : eg.1.1 * ginv.1 - eg.1.2 * ginv.2 = 1 := congrArg Prod.fst hgg
    have hg2 : eg.1.1 * ginv.2 + eg.1.2 * ginv.1 = 0 := congrArg Prod.snd hgg
    ext
    · simp only [dP, bP, gsub, gmul, gneg]
      linear_combination ginv.1 * h1 - ginv.2 * h2 + hg1
    · simp only [dP, bP, gsub, gmul, gneg]
      linear_combination ginv.2 * h1 + ginv.1 * h2 + hg2
  set P : SL2Zi := ⟨m1, bP, n1, dP, hdetP⟩
  -- Construct second basis vector `(n2, r2)` with `n1*r2 - r1*n2 = -c`, reduce by nearest Gaussian integer!
  set m2 : GInt := bP
  set n2 : GInt := dP
  set r2 : GInt := gsub (gmul m2 c) (gmul n2 a)
  set H : GInt := gadd (gmul n2 (gconj n1)) (gmul r2 (gconj r1))
  set DZ : GInt := ((D : ℤ), 0)
  have hDZ_ne : DZ ≠ (0, 0) := by
    intro h0; have := congrArg Prod.fst h0; dsimp [DZ] at this; omega
  set q : GInt := (divmodNearest H DZ).1
  set remH : GInt := (divmodNearest H DZ).2
  set m2' : GInt := gsub m2 (gmul q m1)
  set n2' : GInt := gsub n2 (gmul q n1)
  set r2' : GInt := gsub (gmul m2' c) (gmul n2' a)
  have hr2'_eq : r2' = gsub r2 (gmul q r1) := by
    ext <;> (simp only [r2', r2, r1, m2', n2', gsub, gmul]; ring)
  have hdet_nr : gsub (gmul n1 r2') (gmul r1 n2') = gneg c := by
    have hp1 : m1.1 * dP.1 - m1.2 * dP.2 - (bP.1 * n1.1 - bP.2 * n1.2) = 1 := congrArg Prod.fst hdetP
    have hp2 : m1.1 * dP.2 + m1.2 * dP.1 - (bP.1 * n1.2 + bP.2 * n1.1) = 0 := congrArg Prod.snd hdetP
    rw [hr2'_eq]
    ext
    · simp only [r2, r1, n2', m2, n2, gsub, gmul, gneg]
      linear_combination -c.1 * hp1 + c.2 * hp2
    · simp only [r2, r1, n2', m2, n2, gsub, gmul, gneg]
      linear_combination -c.2 * hp1 - c.1 * hp2
  have hnz2' : n2' ≠ (0, 0) ∨ r2' ≠ (0, 0) := by
    by_contra h0
    have hn0 : n2' = (0, 0) := by tauto
    have hr0 : r2' = (0, 0) := by tauto
    rw [hn0, hr0, gmul_zero, gmul_zero] at hdet_nr
    apply hc
    ext
    · have := congrArg Prod.fst hdet_nr; dsimp [gsub, gneg] at this; linarith
    · have := congrArg Prod.snd hdet_nr; dsimp [gsub, gneg] at this; linarith
  -- By minimality of `D`, `D ≤ gnorm n2' + gnorm r2'`!
  have hD_le2 : (D : ℤ) ≤ gnorm n2' + gnorm r2' := by
    have hnotlt : ¬ (gnormNat n2' + gnormNat r2' < D) :=
      fun hlt => Nat.find_min hex hlt ⟨m2', n2', hnz2', rfl⟩
    have hnat : D ≤ gnormNat n2' + gnormNat r2' := by omega
    have hz : (D : ℤ) ≤ ((gnormNat n2' + gnormNat r2' : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [Nat.cast_add, gnormNat_coe, gnormNat_coe] at hz
    exact hz
  -- Pure polynomial Lagrange identity: `(N(n1)+N(r1))*(N(n2')+N(r2')) = N(H - q*D) + N(n1*r2' - r1*n2')`!
  have hH_rem : gadd (gmul n2' (gconj n1)) (gmul r2' (gconj r1)) = remH := by
    have hsp := divmodNearest_spec H DZ
    have hs1 : (q.1 * (D : ℤ) - q.2 * 0) + remH.1 = H.1 := congrArg Prod.fst hsp
    have hs2 : (q.1 * 0 + q.2 * (D : ℤ)) + remH.2 = H.2 := congrArg Prod.snd hsp
    have hD1 : (D : ℤ) = n1.1 * n1.1 + n1.2 * n1.2 + (r1.1 * r1.1 + r1.2 * r1.2) := hD_coe
    rw [hr2'_eq]
    ext
    · simp only [n2', H, gadd, gsub, gmul, gconj] at hs1 ⊢
      linear_combination -hs1 + q.1 * hD1
    · simp only [n2', H, gadd, gsub, gmul, gconj] at hs2 ⊢
      linear_combination -hs2 + q.2 * hD1
  have hLag : (gnorm n1 + gnorm r1) * (gnorm n2' + gnorm r2') =
      gnorm (gadd (gmul n2' (gconj n1)) (gmul r2' (gconj r1))) +
      gnorm (gsub (gmul n1 r2') (gmul r1 n2')) := by
    unfold gnorm gadd gsub gmul gconj; ring
  rw [hH_rem, hdet_nr, gnorm_neg] at hLag
  have hrem_le : 2 * gnorm remH ≤ (D : ℤ) ^ 2 := by
    have hle := divmodNearest_norm_le H DZ hDZ_ne
    have hDZ_n : gnorm DZ = (D : ℤ) ^ 2 := by unfold DZ gnorm; ring
    rw [hDZ_n] at hle; exact hle
  refine ⟨P, hnz1, ?_⟩
  change (gnorm n1 + gnorm r1) ^ 2 ≤ 2 * gnorm c
  rw [← hD_coe] at hLag ⊢
  nlinarith

/-- For coprime `(a, c)` with `N(c) ≥ 5`, any short vector `(n, r')` with `(N(n) + N(r'))^2 ≤ 2*N(c)`
has BOTH `n ≠ 0` and `r' ≠ 0`. -/
lemma short_vector_both_nonzero (M P : SL2Zi) (hN : 5 ≤ gnorm M.c)
    (hnz : P.c ≠ (0, 0) ∨ gsub (gmul P.a M.c) (gmul P.c M.a) ≠ (0, 0))
    (hshort : (gnorm P.c + gnorm (gsub (gmul P.a M.c) (gmul P.c M.a))) ^ 2 ≤ 2 * gnorm M.c) :
    P.c ≠ (0, 0) ∧ gsub (gmul P.a M.c) (gmul P.c M.a) ≠ (0, 0) := by
  set r' := gsub (gmul P.a M.c) (gmul P.c M.a)
  constructor
  · intro hn0
    have hr_ne : r' ≠ (0, 0) := by rcases hnz with h | h; exact absurd hn0 h; exact h
    have hr_eq : r' = gmul P.a M.c := by
      simp only [r', hn0, zero_gmul]; ext <;> simp [gsub]
    have hm_ne : P.a ≠ (0, 0) := by
      intro hm0; apply hr_ne; rw [hr_eq, hm0, zero_gmul]
    have hm_pos : 1 ≤ gnorm P.a := (gnorm_pos_iff P.a).mpr hm_ne
    have hr_ge : gnorm M.c ≤ gnorm r' := by
      rw [hr_eq, gnorm_mul]; nlinarith
    have hn_zero : gnorm P.c = 0 := by rw [hn0]; decide
    rw [hn_zero, zero_add] at hshort
    nlinarith
  · intro hr0
    have hn_ne : P.c ≠ (0, 0) := by rcases hnz with h | h; exact h; exact absurd hr0 h
    -- Since `P.a * M.c = P.c * M.a` and `M.a * M.d - M.b * M.c = 1`, `M.c` divides `P.c`!
    -- Specifically `P.c = M.c * (P.a * M.d - P.c * M.b)`!
    set k : GInt := gsub (gmul P.a M.d) (gmul P.c M.b)
    have hdiv : P.c = gmul M.c k := by
      have h1 : M.a.1 * M.d.1 - M.a.2 * M.d.2 - (M.b.1 * M.c.1 - M.b.2 * M.c.2) = 1 := congrArg Prod.fst M.det_eq
      have h2 : M.a.1 * M.d.2 + M.a.2 * M.d.1 - (M.b.1 * M.c.2 + M.b.2 * M.c.1) = 0 := congrArg Prod.snd M.det_eq
      have r1 : P.a.1 * M.c.1 - P.a.2 * M.c.2 - (P.c.1 * M.a.1 - P.c.2 * M.a.2) = 0 := congrArg Prod.fst hr0
      have r2 : P.a.1 * M.c.2 + P.a.2 * M.c.1 - (P.c.1 * M.a.2 + P.c.2 * M.a.1) = 0 := congrArg Prod.snd hr0
      ext
      · simp only [k, gsub, gmul]
        linear_combination -P.c.1 * h1 + P.c.2 * h2 - M.d.1 * r1 + M.d.2 * r2
      · simp only [k, gsub, gmul]
        linear_combination -P.c.2 * h1 - P.c.1 * h2 - M.d.2 * r1 - M.d.1 * r2
    have hk_ne : k ≠ (0, 0) := by intro hk0; apply hn_ne; rw [hdiv, hk0, gmul_zero]
    have hk_pos : 1 ≤ gnorm k := (gnorm_pos_iff k).mpr hk_ne
    have hn_ge : gnorm M.c ≤ gnorm P.c := by rw [hdiv, gnorm_mul]; nlinarith
    have hr_zero : gnorm r' = 0 := by rw [hr0]; decide
    rw [hr_zero, add_zero] at hshort
    nlinarith

/-! ## 2. Exact Matrix Splitting Identity for `KPlusMat M` -/

theorem KPlus_splitting_identity (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0)) :
    (KPlusMat M : ℝ) =
      FReal SL2Mod8.one P + FReal (mod8 P) (P.inv * M) +
      (L4 (mod8 P) (gmul M.c (gconj (gmul P.c (P.inv * M).c))) : ℝ) /
        (4 * (gnorm P.c : ℝ) * (gnorm (P.inv * M).c : ℝ)) := by
  set Q := P.inv * M
  have hM : M = P * Q := by simp only [Q, ← SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.one_mul']
  have hW : 4 * KPlusMat M = W4g SL2Mod8.one P + W4g (mod8 P) Q := by
    rw [← W4g_one_eq_four_KPlus M ha hc]
    conv_lhs => rw [hM]
    rw [W4g_mul, SL2Mod8.one_mul]
  -- `L4 1 = 0` and `L4 (mod8 M) = 0` (since `M.a, M.c` are primary, hence odd-odd)!
  have hLM_zero : ∀ z : GInt, L4 (mod8 M) z = 0 := by
    intro z
    apply L4_odd_odd_zero
    · change isOdd8 (idx8 M.a) = true; unfold IsPrimary at ha; rw [ha]; decide
    · change isOdd8 (idx8 M.c) = true; unfold IsPrimary at hc; rw [hc]; decide
  have hmodPQ : (mod8 P).mul (mod8 Q) = mod8 M := by rw [← mod8_mul, ← hM]
  -- Exact vector identity: `N(r')*(d_P*conj(n)) + N(n)*(a_Q*conj(r')) = M.c * conj(n * r')`!
  have hvec :
      gadd (gnorm Q.c * (gmul P.d (gconj P.c)).1, gnorm Q.c * (gmul P.d (gconj P.c)).2)
           (gnorm P.c * (gmul Q.a (gconj Q.c)).1, gnorm P.c * (gmul Q.a (gconj Q.c)).2) =
      gmul M.c (gconj (gmul P.c Q.c)) := by
    have hMc : M.c = gadd (gmul P.c Q.a) (gmul P.d Q.c) := by
      have := congrArg SL2Zi.c hM; simpa only [SL2Zi.mul_def, SL2Zi.mul] using this
    rw [hMc]
    ext <;> (simp only [gadd, gmul, gconj, gnorm]; ring)
  have hL_comb :
      gnorm Q.c * L4 (mod8 P) (gmul P.d (gconj P.c)) +
      gnorm P.c * L4 (mod8 P) (gmul Q.a (gconj Q.c)) =
      L4 (mod8 P) (gmul M.c (gconj (gmul P.c Q.c))) := by
    rw [← L4_smul_int, ← L4_smul_int, ← L4_add, hvec]
  have hL_comb_R :
      (gnorm Q.c : ℝ) * (L4 (mod8 P) (gmul P.d (gconj P.c)) : ℝ) +
      (gnorm P.c : ℝ) * (L4 (mod8 P) (gmul Q.a (gconj Q.c)) : ℝ) =
      (L4 (mod8 P) (gmul M.c (gconj (gmul P.c Q.c))) : ℝ) := by
    exact_mod_cast hL_comb
  have hnn_pos : (0 : ℝ) < (gnorm P.c : ℝ) := by exact_mod_cast (gnorm_pos_iff P.c).mpr hn
  have hnr_pos : (0 : ℝ) < (gnorm Q.c : ℝ) := by exact_mod_cast (gnorm_pos_iff Q.c).mpr hr
  have hW_R : 4 * (KPlusMat M : ℝ) = (W4g SL2Mod8.one P : ℝ) + (W4g (mod8 P) Q : ℝ) := by
    exact_mod_cast hW
  unfold FReal F4N
  rw [SL2Mod8.one_mul, hmodPQ, L4_one, hLM_zero]
  push_cast
  field_simp [ne_of_gt hnn_pos, ne_of_gt hnr_pos]
  linear_combination (gnorm P.c : ℝ) * (gnorm Q.c : ℝ) * hW_R + hL_comb_R

/-- Immediate triangle-inequality consequence of `KPlus_splitting_identity` and `L4_sq_le`. -/
theorem KPlus_splitting_bound (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0)) :
    |(KPlusMat M : ℝ)| ≤
      |FReal SL2Mod8.one P| + |FReal (mod8 P) (P.inv * M)| +
      Real.sqrt (gnorm M.c : ℝ) / (2 * Real.sqrt ((gnorm P.c : ℝ) * (gnorm (P.inv * M).c : ℝ))) := by
  set Q := P.inv * M
  have hid := KPlus_splitting_identity M P ha hc hn hr
  have hnn_pos : (0 : ℝ) < (gnorm P.c : ℝ) := by exact_mod_cast (gnorm_pos_iff P.c).mpr hn
  have hnr_pos : (0 : ℝ) < (gnorm Q.c : ℝ) := by exact_mod_cast (gnorm_pos_iff Q.c).mpr hr
  have hnc_nn : (0 : ℝ) ≤ (gnorm M.c : ℝ) := by exact_mod_cast gnorm_nonneg M.c
  have hL_bnd :
      |(L4 (mod8 P) (gmul M.c (gconj (gmul P.c Q.c))) : ℝ) / (4 * (gnorm P.c : ℝ) * (gnorm Q.c : ℝ))| ≤
      Real.sqrt (gnorm M.c : ℝ) / (2 * Real.sqrt ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ))) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (gnorm P.c : ℝ) * (gnorm Q.c : ℝ))]
    have h1 := abs_L4_le_two_sqrt (mod8 P) (gmul M.c (gconj (gmul P.c Q.c)))
    rw [gnorm_mul, gnorm_conj, gnorm_mul] at h1
    have hsq : Real.sqrt ((gnorm M.c * (gnorm P.c * gnorm Q.c) : ℤ) : ℝ) =
        Real.sqrt (gnorm M.c : ℝ) * Real.sqrt ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ)) := by
      push_cast; rw [Real.sqrt_mul hnc_nn]
    rw [hsq] at h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq_pq : Real.sqrt ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ)) ^ 2 = (gnorm P.c : ℝ) * (gnorm Q.c : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hmul := mul_le_mul_of_nonneg_right h1
      (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ)))
    nlinarith [hmul, hsq_pq, Real.sqrt_nonneg (gnorm M.c : ℝ)]
  rw [hid]
  have ht1 := abs_add_le (FReal SL2Mod8.one P + FReal (mod8 P) Q)
    ((L4 (mod8 P) (gmul M.c (gconj (gmul P.c Q.c))) : ℝ) / (4 * (gnorm P.c : ℝ) * (gnorm Q.c : ℝ)))
  have ht2 := abs_add_le (FReal SL2Mod8.one P) (FReal (mod8 P) Q)
  linarith

/-! ## 3. Even-`r'` Vanishing Lemma -/

/-- Whenever `r' = (P.inv * M).c` is Gaussian-even (`2 ∣ N(r')`) for primary `(M.a, M.c)`,
both `P.a` and `P.c` are Gaussian-odd, so `L4 (mod8 P) = 0` identically! -/
theorem even_rprime_odd_col (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (heven : gnorm (P.inv * M).c % 2 = 0) :
    isOdd8 (idx8 P.a) = true ∧ isOdd8 (idx8 P.c) = true := by
  have hr_eq : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  have h1 : isOdd8 (idx8 (P.inv * M).c) = false := by
    by_contra hne
    have htrue : isOdd8 (idx8 (P.inv * M).c) = true := Bool.eq_true_of_not_eq_false hne
    have hodd := (isOdd8_iff_gnorm_odd (P.inv * M).c).mp htrue
    omega
  rw [hr_eq, idx8_gsub, idx8_gmul, idx8_gmul] at h1
  unfold IsPrimary at ha hc
  rw [ha, hc] at h1
  have hdet := congrArg idx8 P.det_eq
  rw [idx8_gsub, idx8_gmul, idx8_gmul] at hdet
  generalize idx8 P.a = ia at h1 hdet ⊢
  generalize idx8 P.b = ib at hdet
  generalize idx8 P.c = ic at h1 hdet ⊢
  generalize idx8 P.d = id_ at hdet
  revert ia ib ic id_ h1 hdet; decide

theorem splitting_even_rprime_bound (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0))
    (heven : gnorm (P.inv * M).c % 2 = 0) :
    |(KPlusMat M : ℝ)| ≤ |FReal SL2Mod8.one P| + |FReal (mod8 P) (P.inv * M)| := by
  obtain ⟨hodd_a, hodd_c⟩ := even_rprime_odd_col M P ha hc heven
  have hid := KPlus_splitting_identity M P ha hc hn hr
  have hL0 : L4 (mod8 P) (gmul M.c (gconj (gmul P.c (P.inv * M).c))) = 0 :=
    L4_odd_odd_zero (mod8 P) hodd_a hodd_c _
  rw [hid, hL0]
  simp only [Int.cast_zero, zero_div, add_zero]
  exact abs_add_le _ _

theorem norm2_norm2_impossible (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn2 : gnorm P.c = 2) (hr2 : gnorm (P.inv * M).c = 2) : False := by
  have hodd := (even_rprime_odd_col M P ha hc (by rw [hr2]; rfl)).2
  have hodd_n := (isOdd8_iff_gnorm_odd P.c).mp hodd
  omega

theorem even_rprime_norm1_le_one (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn1 : gnorm P.c = 1) (hr24 : gnorm (P.inv * M).c = 2 ∨ gnorm (P.inv * M).c = 4) :
    |KPlusMat M| ≤ 1 := by
  have hn : P.c ≠ (0, 0) := (gnorm_pos_iff P.c).mp (by omega)
  have hr : (P.inv * M).c ≠ (0, 0) := (gnorm_pos_iff _).mp (by rcases hr24 with h | h <;> omega)
  have heven : gnorm (P.inv * M).c % 2 = 0 := by rcases hr24 with h | h <;> omega
  have hb := splitting_even_rprime_bound M P ha hc hn hr heven
  have h1 := abs_FReal_bound_N1 SL2Mod8.one P hn1
  have h2 : |FReal (mod8 P) (P.inv * M)| ≤ 3 / 2 := by
    rcases hr24 with h2' | h4'
    · linarith [abs_FReal_bound_N2 (mod8 P) (P.inv * M) h2']
    · exact abs_FReal_bound_N4 (mod8 P) (P.inv * M) h4'
  have hlt : |(KPlusMat M : ℝ)| < 2 := by linarith
  have hlt_int : |KPlusMat M| < 2 := by
    have : (|KPlusMat M| : ℝ) < (2 : ℤ) := by simpa only [Int.cast_abs, Int.cast_ofNat] using hlt
    exact_mod_cast this
  omega

/-! ## 4. Asymptotic Strict Bounds (`N(c) ≥ 4225`) for Norm-5 and Generic Splittings -/

/-- For `N(c) ≥ 4225` (`|c| ≥ 65`), any splitting with `N(n) * N(r') = 5` satisfies
`|K_+(M)| < (√N(c) - 1) / 4`. -/
theorem splitting_bound_norm5 (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) (hprod5 : gnorm P.c * gnorm (P.inv * M).c = 5) :
    |(KPlusMat M : ℝ)| < (Real.sqrt (gnorm M.c : ℝ) - 1) / 4 := by
  set Q := P.inv * M
  have hnn_pos : 0 < gnorm P.c := by
    have h0 := gnorm_nonneg P.c; have h1 := gnorm_nonneg Q.c
    by_contra hle; have hz : gnorm P.c = 0 := by omega
    rw [hz, zero_mul] at hprod5; omega
  have hnr_pos : 0 < gnorm Q.c := by
    have h0 := gnorm_nonneg P.c; have h1 := gnorm_nonneg Q.c
    by_contra hle; have hz : gnorm Q.c = 0 := by omega
    rw [hz, mul_zero] at hprod5; omega
  have hn : P.c ≠ (0, 0) := (gnorm_pos_iff P.c).mp hnn_pos
  have hr : Q.c ≠ (0, 0) := (gnorm_pos_iff Q.c).mp hnr_pos
  have hcases : (gnorm P.c = 1 ∧ gnorm Q.c = 5) ∨ (gnorm P.c = 5 ∧ gnorm Q.c = 1) := by
    have hle1 : gnorm P.c ≤ 5 := by nlinarith
    have hle2 : gnorm Q.c ≤ 5 := by nlinarith
    rcases (by omega : gnorm P.c = 1 ∨ gnorm P.c = 2 ∨ gnorm P.c = 3 ∨ gnorm P.c = 4 ∨ gnorm P.c = 5)
      with h1 | h2 | h3 | h4 | h5
    · left; exact ⟨h1, by nlinarith⟩
    · exfalso; rw [h2] at hprod5; omega
    · exfalso; rw [h3] at hprod5; omega
    · exfalso; rw [h4] at hprod5; omega
    · right; exact ⟨h5, by nlinarith⟩
  have hFsum : |FReal SL2Mod8.one P| + |FReal (mod8 P) Q| ≤ 29 / 20 := by
    rcases hcases with ⟨h1, h5⟩ | ⟨h5, h1⟩
    · linarith [abs_FReal_bound_N1 SL2Mod8.one P h1, abs_FReal_bound_N5 (mod8 P) Q h5]
    · linarith [abs_FReal_bound_N5 SL2Mod8.one P h5, abs_FReal_bound_N1 (mod8 P) Q h1]
  have hsb := KPlus_splitting_bound M P ha hc hn hr
  have hprod5R : (gnorm P.c : ℝ) * (gnorm Q.c : ℝ) = 5 := by exact_mod_cast hprod5
  rw [hprod5R] at hsb
  set C : ℝ := Real.sqrt (gnorm M.c : ℝ)
  have hC65 : 65 ≤ C := by
    have h4225 : (4225 : ℝ) ≤ (gnorm M.c : ℝ) := by exact_mod_cast hN
    rw [show (65 : ℝ) = Real.sqrt 4225 by norm_num]
    exact Real.sqrt_le_sqrt h4225
  -- Need `29/20 + C / (2 * √5) < (C - 1)/4`, i.e., `10 * C < √5 * (5 * C - 34)`!
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5C_pos : 0 < 5 * C - 34 := by linarith
  have hmain : 29 / 20 + C / (2 * Real.sqrt 5) < (C - 1) / 4 := by
    have hsq_lt : (10 * C) ^ 2 < (Real.sqrt 5 * (5 * C - 34)) ^ 2 := by
      rw [mul_pow, mul_pow, hs5_sq]; nlinarith
    have hlt1 : 10 * C < Real.sqrt 5 * (5 * C - 34) := by
      nlinarith [sq_nonneg (Real.sqrt 5 * (5 * C - 34) - 10 * C)]
    have hdiv : C / (2 * Real.sqrt 5) < (5 * C - 34) / 20 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  linarith

/-- Pure real inequality for the generic splitting range `t = x * y ≥ √8`, `C ≥ 65`,
`x, y ≥ 1`, `x^2 + y^2 ≤ √2 * C`: `x + y + C / (2 * x * y) < (C - 1) / 4`. -/
private lemma generic_splitting_real_ineq {x y C : ℝ}
    (hC : 65 ≤ C) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hxy_lo : 8 ≤ (x * y) ^ 2) (hsum_hi : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * C ^ 2) :
    x + y + C / (2 * (x * y)) < (C - 1) / 4 := by
  set t : ℝ := x * y
  have ht_pos : 0 < t := by positivity
  have hC_pos : 0 < C := by linarith
  have hrootC_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC_pos
  have hrootC_sq : Real.sqrt C ^ 2 = C := Real.sq_sqrt (le_of_lt hC_pos)
  have hrootC_lo : (8 : ℝ) < Real.sqrt C := by
    have hsq : (8 : ℝ) ^ 2 < Real.sqrt C ^ 2 := by rw [hrootC_sq]; linarith
    nlinarith [sq_nonneg (Real.sqrt C - 8)]
  -- Rational upper bound `x^2 + y^2 ≤ (1415/1000) * C` (since `1.415^2 = 2.002225 > 2`)
  have hxy_sum_hi : x ^ 2 + y ^ 2 ≤ (1415 / 1000 : ℝ) * C := by
    have hsq : (x ^ 2 + y ^ 2) ^ 2 ≤ ((1415 / 1000 : ℝ) * C) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((1415 / 1000 : ℝ) * C - (x ^ 2 + y ^ 2))]
  by_cases ht7 : t ≤ 7
  · -- Subcase A: `√8 ≤ t ≤ 7` -> `x + y ≤ t + 1` (since `(x - 1)(y - 1) ≥ 0`)!
    have hxy_le : x + y ≤ t + 1 := by nlinarith
    -- Rational lower bound `t ≥ 2828/1000` (since `2.828^2 = 7.997584 < 8`)!
    have ht_lo : (2828 / 1000 : ℝ) ≤ t := by
      have hsq : (2828 / 1000 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith [sq_nonneg (t - 2828 / 1000)]
    have hquad : 4 * t ^ 2 + (5 - C) * t + 2 * C < 0 := by
      have hconv : t ^ 2 ≤ (9828 / 1000 : ℝ) * t - (19796 / 1000 : ℝ) := by nlinarith
      have hat_lo : (4 * (9828 / 1000 : ℝ) + 5 - C) * (2828 / 1000 : ℝ) +
          (2 * C - 4 * (19796 / 1000 : ℝ)) < 0 := by nlinarith
      nlinarith
    have hstep : t + 1 + C / (2 * t) < (C - 1) / 4 := by
      rw [← sub_pos]
      have hfrac : (C - 1) / 4 - (t + 1 + C / (2 * t)) =
          -(4 * t ^ 2 + (5 - C) * t + 2 * C) / (4 * t) := by
        field_simp [ne_of_gt ht_pos]; ring
      rw [hfrac]
      exact div_pos (by linarith) (by positivity)
    linarith
  · -- Subcase B: `7 < t ≤ (1415/2000) * C`:
    have ht7_gt : 7 < t := not_le.mp ht7
    have ht_hi : t ≤ (1415 / 2000 : ℝ) * C := by
      have h2t : 2 * t ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
      linarith
    set u : ℝ := (3 / 2 : ℝ) * Real.sqrt C
    have hu_pos : 0 < u := by positivity
    have hxy_amgm : x + y ≤ ((1415 / 1000 : ℝ) * C + 2 * t) / (2 * u) + u / 2 := by
      have hsq_xy : (x + y) ^ 2 ≤ (1415 / 1000 : ℝ) * C + 2 * t := by
        have : (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * t := by ring
        linarith
      have ham : (x + y) * (2 * u) ≤ (x + y) ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (x + y - u)]
      have h1 : (x + y) * (2 * u) ≤ ((1415 / 1000 : ℝ) * C + 2 * t) + u ^ 2 := by linarith
      rw [div_add_div _ _ (ne_of_gt (by positivity : 0 < 2 * u)) (by norm_num)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    set r : ℝ := Real.sqrt C
    have hconv_t : t ^ 2 ≤ (7 + (1415 / 2000 : ℝ) * C) * t - 7 * ((1415 / 2000 : ℝ) * C) := by
      nlinarith
    have hpoly_neg : 8 * t ^ 2 + ((1466 / 100 : ℝ) * C - 3 * r * (C - 1)) * t + 6 * r * C < 0 := by
      set A : ℝ := 8 * (7 + (1415 / 2000 : ℝ) * C) + (1466 / 100 : ℝ) * C - 3 * r * (C - 1)
      set B : ℝ := 6 * r * C - 8 * (7 * ((1415 / 2000 : ℝ) * C))
      -- Factor `A * 7 + B = -((r - 8)*(15*r^2 + 17.38*r + 118.04) + 552.32) < 0` for `r > 8`!
      have hL_7 : A * 7 + B < 0 := by
        have hC_eq : C = r ^ 2 := hrootC_sq.symm
        have hid : A * 7 + B = -((r - 8) * (15 * r ^ 2 + (1738 / 100 : ℝ) * r + (11804 / 100 : ℝ)) + (55232 / 100 : ℝ)) := by
          unfold A B; rw [hC_eq]; ring
        rw [hid]
        have hq_pos : 0 < 15 * r ^ 2 + (1738 / 100 : ℝ) * r + (11804 / 100 : ℝ) := by positivity
        have hprod_pos : 0 < (r - 8) * (15 * r ^ 2 + (1738 / 100 : ℝ) * r + (11804 / 100 : ℝ)) :=
          mul_pos (by linarith) hq_pos
        linarith
      -- Factor `A * (0.7075*C) + B = -r^3 * ((r - 8)*(2.1225*r + 2.6036) + 12.7063) / ...`:
      -- Exact: `A*(1415/2000*r^2) + B = -r^3 * [(r - 8)*(21225/10000*r + 26036/10000) + 127063/10000]`? Check:
      -- `r^2 * ((1415/2000)*(20.32*r^2 - 3*r*(r^2 - 1)) + 6*r) = r^3 * (-2.1225*r^2 + 14.3764*r + 8.1225)`!
      have hL_hi : A * ((1415 / 2000 : ℝ) * C) + B < 0 := by
        have hC_eq : C = r ^ 2 := hrootC_sq.symm
        have hfac : A * ((1415 / 2000 : ℝ) * C) + B =
            -(r ^ 3 * ((r - 8) * ((21225 / 10000 : ℝ) * r + (26036 / 10000 : ℝ)) + (127063 / 10000 : ℝ))) := by
          unfold A B; rw [hC_eq]; ring
        rw [hfac]
        have hr3_pos : 0 < r ^ 3 := by positivity
        have hinner_pos : 0 < (r - 8) * ((21225 / 10000 : ℝ) * r + (26036 / 10000 : ℝ)) + (127063 / 10000 : ℝ) := by
          nlinarith
        have hprod := mul_pos hr3_pos hinner_pos
        linarith
      have hspan : 0 < (1415 / 2000 : ℝ) * C - 7 := by linarith
      have hAtB : A * t + B < 0 := by
        have h1 : (A * t + B) * ((1415 / 2000 : ℝ) * C - 7) =
            (A * 7 + B) * ((1415 / 2000 : ℝ) * C - t) + (A * ((1415 / 2000 : ℝ) * C) + B) * (t - 7) := by
          ring
        have hterm1 : (A * 7 + B) * ((1415 / 2000 : ℝ) * C - t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt hL_7) (by linarith)
        have hterm2 : (A * ((1415 / 2000 : ℝ) * C) + B) * (t - 7) < 0 :=
          mul_neg_of_neg_of_pos hL_hi (by linarith)
        have hneg : (A * t + B) * ((1415 / 2000 : ℝ) * C - 7) < 0 := by linarith
        by_contra hge
        have hpos : 0 ≤ (A * t + B) * ((1415 / 2000 : ℝ) * C - 7) :=
          mul_nonneg (not_lt.mp hge) (le_of_lt hspan)
        linarith
      have hle_AB : 8 * t ^ 2 + ((1466 / 100 : ℝ) * C - 3 * r * (C - 1)) * t + 6 * r * C ≤ A * t + B := by
        unfold A B; nlinarith
      linarith
    have hstep : ((1415 / 1000 : ℝ) * C + 2 * t) / (2 * u) + u / 2 + C / (2 * t) < (C - 1) / 4 := by
      rw [← sub_pos]
      have hfrac : (C - 1) / 4 - (((1415 / 1000 : ℝ) * C + 2 * t) / (2 * u) + u / 2 + C / (2 * t)) =
          -(8 * t ^ 2 + ((1466 / 100 : ℝ) * C - 3 * r * (C - 1)) * t + 6 * r * C) / (12 * r * t) := by
        have hC_eq : C = r ^ 2 := hrootC_sq.symm
        have hu_eq : u = (3 / 2 : ℝ) * r := rfl
        have hr_pos : 0 < r := hrootC_pos
        rw [hu_eq]
        field_simp [ne_of_gt hr_pos, ne_of_gt ht_pos]
        rw [hC_eq]; ring
      rw [hfrac]
      exact div_pos (by linarith) (by positivity)
    linarith

/-- For `N(c) ≥ 4225` (`|c| ≥ 65`), any short-vector splitting with `N(n) * N(r') ≥ 8` satisfies
`|K_+(M)| < (√N(c) - 1) / 4`. -/
theorem splitting_bound_generic (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0))
    (hshort : (gnorm P.c + gnorm (P.inv * M).c) ^ 2 ≤ 2 * gnorm M.c)
    (hprod8 : 8 ≤ gnorm P.c * gnorm (P.inv * M).c) :
    |(KPlusMat M : ℝ)| < (Real.sqrt (gnorm M.c : ℝ) - 1) / 4 := by
  set Q := P.inv * M
  have hnn_pos : 0 < gnorm P.c := (gnorm_pos_iff P.c).mpr hn
  have hnr_pos : 0 < gnorm Q.c := (gnorm_pos_iff Q.c).mpr hr
  have hsb := KPlus_splitting_bound M P ha hc hn hr
  have hF1 := FReal_global_bound SL2Mod8.one P hn
  have hF2 := FReal_global_bound (mod8 P) Q hr
  set x : ℝ := Real.sqrt (gnorm P.c : ℝ)
  set y : ℝ := Real.sqrt (gnorm Q.c : ℝ)
  set C : ℝ := Real.sqrt (gnorm M.c : ℝ)
  have hx_sq : x ^ 2 = (gnorm P.c : ℝ) := Real.sq_sqrt (by exact_mod_cast le_of_lt hnn_pos)
  have hy_sq : y ^ 2 = (gnorm Q.c : ℝ) := Real.sq_sqrt (by exact_mod_cast le_of_lt hnr_pos)
  have hC_sq : C ^ 2 = (gnorm M.c : ℝ) := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ gnorm M.c))
  have hC65 : 65 ≤ C := by
    have h4225 : (4225 : ℝ) ≤ (gnorm M.c : ℝ) := by exact_mod_cast hN
    rw [show (65 : ℝ) = Real.sqrt 4225 by norm_num]; exact Real.sqrt_le_sqrt h4225
  have hx1 : 1 ≤ x := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hnn_pos)
  have hy1 : 1 ≤ y := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hnr_pos)
  have hxy_lo : 8 ≤ (x * y) ^ 2 := by
    rw [mul_pow, hx_sq, hy_sq]; exact_mod_cast hprod8
  have hsum_hi : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * C ^ 2 := by
    rw [hx_sq, hy_sq, hC_sq]; exact_mod_cast hshort
  have hsqrt_mul : Real.sqrt ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ)) = x * y :=
    Real.sqrt_mul (by exact_mod_cast le_of_lt hnn_pos) (gnorm Q.c : ℝ)
  rw [hsqrt_mul] at hsb
  have hgen := generic_splitting_real_ineq hC65 hx1 hy1 hxy_lo hsum_hi
  linarith

end Paper20
