import Paper7.GaussianTables

/-!
# Paper 07, Module 1b: Universal SL_2(Z[i]) 1-Cocycle Law for the Algebraic Sczech Cocycle

Proves from scratch (zero external Swan presentation axioms!) that the deterministic
Euclidean factorization evaluator `evalMat M := evalScalar (factorSL2 M)` is an EXACT
1-cocycle on ALL of `SL_2(Z[i])`:

    `evalMat (M1 * M2) j uv = gadd (evalMat M1 j uv) (evalMat M2 j (matAct M1 uv))`

for all `M1, M2 ∈ SL_2(Z[i])`, `j : Fin 3`, and `uv : Fin 8 × Fin 8`.
Also defines the weighted Gaussian symbol `W128`, proves exact `Gamma(2(1+i))`-homomorphicity,
integrality, column-independence, reciprocity, and the closed forms for `K_plus (-1, c)` and
`K_plus (±i, c)`.
-/

namespace Paper7

/-! ## 5. Deterministic Euclidean Factorization `factorSL2` & Unconditional `T_q`, `Dm1` Laws -/

def stepMat (M : SL2Zi) : GInt × SL2Zi :=
  let qr := divmodNearest M.a M.c
  let q := qr.1
  let r := qr.2
  let b' := gsub M.b (gmul q M.d)
  let M' : SL2Zi := ⟨M.c, M.d, gneg r, gneg b', by
    have hM1 : M.a.1 * M.d.1 - M.a.2 * M.d.2 - (M.b.1 * M.c.1 - M.b.2 * M.c.2) = 1 :=
      congrArg Prod.fst M.det_eq
    have hM2 : M.a.1 * M.d.2 + M.a.2 * M.d.1 - (M.b.1 * M.c.2 + M.b.2 * M.c.1) = 0 :=
      congrArg Prod.snd M.det_eq
    have hspec := divmodNearest_spec M.a M.c
    have hs1 : (q.1 * M.c.1 - q.2 * M.c.2) + r.1 = M.a.1 := congrArg Prod.fst hspec
    have hs2 : (q.1 * M.c.2 + q.2 * M.c.1) + r.2 = M.a.2 := congrArg Prod.snd hspec
    ext <;> simp only [gsub, gmul, gneg, b']
    · linear_combination hM1 + M.d.1 * hs1 - M.d.2 * hs2
    · linear_combination hM2 + M.d.2 * hs1 + M.d.1 * hs2⟩
  (q, M')

lemma stepMat_eq (M : SL2Zi) : SL2Zi.T (stepMat M).1 * SL2Zi.S * (stepMat M).2 = M := by
  have hspec := divmodNearest_spec M.a M.c
  have hs1 : ((divmodNearest M.a M.c).1.1 * M.c.1 - (divmodNearest M.a M.c).1.2 * M.c.2) +
      (divmodNearest M.a M.c).2.1 = M.a.1 := congrArg Prod.fst hspec
  have hs2 : ((divmodNearest M.a M.c).1.1 * M.c.2 + (divmodNearest M.a M.c).1.2 * M.c.1) +
      (divmodNearest M.a M.c).2.2 = M.a.2 := congrArg Prod.snd hspec
  ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, stepMat, SL2Zi.T, SL2Zi.S, gadd, gsub, gmul, gneg]; linarith)

lemma stepMat_norm_lt (M : SL2Zi) (hc : M.c ≠ (0, 0)) :
    gnormNat (stepMat M).2.c < gnormNat M.c := by
  dsimp [stepMat]; rw [gnormNat_neg]; exact divmodNearest_normNat_lt M.a M.c hc

def factorSL2 (M : SL2Zi) : List SL2Zi.Gen :=
  if hc : M.c = (0, 0) then
    unitWord M.a ++ [.T (gmul M.d M.b)]
  else
    let sm := stepMat M
    .T sm.1 :: .S :: factorSL2 sm.2
termination_by gnormNat M.c
decreasing_by exact stepMat_norm_lt M hc

lemma unit_of_c_zero (M : SL2Zi) (hc : M.c = (0, 0)) :
    (M.a = (1, 0) ∧ M.d = (1, 0)) ∨ (M.a = (-1, 0) ∧ M.d = (-1, 0)) ∨
    (M.a = (0, 1) ∧ M.d = (0, -1)) ∨ (M.a = (0, -1) ∧ M.d = (0, 1)) := by
  have hdet := M.det_eq
  rw [hc, gmul_zero] at hdet
  have hmul : gmul M.a M.d = (1, 0) := by
    have h1 : (gmul M.a M.d).1 = 1 := by
      have := congrArg Prod.fst hdet; simp [gsub] at this; exact this
    have h2 : (gmul M.a M.d).2 = 0 := by
      have := congrArg Prod.snd hdet; simp [gsub] at this; exact this
    exact Prod.ext h1 h2
  have hn : gnorm M.a * gnorm M.d = 1 := by rw [← gnorm_mul, hmul]; decide
  have ha0 := gnorm_nonneg M.a
  have hd0 := gnorm_nonneg M.d
  have hd1_ge : 1 ≤ gnorm M.d := by
    by_contra hlt; have : gnorm M.d = 0 := by omega
    rw [this, mul_zero] at hn; omega
  have ha1 : M.a.1 * M.a.1 + M.a.2 * M.a.2 = 1 := by unfold gnorm at hn ha0 hd0 hd1_ge; nlinarith
  have hd1 : M.a.1 * M.d.1 - M.a.2 * M.d.2 = 1 := congrArg Prod.fst hmul
  have hd2 : M.a.1 * M.d.2 + M.a.2 * M.d.1 = 0 := congrArg Prod.snd hmul
  have h1 : M.a.1 = -1 ∨ M.a.1 = 0 ∨ M.a.1 = 1 := by
    have : M.a.1 * M.a.1 ≤ 1 := by nlinarith
    have : -1 ≤ M.a.1 ∧ M.a.1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  have h2 : M.a.2 = -1 ∨ M.a.2 = 0 ∨ M.a.2 = 1 := by
    have : M.a.2 * M.a.2 ≤ 1 := by nlinarith
    have : -1 ≤ M.a.2 ∧ M.a.2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exfalso; nlinarith
  · right; left; exact ⟨Prod.ext h1 h2, Prod.ext (by nlinarith) (by nlinarith)⟩
  · exfalso; nlinarith
  · right; right; right; exact ⟨Prod.ext h1 h2, Prod.ext (by nlinarith) (by nlinarith)⟩
  · exfalso; nlinarith
  · right; right; left; exact ⟨Prod.ext h1 h2, Prod.ext (by nlinarith) (by nlinarith)⟩
  · exfalso; nlinarith
  · left; exact ⟨Prod.ext h1 h2, Prod.ext (by nlinarith) (by nlinarith)⟩
  · exfalso; nlinarith

lemma wordMat_factorSL2 (M : SL2Zi) : SL2Zi.wordMat (factorSL2 M) = M := by
  unfold factorSL2
  split_ifs with hc
  · rw [SL2Zi.wordMat_append]
    rcases unit_of_c_zero M hc with ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩
    · simp only [unitWord, ha, ↓reduceIte, SL2Zi.wordMat, SL2Zi.genMat, SL2Zi.one_mul', SL2Zi.mul_one']
      ext <;> (simp only [SL2Zi.T, gmul, ha, hd, hc]; try ring)
    · simp only [unitWord, ha, show ((-1 : ℤ), (0 : ℤ)) ≠ (1, 0) by decide, ↓reduceIte,
        wordMat_wordDm1, SL2Zi.wordMat, SL2Zi.genMat, SL2Zi.mul_one']
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, SL2Zi.T, gadd, gmul, ha, hd, hc]; ring)
    · simp only [unitWord, ha, show ((0 : ℤ), (1 : ℤ)) ≠ (1, 0) by decide,
        show ((0 : ℤ), (1 : ℤ)) ≠ (-1, 0) by decide, ↓reduceIte,
        wordMat_wordDi, SL2Zi.wordMat, SL2Zi.genMat, SL2Zi.mul_one']
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, SL2Zi.T, gadd, gmul, ha, hd, hc]; ring)
    · simp only [unitWord, ha, show ((0 : ℤ), (-1 : ℤ)) ≠ (1, 0) by decide,
        show ((0 : ℤ), (-1 : ℤ)) ≠ (-1, 0) by decide,
        show ((0 : ℤ), (-1 : ℤ)) ≠ (0, 1) by decide, ↓reduceIte,
        wordMat_wordDmi, SL2Zi.wordMat, SL2Zi.genMat, SL2Zi.mul_one']
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, SL2Zi.T, gadd, gmul, ha, hd, hc]; ring)
  · simp only [SL2Zi.wordMat, SL2Zi.genMat]
    have ih := wordMat_factorSL2 (stepMat M).2
    rw [ih, ← SL2Zi.mul_assoc', stepMat_eq]
termination_by gnormNat M.c
decreasing_by exact stepMat_norm_lt M hc

lemma factorSL2_mul_T (M : SL2Zi) (k : GInt) :
    WordEquiv (factorSL2 (M * SL2Zi.T k)) (factorSL2 M ++ [.T k]) := by
  have hMc : (M * SL2Zi.T k).c = M.c := by
    simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T]; rw [gmul_one, gmul_zero, gadd_zero]
  have hMa : (M * SL2Zi.T k).a = M.a := by
    simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T]; rw [gmul_one, gmul_zero, gadd_zero]
  rw [factorSL2.eq_def (M * SL2Zi.T k), factorSL2.eq_def M]
  simp only [hMc]
  split_ifs with hc
  · rw [hMa]
    have hdb : gmul (M * SL2Zi.T k).d (M * SL2Zi.T k).b = gadd (gmul M.d M.b) k := by
      rcases unit_of_c_zero M hc with ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
      · ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul, ha, hd, hc]; ring)
    rw [hdb, List.append_assoc]
    exact (WordEquiv.refl _).append (wordEquiv_T_add (gmul M.d M.b) k).symm
  · have hq : (stepMat (M * SL2Zi.T k)).1 = (stepMat M).1 := by
      dsimp [stepMat]; rw [hMa, hMc]
    have hM' : (stepMat (M * SL2Zi.T k)).2 = (stepMat M).2 * SL2Zi.T k := by
      apply SL2Zi.ext
      · dsimp only [stepMat]; rw [hMc]; simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gmul_one, gmul_zero, gadd_zero]
      · dsimp only [stepMat]; ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; try ring)
      · dsimp only [stepMat]; rw [hMa, hMc]; simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gmul_one, gmul_zero, gadd_zero]
      · dsimp only [stepMat]; rw [hMa, hMc]
        have hspec := divmodNearest_spec M.a M.c
        have hs1 : ((divmodNearest M.a M.c).1.1 * M.c.1 - (divmodNearest M.a M.c).1.2 * M.c.2) +
            (divmodNearest M.a M.c).2.1 = M.a.1 := congrArg Prod.fst hspec
        have hs2 : ((divmodNearest M.a M.c).1.1 * M.c.2 + (divmodNearest M.a M.c).1.2 * M.c.1) +
            (divmodNearest M.a M.c).2.2 = M.a.2 := congrArg Prod.snd hspec
        ext <;> simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gsub, gmul, gneg]
        · linear_combination k.1 * hs1 - k.2 * hs2
        · linear_combination k.2 * hs1 + k.1 * hs2
    rw [hq, hM']
    have ih := factorSL2_mul_T (stepMat M).2 k
    change WordEquiv ([.T (stepMat M).1, .S] ++ factorSL2 ((stepMat M).2 * SL2Zi.T k))
                     ([.T (stepMat M).1, .S] ++ (factorSL2 (stepMat M).2 ++ [.T k]))
    exact (WordEquiv.refl _).append ih
termination_by gnormNat M.c
decreasing_by exact stepMat_norm_lt M hc

lemma factorSL2_T_mul (q : GInt) (M : SL2Zi) :
    WordEquiv (factorSL2 (SL2Zi.T q * M)) (.T q :: factorSL2 M) := by
  have hMc : (SL2Zi.T q * M).c = M.c := by
    simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T]; rw [zero_gmul, one_gmul, zero_gadd]
  rw [factorSL2.eq_def (SL2Zi.T q * M), factorSL2.eq_def M]
  simp only [hMc]
  split_ifs with hc
  · have hMa : (SL2Zi.T q * M).a = M.a := by
      simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T]; rw [hc, gmul_zero, one_gmul, gadd_zero]
    have hMd : (SL2Zi.T q * M).d = M.d := by
      simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T]; rw [zero_gmul, one_gmul, zero_gadd]
    have hMb : (SL2Zi.T q * M).b = gadd M.b (gmul q M.d) := by
      simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T]; rw [one_gmul]
    rw [hMa, hMd, hMb]
    rcases unit_of_c_zero M hc with ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩
    · simp only [unitWord, ha, ↓reduceIte, List.nil_append]
      have harg : gmul M.d (gadd M.b (gmul q M.d)) = gadd q (gmul M.d M.b) := by
        ext <;> (simp only [gadd, gmul, hd]; ring)
      rw [harg]; exact (wordEquiv_T_add q (gmul M.d M.b)).symm
    · simp only [unitWord, ha, show ((-1 : ℤ), (0 : ℤ)) ≠ (1, 0) by decide, ↓reduceIte]
      have harg : gmul M.d (gadd M.b (gmul q M.d)) = gadd q (gmul M.d M.b) := by
        ext <;> (simp only [gadd, gmul, hd]; ring)
      rw [harg]
      have s1 := (WordEquiv.refl wordDm1).append (wordEquiv_T_add q (gmul M.d M.b)).symm
      have s2 : WordEquiv (wordDm1 ++ [.T q, .T (gmul M.d M.b)])
                          ((wordDm1 ++ [.T q]) ++ [.T (gmul M.d M.b)]) := by
        simp; exact WordEquiv.refl _
      have s3 := (rel_Dm1_Tq q).append (WordEquiv.refl [.T (gmul M.d M.b)])
      have s4 : WordEquiv (([.T q] ++ wordDm1) ++ [.T (gmul M.d M.b)])
                          (.T q :: (wordDm1 ++ [.T (gmul M.d M.b)])) := by
        simp; exact WordEquiv.refl _
      exact s1.trans (s2.trans (s3.trans s4))
    · simp only [unitWord, ha, show ((0 : ℤ), (1 : ℤ)) ≠ (1, 0) by decide,
        show ((0 : ℤ), (1 : ℤ)) ≠ (-1, 0) by decide, ↓reduceIte]
      have harg : gmul M.d (gadd M.b (gmul q M.d)) = gadd (gneg q) (gmul M.d M.b) := by
        ext <;> (simp only [gadd, gmul, gneg, hd]; ring)
      rw [harg]
      have s1 := (WordEquiv.refl wordDi).append (wordEquiv_T_add (gneg q) (gmul M.d M.b)).symm
      have s2 : WordEquiv (wordDi ++ [.T (gneg q), .T (gmul M.d M.b)])
                          ((wordDi ++ [.T (gneg q)]) ++ [.T (gmul M.d M.b)]) := by
        simp; exact WordEquiv.refl _
      have hrel := rel_Di_Tq (gneg q); rw [gneg_gneg] at hrel
      have s3 := hrel.append (WordEquiv.refl [.T (gmul M.d M.b)])
      have s4 : WordEquiv (([.T q] ++ wordDi) ++ [.T (gmul M.d M.b)])
                          (.T q :: (wordDi ++ [.T (gmul M.d M.b)])) := by
        simp; exact WordEquiv.refl _
      exact s1.trans (s2.trans (s3.trans s4))
    · simp only [unitWord, ha, show ((0 : ℤ), (-1 : ℤ)) ≠ (1, 0) by decide,
        show ((0 : ℤ), (-1 : ℤ)) ≠ (-1, 0) by decide,
        show ((0 : ℤ), (-1 : ℤ)) ≠ (0, 1) by decide, ↓reduceIte]
      have harg : gmul M.d (gadd M.b (gmul q M.d)) = gadd (gneg q) (gmul M.d M.b) := by
        ext <;> (simp only [gadd, gmul, gneg, hd]; ring)
      rw [harg]
      have s1 := (WordEquiv.refl wordDmi).append (wordEquiv_T_add (gneg q) (gmul M.d M.b)).symm
      have s2 : WordEquiv (wordDmi ++ [.T (gneg q), .T (gmul M.d M.b)])
                          ((wordDmi ++ [.T (gneg q)]) ++ [.T (gmul M.d M.b)]) := by
        simp; exact WordEquiv.refl _
      have hrel := rel_Dmi_Tq (gneg q); rw [gneg_gneg] at hrel
      have s3 := hrel.append (WordEquiv.refl [.T (gmul M.d M.b)])
      have s4 : WordEquiv (([.T q] ++ wordDmi) ++ [.T (gmul M.d M.b)])
                          (.T q :: (wordDmi ++ [.T (gmul M.d M.b)])) := by
        simp; exact WordEquiv.refl _
      exact s1.trans (s2.trans (s3.trans s4))
  · have hMa : (SL2Zi.T q * M).a = gadd M.a (gmul q M.c) := by
      simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T]; rw [one_gmul]
    have hdm := divmodNearest_add_mul M.a M.c q hc
    have hq1 : (stepMat (SL2Zi.T q * M)).1 = gadd q (stepMat M).1 := by
      dsimp [stepMat]; rw [hMa, hMc, hdm, gadd_comm]
    have hM' : (stepMat (SL2Zi.T q * M)).2 = (stepMat M).2 := by
      apply SL2Zi.ext
      · dsimp only [stepMat]; exact hMc
      · dsimp only [stepMat]; simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, zero_gmul, one_gmul, zero_gadd]
      · dsimp only [stepMat]; rw [hMa, hMc, hdm]
      · dsimp only [stepMat]; rw [hMa, hMc, hdm]
        ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, gadd, gsub, gmul, gneg]; ring)
    rw [hq1, hM']
    change WordEquiv ([.T (gadd q (stepMat M).1)] ++ (.S :: factorSL2 (stepMat M).2))
                     ([.T q, .T (stepMat M).1] ++ (.S :: factorSL2 (stepMat M).2))
    exact (wordEquiv_T_add q (stepMat M).1).symm.append (WordEquiv.refl _)

lemma divmodNearest_neg_neg (a b : GInt) :
    divmodNearest (gneg a) (gneg b) = ((divmodNearest a b).1, gneg (divmodNearest a b).2) := by
  unfold divmodNearest
  have h1 : gnorm (gneg b) = gnorm b := gnorm_neg b
  have h2 : gmul (gneg a) (gconj (gneg b)) = gmul a (gconj b) := by
    ext <;> simp [gmul, gneg, gconj] <;> ring
  rw [h1, h2]
  ext <;> (dsimp [gsub, gmul, gneg]; try ring)

/-- Unconditional `-I` cocycle law: `factorSL2 (Dm1 * M) ~ wordDm1 ++ factorSL2 M` for ALL `M`. -/
lemma factorSL2_Dm1_mul (M : SL2Zi) :
    WordEquiv (factorSL2 (SL2Zi.Dm1 * M)) (wordDm1 ++ factorSL2 M) := by
  have hMc : (SL2Zi.Dm1 * M).c = gneg M.c := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
  have hMa : (SL2Zi.Dm1 * M).a = gneg M.a := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
  have hMb : (SL2Zi.Dm1 * M).b = gneg M.b := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
  have hMd : (SL2Zi.Dm1 * M).d = gneg M.d := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
  have hc_iff : gneg M.c = (0, 0) ↔ M.c = (0, 0) := by
    constructor <;> intro h <;> ext
    · have := congrArg Prod.fst h; dsimp [gneg] at this; linarith
    · have := congrArg Prod.snd h; dsimp [gneg] at this; linarith
    · rw [h]; rfl
    · rw [h]; rfl
  rw [factorSL2.eq_def (SL2Zi.Dm1 * M), factorSL2.eq_def M]
  simp only [hMc, hc_iff]
  split_ifs with hc
  · rw [hMa, hMd, hMb]
    have hdb : gmul (gneg M.d) (gneg M.b) = gmul M.d M.b := by
      ext <;> (simp only [gmul, gneg]; ring)
    rw [hdb, ← List.append_assoc]
    refine WordEquiv.append ?_ (WordEquiv.refl _)
    rcases unit_of_c_zero M hc with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha]; simp [unitWord, gneg]; exact WordEquiv.refl _
    · rw [ha]; simp [unitWord, gneg]; exact rel_S4.symm
    · rw [ha]; simp [unitWord, gneg]; exact rel_Dm1_Di.symm
    · rw [ha]; simp [unitWord, gneg]; exact rel_Dm1_Dmi.symm
  · have hq : (stepMat (SL2Zi.Dm1 * M)).1 = (stepMat M).1 := by
      dsimp only [stepMat]; rw [hMa, hMc, divmodNearest_neg_neg]
    have hM' : (stepMat (SL2Zi.Dm1 * M)).2 = SL2Zi.Dm1 * (stepMat M).2 := by
      apply SL2Zi.ext
      · dsimp only [stepMat]; rw [hMc]; ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
      · dsimp only [stepMat]; rw [hMd]; ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
      · dsimp only [stepMat]; rw [hMa, hMc, divmodNearest_neg_neg]
        ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gmul, gneg]; ring)
      · dsimp only [stepMat]; rw [hMa, hMc, hMb, hMd, divmodNearest_neg_neg]
        ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, gadd, gsub, gmul, gneg]; ring)
    rw [hq, hM']
    have ih := factorSL2_Dm1_mul (stepMat M).2
    set q := (stepMat M).1
    set rest := factorSL2 (stepMat M).2
    have s1 : WordEquiv (.T q :: .S :: factorSL2 (SL2Zi.Dm1 * (stepMat M).2))
                        ([.T q, .S] ++ (wordDm1 ++ rest)) :=
      (WordEquiv.refl [.T q, .S]).append ih
    have s2 : WordEquiv ([.T q, .S] ++ (wordDm1 ++ rest))
                        ([.T q] ++ (([.S] ++ wordDm1) ++ rest)) := by simp; exact WordEquiv.refl _
    have s3 := (WordEquiv.refl [.T q]).append (rel_Dm1_S.symm.append (WordEquiv.refl rest))
    have s4 : WordEquiv ([.T q] ++ ((wordDm1 ++ [.S]) ++ rest))
                        (([.T q] ++ wordDm1) ++ (.S :: rest)) := by simp; exact WordEquiv.refl _
    have s5 := (rel_Dm1_Tq q).symm.append (WordEquiv.refl (.S :: rest))
    have s6 : WordEquiv ((wordDm1 ++ [.T q]) ++ (.S :: rest))
                        (wordDm1 ++ (.T q :: .S :: rest)) := by simp; exact WordEquiv.refl _
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
termination_by gnormNat M.c
decreasing_by exact stepMat_norm_lt M hc

/-! ## 6. Cancellation Helpers & Simultaneous Strong Induction on `N(a) + N(c)` -/

private lemma wordEquiv_cancel_S_left {w1 w2 : List SL2Zi.Gen}
    (h : WordEquiv (.S :: w1) (.S :: w2)) : WordEquiv w1 w2 := by
  have s1 : WordEquiv w1 ([] ++ w1) := WordEquiv.refl _
  have s2 := rel_S4.symm.append (WordEquiv.refl w1)
  have s3 : WordEquiv ([.S, .S, .S, .S] ++ w1) ([.S, .S, .S] ++ (.S :: w1)) := by simp; exact WordEquiv.refl _
  have s4 := (WordEquiv.refl [.S, .S, .S]).append h
  have s5 : WordEquiv ([.S, .S, .S] ++ (.S :: w2)) ([.S, .S, .S, .S] ++ w2) := by simp; exact WordEquiv.refl _
  have s6 := rel_S4.append (WordEquiv.refl w2)
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

private lemma factorSL2_Di_of_c_zero (M : SL2Zi) (hc : M.c = (0, 0)) :
    WordEquiv (factorSL2 (SL2Zi.Di * M)) (wordDi ++ factorSL2 M) := by
  have hMc : (SL2Zi.Di * M).c = (0, 0) := by
    simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, hc, gmul_zero, zero_gmul, gadd_zero]
  rw [factorSL2.eq_def (SL2Zi.Di * M), factorSL2.eq_def M, dif_pos hMc, dif_pos hc]
  have hdb : gmul (SL2Zi.Di * M).d (SL2Zi.Di * M).b = gmul M.d M.b := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul, hc]; ring)
  rw [hdb, ← List.append_assoc]
  refine WordEquiv.append ?_ (WordEquiv.refl _)
  rcases unit_of_c_zero M hc with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
  · have ha' : (SL2Zi.Di * M).a = (0, 1) := by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul, ha, hc]; ring)
    rw [ha', ha]; simp [unitWord]; exact WordEquiv.refl _
  · have ha' : (SL2Zi.Di * M).a = (0, -1) := by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul, ha, hc]; ring)
    rw [ha', ha]; simp [unitWord]
    have h1 : WordEquiv wordDmi (wordDi ++ wordDm1) := by
      have a := rel_Di_Di.symm.append (WordEquiv.refl wordDmi)
      have b : WordEquiv ((wordDi ++ wordDi) ++ wordDmi) (wordDi ++ (wordDi ++ wordDmi)) := by simp; exact WordEquiv.refl _
      have c := (WordEquiv.refl wordDi).append rel_Di_Dmi
      have d : WordEquiv (wordDi ++ []) wordDi := by simp; exact WordEquiv.refl _
      -- Wait: Di * Dm1 = Dmi! Check: (wordDi ++ wordDm1) ~ wordDi ++ (wordDmi ++ wordDmi) = (wordDi ++ wordDmi) ++ wordDmi ~ wordDmi!
      have p1 := (WordEquiv.refl wordDi).append rel_Dmi_Dmi.symm
      have p2 : WordEquiv (wordDi ++ (wordDmi ++ wordDmi)) ((wordDi ++ wordDmi) ++ wordDmi) := by simp; exact WordEquiv.refl _
      have p3 := rel_Di_Dmi.append (WordEquiv.refl wordDmi)
      exact (p1.trans (p2.trans p3)).symm
    exact h1
  · have ha' : (SL2Zi.Di * M).a = (-1, 0) := by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul, ha, hc]; ring)
    rw [ha', ha]; simp [unitWord]; exact rel_Di_Di.symm
  · have ha' : (SL2Zi.Di * M).a = (1, 0) := by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, gadd, gmul, ha, hc]; ring)
    rw [ha', ha]; simp [unitWord]; exact rel_Di_Dmi.symm

private lemma factorSL2_Dmi_of_c_zero (M : SL2Zi) (hc : M.c = (0, 0)) :
    WordEquiv (factorSL2 (SL2Zi.Dmi * M)) (wordDmi ++ factorSL2 M) := by
  have hMc : (SL2Zi.Dmi * M).c = (0, 0) := by
    simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, hc, gmul_zero, zero_gmul, gadd_zero]
  rw [factorSL2.eq_def (SL2Zi.Dmi * M), factorSL2.eq_def M, dif_pos hMc, dif_pos hc]
  have hdb : gmul (SL2Zi.Dmi * M).d (SL2Zi.Dmi * M).b = gmul M.d M.b := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul, hc]; ring)
  rw [hdb, ← List.append_assoc]
  refine WordEquiv.append ?_ (WordEquiv.refl _)
  rcases unit_of_c_zero M hc with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
  · have ha' : (SL2Zi.Dmi * M).a = (0, -1) := by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul, ha, hc]; ring)
    rw [ha', ha]; simp [unitWord]; exact WordEquiv.refl _
  · have ha' : (SL2Zi.Dmi * M).a = (0, 1) := by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul, ha, hc]; ring)
    rw [ha', ha]; simp [unitWord]
    have p1 := (WordEquiv.refl wordDmi).append rel_Di_Di.symm
    have p2 : WordEquiv (wordDmi ++ (wordDi ++ wordDi)) ((wordDmi ++ wordDi) ++ wordDi) := by simp; exact WordEquiv.refl _
    have p3 := rel_Dmi_Di.append (WordEquiv.refl wordDi)
    exact (p1.trans (p2.trans p3)).symm
  · have ha' : (SL2Zi.Dmi * M).a = (1, 0) := by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul, ha, hc]; ring)
    rw [ha', ha]; simp [unitWord]; exact rel_Dmi_Di.symm
  · have ha' : (SL2Zi.Dmi * M).a = (-1, 0) := by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, gadd, gmul, ha, hc]; ring)
    rw [ha', ha]; simp [unitWord]; exact rel_Dmi_Dmi.symm

private lemma factorSL2_S_of_c_zero (M : SL2Zi) (hc : M.c = (0, 0)) :
    WordEquiv (factorSL2 (SL2Zi.S * M)) (.S :: factorSL2 M) := by
  have hSc : (SL2Zi.S * M).c = M.a := by
    simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, hc, gmul_zero, one_gmul, gadd_zero]
  have hSa : (SL2Zi.S * M).a = (0, 0) := by
    simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, hc, zero_gmul, gmul_zero, gadd_zero]
  have hSc_ne : (SL2Zi.S * M).c ≠ (0, 0) := by
    rw [hSc]
    rcases unit_of_c_zero M hc with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> (rw [ha]; decide)
  rw [factorSL2.eq_def (SL2Zi.S * M), dif_neg hSc_ne]
  have hdm0 : divmodNearest (0, 0) M.a = ((0, 0), (0, 0)) := by
    have hnb : 0 < gnorm M.a := (gnorm_pos_iff M.a).mpr (by rw [← hSc]; exact hSc_ne)
    unfold divmodNearest
    have hmul0 : gmul (0, 0) (gconj M.a) = (0, 0) := zero_gmul _
    rw [hmul0]
    have hdiv : (2 * (0 : ℤ) + gnorm M.a) / (2 * gnorm M.a) = 0 := by
      rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp only [hdiv, zero_gmul]; decide
  have hq : (stepMat (SL2Zi.S * M)).1 = (0, 0) := by
    dsimp only [stepMat]; rw [hSa, hSc, hdm0]
  have hM' : (stepMat (SL2Zi.S * M)).2 = M := by
    apply SL2Zi.ext
    · dsimp only [stepMat]; exact hSc
    · dsimp only [stepMat]; ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, gadd, gmul, hc]; ring)
    · dsimp only [stepMat]; rw [hSa, hSc, hdm0]; rw [hc]; rfl
    · dsimp only [stepMat]; rw [hSa, hSc, hdm0]
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, gadd, gsub, gmul, gneg, hc]; ring)
  dsimp only; rw [hq, hM']
  change WordEquiv ([.T (0, 0)] ++ (.S :: factorSL2 M)) ([] ++ (.S :: factorSL2 M))
  exact wordEquiv_T_zero.append (WordEquiv.refl _)

/-- Helper: quotient of `divmodNearest a b` when `2*num.1` and `2*num.2` lie in `[-nb, nb)`. -/
private lemma divmodNearest_eq_zero_of_bounds (a b : GInt) (hb : b ≠ (0, 0))
    (h1l : -gnorm b ≤ 2 * (gmul a (gconj b)).1) (h1u : 2 * (gmul a (gconj b)).1 < gnorm b)
    (h2l : -gnorm b ≤ 2 * (gmul a (gconj b)).2) (h2u : 2 * (gmul a (gconj b)).2 < gnorm b) :
    divmodNearest a b = ((0, 0), a) := by
  have hnb : 0 < gnorm b := (gnorm_pos_iff b).mpr hb
  unfold divmodNearest
  have d1 : (2 * (gmul a (gconj b)).1 + gnorm b) / (2 * gnorm b) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have d2 : (2 * (gmul a (gconj b)).2 + gnorm b) / (2 * gnorm b) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp only [d1, d2, zero_gmul]
  ext <;> simp [gsub]

private lemma divmodNearest_eq_one_of_bounds (a b : GInt) (hb : b ≠ (0, 0))
    (h1 : 2 * (gmul a (gconj b)).1 = gnorm b)
    (h2l : -gnorm b ≤ 2 * (gmul a (gconj b)).2) (h2u : 2 * (gmul a (gconj b)).2 < gnorm b) :
    divmodNearest a b = ((1, 0), gsub a b) := by
  have hnb : 0 < gnorm b := (gnorm_pos_iff b).mpr hb
  unfold divmodNearest
  have d1 : (2 * (gmul a (gconj b)).1 + gnorm b) / (2 * gnorm b) = 1 := by
    rw [h1, show gnorm b + gnorm b = 2 * gnorm b by ring, Int.ediv_self (by omega)]
  have d2 : (2 * (gmul a (gconj b)).2 + gnorm b) / (2 * gnorm b) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp only [d1, d2, one_gmul]

private lemma divmodNearest_eq_i_of_bounds (a b : GInt) (hb : b ≠ (0, 0))
    (h1l : -gnorm b ≤ 2 * (gmul a (gconj b)).1) (h1u : 2 * (gmul a (gconj b)).1 < gnorm b)
    (h2 : 2 * (gmul a (gconj b)).2 = gnorm b) :
    divmodNearest a b = ((0, 1), gsub a (gmul (0, 1) b)) := by
  have hnb : 0 < gnorm b := (gnorm_pos_iff b).mpr hb
  unfold divmodNearest
  have d1 : (2 * (gmul a (gconj b)).1 + gnorm b) / (2 * gnorm b) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have d2 : (2 * (gmul a (gconj b)).2 + gnorm b) / (2 * gnorm b) = 1 := by
    rw [h2, show gnorm b + gnorm b = 2 * gnorm b by ring, Int.ediv_self (by omega)]
  simp only [d1, d2]

private lemma divmodNearest_eq_1i_of_bounds (a b : GInt) (hb : b ≠ (0, 0))
    (h1 : 2 * (gmul a (gconj b)).1 = gnorm b)
    (h2 : 2 * (gmul a (gconj b)).2 = gnorm b) :
    divmodNearest a b = ((1, 1), gsub a (gmul (1, 1) b)) := by
  have hnb : 0 < gnorm b := (gnorm_pos_iff b).mpr hb
  unfold divmodNearest
  have d1 : (2 * (gmul a (gconj b)).1 + gnorm b) / (2 * gnorm b) = 1 := by
    rw [h1, show gnorm b + gnorm b = 2 * gnorm b by ring, Int.ediv_self (by omega)]
  have d2 : (2 * (gmul a (gconj b)).2 + gnorm b) / (2 * gnorm b) = 1 := by
    rw [h2, show gnorm b + gnorm b = 2 * gnorm b by ring, Int.ediv_self (by omega)]
  simp only [d1, d2]

/-- Matrix identities for the four unit conjugations `S * T u * S = D_v * T u_mid * S * T u_right`. -/
private lemma mat_ST1S : SL2Zi.S * SL2Zi.T (1, 0) * SL2Zi.S = SL2Zi.T (-1, 0) * SL2Zi.S * SL2Zi.T (-1, 0) := by decide
private lemma mat_STm1S : SL2Zi.S * SL2Zi.T (-1, 0) * SL2Zi.S = SL2Zi.Dm1 * SL2Zi.T (1, 0) * SL2Zi.S * SL2Zi.T (1, 0) := by decide
private lemma mat_STmiS : SL2Zi.S * SL2Zi.T (0, -1) * SL2Zi.S = SL2Zi.Di * SL2Zi.T (0, 1) * SL2Zi.S * SL2Zi.T (0, -1) := by decide
private lemma mat_STiS : SL2Zi.S * SL2Zi.T (0, 1) * SL2Zi.S = SL2Zi.Dmi * SL2Zi.T (0, -1) * SL2Zi.S * SL2Zi.T (0, 1) := by decide
private lemma mat_Di_T (q : GInt) : SL2Zi.Di * SL2Zi.T q = SL2Zi.T (gneg q) * SL2Zi.Di := by
  ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Di, SL2Zi.T, gadd, gmul, gneg]; ring)
private lemma mat_Dmi_T (q : GInt) : SL2Zi.Dmi * SL2Zi.T q = SL2Zi.T (gneg q) * SL2Zi.Dmi := by
  ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dmi, SL2Zi.T, gadd, gmul, gneg]; ring)
private lemma mat_Di_S : SL2Zi.Di * SL2Zi.S = SL2Zi.S * SL2Zi.Dmi := by decide
private lemma mat_Dmi_S : SL2Zi.Dmi * SL2Zi.S = SL2Zi.S * SL2Zi.Di := by decide
private lemma mat_S_S : SL2Zi.S * SL2Zi.S = SL2Zi.Dm1 := by decide
private lemma mat_Dm1_Dm1 : SL2Zi.Dm1 * SL2Zi.Dm1 = 1 := by decide
private lemma mat_Dm1_S : SL2Zi.Dm1 * SL2Zi.S = SL2Zi.S * SL2Zi.Dm1 := by decide
private lemma mat_Dm1_T (q : GInt) : SL2Zi.Dm1 * SL2Zi.T q = SL2Zi.T q * SL2Zi.Dm1 := by
  ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.Dm1, SL2Zi.T, gadd, gmul]; ring)

/-- Simultaneous strong induction target on `n = N(a) + N(c)`. -/
private def CocycleStep (M : SL2Zi) : Prop :=
  WordEquiv (factorSL2 (SL2Zi.Di  * M)) (wordDi  ++ factorSL2 M) ∧
  WordEquiv (factorSL2 (SL2Zi.Dmi * M)) (wordDmi ++ factorSL2 M) ∧
  WordEquiv (factorSL2 (SL2Zi.S   * M)) (.S      :: factorSL2 M)

/-- Unified helper: given `S * M = T u * S * M_u`, `factorSL2 (S * M) ~ .T u :: .S :: factorSL2 M_u`,
and `M_small = T u_right * M_u` satisfying `S * M_small` (and `D_v` if needed), deduce
`factorSL2 (S * M) ~ .S :: factorSL2 M`! -/
private lemma S_from_unit_decomp (M M_u : SL2Zi) (u u_mid u_right : GInt)
    (D_mat : SL2Zi) (D_word : List SL2Zi.Gen)
    (hSM_eq : SL2Zi.S * M = SL2Zi.T u * SL2Zi.S * M_u)
    (hmat_rel : SL2Zi.S * SL2Zi.T u * SL2Zi.S = D_mat * SL2Zi.T u_mid * SL2Zi.S * SL2Zi.T u_right)
    (hword_rel : WordEquiv [.S, .T u, .S] (D_word ++ [.T u_mid, .S, .T u_right]))
    (hfac_SM : WordEquiv (factorSL2 (SL2Zi.S * M)) (.T u :: .S :: factorSL2 M_u))
    (hfac_S_small : WordEquiv (factorSL2 (SL2Zi.S * (SL2Zi.T u_right * M_u)))
                              (.S :: factorSL2 (SL2Zi.T u_right * M_u)))
    (hfac_D : WordEquiv (factorSL2 (D_mat * (SL2Zi.T u_mid * SL2Zi.S * (SL2Zi.T u_right * M_u))))
                        (D_word ++ factorSL2 (SL2Zi.T u_mid * SL2Zi.S * (SL2Zi.T u_right * M_u)))) :
    WordEquiv (factorSL2 (SL2Zi.S * M)) (.S :: factorSL2 M) := by
  have hDm1M : SL2Zi.Dm1 * M = D_mat * (SL2Zi.T u_mid * SL2Zi.S * (SL2Zi.T u_right * M_u)) := by
    calc SL2Zi.Dm1 * M = SL2Zi.S * SL2Zi.S * M := by rw [mat_S_S]
      _ = SL2Zi.S * (SL2Zi.S * M) := SL2Zi.mul_assoc' _ _ _
      _ = SL2Zi.S * (SL2Zi.T u * SL2Zi.S * M_u) := by rw [hSM_eq]
      _ = (SL2Zi.S * SL2Zi.T u * SL2Zi.S) * M_u := by simp only [SL2Zi.mul_assoc']
      _ = (D_mat * SL2Zi.T u_mid * SL2Zi.S * SL2Zi.T u_right) * M_u := by rw [hmat_rel]
      _ = D_mat * (SL2Zi.T u_mid * SL2Zi.S * (SL2Zi.T u_right * M_u)) := by simp only [SL2Zi.mul_assoc']
  have h1 : WordEquiv (factorSL2 (SL2Zi.Dm1 * M))
                      (D_word ++ [.T u_mid, .S, .T u_right] ++ factorSL2 M_u) := by
    rw [hDm1M]
    have a1 := hfac_D
    have a2 := factorSL2_T_mul u_mid (SL2Zi.S * (SL2Zi.T u_right * M_u))
    rw [← SL2Zi.mul_assoc'] at a2
    have a3 := (WordEquiv.refl [.T u_mid]).append hfac_S_small
    have a4 := (WordEquiv.refl [.T u_mid, .S]).append (factorSL2_T_mul u_right M_u)
    have b := a2.trans (a3.trans a4)
    have c := a1.trans ((WordEquiv.refl D_word).append b)
    have d : WordEquiv (D_word ++ (.T u_mid :: .S :: .T u_right :: factorSL2 M_u))
                       (D_word ++ [.T u_mid, .S, .T u_right] ++ factorSL2 M_u) := by
      simp; exact WordEquiv.refl _
    exact c.trans d
  have h2 : WordEquiv (factorSL2 (SL2Zi.Dm1 * M)) (.S :: factorSL2 (SL2Zi.S * M)) := by
    have s1 := h1.trans (hword_rel.symm.append (WordEquiv.refl (factorSL2 M_u)))
    have s2 : WordEquiv ([.S, .T u, .S] ++ factorSL2 M_u) (.S :: (.T u :: .S :: factorSL2 M_u)) := by
      simp; exact WordEquiv.refl _
    exact s1.trans (s2.trans ((WordEquiv.refl [.S]).append hfac_SM.symm))
  have h3 : WordEquiv (.S :: factorSL2 (SL2Zi.S * M)) (.S :: (.S :: factorSL2 M)) :=
    h2.symm.trans (factorSL2_Dm1_mul M)
  exact wordEquiv_cancel_S_left h3

/-- Helper: `S * M` when `M.a = (-1+i) * M.c` and `gnorm M.c = 1` (the unique double-tie case!). -/
private lemma S_step_double_tie (M : SL2Zi) (hc1 : gnorm M.c = 1) (ha : M.a = gmul (-1, 1) M.c) :
    WordEquiv (factorSL2 (SL2Zi.S * M)) (.S :: factorSL2 M) := by
  have hc_ne : M.c ≠ (0, 0) := (gnorm_pos_iff M.c).mp (by omega)
  have ha_ne : M.a ≠ (0, 0) := (gnorm_pos_iff M.a).mp (by rw [ha, gnorm_mul, hc1]; decide)
  -- M = T (-1, 1) * S * M' where M'.c = 0!
  have hdmM : divmodNearest M.a M.c = ((-1, 1), (0, 0)) := by
    rw [ha]
    have := divmodNearest_add_mul (0, 0) M.c (-1, 1) hc_ne
    have h0 : divmodNearest (0, 0) M.c = ((0, 0), (0, 0)) := by
      unfold divmodNearest; rw [zero_gmul]
      have hd : (2 * (0 : ℤ) + gnorm M.c) / (2 * gnorm M.c) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      simp only [hd, zero_gmul]; decide
    simpa [zero_gadd, h0] using this
  have hqM : (stepMat M).1 = (-1, 1) := by dsimp [stepMat]; rw [hdmM]
  set M' := (stepMat M).2
  have hM'c : M'.c = (0, 0) := by dsimp [M', stepMat]; rw [hdmM]; rfl
  have hMeq : M = SL2Zi.T (-1, 1) * SL2Zi.S * M' := by rw [← hqM, stepMat_eq]
  have hfacM : factorSL2 M = .T (-1, 1) :: .S :: factorSL2 M' := by
    rw [factorSL2.eq_def M, dif_neg hc_ne]; dsimp only; rw [hqM]
  -- Compute S * M = S * T (-1, 1) * S * M' = T (1, 1) * S * T (1, -1) * S * Dm1 * T (1, 1) * M'
  -- Step 1 on S * M: divmodNearest (-M.c) M.a = ((1, 1), M.c)!
  have hSMc : (SL2Zi.S * M).c = M.a := by
    simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, one_gmul, zero_gmul, gadd_zero]
  have hSMa : (SL2Zi.S * M).a = gneg M.c := by
    simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, zero_gmul, zero_gadd]
    ext <;> (simp only [gmul, gneg]; ring)
  have hnum : gmul (gneg M.c) (gconj M.a) = (1, 1) := by
    rw [ha]; ext <;> (simp only [gmul, gneg, gconj]; unfold gnorm at hc1; nlinarith)
  have hna : gnorm M.a = 2 := by rw [ha, gnorm_mul, hc1]; decide
  have hdm1 : divmodNearest (gneg M.c) M.a = ((1, 1), M.c) := by
    have h := divmodNearest_eq_1i_of_bounds (gneg M.c) M.a ha_ne (by rw [hnum, hna]; rfl) (by rw [hnum, hna]; rfl)
    rw [h, ha]; ext <;> (simp only [gsub, gmul, gneg]; try ring)
  rw [factorSL2.eq_def (SL2Zi.S * M), dif_neg (by rw [hSMc]; exact ha_ne)]; dsimp only
  have hq1 : (stepMat (SL2Zi.S * M)).1 = (1, 1) := by dsimp [stepMat]; rw [hSMa, hSMc, hdm1]
  set M1 := (stepMat (SL2Zi.S * M)).2
  have hM1a : M1.a = M.a := by dsimp [M1, stepMat]; exact hSMc
  have hM1c : M1.c = gneg M.c := by dsimp [M1, stepMat]; rw [hSMa, hSMc, hdm1]
  have hM1c_ne : M1.c ≠ (0, 0) := by
    rw [hM1c]; intro h; apply hc_ne; ext
    · have := congrArg Prod.fst h; dsimp [gneg] at this; linarith
    · have := congrArg Prod.snd h; dsimp [gneg] at this; linarith
  -- Step 2 on M1: divmodNearest M.a (-M.c) = ((1, -1), (0, 0))!
  have hdm2 : divmodNearest M.a (gneg M.c) = ((1, -1), (0, 0)) := by
    have ha2 : M.a = gmul (1, -1) (gneg M.c) := by rw [ha]; ext <;> (simp only [gmul, gneg]; ring)
    rw [ha2]
    have := divmodNearest_add_mul (0, 0) (gneg M.c) (1, -1) (by rw [← hM1c]; exact hM1c_ne)
    have h0 : divmodNearest (0, 0) (gneg M.c) = ((0, 0), (0, 0)) := by
      unfold divmodNearest; rw [zero_gmul, gnorm_neg]
      have hd : (2 * (0 : ℤ) + gnorm M.c) / (2 * gnorm M.c) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      simp only [hd, zero_gmul]; decide
    simpa [zero_gadd, h0] using this
  rw [hq1, factorSL2.eq_def M1, dif_neg hM1c_ne]; dsimp only
  have hq2 : (stepMat M1).1 = (1, -1) := by dsimp [stepMat]; rw [hM1a, hM1c, hdm2]
  set M2 := (stepMat M1).2
  have hM2eq : M2 = SL2Zi.Dm1 * (SL2Zi.T (1, 1) * M') := by
    have hmat_rel : SL2Zi.S * SL2Zi.T (-1, 1) * SL2Zi.S =
        SL2Zi.T (1, 1) * SL2Zi.S * SL2Zi.T (1, -1) * SL2Zi.S * SL2Zi.Dm1 * SL2Zi.T (1, 1) := by decide
    have h1 : SL2Zi.T (1, 1) * SL2Zi.S * (SL2Zi.T (1, -1) * SL2Zi.S * M2) =
        SL2Zi.T (1, 1) * SL2Zi.S * (SL2Zi.T (1, -1) * SL2Zi.S * (SL2Zi.Dm1 * (SL2Zi.T (1, 1) * M'))) := by
      calc SL2Zi.T (1, 1) * SL2Zi.S * (SL2Zi.T (1, -1) * SL2Zi.S * M2)
          = SL2Zi.T (1, 1) * SL2Zi.S * M1 := by rw [← hq2, stepMat_eq]
        _ = SL2Zi.S * M := by rw [← hq1, stepMat_eq]
        _ = SL2Zi.S * (SL2Zi.T (-1, 1) * SL2Zi.S * M') := by rw [hMeq]
        _ = (SL2Zi.S * SL2Zi.T (-1, 1) * SL2Zi.S) * M' := by simp only [SL2Zi.mul_assoc']
        _ = (SL2Zi.T (1, 1) * SL2Zi.S * SL2Zi.T (1, -1) * SL2Zi.S * SL2Zi.Dm1 * SL2Zi.T (1, 1)) * M' := by rw [hmat_rel]
        _ = SL2Zi.T (1, 1) * SL2Zi.S * (SL2Zi.T (1, -1) * SL2Zi.S * (SL2Zi.Dm1 * (SL2Zi.T (1, 1) * M'))) := by
              simp only [SL2Zi.mul_assoc']
    set P := SL2Zi.T (1, 1) * SL2Zi.S * SL2Zi.T (1, -1) * SL2Zi.S
    have h2 : P * M2 = P * (SL2Zi.Dm1 * (SL2Zi.T (1, 1) * M')) := by
      simpa only [P, SL2Zi.mul_assoc'] using h1
    have h3 := congrArg (fun X => P.inv * X) h2
    simpa only [← SL2Zi.mul_assoc', SL2Zi.inv_mul_self, SL2Zi.one_mul'] using h3
  rw [hq2, hM2eq, hfacM]
  have s1 := (WordEquiv.refl [.T (1, 1), .S, .T (1, -1), .S]).append (factorSL2_Dm1_mul (SL2Zi.T (1, 1) * M'))
  have s2 := (WordEquiv.refl ([.T (1, 1), .S, .T (1, -1), .S] ++ wordDm1)).append (factorSL2_T_mul (1, 1) M')
  have s12 : WordEquiv ([.T (1, 1), .S, .T (1, -1), .S] ++ factorSL2 (SL2Zi.Dm1 * (SL2Zi.T (1, 1) * M')))
                       (([.T (1, 1), .S, .T (1, -1), .S] ++ wordDm1 ++ [.T (1, 1)]) ++ factorSL2 M') := by
    have a : WordEquiv ([.T (1, 1), .S, .T (1, -1), .S] ++ (wordDm1 ++ factorSL2 (SL2Zi.T (1, 1) * M')))
                       (([.T (1, 1), .S, .T (1, -1), .S] ++ wordDm1) ++ factorSL2 (SL2Zi.T (1, 1) * M')) := by
      simp; exact WordEquiv.refl _
    have b : WordEquiv (([.T (1, 1), .S, .T (1, -1), .S] ++ wordDm1) ++ (.T (1, 1) :: factorSL2 M'))
                       (([.T (1, 1), .S, .T (1, -1), .S] ++ wordDm1 ++ [.T (1, 1)]) ++ factorSL2 M') := by
      simp; exact WordEquiv.refl _
    exact s1.trans (a.trans (s2.trans b))
  have s3 := rel_STm1iS.symm.append (WordEquiv.refl (factorSL2 M'))
  exact s12.trans s3

/-- Main strong induction proving `CocycleStep M` (`Di * M`, `Dmi * M`, `S * M`) for EVERY `M ∈ SL_2(Z[i])`. -/
private lemma cocycleStep_all : ∀ n : ℕ, ∀ M : SL2Zi, gnormNat M.a + gnormNat M.c ≤ n → CocycleStep M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    -- Step A: prove CocycleStep M for all M with N(a) + N(c) ≤ n and N(c) ≤ N(a)!
    have stepA : ∀ M : SL2Zi, gnormNat M.a + gnormNat M.c ≤ n → gnormNat M.c ≤ gnormNat M.a →
        CocycleStep M := by
      intro M hle hca
      -- First prove Di * M and Dmi * M
      have hDi : WordEquiv (factorSL2 (SL2Zi.Di * M)) (wordDi ++ factorSL2 M) := by
        by_cases hc : M.c = (0, 0)
        · exact factorSL2_Di_of_c_zero M hc
        · set sm := stepMat M
          set q := sm.1; set M' := sm.2
          have hM'lt : gnormNat M'.a + gnormNat M'.c < n := by
            have h1 : M'.a = M.c := rfl
            have h2 : gnormNat M'.c < gnormNat M.c := stepMat_norm_lt M hc
            rw [h1]; omega
          have hDmiM'lt : gnormNat (SL2Zi.Dmi * M').a + gnormNat (SL2Zi.Dmi * M').c < n := by
            have ha : gnormNat (SL2Zi.Dmi * M').a = gnormNat M'.a := by
              change gnormNat (gadd (gmul (0, -1) M'.a) (gmul (0, 0) M'.c)) = _
              rw [zero_gmul, gadd_zero, gnormNat_mul]; simp [gnormNat]
            have hc' : gnormNat (SL2Zi.Dmi * M').c = gnormNat M'.c := by
              change gnormNat (gadd (gmul (0, 0) M'.a) (gmul (0, 1) M'.c)) = _
              rw [zero_gmul, zero_gadd, gnormNat_mul]; simp [gnormNat]
            rw [ha, hc']; exact hM'lt
          have hEq : SL2Zi.Di * M = SL2Zi.T (gneg q) * (SL2Zi.S * (SL2Zi.Dmi * M')) := by
            calc SL2Zi.Di * M = SL2Zi.Di * (SL2Zi.T q * SL2Zi.S * M') := by rw [stepMat_eq]
              _ = (SL2Zi.Di * SL2Zi.T q) * SL2Zi.S * M' := by simp only [SL2Zi.mul_assoc']
              _ = SL2Zi.T (gneg q) * (SL2Zi.Di * SL2Zi.S) * M' := by rw [mat_Di_T]; simp only [SL2Zi.mul_assoc']
              _ = SL2Zi.T (gneg q) * (SL2Zi.S * (SL2Zi.Dmi * M')) := by rw [mat_Di_S]; simp only [SL2Zi.mul_assoc']
          rw [hEq, factorSL2.eq_def M, dif_neg hc]
          have a1 := factorSL2_T_mul (gneg q) (SL2Zi.S * (SL2Zi.Dmi * M'))
          have a2 := (WordEquiv.refl [.T (gneg q)]).append (ih _ hDmiM'lt (SL2Zi.Dmi * M') (le_refl _)).2.2
          have a3 := (WordEquiv.refl [.T (gneg q), .S]).append (ih _ hM'lt M' (le_refl _)).2.1
          have s1 : WordEquiv ([.T (gneg q), .S] ++ (wordDmi ++ factorSL2 M'))
                              ([.T (gneg q)] ++ (([.S] ++ wordDmi) ++ factorSL2 M')) := by simp; exact WordEquiv.refl _
          have s2 := (WordEquiv.refl [.T (gneg q)]).append (rel_Di_S.symm.append (WordEquiv.refl (factorSL2 M')))
          have s3 : WordEquiv ([.T (gneg q)] ++ ((wordDi ++ [.S]) ++ factorSL2 M'))
                              (([.T (gneg q)] ++ wordDi) ++ (.S :: factorSL2 M')) := by simp; exact WordEquiv.refl _
          have s4 := (rel_Di_Tq q).symm.append (WordEquiv.refl (.S :: factorSL2 M'))
          have s5 : WordEquiv ((wordDi ++ [.T q]) ++ (.S :: factorSL2 M'))
                              (wordDi ++ (.T q :: .S :: factorSL2 M')) := by simp; exact WordEquiv.refl _
          exact a1.trans (a2.trans (a3.trans (s1.trans (s2.trans (s3.trans (s4.trans s5))))))
      have hDmi : WordEquiv (factorSL2 (SL2Zi.Dmi * M)) (wordDmi ++ factorSL2 M) := by
        by_cases hc : M.c = (0, 0)
        · exact factorSL2_Dmi_of_c_zero M hc
        · set sm := stepMat M
          set q := sm.1; set M' := sm.2
          have hM'lt : gnormNat M'.a + gnormNat M'.c < n := by
            have h1 : M'.a = M.c := rfl
            have h2 : gnormNat M'.c < gnormNat M.c := stepMat_norm_lt M hc
            rw [h1]; omega
          have hDiM'lt : gnormNat (SL2Zi.Di * M').a + gnormNat (SL2Zi.Di * M').c < n := by
            have ha : gnormNat (SL2Zi.Di * M').a = gnormNat M'.a := by
              change gnormNat (gadd (gmul (0, 1) M'.a) (gmul (0, 0) M'.c)) = _
              rw [zero_gmul, gadd_zero, gnormNat_mul]; simp [gnormNat]
            have hc' : gnormNat (SL2Zi.Di * M').c = gnormNat M'.c := by
              change gnormNat (gadd (gmul (0, 0) M'.a) (gmul (0, -1) M'.c)) = _
              rw [zero_gmul, zero_gadd, gnormNat_mul]; simp [gnormNat]
            rw [ha, hc']; exact hM'lt
          have hEq : SL2Zi.Dmi * M = SL2Zi.T (gneg q) * (SL2Zi.S * (SL2Zi.Di * M')) := by
            calc SL2Zi.Dmi * M = SL2Zi.Dmi * (SL2Zi.T q * SL2Zi.S * M') := by rw [stepMat_eq]
              _ = (SL2Zi.Dmi * SL2Zi.T q) * SL2Zi.S * M' := by simp only [SL2Zi.mul_assoc']
              _ = SL2Zi.T (gneg q) * (SL2Zi.Dmi * SL2Zi.S) * M' := by rw [mat_Dmi_T]; simp only [SL2Zi.mul_assoc']
              _ = SL2Zi.T (gneg q) * (SL2Zi.S * (SL2Zi.Di * M')) := by rw [mat_Dmi_S]; simp only [SL2Zi.mul_assoc']
          rw [hEq, factorSL2.eq_def M, dif_neg hc]
          have a1 := factorSL2_T_mul (gneg q) (SL2Zi.S * (SL2Zi.Di * M'))
          have a2 := (WordEquiv.refl [.T (gneg q)]).append (ih _ hDiM'lt (SL2Zi.Di * M') (le_refl _)).2.2
          have a3 := (WordEquiv.refl [.T (gneg q), .S]).append (ih _ hM'lt M' (le_refl _)).1
          have s1 : WordEquiv ([.T (gneg q), .S] ++ (wordDi ++ factorSL2 M'))
                              ([.T (gneg q)] ++ (([.S] ++ wordDi) ++ factorSL2 M')) := by simp; exact WordEquiv.refl _
          have s2 := (WordEquiv.refl [.T (gneg q)]).append (rel_Dmi_S.symm.append (WordEquiv.refl (factorSL2 M')))
          have s3 : WordEquiv ([.T (gneg q)] ++ ((wordDmi ++ [.S]) ++ factorSL2 M'))
                              (([.T (gneg q)] ++ wordDmi) ++ (.S :: factorSL2 M')) := by simp; exact WordEquiv.refl _
          have s4 := (rel_Dmi_Tq q).symm.append (WordEquiv.refl (.S :: factorSL2 M'))
          have s5 : WordEquiv ((wordDmi ++ [.T q]) ++ (.S :: factorSL2 M'))
                              (wordDmi ++ (.T q :: .S :: factorSL2 M')) := by simp; exact WordEquiv.refl _
          exact a1.trans (a2.trans (a3.trans (s1.trans (s2.trans (s3.trans (s4.trans s5))))))
      -- Next prove S * M for M with N(c) ≤ N(a)
      have hS : WordEquiv (factorSL2 (SL2Zi.S * M)) (.S :: factorSL2 M) := by
        by_cases hc : M.c = (0, 0)
        · exact factorSL2_S_of_c_zero M hc
        · have hc_pos : 0 < gnormNat M.c := (gnormNat_pos_iff M.c).mpr hc
          have ha_pos : 0 < gnormNat M.a := by omega
          have ha_ne : M.a ≠ (0, 0) := (gnormNat_pos_iff M.a).mp ha_pos
          have hnb_pos : 0 < gnorm M.a := (gnorm_pos_iff M.a).mpr ha_ne
          have hSMc : (SL2Zi.S * M).c = M.a := by
            simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, one_gmul, zero_gmul, gadd_zero]
          have hSMa : (SL2Zi.S * M).a = gneg M.c := by
            simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, zero_gmul, zero_gadd]
            ext <;> (simp only [gmul, gneg]; ring)
          set num := gmul (gneg M.c) (gconj M.a)
          set nb := gnorm M.a
          -- Helper to reduce via any unit u with strictly smaller remainder gnorm(c + u*a) < gnorm c
          have hD_any : ∀ (D_mat : SL2Zi) (D_word : List SL2Zi.Gen) (X : SL2Zi),
              ((D_mat = 1 ∧ D_word = []) ∨
               (D_mat = SL2Zi.Dm1 ∧ D_word = wordDm1) ∨
               (D_mat = SL2Zi.Di ∧ D_word = wordDi) ∨
               (D_mat = SL2Zi.Dmi ∧ D_word = wordDmi)) →
              D_mat * X = SL2Zi.Dm1 * M →
              WordEquiv (factorSL2 (D_mat * X)) (D_word ++ factorSL2 X) := by
            intro D_mat D_word X hD hDX
            rcases hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [SL2Zi.one_mul']; exact WordEquiv.refl _
            · exact factorSL2_Dm1_mul X
            · -- Di * X = Dm1 * M => X = Dmi * Dm1 * M = Di * M!
              have hX : X = SL2Zi.Di * M := by
                have h1 := congrArg (fun Y => SL2Zi.Dmi * Y) hDX
                have h2 : SL2Zi.Dmi * SL2Zi.Di = 1 := by decide
                have h3 : SL2Zi.Dmi * SL2Zi.Dm1 = SL2Zi.Di := by decide
                simpa only [← SL2Zi.mul_assoc', h2, h3, SL2Zi.one_mul'] using h1
              -- So Di * X = Dm1 * M, and we already have hDi : factorSL2 (Di * M) ~ wordDi ++ factorSL2 M!
              rw [hDX, hX]
              have s1 := factorSL2_Dm1_mul M
              have s2 := rel_Di_Di.symm.append (WordEquiv.refl (factorSL2 M))
              have s3 : WordEquiv ((wordDi ++ wordDi) ++ factorSL2 M) (wordDi ++ (wordDi ++ factorSL2 M)) := by
                simp; exact WordEquiv.refl _
              have s4 := (WordEquiv.refl wordDi).append hDi.symm
              exact s1.trans (s2.trans (s3.trans s4))
            · -- Dmi * X = Dm1 * M => X = Dmi * M!
              have hX : X = SL2Zi.Dmi * M := by
                have h1 := congrArg (fun Y => SL2Zi.Di * Y) hDX
                have h2 : SL2Zi.Di * SL2Zi.Dmi = 1 := by decide
                have h3 : SL2Zi.Di * SL2Zi.Dm1 = SL2Zi.Dmi := by decide
                simpa only [← SL2Zi.mul_assoc', h2, h3, SL2Zi.one_mul'] using h1
              rw [hDX, hX]
              have s1 := factorSL2_Dm1_mul M
              have s2 := rel_Dmi_Dmi.symm.append (WordEquiv.refl (factorSL2 M))
              have s3 : WordEquiv ((wordDmi ++ wordDmi) ++ factorSL2 M) (wordDmi ++ (wordDmi ++ factorSL2 M)) := by
                simp; exact WordEquiv.refl _
              have s4 := (WordEquiv.refl wordDmi).append hDmi.symm
              exact s1.trans (s2.trans (s3.trans s4))
          have strict_unit : ∀ (u u_mid u_right : GInt) (D_mat : SL2Zi) (D_word : List SL2Zi.Gen),
              ((D_mat = 1 ∧ D_word = []) ∨ (D_mat = SL2Zi.Dm1 ∧ D_word = wordDm1) ∨
               (D_mat = SL2Zi.Di ∧ D_word = wordDi) ∨ (D_mat = SL2Zi.Dmi ∧ D_word = wordDmi)) →
              SL2Zi.S * SL2Zi.T u * SL2Zi.S = D_mat * SL2Zi.T u_mid * SL2Zi.S * SL2Zi.T u_right →
              WordEquiv [.S, .T u, .S] (D_word ++ [.T u_mid, .S, .T u_right]) →
              gnorm (gadd M.c (gmul u M.a)) < gnorm M.c →
              gnorm (gadd M.a (gmul u_right (gadd M.c (gmul u M.a)))) = gnorm M.c →
              WordEquiv (factorSL2 (SL2Zi.S * M)) (.S :: factorSL2 M) := by
            intro u u_mid u_right D_mat D_word hD hmr hwr hlt_r h_small_a
            set M_u := (SL2Zi.T u * SL2Zi.S).inv * (SL2Zi.S * M)
            have hSM_eq : SL2Zi.S * M = SL2Zi.T u * SL2Zi.S * M_u := by
              simp only [M_u, ← SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.one_mul']
            have hMua : M_u.a = M.a := by
              ext <;> (simp only [M_u, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, SL2Zi.T, SL2Zi.S, gadd, gmul, gneg]; ring)
            have hMuc : M_u.c = gadd M.c (gmul u M.a) := by
              ext <;> (simp only [M_u, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, SL2Zi.T, SL2Zi.S, gadd, gmul, gneg]; ring)
            have hMu_lt : gnormNat M_u.a + gnormNat M_u.c < n := by
              rw [hMua, hMuc]
              have := gnormNat_coe (gadd M.c (gmul u M.a)); have := gnormNat_coe M.c; omega
            have hfac_SM : WordEquiv (factorSL2 (SL2Zi.S * M)) (.T u :: .S :: factorSL2 M_u) := by
              rw [hSM_eq, SL2Zi.mul_assoc']
              exact (factorSL2_T_mul u (SL2Zi.S * M_u)).trans
                ((WordEquiv.refl [.T u]).append (ih _ hMu_lt M_u (le_refl _)).2.2)
            set M_sm := SL2Zi.T u_right * M_u
            have hMsm_a : gnormNat M_sm.a = gnormNat M.c := by
              have ha' : M_sm.a = gadd M.a (gmul u_right (gadd M.c (gmul u M.a))) := by
                simp only [M_sm, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, hMua, hMuc, one_gmul]
              have hgn : gnorm M_sm.a = gnorm M.c := by rw [ha', h_small_a]
              have h1 := gnormNat_coe M_sm.a; have h2 := gnormNat_coe M.c
              omega
            have hMsm_c : M_sm.c = M_u.c := by
              simp only [M_sm, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, zero_gmul, one_gmul, zero_gadd]
            have hMsm_lt : gnormNat M_sm.a + gnormNat M_sm.c < n := by
              rw [hMsm_a, hMsm_c, hMuc]
              have := gnormNat_coe (gadd M.c (gmul u M.a)); have := gnormNat_coe M.c; omega
            have hfac_S_sm := (ih _ hMsm_lt M_sm (le_refl _)).2.2
            set X := SL2Zi.T u_mid * SL2Zi.S * M_sm
            have hX_eq : D_mat * X = SL2Zi.Dm1 * M := by
              calc D_mat * X = (D_mat * SL2Zi.T u_mid * SL2Zi.S * SL2Zi.T u_right) * M_u := by
                    simp only [X, M_sm, SL2Zi.mul_assoc']
                _ = (SL2Zi.S * SL2Zi.T u * SL2Zi.S) * M_u := by rw [← hmr]
                _ = SL2Zi.S * (SL2Zi.T u * SL2Zi.S * M_u) := by simp only [SL2Zi.mul_assoc']
                _ = SL2Zi.S * (SL2Zi.S * M) := by rw [← hSM_eq]
                _ = SL2Zi.Dm1 * M := by rw [← SL2Zi.mul_assoc', mat_S_S]
            exact S_from_unit_decomp M M_u u u_mid u_right D_mat D_word hSM_eq hmr hwr hfac_SM hfac_S_sm
              (hD_any D_mat D_word X hD hX_eq)
          -- Four strict inequalities (Subcase 2)
          by_cases h1gt : nb < 2 * num.1
          · refine strict_unit (1, 0) (-1, 0) (-1, 0) 1 [] (Or.inl ⟨rfl, rfl⟩)
              (by simpa [SL2Zi.one_mul'] using mat_ST1S) (by simpa using rel_ST1S) ?_ ?_
            · have hmul : gnorm (gadd M.c (gmul (1, 0) M.a)) * nb = gnorm M.c * nb - nb * (2 * num.1 - nb) := by
                unfold num nb gnorm gadd gmul gneg gconj; ring
              nlinarith
            · unfold gnorm gadd gmul; ring
          · by_cases h1lt : 2 * num.1 < -nb
            · refine strict_unit (-1, 0) (1, 0) (1, 0) SL2Zi.Dm1 wordDm1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
                mat_STm1S rel_STm1S ?_ ?_
              · have hmul : gnorm (gadd M.c (gmul (-1, 0) M.a)) * nb = gnorm M.c * nb + nb * (2 * num.1 + nb) := by
                  unfold num nb gnorm gadd gmul gneg gconj; ring
                nlinarith
              · unfold gnorm gadd gmul; ring
            · by_cases h2gt : nb < 2 * num.2
              · refine strict_unit (0, 1) (0, -1) (0, 1) SL2Zi.Dmi wordDmi (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
                  mat_STiS rel_STiS ?_ ?_
                · have hmul : gnorm (gadd M.c (gmul (0, 1) M.a)) * nb = gnorm M.c * nb - nb * (2 * num.2 - nb) := by
                    unfold num nb gnorm gadd gmul gneg gconj; ring
                  nlinarith
                · unfold gnorm gadd gmul; ring
              · by_cases h2lt : 2 * num.2 < -nb
                · refine strict_unit (0, -1) (0, 1) (0, -1) SL2Zi.Di wordDi (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                    mat_STmiS rel_STmiS ?_ ?_
                  · have hmul : gnorm (gadd M.c (gmul (0, -1) M.a)) * nb = gnorm M.c * nb + nb * (2 * num.2 + nb) := by
                      unfold num nb gnorm gadd gmul gneg gconj; ring
                    nlinarith
                  · unfold gnorm gadd gmul; ring
                · -- Now -nb ≤ 2*num.1 ≤ nb AND -nb ≤ 2*num.2 ≤ nb!
                  by_cases h1eq : 2 * num.1 = nb
                  · by_cases h2eq : 2 * num.2 = nb
                    · -- Subcase 3c: DOUBLE TIE 2*num.1 = nb ∧ 2*num.2 = nb!
                      have hnorm_eq : 4 * (gnorm M.c * nb) = 2 * nb * nb := by
                        have hsq : num.1 * num.1 + num.2 * num.2 = gnorm M.c * nb := by
                          unfold num nb gnorm gmul gneg gconj; ring
                        nlinarith
                      have hnb2 : nb = 2 * gnorm M.c := by nlinarith
                      have hdiff0 : gnorm (gsub M.a (gmul (-1, 1) M.c)) * nb = 0 := by
                        have hid2 : gnorm (gsub M.a (gmul (-1, 1) M.c)) =
                            nb + 2 * gnorm M.c - 2 * (num.1 + num.2) := by
                          unfold num nb gnorm gsub gmul gneg gconj; ring
                        nlinarith
                      have ha_eq : M.a = gmul (-1, 1) M.c := by
                        have h0 : gnorm (gsub M.a (gmul (-1, 1) M.c)) = 0 := by nlinarith
                        have hsub := (gnorm_eq_zero_iff _).mp h0
                        ext
                        · have := congrArg Prod.fst hsub; dsimp [gsub] at this; linarith
                        · have := congrArg Prod.snd hsub; dsimp [gsub] at this; linarith
                      have hc1 : gnorm M.c = 1 := by
                        have hdet := M.det_eq
                        rw [ha_eq] at hdet
                        have hfac : gmul M.c (gsub (gmul (-1, 1) M.d) M.b) = (1, 0) := by
                          rw [← hdet]; ext <;> (simp only [gsub, gmul]; ring)
                        have hnm : gnorm M.c * gnorm (gsub (gmul (-1, 1) M.d) M.b) = 1 := by
                          rw [← gnorm_mul, hfac]; decide
                        have hc0 := gnorm_nonneg M.c
                        have hr0 := gnorm_nonneg (gsub (gmul (-1, 1) M.d) M.b)
                        have hr1 : 1 ≤ gnorm (gsub (gmul (-1, 1) M.d) M.b) := by
                          by_contra hlt; have : gnorm (gsub (gmul (-1, 1) M.d) M.b) = 0 := by omega
                          rw [this, mul_zero] at hnm; omega
                        nlinarith
                      exact S_step_double_tie M hc1 ha_eq
                    · -- Subcase 3a: 2*num.1 = nb ∧ 2*num.2 < nb => exact quotient (1, 0)!
                      have hdm1 : divmodNearest (gneg M.c) M.a = ((1, 0), gsub (gneg M.c) M.a) :=
                        divmodNearest_eq_one_of_bounds (gneg M.c) M.a ha_ne h1eq
                          (by dsimp only [num, nb] at *; omega) (by dsimp only [num, nb] at *; omega)
                      have hca_lt : gnorm M.c < nb := by
                        have hsq : num.1 * num.1 + num.2 * num.2 = gnorm M.c * nb := by
                          unfold num nb gnorm gmul gneg gconj; ring
                        nlinarith
                      set M_u := (stepMat (SL2Zi.S * M)).2
                      have hq1 : (stepMat (SL2Zi.S * M)).1 = (1, 0) := by
                        dsimp [stepMat]; rw [hSMa, hSMc, hdm1]
                      have hSM_eq : SL2Zi.S * M = SL2Zi.T (1, 0) * SL2Zi.S * M_u := by
                        rw [← hq1, stepMat_eq]
                      have hfac_SM : WordEquiv (factorSL2 (SL2Zi.S * M)) (.T (1, 0) :: .S :: factorSL2 M_u) := by
                        rw [factorSL2.eq_def (SL2Zi.S * M), dif_neg (by rw [hSMc]; exact ha_ne)]; dsimp only; rw [hq1]
                        exact WordEquiv.refl _
                      set M_sm := SL2Zi.T (-1, 0) * M_u
                      have hMua : M_u.a = M.a := hSMc
                      have hMuc : M_u.c = gadd M.c M.a := by
                        dsimp [M_u, stepMat]; rw [hSMa, hSMc, hdm1]; ext <;> (simp only [gsub, gneg, gadd]; ring)
                      have hMuc_norm : gnorm M_u.c = gnorm M.c := by
                        have hid : gnorm (gadd M.c M.a) * nb = gnorm M.c * nb + nb * (nb - 2 * num.1) := by
                          unfold num nb gnorm gadd gmul gneg gconj; ring
                        rw [hMuc]; nlinarith
                      have hMsm_a : M_sm.a = gneg M.c := by
                        simp only [M_sm, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, hMua, hMuc, one_gmul]
                        ext <;> (simp only [gadd, gmul, gneg]; ring)
                      have hMsm_c : M_sm.c = M_u.c := by
                        simp only [M_sm, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, zero_gmul, one_gmul, zero_gadd]
                      have hMsm_lt : gnormNat M_sm.a + gnormNat M_sm.c < n := by
                        have hga : gnorm M_sm.a = gnorm M.c := by rw [hMsm_a, gnorm_neg]
                        have hgc : gnorm M_sm.c = gnorm M.c := by rw [hMsm_c, hMuc_norm]
                        have h1 := gnormNat_coe M_sm.a; have h2 := gnormNat_coe M_sm.c
                        have h3 := gnormNat_coe M.a; have h4 := gnormNat_coe M.c
                        have hlt' : gnorm M.c < gnorm M.a := hca_lt
                        omega
                      have hfac_S_sm := (ih _ hMsm_lt M_sm (le_refl _)).2.2
                      set X := SL2Zi.T (-1, 0) * SL2Zi.S * M_sm
                      have hX_eq : (1 : SL2Zi) * X = SL2Zi.Dm1 * M := by
                        calc (1 : SL2Zi) * X = (SL2Zi.T (-1, 0) * SL2Zi.S * SL2Zi.T (-1, 0)) * M_u := by
                              simp only [X, M_sm, SL2Zi.one_mul', SL2Zi.mul_assoc']
                          _ = (SL2Zi.S * SL2Zi.T (1, 0) * SL2Zi.S) * M_u := by rw [← mat_ST1S]
                          _ = SL2Zi.S * (SL2Zi.T (1, 0) * SL2Zi.S * M_u) := by simp only [SL2Zi.mul_assoc']
                          _ = SL2Zi.S * (SL2Zi.S * M) := by rw [← hSM_eq]
                          _ = SL2Zi.Dm1 * M := by rw [← SL2Zi.mul_assoc', mat_S_S]
                      exact S_from_unit_decomp M M_u (1, 0) (-1, 0) (-1, 0) 1 [] hSM_eq
                        (by simpa [SL2Zi.one_mul'] using mat_ST1S) (by simpa using rel_ST1S)
                        hfac_SM hfac_S_sm (hD_any 1 [] X (Or.inl ⟨rfl, rfl⟩) hX_eq)
                  · by_cases h2eq : 2 * num.2 = nb
                    · -- Subcase 3b: 2*num.2 = nb ∧ 2*num.1 < nb => exact quotient (0, 1)!
                      have hdmi : divmodNearest (gneg M.c) M.a = ((0, 1), gsub (gneg M.c) (gmul (0, 1) M.a)) :=
                        divmodNearest_eq_i_of_bounds (gneg M.c) M.a ha_ne
                          (by dsimp only [num, nb] at *; omega) (by dsimp only [num, nb] at *; omega) h2eq
                      have hca_lt : gnorm M.c < nb := by
                        have hsq : num.1 * num.1 + num.2 * num.2 = gnorm M.c * nb := by
                          unfold num nb gnorm gmul gneg gconj; ring
                        nlinarith
                      set M_u := (stepMat (SL2Zi.S * M)).2
                      have hq1 : (stepMat (SL2Zi.S * M)).1 = (0, 1) := by
                        dsimp [stepMat]; rw [hSMa, hSMc, hdmi]
                      have hSM_eq : SL2Zi.S * M = SL2Zi.T (0, 1) * SL2Zi.S * M_u := by
                        rw [← hq1, stepMat_eq]
                      have hfac_SM : WordEquiv (factorSL2 (SL2Zi.S * M)) (.T (0, 1) :: .S :: factorSL2 M_u) := by
                        rw [factorSL2.eq_def (SL2Zi.S * M), dif_neg (by rw [hSMc]; exact ha_ne)]; dsimp only; rw [hq1]
                        exact WordEquiv.refl _
                      set M_sm := SL2Zi.T (0, 1) * M_u
                      have hMua : M_u.a = M.a := hSMc
                      have hMuc : M_u.c = gadd M.c (gmul (0, 1) M.a) := by
                        dsimp [M_u, stepMat]; rw [hSMa, hSMc, hdmi]; ext <;> (simp only [gsub, gneg, gadd, gmul]; ring)
                      have hMuc_norm : gnorm M_u.c = gnorm M.c := by
                        have hid : gnorm (gadd M.c (gmul (0, 1) M.a)) * nb = gnorm M.c * nb + nb * (nb - 2 * num.2) := by
                          unfold num nb gnorm gadd gmul gneg gconj; ring
                        rw [hMuc]; nlinarith
                      have hMsm_a : M_sm.a = gmul (0, 1) M.c := by
                        simp only [M_sm, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, hMua, hMuc, one_gmul]
                        ext <;> (simp only [gadd, gmul]; ring)
                      have hMsm_c : M_sm.c = M_u.c := by
                        simp only [M_sm, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.T, zero_gmul, one_gmul, zero_gadd]
                      have hMsm_lt : gnormNat M_sm.a + gnormNat M_sm.c < n := by
                        have hgi : gnorm (0, 1) = 1 := by decide
                        have hga : gnorm M_sm.a = gnorm M.c := by rw [hMsm_a, gnorm_mul, hgi, one_mul]
                        have hgc : gnorm M_sm.c = gnorm M.c := by rw [hMsm_c, hMuc_norm]
                        have h1 := gnormNat_coe M_sm.a; have h2 := gnormNat_coe M_sm.c
                        have h3 := gnormNat_coe M.a; have h4 := gnormNat_coe M.c
                        have hlt' : gnorm M.c < gnorm M.a := hca_lt
                        omega
                      have hfac_S_sm := (ih _ hMsm_lt M_sm (le_refl _)).2.2
                      set X := SL2Zi.T (0, -1) * SL2Zi.S * M_sm
                      have hX_eq : SL2Zi.Dmi * X = SL2Zi.Dm1 * M := by
                        calc SL2Zi.Dmi * X = (SL2Zi.Dmi * SL2Zi.T (0, -1) * SL2Zi.S * SL2Zi.T (0, 1)) * M_u := by
                              simp only [X, M_sm, SL2Zi.mul_assoc']
                          _ = (SL2Zi.S * SL2Zi.T (0, 1) * SL2Zi.S) * M_u := by rw [← mat_STiS]
                          _ = SL2Zi.S * (SL2Zi.T (0, 1) * SL2Zi.S * M_u) := by simp only [SL2Zi.mul_assoc']
                          _ = SL2Zi.S * (SL2Zi.S * M) := by rw [← hSM_eq]
                          _ = SL2Zi.Dm1 * M := by rw [← SL2Zi.mul_assoc', mat_S_S]
                      exact S_from_unit_decomp M M_u (0, 1) (0, -1) (0, 1) SL2Zi.Dmi wordDmi hSM_eq
                        mat_STiS rel_STiS hfac_SM hfac_S_sm
                        (hD_any SL2Zi.Dmi wordDmi X (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hX_eq)
                    · -- Subcase 1: -nb ≤ 2*num.1 < nb ∧ -nb ≤ 2*num.2 < nb => quotient = (0, 0)!
                      have hdm0 : divmodNearest (gneg M.c) M.a = ((0, 0), gneg M.c) :=
                        divmodNearest_eq_zero_of_bounds (gneg M.c) M.a ha_ne
                          (by dsimp only [num, nb] at *; omega) (by dsimp only [num, nb] at *; omega)
                          (by dsimp only [num, nb] at *; omega) (by dsimp only [num, nb] at *; omega)
                      rw [factorSL2.eq_def (SL2Zi.S * M), dif_neg (by rw [hSMc]; exact ha_ne)]; dsimp only
                      have hq0 : (stepMat (SL2Zi.S * M)).1 = (0, 0) := by
                        dsimp [stepMat]; rw [hSMa, hSMc, hdm0]
                      have hM'0 : (stepMat (SL2Zi.S * M)).2 = M := by
                        apply SL2Zi.ext
                        · dsimp [stepMat]; exact hSMc
                        · dsimp [stepMat]; simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, one_gmul, zero_gmul, gadd_zero]
                        · dsimp [stepMat]; rw [hSMa, hSMc, hdm0]; exact gneg_gneg M.c
                        · dsimp [stepMat]; rw [hSMa, hSMc, hdm0]
                          ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, gadd, gsub, gmul, gneg]; ring)
                      rw [hq0, hM'0]
                      change WordEquiv ([.T (0, 0)] ++ (.S :: factorSL2 M)) ([] ++ (.S :: factorSL2 M))
                      exact wordEquiv_T_zero.append (WordEquiv.refl _)
      exact ⟨hDi, hDmi, hS⟩
    -- Step B: for arbitrary M with N(a) + N(c) ≤ n:
    intro M hle
    by_cases hca : gnormNat M.c ≤ gnormNat M.a
    · exact stepA M hle hca
    · -- Now N(a) < N(c)! Set M1 := S * M, which has N(M1.c) = N(M.a) < N(M.c) = N(M1.a)!
      have hS_lt : ∀ K : SL2Zi, gnormNat K.a + gnormNat K.c ≤ n → gnormNat K.a < gnormNat K.c →
          WordEquiv (factorSL2 (SL2Zi.S * K)) (.S :: factorSL2 K) := by
        intro K hKle hKlt
        set K1 := SL2Zi.S * K
        have hK1a : gnormNat K1.a = gnormNat K.c := by
          have : K1.a = gneg K.c := by
            ext <;> (simp only [K1, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, gadd, gmul, gneg]; ring)
          rw [this, gnormNat_neg]
        have hK1c : gnormNat K1.c = gnormNat K.a := by
          have : K1.c = K.a := by
            simp only [K1, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, one_gmul, zero_gmul, gadd_zero]
          rw [this]
        have hstep1 := stepA K1 (by rw [hK1a, hK1c]; omega) (by rw [hK1a, hK1c]; omega)
        have hSK1 : SL2Zi.S * K1 = SL2Zi.Dm1 * K := by
          simp only [K1, ← SL2Zi.mul_assoc', mat_S_S]
        have h1 : WordEquiv (.S :: factorSL2 (SL2Zi.S * K)) (wordDm1 ++ factorSL2 K) := by
          have := hstep1.2.2; rw [hSK1] at this
          exact this.symm.trans (factorSL2_Dm1_mul K)
        exact wordEquiv_cancel_S_left h1
      have hSM := hS_lt M hle (by omega)
      -- Now deduce Di * M via S * (Di * M) = Dmi * (S * M)!
      set M1 := SL2Zi.S * M
      have hM1a : gnormNat M1.a = gnormNat M.c := by
        have : M1.a = gneg M.c := by
          ext <;> (simp only [M1, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, gadd, gmul, gneg]; ring)
        rw [this, gnormNat_neg]
      have hM1c : gnormNat M1.c = gnormNat M.a := by
        have : M1.c = M.a := by
          simp only [M1, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.S, one_gmul, zero_gmul, gadd_zero]
        rw [this]
      have hstepM1 := stepA M1 (by rw [hM1a, hM1c]; omega) (by rw [hM1a, hM1c]; omega)
      have hDi : WordEquiv (factorSL2 (SL2Zi.Di * M)) (wordDi ++ factorSL2 M) := by
        have ha : gnormNat (SL2Zi.Di * M).a = gnormNat M.a := by
          change gnormNat (gadd (gmul (0, 1) M.a) (gmul (0, 0) M.c)) = _
          rw [zero_gmul, gadd_zero, gnormNat_mul]; simp [gnormNat]
        have hc : gnormNat (SL2Zi.Di * M).c = gnormNat M.c := by
          change gnormNat (gadd (gmul (0, 0) M.a) (gmul (0, -1) M.c)) = _
          rw [zero_gmul, zero_gadd, gnormNat_mul]; simp [gnormNat]
        have h1 := hS_lt (SL2Zi.Di * M) (by rw [ha, hc]; exact hle) (by rw [ha, hc]; omega)
        have hEq : SL2Zi.S * (SL2Zi.Di * M) = SL2Zi.Dmi * M1 := by
          simp only [M1, ← SL2Zi.mul_assoc', mat_Dmi_S]
        rw [hEq] at h1
        have h2 := h1.symm.trans (hstepM1.2.1.trans ((WordEquiv.refl wordDmi).append hSM))
        have h3 : WordEquiv (wordDmi ++ (.S :: factorSL2 M)) ((wordDmi ++ [.S]) ++ factorSL2 M) := by
          simp; exact WordEquiv.refl _
        have h4 := rel_Dmi_S.append (WordEquiv.refl (factorSL2 M))
        exact wordEquiv_cancel_S_left (h2.trans (h3.trans h4))
      have hDmi : WordEquiv (factorSL2 (SL2Zi.Dmi * M)) (wordDmi ++ factorSL2 M) := by
        have ha : gnormNat (SL2Zi.Dmi * M).a = gnormNat M.a := by
          change gnormNat (gadd (gmul (0, -1) M.a) (gmul (0, 0) M.c)) = _
          rw [zero_gmul, gadd_zero, gnormNat_mul]; simp [gnormNat]
        have hc : gnormNat (SL2Zi.Dmi * M).c = gnormNat M.c := by
          change gnormNat (gadd (gmul (0, 0) M.a) (gmul (0, 1) M.c)) = _
          rw [zero_gmul, zero_gadd, gnormNat_mul]; simp [gnormNat]
        have h1 := hS_lt (SL2Zi.Dmi * M) (by rw [ha, hc]; exact hle) (by rw [ha, hc]; omega)
        have hEq : SL2Zi.S * (SL2Zi.Dmi * M) = SL2Zi.Di * M1 := by
          simp only [M1, ← SL2Zi.mul_assoc', mat_Di_S]
        rw [hEq] at h1
        have h2 := h1.symm.trans (hstepM1.1.trans ((WordEquiv.refl wordDi).append hSM))
        have h3 : WordEquiv (wordDi ++ (.S :: factorSL2 M)) ((wordDi ++ [.S]) ++ factorSL2 M) := by
          simp; exact WordEquiv.refl _
        have h4 := rel_Di_S.append (WordEquiv.refl (factorSL2 M))
        exact wordEquiv_cancel_S_left (h2.trans (h3.trans h4))
      exact ⟨hDi, hDmi, hSM⟩

/-- Unconditional `S * M` cocycle law for ALL `M ∈ SL_2(Z[i])`. -/
theorem factorSL2_S_mul (M : SL2Zi) :
    WordEquiv (factorSL2 (SL2Zi.S * M)) (.S :: factorSL2 M) :=
  (cocycleStep_all (gnormNat M.a + gnormNat M.c) M (le_refl _)).2.2

/-- Left multiplication by any generator word `w` commutes with `factorSL2` up to `WordEquiv`. -/
theorem factorSL2_wordMat_mul (w : List SL2Zi.Gen) (M : SL2Zi) :
    WordEquiv (factorSL2 (SL2Zi.wordMat w * M)) (w ++ factorSL2 M) := by
  induction w with
  | nil => simp [SL2Zi.wordMat, SL2Zi.one_mul']; exact WordEquiv.refl _
  | cons g gs ih =>
    simp only [SL2Zi.wordMat, SL2Zi.mul_assoc', List.cons_append]
    cases g with
    | S =>
      exact (factorSL2_S_mul (SL2Zi.wordMat gs * M)).trans ((WordEquiv.refl [.S]).append ih)
    | T q =>
      exact (factorSL2_T_mul q (SL2Zi.wordMat gs * M)).trans ((WordEquiv.refl [.T q]).append ih)

/-- **THEOREM (Universal `SL_2(Z[i])` Word-Factorization Cocycle Law).**
For ALL `M1, M2 ∈ SL_2(Z[i])`, `factorSL2 (M1 * M2)` is cocycle-equivalent to
`factorSL2 M1 ++ factorSL2 M2` across all 192 torsion states `(j, u, v)`. -/
theorem factorSL2_mul (M1 M2 : SL2Zi) :
    WordEquiv (factorSL2 (M1 * M2)) (factorSL2 M1 ++ factorSL2 M2) := by
  have h := factorSL2_wordMat_mul (factorSL2 M1) M2
  rwa [wordMat_factorSL2] at h

/-- Exact algebraic scalar Sczech 1-cocycle evaluated on any `M ∈ SL_2(Z[i])`. -/
def evalMat (M : SL2Zi) (j : Fin 3) (uv : Fin 8 × Fin 8) : GInt :=
  evalScalar (factorSL2 M) j uv

/-- **THEOREM (Universal `SL_2(Z[i])` 1-Cocycle Identity on `E_{-4}[2(1+i)]`).**
For EVERY `M1, M2 ∈ SL_2(Z[i])`, EVERY weight index `j : Fin 3`, and EVERY torsion pair
`uv ∈ (Z[i]/(2+2i))^2`, the exact algebraic Sczech map satisfies the 1-cocycle law:
    `evalMat (M1 * M2) j uv = evalMat M1 j uv + evalMat M2 j (matAct M1 uv)`. -/
theorem evalMat_mul (M1 M2 : SL2Zi) (j : Fin 3) (uv : Fin 8 × Fin 8) :
    evalMat (M1 * M2) j uv = gadd (evalMat M1 j uv) (evalMat M2 j (matAct M1 uv)) := by
  unfold evalMat
  rw [(factorSL2_mul M1 M2).2 j uv, evalScalar_append, wordAct_eq_matAct, wordMat_factorSL2]

theorem evalMat_one (j : Fin 3) (uv : Fin 8 × Fin 8) : evalMat 1 j uv = (0, 0) := by
  unfold evalMat
  have hc1 : (1 : SL2Zi).c = (0, 0) := rfl
  have h : factorSL2 1 = [.T (0, 0)] := by
    rw [factorSL2.eq_def 1, dif_pos hc1]; rfl
  rw [h, wordEquiv_T_zero.2 j uv]; rfl

theorem evalMat_eq_of_word (w : List SL2Zi.Gen) (j : Fin 3) (uv : Fin 8 × Fin 8) :
    evalMat (SL2Zi.wordMat w) j uv = evalScalar w j uv := by
  have h := factorSL2_wordMat_mul w 1
  rw [SL2Zi.mul_one'] at h
  unfold evalMat
  rw [h.2 j uv, evalScalar_append]
  have h1 : evalScalar (factorSL2 1) j (wordAct w uv) = (0, 0) := evalMat_one j _
  rw [h1, gadd_zero]

end Paper7
