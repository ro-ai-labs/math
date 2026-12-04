import Mathlib.FieldTheory.Separable
import TraceCriterion.Descent
import TraceCriterion.Newton
import TraceCriterion.NormIncidence

open Polynomial
open scoped BigOperators

namespace TraceCriterion.Results

/-- The trace premise in the descent theorem can be evaluated using the
Newton formula on the polynomial remainder. -/
theorem quintic_cubic_trace_from_remainder (p : ℕ) [Fact p.Prime]
    (f : (ZMod p)[X]) (hm : f.Monic) (hdeg : f.natDegree = 5) :
    let g : (ZMod p)[X] := (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)
    let r := g %ₘ f
    let a := f.coeff 4
    let b := f.coeff 3
    let c := f.coeff 2
    let d := f.coeff 1
    Algebra.trace (ZMod p) (AdjoinRoot f)
        (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) =
      r.coeff 0 * 5 + r.coeff 1 * (-a) + r.coeff 2 * (a ^ 2 - 2 * b) +
        r.coeff 3 * (-a ^ 3 + 3 * a * b - 3 * c) +
        r.coeff 4 * (a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 + 4 * a * c - 4 * d) := by
  dsimp only
  rw [← map_pow (AdjoinRoot.mk f) (X ^ 3 + C (7 : ZMod p)) ((p - 1) / 2)]
  exact quintic_quotient_trace_mk hm hdeg ((X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2))

/-- The norm identity and signed incidence construct five residual points with
prime-field ordinates. Six-point uniqueness descends the normalized coefficient
vector, and the norm and anchor equations then hold over the prime field. -/
theorem norm_quintic_coefficients_descend
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (f H : (ZMod p)[X]) (hm : f.Monic) (hdeg : f.natDegree = 5) (hdvd : f ∣ H)
    (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0)
    (htrace : Algebra.trace (ZMod p) (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p))
    (r y₀ : ZMod p) (hcurve : y₀ ^ 2 = r ^ 3 + 7) (hanchorRoot : f.eval r ≠ 0)
    (c : Fin 5 → K)
    (hanchor : (Targets.conicA c).eval (algebraMap (ZMod p) K r) +
      (Targets.conicB c).eval (algebraMap (ZMod p) K r) * algebraMap (ZMod p) K y₀ = 0)
    (hnorm : conicNorm c = (X - C (algebraMap (ZMod p) K r)) * f.map (algebraMap (ZMod p) K)) :
    letI : Fact p.Prime := ⟨hp⟩
    let ι := algebraMap (ZMod p) K
    ∃ (x y : Fin 5 → ZMod p) (d : Fin 5 → ZMod p),
      f = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      (∀ j, ι (d j) = c j) ∧ (∀ i, H.IsRoot (x i)) ∧
      (∀ i, y i ^ 2 = x i ^ 3 + 7 ∧ y i ≠ 0 ∧
        ι (y i) = signedOrdinate (Targets.conicA c) (Targets.conicB c) (ι (x i))) ∧
      (∀ i, y i = signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i)) ∧
      conicNorm d = (X - C r) * f ∧
      (Targets.conicA d).eval r + (Targets.conicB d).eval r * y₀ = 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let ι := algebraMap (ZMod p) K
  have hs : f.Splits := hHs.of_dvd hHsq.ne_zero hdvd
  have hsq : Squarefree f := hHsq.squarefree_of_dvd hdvd
  obtain ⟨x, hx, hfactor, hroot⟩ := monic_split_squarefree_root_enumeration hm hs hsq hdeg
  have hroots (i : Fin 5) : f.IsRoot (x i) := (hroot (x i)).mpr ⟨i, rfl⟩
  have hfactorBase (i : Fin 5) : H.IsRoot (x i) :=
    dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (hroots i)).trans hdvd)
  have hxAnchor : r ∉ Set.range x := fun h => hanchorRoot ((hroot r).mpr h)
  have hx₆ : Function.Injective (Fin.cons r x) := Fin.cons_injective_of_injective hxAnchor hx
  let xK : Fin 5 → K := ι ∘ x
  have hxK : Function.Injective xK := ι.injective.comp hx
  have hfactorK : f.map ι = Targets.splitPoly xK := by
    rw [hfactor]
    simp [Targets.splitPoly, Polynomial.map_prod, xK]
  have hsqK : Squarefree (f.map ι) := by
    rw [hfactorK, Targets.splitPoly]
    exact (separable_prod_X_sub_C_iff.mpr hxK).squarefree
  have hmap (z : ZMod p) : ι (z ^ 3 + 7) = (ι z) ^ 3 + 7 := by
    simp only [map_add, map_pow, map_ofNat]
  have hrK : (f.map ι).eval (ι r) ≠ 0 := by
    rw [eval_map_apply]
    exact fun h => hanchorRoot (ι.injective (h.trans (map_zero ι).symm))
  have hcurveAnchorK : (ι y₀) ^ 2 = (ι r) ^ 3 + 7 := by
    rw [← map_pow, hcurve, hmap]
  let z : Fin 5 → K := signedOrdinate (Targets.conicA c) (Targets.conicB c) ∘ xK
  let Xs : Fin 6 → K := Fin.cons (ι r) xK
  let Ys : Fin 6 → K := Fin.cons (ι y₀) z
  obtain ⟨_, _, _, hx₆K, hcurve₆, hinc₆⟩ :=
    norm_incidences_of_roots c (f.map ι) xK hxK hfactorK hsqK
      (ι r) (ι y₀) hrK hcurveAnchorK hanchor hnorm
  have hcurveK (i : Fin 5) : z i ^ 2 = (ι (x i)) ^ 3 + 7 := by
    simpa only [Fin.cons_succ, z, xK, Function.comp_apply] using hcurve₆ i.succ
  have hlift := (quintic_cubic_quotient_character_criterion
    p hp hp5 f H hm hdeg hdvd hHs hHsq hHnz).mp htrace
  have hzRat (i : Fin 5) : z i ∈ Set.range ι := by
    obtain ⟨v, hv⟩ := hlift (x i) (hroots i)
    apply sqrt_mem_primeField v
    rw [← map_pow, hv, hmap]
    exact hcurveK i
  have hxRat (i : Fin 6) : Xs i ∈ Set.range ι := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨r, rfl⟩
    · exact ⟨x j, rfl⟩
  have hyRat (i : Fin 6) : Ys i ∈ Set.range ι := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨y₀, rfl⟩
    · exact hzRat j
  obtain ⟨d, hd⟩ := six_point_frobenius_descent Xs Ys hx₆K hxRat hyRat hcurve₆ c hinc₆
  change ∀ j, ι (d j) = c j at hd
  have ha : (Targets.conicA d).map ι = Targets.conicA c := by
    simp [Targets.conicA, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, hd]
  have hb : (Targets.conicB d).map ι = Targets.conicB c := by
    simp [Targets.conicB, Polynomial.map_add, Polynomial.map_mul, hd]
  have hnormBase : conicNorm d = (X - C r) * f := by
    apply Polynomial.map_injective ι ι.injective
    simpa only [conicNorm, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat,
      map_ofNat, ha, hb] using hnorm
  have hanchorBase : (Targets.conicA d).eval r + (Targets.conicB d).eval r * y₀ = 0 := by
    apply ι.injective
    simpa only [← eval_map_apply, map_add, map_mul, map_zero, ha, hb] using hanchor
  let y (i : Fin 5) := signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i)
  have hmapY (i : Fin 5) : ι (y i) = z i := by
    dsimp only [y, z, signedOrdinate, Function.comp_apply, xK]
    rw [map_div₀, map_neg, ← eval_map_apply, ← eval_map_apply, ha, hb]
  have hyCurve (i : Fin 5) : y i ^ 2 = x i ^ 3 + 7 := by
    apply ι.injective
    rw [map_pow, hmapY, hmap]
    exact hcurveK i
  have hyNe (i : Fin 5) : y i ≠ 0 := by
    intro hi
    apply hHnz (x i) (hfactorBase i)
    rw [← hyCurve i, hi, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact ⟨x, y, d, hfactor, hx₆, hd, hfactorBase,
    fun i => ⟨hyCurve i, hyNe i, hmapY i⟩, fun _ => rfl, hnormBase, hanchorBase⟩

/-- A monic divisor over an extension of the image of a nonzero split base polynomial
descends to a monic divisor over the base field. -/
theorem monic_divisor_descends_of_splits {F K : Type*} [Field F] [Field K] [Algebra F K]
    {H : F[X]} (hHs : H.Splits) (hH0 : H ≠ 0)
    {f : K[X]} (hm : f.Monic) (hdvd : f ∣ H.map (algebraMap F K)) :
    ∃ f₀ : F[X], f₀.Monic ∧ f₀.natDegree = f.natDegree ∧ f₀ ∣ H ∧
      f₀.map (algebraMap F K) = f := by
  classical
  let ι := algebraMap F K
  have hHmap0 : H.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hH0
  have hHmapSplits : (H.map ι).Splits := hHs.map ι
  have hfSplits : f.Splits := hHmapSplits.of_dvd hHmap0 hdvd
  have hrootsLe : f.roots ≤ (H.map ι).roots := Polynomial.roots.le_of_dvd hHmap0 hdvd
  have hHroots : (H.map ι).roots = H.roots.map ι := by
    have h1 : H = C H.leadingCoeff * (H.roots.map fun a => X - C a).prod := hHs.eq_prod_roots
    have h2 : H.map ι = C (ι H.leadingCoeff) * ((H.roots.map ι).map fun b => X - C b).prod := by
      have := congrArg (Polynomial.map ι) h1
      simpa [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
        Multiset.map_map] using this
    rw [h2, roots_C_mul _ ((map_ne_zero_iff ι ι.injective).mpr (leadingCoeff_ne_zero.mpr hH0)),
      roots_multiset_prod_X_sub_C]
  rw [hHroots] at hrootsLe
  have hmem : ∀ b ∈ f.roots, ∃ a : F, ι a = b := by
    intro b hb
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hrootsLe hb)
    exact ⟨a, ha⟩
  choose g hg using fun b : {b // b ∈ f.roots} => hmem b.1 b.2
  let s : Multiset F := f.roots.attach.map g
  have hsMap : s.map ι = f.roots := by
    dsimp only [s]
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val f.roots]
    apply Multiset.map_congr rfl
    intro b _
    exact hg b
  let f₀ : F[X] := (s.map fun a => X - C a).prod
  have hm₀ : f₀.Monic := monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hmap₀ : f₀.map ι = f := by
    calc
      f₀.map ι = ((s.map ι).map fun b => X - C b).prod := by
        simp [f₀, Polynomial.map_multiset_prod, Multiset.map_map]
      _ = (f.roots.map fun b => X - C b).prod := by rw [hsMap]
      _ = f := (hfSplits.eq_prod_roots_of_monic hm).symm
  have hdeg₀ : f₀.natDegree = f.natDegree := by
    rw [← hmap₀, natDegree_map_eq_of_injective ι.injective]
  have hdvd₀ : f₀ ∣ H := by
    have hmapDvd : f₀.map ι ∣ H.map ι := hmap₀.symm ▸ hdvd
    exact (Polynomial.map_dvd_map ι ι.injective hm₀).mp hmapDvd
  exact ⟨f₀, hm₀, hdeg₀, hdvd₀, hmap₀⟩

/-- Algebra trace in a monic polynomial quotient is compatible with scalar extension. -/
theorem adjoinRoot_trace_map {F K : Type*} [Field F] [Field K] [Algebra F K]
    {f₀ : F[X]} (hm : f₀.Monic) (g₀ : F[X]) :
    Algebra.trace K (AdjoinRoot (f₀.map (algebraMap F K)))
      (AdjoinRoot.mk (f₀.map (algebraMap F K)) (g₀.map (algebraMap F K))) =
      algebraMap F K (Algebra.trace F (AdjoinRoot f₀) (AdjoinRoot.mk f₀ g₀)) := by
  let ι := algebraMap F K
  have hmK : (f₀.map ι).Monic := hm.map ι
  have hdeg : (f₀.map ι).natDegree = f₀.natDegree := natDegree_map_eq_of_injective ι.injective f₀
  let e : Fin (f₀.map ι).natDegree ≃ Fin f₀.natDegree := finCongr hdeg
  let bF := AdjoinRoot.powerBasisAux' hm
  let bK := AdjoinRoot.powerBasisAux' hmK
  let MF : Matrix (Fin f₀.natDegree) (Fin f₀.natDegree) F :=
    Algebra.leftMulMatrix bF (AdjoinRoot.root f₀)
  let MK : Matrix (Fin (f₀.map ι).natDegree) (Fin (f₀.map ι).natDegree) K :=
    Algebra.leftMulMatrix bK (AdjoinRoot.root (f₀.map ι))
  have hmat : MK = Matrix.reindexAlgEquiv K K e.symm (MF.map ι) := by
    have hMK : MK = Matrix.of (fun i j : Fin (f₀.map ι).natDegree =>
        if (j : ℕ) + 1 = (f₀.map ι).natDegree then -(f₀.map ι).coeff i
        else if (i : ℕ) = j + 1 then 1 else 0) := quotient_root_leftMulMatrix hmK
    have hMF : MF = Matrix.of (fun i j : Fin f₀.natDegree =>
        if (j : ℕ) + 1 = f₀.natDegree then -f₀.coeff i
        else if (i : ℕ) = j + 1 then 1 else 0) := quotient_root_leftMulMatrix hm
    rw [hMK, hMF]
    ext i j
    simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.map_apply, Matrix.of_apply, Equiv.symm_symm, e, finCongr_apply, Fin.val_cast,
      hdeg, coeff_map]
    split_ifs <;> simp
  have hpow (k : ℕ) :
      Algebra.trace K (AdjoinRoot (f₀.map ι)) (AdjoinRoot.root (f₀.map ι) ^ k) =
        ι (Algebra.trace F (AdjoinRoot f₀) (AdjoinRoot.root f₀ ^ k)) := by
    rw [Algebra.trace_eq_matrix_trace bK, Algebra.trace_eq_matrix_trace bF,
      map_pow (Algebra.leftMulMatrix bK), map_pow (Algebra.leftMulMatrix bF)]
    change Matrix.trace (MK ^ k) = ι (Matrix.trace (MF ^ k))
    have hre : MK ^ k = Matrix.reindexAlgEquiv K K e.symm ((MF ^ k).map ι) := by
      have hmapPow : (MF ^ k).map ι = (MF.map ι) ^ k := by
        simpa using (RingHom.mapMatrix_apply ι (MF ^ k)).symm.trans
          (map_pow (RingHom.mapMatrix ι) MF k)
      rw [hmapPow, map_pow (Matrix.reindexAlgEquiv K K e.symm), ← hmat]
    rw [hre]
    simp only [Matrix.trace, Matrix.diag, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.map_apply, Equiv.symm_symm, map_sum]
    exact e.sum_comp (fun i => ι ((MF ^ k) i i))
  rw [quotient_trace_mk_eq_sum hmK, quotient_trace_mk_eq_sum hm, map_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (e.sum_comp (fun i : Fin f₀.natDegree =>
      ι ((g₀ %ₘ f₀).coeff i * Algebra.trace F (AdjoinRoot f₀) (AdjoinRoot.root f₀ ^ (i : ℕ)))))
  rw [map_mul, ← hpow, ← Polynomial.map_modByMonic ι hm, coeff_map]
  rfl

/-- Extension-supplied version of `norm_quintic_coefficients_descend`: the residual
quintic `f` may be supplied initially over the field extension `K` as a monic divisor
of `H.map ι`, with the trace test evaluated over `K`. Both `f` and the normalized
conic coefficients descend to `ZMod p`. -/
theorem norm_quintic_coefficients_descend_ext
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (H : (ZMod p)[X]) (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0)
    (f : K[X]) (hm : f.Monic) (hdeg : f.natDegree = 5)
    (hdvd : f ∣ H.map (algebraMap (ZMod p) K))
    (htrace : Algebra.trace K (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : K)) ^ ((p - 1) / 2)) = (5 : K))
    (r y₀ : ZMod p) (hcurve : y₀ ^ 2 = r ^ 3 + 7)
    (hanchorRoot : f.eval (algebraMap (ZMod p) K r) ≠ 0)
    (c : Fin 5 → K)
    (hanchor : (Targets.conicA c).eval (algebraMap (ZMod p) K r) +
      (Targets.conicB c).eval (algebraMap (ZMod p) K r) * algebraMap (ZMod p) K y₀ = 0)
    (hnorm : conicNorm c = (X - C (algebraMap (ZMod p) K r)) * f) :
    letI : Fact p.Prime := ⟨hp⟩
    let ι := algebraMap (ZMod p) K
    ∃ (f₀ : (ZMod p)[X]) (x y d : Fin 5 → ZMod p),
      f₀.Monic ∧ f₀.natDegree = 5 ∧ f₀ ∣ H ∧ f₀.map ι = f ∧
      f₀ = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      (∀ j, ι (d j) = c j) ∧ (∀ i, H.IsRoot (x i)) ∧
      (∀ i, y i ^ 2 = x i ^ 3 + 7 ∧ y i ≠ 0 ∧
        ι (y i) = signedOrdinate (Targets.conicA c) (Targets.conicB c) (ι (x i))) ∧
      (∀ i, y i = signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i)) ∧
      conicNorm d = (X - C r) * f₀ ∧
      (Targets.conicA d).eval r + (Targets.conicB d).eval r * y₀ = 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let ι := algebraMap (ZMod p) K
  obtain ⟨f₀, hm₀, hdeg₀, hdvd₀, hmap₀⟩ :=
    monic_divisor_descends_of_splits hHs hHsq.ne_zero hm hdvd
  rw [hdeg] at hdeg₀
  have htrace₀ : Algebra.trace (ZMod p) (AdjoinRoot f₀)
      (AdjoinRoot.mk f₀ (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p) := by
    apply ι.injective
    have hg : ((X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)).map ι =
        (X ^ 3 + C (7 : K)) ^ ((p - 1) / 2) := by
      simp [Polynomial.map_pow, Polynomial.map_add, map_ofNat]
    rw [← map_pow (AdjoinRoot.mk f₀), ← adjoinRoot_trace_map hm₀, hg, map_pow (AdjoinRoot.mk _)]
    have ht : Algebra.trace K (AdjoinRoot (f₀.map ι))
        (AdjoinRoot.mk (f₀.map ι) (X ^ 3 + C (7 : K)) ^ ((p - 1) / 2)) = (5 : K) :=
      hmap₀.symm ▸ htrace
    simpa only [map_ofNat] using ht
  have hanchorRoot₀ : f₀.eval r ≠ 0 := by
    intro h
    apply hanchorRoot
    rw [← hmap₀, eval_map_apply, h, map_zero]
  obtain ⟨x, y, d, hfactor, hx₆, hd, hH, hy, hsign, hn, ha⟩ :=
    norm_quintic_coefficients_descend p hp hp5 f₀ H hm₀ hdeg₀ hdvd₀ hHs hHsq hHnz htrace₀
      r y₀ hcurve hanchorRoot₀ c hanchor (by rwa [hmap₀])
  exact ⟨f₀, x, y, d, hm₀, hdeg₀, hdvd₀, hmap₀, hfactor, hx₆, hd, hH, hy, hsign, hn, ha⟩

end TraceCriterion.Results
