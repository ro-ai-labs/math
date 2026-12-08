import TraceCriterion.SplitCubicCharacterSeries
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! The finite, coefficientwise Euler product for the quadratic character of a split cubic.
At degree m an irreducible of degree d contributes once for its (m/d)-th power.
Counting the same powers inside each monic polynomial gives the logarithmic derivative. -/

namespace TraceCriterion.SplitCubicEuler

open scoped Classical
open Finset Polynomial UniqueFactorizationMonoid SplitCubicCharacterSeries
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Monic irreducibles whose degree divides the positive extension degree. -/
private noncomputable def primesAt (K : Type*) [Field K] [Fintype K] (m : ℕ) : Finset K[X] := by
  classical
  exact ((range (m+1)).biUnion fun d =>
    (univ : Finset (Monics K d)).image Subtype.val).filter fun h =>
      Irreducible h ∧ h.natDegree ∣ m

omit [DecidableEq K] in
private theorem mem_primesAt {m : ℕ} (hm : 0 < m) {h : K[X]} :
    h ∈ primesAt K m ↔ h.Monic ∧ Irreducible h ∧ h.natDegree ∣ m := by
  classical
  simp only [primesAt, mem_filter, mem_biUnion, mem_image, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨⟨d,_,g,rfl⟩,hi,hd⟩
    exact ⟨g.property.1,hi,hd⟩
  · rintro ⟨hh,hi,hd⟩
    exact ⟨⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd hm hd),⟨h,hh,rfl⟩,rfl⟩,hi,hd⟩

private noncomputable def orbitSum (a b c : K) (m : ℕ) : ℤ :=
  ∑ h ∈ primesAt K m, (h.natDegree:ℤ) * weight a b c h.natDegree h ^ (m/h.natDegree)

/-- The character sum over the extension is the sum over its minimal polynomials. -/
private theorem extension_sum (L : Type*) [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (hchar : ringChar K ≠ 2) (a b c : K) :
    (∑ z : L, quadraticChar L ((z-algebraMap K L a)*(z-algebraMap K L b)*(z-algebraMap K L c))) =
      orbitSum a b c (Module.finrank K L) := by
  classical
  let m := Module.finrank K L
  have hm : 0 < m := Module.finrank_pos
  have incl (z : L) (_ : z ∈ (univ : Finset L)) : minpoly K z ∈ primesAt K m := by
    have hz := Algebra.IsIntegral.isIntegral (R:=K) z
    apply (mem_primesAt hm).mpr
    refine ⟨minpoly.monic hz,minpoly.irreducible hz,?_⟩
    rw [← IntermediateField.adjoin.finrank hz]
    exact ⟨_,(Module.finrank_mul_finrank K (IntermediateField.adjoin K {z}) L).symm⟩
  rw [← sum_fiberwise_of_maps_to incl]
  apply sum_congr rfl
  intro h hh
  obtain ⟨hmon,hirr,hdiv⟩ := (mem_primesAt hm).mp hh
  rw [sum_subtype _ (fun z => by simp : ∀ z : L, z ∈ univ.filter (fun v => minpoly K v = h) ↔ minpoly K z = h)]
  change h.natDegree ∣ Module.finrank K L at hdiv
  simpa only [ite_eq_left hdiv] using orbit_contribution L hchar a b c hmon hirr

private def powerDegree (v : K[X] × ℕ) := v.1.natDegree * (v.2+1)

omit [Fintype K] in
private theorem power_dvd_iff {h g : K[X]} (hh : h.Monic) (hi : Irreducible h) (hg : g ≠ 0)
    (j : ℕ) : h^(j+1) ∣ g ↔ j < (normalizedFactors g).count h := by
  rw [pow_dvd_iff_le_emultiplicity,emultiplicity_eq_count_normalizedFactors hi hg,
    hh.normalize_eq_self, Nat.cast_le]
  omega

/-- At fixed total power degree, the enumerated factors of g correspond bijectively
to the irreducibles whose indicated power divides g. -/
private theorem degree_slice {g : K[X]} (hg : g.Monic) {m : ℕ} (hm : 0 < m) :
    (∑ v ∈ (normalizedFactors g).toEnumFinset with powerDegree v = m, v.1.natDegree) =
    ∑ h ∈ primesAt K m with h^(m/h.natDegree) ∣ g, h.natDegree := by
  classical
  apply sum_bij (fun v _ => v.1)
  · rintro ⟨h,j⟩ hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    obtain ⟨hi,hh,_⟩ := (Polynomial.mem_normalizedFactors_iff hg.ne_zero).mp
      (Multiset.mem_of_mem_toEnumFinset hv)
    change h.natDegree * (j+1) = m at he
    have hd : m/h.natDegree = j+1 := he ▸ Nat.mul_div_cancel_left _ hi.natDegree_pos
    exact mem_filter.mpr ⟨(mem_primesAt hm).mpr ⟨hh,hi,⟨_,he.symm⟩⟩,
      hd ▸ (power_dvd_iff hh hi hg.ne_zero j).mpr ((Multiset.mem_toEnumFinset ..).mp hv)⟩
  · rintro ⟨h,j⟩ hv ⟨h',k⟩ hw rfl
    have hj := (mem_filter.mp hv).2
    have hk := (mem_filter.mp hw).2
    have hi := ((Polynomial.mem_normalizedFactors_iff hg.ne_zero).mp
      (Multiset.mem_of_mem_toEnumFinset (mem_filter.mp hw).1)).1
    simp only [powerDegree] at hj hk
    congr 1
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hi.natDegree_pos (hj.trans hk.symm))
  · intro h hv
    obtain ⟨hh,hdvd⟩ := mem_filter.mp hv
    obtain ⟨hmon,hi,hdiv⟩ := (mem_primesAt hm).mp hh
    have mul := Nat.mul_div_cancel' hdiv
    have pos : 0 < m/h.natDegree := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at mul
      omega
    let j := m/h.natDegree-1
    have hj : j+1 = m/h.natDegree := by dsimp [j]; omega
    refine ⟨(h,j),mem_filter.mpr ⟨(Multiset.mem_toEnumFinset ..).mpr ?_,?_⟩,rfl⟩
    · exact (power_dvd_iff hmon hi hg.ne_zero j).mp (hj ▸ hdvd)
    · simpa only [powerDegree,hj] using mul
  · intros; rfl

private theorem degree_partition {g : K[X]} (hg : g.Monic) :
    g.natDegree = ∑ i ∈ range g.natDegree,
      ∑ h ∈ primesAt K (i+1) with h^((i+1)/h.natDegree) ∣ g, h.natDegree := by
  classical
  let s := (normalizedFactors g).toEnumFinset
  have bounds (v : K[X] × ℕ) (hv : v ∈ s) :
      0 < powerDegree v ∧ powerDegree v ≤ g.natDegree := by
    obtain ⟨hi,hh,_⟩ := (Polynomial.mem_normalizedFactors_iff hg.ne_zero).mp
      (Multiset.mem_of_mem_toEnumFinset hv)
    have div := (power_dvd_iff hh hi hg.ne_zero v.2).mpr ((Multiset.mem_toEnumFinset ..).mp hv)
    exact ⟨Nat.mul_pos hi.natDegree_pos (Nat.succ_pos _),
      by simpa only [powerDegree,natDegree_pow,Nat.mul_comm] using natDegree_le_of_dvd div hg.ne_zero⟩
  have incl (v : K[X] × ℕ) (hv : v ∈ s) : powerDegree v-1 ∈ range g.natDegree := by
    have := bounds v hv
    rw [mem_range]; omega
  calc
    _ = ∑ v ∈ s, v.1.natDegree := g.sum_natDegree_normalizedFactors.symm.trans
      (Multiset.sum_map_eq_sum_toEnumFinset ..)
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to incl]
      apply sum_congr rfl
      intro i _
      rw [←degree_slice hg (Nat.succ_pos i)]
      apply sum_congr _ (fun _ _ => rfl)
      apply filter_congr
      intro v hv
      have := (bounds v hv).1
      omega

private theorem weight_pow (a b c : K) (h : K[X]) (k : ℕ) :
    weight a b c (k*h.natDegree) (h^k) = weight a b c h.natDegree h ^ k := by
  induction k with
  | zero => simp [weight]
  | succ k ih => rw [Nat.succ_mul,pow_succ,weight_mul,ih,pow_succ]

/-- Multiplication by a fixed monic polynomial identifies its degree-N multiples
with the monic polynomials of complementary degree. -/
private theorem multiples_sum (a b c : K) {N : ℕ} {u : K[X]} (hu : u.Monic)
    (hd : u.natDegree ≤ N) :
    (∑ g : Monics K N with u ∣ g.val, weight a b c N g.val) =
      weight a b c u.natDegree u * coefficient a b c (N-u.natDegree) := by
  classical
  have size := Nat.add_sub_of_le hd
  let embed (r : Monics K (N-u.natDegree)) : Monics K N :=
    ⟨u*r.val,hu.mul r.property.1,by rw [natDegree_mul hu.ne_zero r.property.1.ne_zero,r.property.2]; omega⟩
  rw [coefficient,mul_sum]
  symm
  apply sum_bij (fun r _ => embed r)
  · intro r _; exact mem_filter.mpr ⟨mem_univ _,dvd_mul_right ..⟩
  · intro r _ t _ he
    exact Subtype.ext (mul_left_cancel₀ hu.ne_zero (congrArg Subtype.val he))
  · intro g hg
    obtain ⟨r,hr⟩ := (mem_filter.mp hg).2
    have hrm := hu.of_mul_monic_left (hr ▸ g.property.1)
    have hrdeg := g.property.2
    rw [hr,natDegree_mul hu.ne_zero hrm.ne_zero] at hrdeg
    exact ⟨⟨r,hrm,by omega⟩,mem_univ _,Subtype.ext hr.symm⟩
  · intro r _
    change _ = weight a b c N (u*r.val)
    exact (weight_mul ..).symm.trans (congrArg (fun d => weight a b c d (u*r.val)) size)

/-- Count a fixed degree of prime powers inside every monic polynomial of degree N. -/
private theorem weighted_slice (a b c : K) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (∑ g : Monics K N, (∑ h ∈ primesAt K m with h^(m/h.natDegree) ∣ g.val, (h.natDegree:ℤ)) *
      weight a b c N g.val) = orbitSum a b c m * coefficient a b c (N-m) := by
  classical
  simp_rw [sum_filter,sum_mul]
  rw [sum_comm]
  unfold orbitSum
  rw [sum_mul]
  apply sum_congr rfl
  intro h hh
  obtain ⟨hmon,_,hdiv⟩ := (mem_primesAt hm).mp hh
  let u := h^(m/h.natDegree)
  have degree : u.natDegree = m := (natDegree_pow ..).trans (Nat.div_mul_cancel hdiv)
  have wu : weight a b c m u = weight a b c h.natDegree h ^ (m/h.natDegree) := by
    simpa only [Nat.div_mul_cancel hdiv,u] using weight_pow a b c h (m/h.natDegree)
  have factor (g : Monics K N) :
      (if u ∣ g.val then (h.natDegree:ℤ) else 0)*weight a b c N g.val =
      (h.natDegree:ℤ)*(if u ∣ g.val then weight a b c N g.val else 0) := by
    split <;> simp
  change (∑ g : Monics K N, (if u ∣ g.val then (h.natDegree:ℤ) else 0)*weight a b c N g.val) = _
  simp_rw [factor]
  have bound : u.natDegree ≤ N := degree.le.trans hmN
  rw [←mul_sum,←sum_filter,multiples_sum a b c (u:=u) (hmon.pow _) bound,degree,wu,mul_assoc]

/-- Coefficientwise logarithmic derivative, obtained by counting the degree
with multiplicity of the prime factors of each monic polynomial. -/
private theorem euler_coeff (a b c : K) (N : ℕ) :
    (N:ℤ) * coefficient a b c N =
      ∑ i ∈ range N, orbitSum a b c (i+1) * coefficient a b c (N-(i+1)) := by
  classical
  conv_lhs => rw [coefficient,mul_sum]
  have term (g : Monics K N) : (N:ℤ) =
      ∑ i ∈ range N, ∑ h ∈ primesAt K (i+1) with h^((i+1)/h.natDegree) ∣ g.val, (h.natDegree:ℤ) := by
    exact_mod_cast (g.property.2 ▸ degree_partition g.property.1)
  calc
    _ = ∑ g : Monics K N, ∑ i ∈ range N,
          (∑ h ∈ primesAt K (i+1) with h^((i+1)/h.natDegree) ∣ g.val, (h.natDegree:ℤ)) *
          weight a b c N g.val := by
      apply sum_congr rfl
      intro g _
      rw [←sum_mul,←term]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      exact weighted_slice a b c (Nat.succ_pos _) (mem_range.mp hi)

open WeilTraceReconstruction

/-- For any tower of finite fields of the indicated degrees, the split cubic's
negative character sums have the monic-polynomial character series as numerator. -/
theorem split_cubic_numerator (L : ℕ → Type*) [∀ n, Field (L n)] [∀ n, Fintype (L n)]
    [∀ n, DecidableEq (L n)] [∀ n, Algebra K (L n)]
    (rank : ∀ n, 0 < n → Module.finrank K (L n) = n) (hchar : ringChar K ≠ 2) (a b c : K) :
    HasWeilNumerator (fun n => -∑ z : L n, quadraticChar (L n)
      ((z-algebraMap K (L n) a)*(z-algebraMap K (L n) b)*(z-algebraMap K (L n) c)))
      (characterSeries a b c) := by
  classical
  unfold HasWeilNumerator
  rw [mul_comm]
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i _ * PowerSeries.coeff j _),
    map_neg,PowerSeries.coeff_derivative]
  simp only [traceSeries,characterSeries,PowerSeries.coeff_mk]
  have sums (i : ℕ) := extension_sum (L (i+1)) hchar a b c
  simp_rw [sums,rank _ (Nat.succ_pos _)]
  simp only [neg_mul,sum_neg_distrib,neg_inj]
  simpa only [Nat.succ_sub_succ_eq_sub,Nat.cast_succ,mul_comm (coefficient a b c (n+1))]
    using (euler_coeff a b c (n+1)).symm

/-- Twisting both elliptic Frobenius roots by the two nontrivial cubic characters
multiplies their n-th power sum by 2 or -1 according to n modulo three. -/
theorem cubic_twist_numerator (q A : ℤ) (t : ℕ → ℤ)
    (ht : ∀ n, 0 < n → t n = (if 3 ∣ n then 2 else -1) * (dickson 1 q n).eval A) :
    HasWeilNumerator t (genusTwoNumerator q (-A) (A^2-q)) := by
  let S := traceSeries t
  let Y := (PowerSeries.X : PowerSeries ℤ)
  let C := PowerSeries.C (R:=ℤ)
  let P := genusTwoNumerator q (-A) (A^2-q)
  have expand : P*S = S + C A*(S*Y^1) + C (A^2-q)*(S*Y^2) +
      C (q*A)*(S*Y^3) + C (q^2)*(S*Y^4) := by
    simp only [P,genusTwoNumerator,C,Y,map_neg,mul_neg]
    ring
  change P*S = -PowerSeries.derivative P
  ext n
  rw [expand,map_neg,PowerSeries.coeff_derivative]
  have quartic (u v : ℤ) (i : ℕ) :
      PowerSeries.coeff i (genusTwoNumerator q u v) =
        (if i=0 then 1 else 0) - u*(if i=1 then 1 else 0) + v*(if i=2 then 1 else 0) -
        (q*u)*(if i=3 then 1 else 0) + q^2*(if i=4 then 1 else 0) := by
    simp only [genusTwoNumerator,map_add,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_one,
      PowerSeries.coeff_X,PowerSeries.coeff_X_pow]
  rw [show PowerSeries.coeff (n+1) P = _ from quartic (-A) (A^2-q) (n+1)]
  simp only [C,Y,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',S,
    traceSeries,PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | _ | j
  all_goals simp [ht _ (Nat.succ_pos _),dickson]
  all_goals first | (solve | ring) | (split_ifs <;> first | omega | ring)

section Certificates

open Secp256k1 ExplicitTraceFiber OrdinaryTraceMultiplicity DegreeFiveWeilBridge

private noncomputable instance (n : ℕ) : Fintype (GaloisField p n) := Fintype.ofFinite _
private noncomputable instance (n : ℕ) : DecidableEq (GaloisField p n) := Classical.decEq _

private theorem lifted_quotient_factors (L : Type*) [Field L] [Algebra F L] (i : Fin 8) (z : L) :
    (z-algebraMap F L (branchRoot i 0))*(z-algebraMap F L (branchRoot i 1))*
      (z-algebraMap F L (branchRoot i 2)) = quotientRhs (algebraMap F L (orientedParameter i)) z := by
  obtain ⟨_,_,_,s,t,u⟩ := branch_certificate i
  have hs := congrArg (algebraMap F L) s
  have ht := congrArg (algebraMap F L) t
  have hu := congrArg (algebraMap F L) u
  simp only [map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat] at hs ht hu
  unfold quotientRhs
  linear_combination -z^2*hs + z*ht - hu

/-- The Euler comparison for the eight actual elliptic point-count sequences. -/
theorem certified_numerator (i : Fin 8) : HasWeilNumerator (ellipticTowerTrace i)
    (characterSeries (branchRoot i 0) (branchRoot i 1) (branchRoot i 2)) := by
  have H := split_cubic_numerator (GaloisField p) (K:=F)
    (fun _ hn => GaloisField.finrank p hn.ne') (by rw [ZMod.ringChar_zmod_n]; decide)
    (branchRoot i 0) (branchRoot i 1) (branchRoot i 2)
  change HasWeilNumerator (fun n => -∑ z : GaloisField p n, quadraticChar _
    (quotientRhs (algebraMap F (GaloisField p n) (orientedParameter i)) z)) _
  simpa only [lifted_quotient_factors] using H

/-- The projective trace of every listed genus-two model over every positive
extension degree, with no hypothesis on a Weil numerator or a point count. -/
theorem listed_trace {n : ℕ} (hn : 0 < n) {c : F} (hc : c ∈ listed) :
    chartTrace (7:F) c n = (if 3 ∣ n then 2 else -1) *
      (Polynomial.dickson 1 (p:ℤ) n).eval (2*(cmX:ℤ)) :=
  trace_of_euler_comparison certified_numerator hn hc

/-- The quartic displayed for the four classes is their actual trace numerator. -/
theorem listed_numerator {c : F} (hc : c ∈ listed) :
    let A : ℤ := 2*(cmX:ℤ)
    HasWeilNumerator (chartTrace (7:F) c) (genusTwoNumerator p (-A) (A^2-p)) :=
  cubic_twist_numerator _ _ _ (fun _ hn => listed_trace hn hc)

/-- Actual projective point count, including the points at infinity. -/
theorem listed_count {n : ℕ} (hn : 0 < n) {c : F} (hc : c ∈ listed) :
    ExtensionAgreement.count p n 7 c = (p:ℤ)^n + 1 - (if 3 ∣ n then 2 else -1) *
      (Polynomial.dickson 1 (p:ℤ) n).eval (2*(cmX:ℤ)) := by
  have ht := listed_trace hn hc
  have card : Fintype.card (GaloisField p n) = p^n :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p n hn.ne')
  change (Fintype.card (GaloisField p n):ℤ) + 1 - ExtensionAgreement.count p n 7 c = _ at ht
  rw [card,Nat.cast_pow] at ht
  linarith

/-- All listed curves have the same zeta series after any finite base extension. -/
theorem listed_zeta {k : ℕ} (hk : 0 < k) {c d : F} (hc : c ∈ listed) (hd : d ∈ listed) :
    ExtensionAgreement.zetaSeries p k 7 c = ExtensionAgreement.zetaSeries p k 7 d := by
  rw [ExtensionAgreement.zeta_eq_iff_all_counts]
  funext j
  have hn := Nat.mul_pos (Nat.succ_pos j) hk
  rw [listed_count hn hc,listed_count hn hd]

end Certificates

end TraceCriterion.SplitCubicEuler
