import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Residue certificates for the two sextic models over the SEC 2 secp256k1 base field. -/

namespace TraceCriterion.Secp256k1

/-- The characteristic of the standard field, in its SEC 2 form. -/
abbrev p : ℕ := 2 ^ 256 - 2 ^ 32 - 977

abbrev F := ZMod p

/-- A Lucas certificate, including a certificate for every prime divisor required recursively. -/
theorem prime : Nat.Prime p := by
  unfold p
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 7, 13441,
      205115282021455665897114700593932402728804164701536103180137503955397371] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 7] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 29, 31, 7723, 132896956044521568488119,
      255515944373312847190720520512484175977] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 13] },
    .lucas { root := 6, primeFactors := [2, 3, 22149492674086928081353] },
    .lucas { root := 5, primeFactors := [2, 3, 5323, 173378833005251801] },
    .lucas { root := 5, primeFactors := [2, 3, 887] },
    .lucas { root := 6, primeFactors := [2, 5, 2621, 24809, 13331831] },
    .lucas { root := 2, primeFactors := [2, 5, 131] },
    .lucas { root := 6, primeFactors := [2, 7, 443] },
    .lucas { root := 13, primeFactors := [2, 5, 971, 1373] },
    .lucas { root := 2, primeFactors := [2, 7] },
    .lucas { root := 3, primeFactors := [2, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687,
      107590001] },
    .lucas { root := 3, primeFactors := [2, 3, 271] },
    .lucas { root := 3, primeFactors := [2, 83] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 67] },
    .lucas { root := 3, primeFactors := [2, 5, 103] },
    .lucas { root := 2, primeFactors := [2, 101, 239] },
    .lucas { root := 3, primeFactors := [2, 3, 1206781] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 20113] },
    .lucas { root := 10, primeFactors := [2, 3, 419] },
    .lucas { root := 3, primeFactors := [2, 5, 7, 29, 53] }])

instance : Fact p.Prime := ⟨prime⟩

/-- The congruence determining the parity of half the number of rotation orbits. -/
theorem prime_mod_twelve : p % 12 = 7 := by decide

/-- Quadratic characters used for the torsion check, the horizontal example and the trace table. -/
theorem quadratic_characters :
    legendreSym p (-5) = 1 ∧ legendreSym p 7 = -1 ∧ legendreSym p (-21) = -1 ∧
    legendreSym p (-7) = 1 ∧ legendreSym p 8 = 1 ∧ legendreSym p 6 = -1 ∧
    legendreSym p (-1) = -1 ∧ legendreSym p 2 = 1 ∧ legendreSym p 3 = -1 ∧
    legendreSym p 16 = 1 := by
  norm_num [p]

/-- A cube root certifying the existence of the second relative scale. -/
theorem five_fourths_cube : ∃ t : F, t ^ 3 = 5 / 4 := by
  refine ⟨81433895374200100755312669945475182214432483993474157140115293688589346920794, ?_⟩
  apply (eq_div_iff (by decide : (4 : F) ≠ 0)).2
  decide

theorem neg_five_square : IsSquare (-5 : F) := by
  have h := (legendreSym.eq_one_iff (p := p) (a := -5) (by decide)).1 quadratic_characters.1
  simpa using h

/-- A sixth root certifying the scaling between the two elliptic factors. -/
theorem neg_four_fifths_sixth_power : ∃ t : F, t ^ 6 = -(4 / 5) := by
  refine ⟨106914599915563321111211367138249165767862969332688897228412668503101657931621, ?_⟩
  rw [← neg_div, eq_div_iff (by decide : (5 : F) ≠ 0)]
  decide

theorem neg_twenty_eight_cube : ∃ t : F, t ^ 3 = -28 := by
  exact ⟨47595685624875716503593742721455473488512025148931722068013127562527645052754, by decide⟩

/-- The cubic-character value used in the change to rotation coordinates. -/
abbrev omega : F := 55594575648329892869085402983802832744385952214688224221778511981742606582254

theorem seven_cubic_character : (7 : F) ^ ((p - 1) / 3) = omega := by
  have h : Mathlib.Tactic.Primality.powMod 7 ((p - 1) / 3) p =
      55594575648329892869085402983802832744385952214688224221778511981742606582254 := by decide +kernel
  rw [Mathlib.Tactic.Primality.powMod_def] at h
  have hcast := congrArg (fun a : ℕ => (a : F)) h
  simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat] using hcast

theorem omega_primitive : IsPrimitiveRoot omega 3 :=
  isPrimitiveRoot_of_mem_nthRootsFinset Nat.prime_three
    ((Polynomial.mem_nthRootsFinset (by decide) _).2 (by decide)) (by decide)

theorem seven_noncube (x : F) : x ^ 3 ≠ 7 := by
  intro hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : F) ^ 3 ≠ 7) hx
  have h : omega = 1 := calc
    omega = (x ^ 3) ^ ((p - 1) / 3) := by rw [hx, seven_cubic_character]
    _ = x ^ (p - 1) := by rw [← pow_mul]; rfl
    _ = 1 := ZMod.pow_card_sub_one_eq_one hx0
  exact (by decide : omega ≠ 1) h

/-- Every cubic fiber used for the marked orbits is nonbranch. -/
theorem scaled_sextic_ne_zero (a x : F) : (7 + x ^ 3) * (7 + a ^ 3 * x ^ 3) ≠ 0 := by
  have h (z : F) : 7 + z ^ 3 ≠ 0 := by
    intro hz
    apply seven_noncube (-z)
    linear_combination -hz
  rw [← mul_pow]
  exact mul_ne_zero (h _) (h _)

/-- The three simultaneous residue conditions in the marked collision corollary. -/
theorem two_scale_residues : (∃ t : F, t ^ 3 = 5 / 4) ∧ IsSquare (-5 : F) ∧
    ∀ x : F, x ^ 3 ≠ 7 := ⟨five_fourths_cube, neg_five_square, seven_noncube⟩

/-- The rational branch abscissae of an even-degree hyperelliptic model. -/
def branchAbscissae (f : F → F) : Finset F := Finset.univ.filter (fun x => f x = 0)

/-- The marked sextic at ratio `5/4` has no rational branch abscissae. -/
theorem five_fourths_branch_empty :
    branchAbscissae (fun x => (7 + x ^ 3) * (7 + (5 / 4) * x ^ 3)) = ∅ := by
  obtain ⟨a, ha⟩ := five_fourths_cube
  ext x
  simp only [branchAbscissae, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, ← ha]
  exact scaled_sextic_ne_zero a x

private theorem card_cube_fiber (a : F) (ha : a ≠ 0) (h : ∃ t : F, t ^ 3 = a) :
    (Polynomial.nthRootsFinset 3 a).card = 3 := by
  classical
  rw [Polynomial.nthRootsFinset_def, Multiset.toFinset_card_of_nodup (omega_primitive.nthRoots_nodup ha),
    omega_primitive.card_nthRoots, ite_eq_left h]

/-- Koshelev's sextic has exactly six different rational branch abscissae. -/
theorem koshelev_branch_card :
    (branchAbscissae (fun z => 5 * (2 * z ^ 6 - 45 * z ^ 3 + 250))).card = 6 := by
  let a := (10 : F)
  let b := (25 / 2 : F)
  have h₂ : (2 : F) ≠ 0 := by decide
  have hb : 2 * b = 25 := by rw [show b = 25 / 2 by rfl, mul_div_cancel₀ _ h₂]
  have haRoots : ∃ t : F, t ^ 3 = a :=
    ⟨83549514474938362438125185671820407251723656273024142560832327007604990633811, by decide⟩
  have hbRoots : ∃ t : F, t ^ 3 = b := by
    refine ⟨46254937138023440178825846629695354663304905398591760160928488316158256035525, (eq_div_iff h₂).2 ?_⟩
    decide
  have ha0 : a ≠ 0 := by decide
  have hb0 : b ≠ 0 := by exact div_ne_zero (by decide) h₂
  have hab : a ≠ b := by
    intro h
    have := (eq_div_iff h₂).1 h
    exact (by decide : a * 2 ≠ 25) this
  have hbranch : branchAbscissae (fun z => 5 * (2 * z ^ 6 - 45 * z ^ 3 + 250)) =
      Polynomial.nthRootsFinset 3 a ∪ Polynomial.nthRootsFinset 3 b := by
    ext z
    have hfactor : 5 * (2 * z ^ 6 - 45 * z ^ 3 + 250) = 10 * (z ^ 3 - a) * (z ^ 3 - b) := by
      dsimp only [a]
      linear_combination (5 * z ^ 3 - 50) * hb
    simp only [branchAbscissae, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Polynomial.mem_nthRootsFinset (by decide : 0 < 3)]
    rw [hfactor]
    simp only [mul_eq_zero, sub_eq_zero, show (10 : F) ≠ 0 by decide, false_or]
  have hd : Disjoint (Polynomial.nthRootsFinset 3 a) (Polynomial.nthRootsFinset 3 b) := by
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    exact hab (((Polynomial.mem_nthRootsFinset (by decide) _).1 hza).symm.trans
      ((Polynomial.mem_nthRootsFinset (by decide) _).1 hzb))
  rw [hbranch, Finset.card_union_of_disjoint hd, card_cube_fiber a ha0 haRoots,
    card_cube_fiber b hb0 hbRoots]

end TraceCriterion.Secp256k1
