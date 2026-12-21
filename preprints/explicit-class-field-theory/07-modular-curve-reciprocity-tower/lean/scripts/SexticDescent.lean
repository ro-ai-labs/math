import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Binary ranks in the sextic 2-descent at 431

The three row lists below are the hexadecimal masks printed by
`python3 -IBO python/scripts/verify_paper7_sextic_selmer.py`, read from top
to bottom in the six orders 012, 021, 102, 120, 201, 210. Within each
row, column zero is the least significant bit. The last condition is
the single row at 431.

The masks are inputs. Their derivation from local squareclasses, the
arithmetic validity of the constraints and the map from the Selmer group
into the binary kernel are separate from these linear algebra results.
We decode the masks as Mathlib matrices over ZMod 2, prove the rule
for multiplying packed rows, and check explicit one-sided inverses.
-/

namespace SexticDescent

/-- Binary digit at position j, interpreted in the prime field. -/
def digit (r j : ℕ) : ZMod 2 := if r.testBit j then 1 else 0

/-- Read the low n bits of each mask as one matrix row. -/
def matrix (rows : List ℕ) (n : ℕ) : Matrix (Fin rows.length) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => digit (rows.get i) j.val

/-- Add the selected rows by bitwise exclusive-or. -/
def mix : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, a => (if a.testBit 0 then b else 0) ^^^ mix bs (a >>> 1)

private theorem digit_xor (a b j : ℕ) :
    digit (a ^^^ b) j = digit a j + digit b j := by
  unfold digit
  rw [Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

/-- Each bit of the result is the corresponding dot product over 𝔽₂. -/
theorem digit_mix (rows : List ℕ) (a j : ℕ) :
    digit (mix rows a) j =
      ∑ i : Fin rows.length, digit a i.val * digit (rows.get i) j := by
  induction rows generalizing a with
  | nil => simp [mix, digit]
  | cons b bs ih =>
    rw [mix, digit_xor, ih]
    change _ = ∑ i : Fin (bs.length + 1), digit a i.val * digit ((b :: bs).get i) j
    rw [Fin.sum_univ_succ]
    congr 1
    · change digit (if a.testBit 0 then b else 0) j = digit a 0 * digit b j
      cases h : a.testBit 0 <;> simp [digit, h]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change digit (a >>> 1) i.val * digit (bs.get i) j =
        digit a (i.val + 1) * digit (bs.get i) j
      simp only [digit, Nat.testBit_shiftRight, Nat.add_comm 1]

/-- The packed certificate for AB = I checks a single equality of
natural numbers per row. -/
theorem product_eq_one (A B : List ℕ)
    (check : ∀ i : Fin A.length, mix B (A.get i) = 2 ^ i.val) :
    matrix A B.length * matrix B A.length = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ k : Fin B.length, digit (A.get i) k.val * digit (B.get k) j.val) = _
  rw [← digit_mix, check]
  simp [digit, Nat.testBit_two_pow, Fin.val_inj]

private theorem full_columns (rows L : List ℕ)
    (check : ∀ i : Fin L.length, mix rows (L.get i) = 2 ^ i.val) :
    (matrix rows L.length).rank = L.length := by
  have h := Matrix.rank_mul_le_right (matrix L rows.length) (matrix rows L.length)
  rw [product_eq_one L rows check, Matrix.rank_one, Fintype.card_fin] at h
  exact Nat.le_antisymm (Matrix.rank_le_width _) h

private theorem full_rows (rows R : List ℕ)
    (check : ∀ i : Fin rows.length, mix R (rows.get i) = 2 ^ i.val) :
    (matrix rows R.length).rank = rows.length := by
  have h := Matrix.rank_mul_le_left (matrix rows R.length) (matrix R rows.length)
  rw [product_eq_one rows R check, Matrix.rank_one, Fintype.card_fin] at h
  exact Nat.le_antisymm (Matrix.rank_le_height _) h

/-- Three rows in the local basis (2, −1, 5) at each place above two. -/
def squareclasses : List ℕ :=
  [0x818, 0x7d5, 0x962,
   0x910, 0x4b5, 0x966,
   0x420, 0x9e3, 0x4d4,
   0xd48, 0x2e7, 0xdb4,
   0x4a8, 0xb33, 0x4d6,
   0xcc0, 0x157, 0xdb2]

/-- Six local coordinates for each of the five point columns. -/
def pointImages : List ℕ :=
  [0x00, 0x00, 0x1c, 0x00, 0x15, 0x08,
   0x00, 0x00, 0x0c, 0x00, 0x17, 0x14,
   0x00, 0x0e, 0x10, 0x00, 0x00, 0x1c,
   0x00, 0x1e, 0x10, 0x00, 0x1e, 0x1c,
   0x00, 0x0f, 0x0c, 0x00, 0x00, 0x14,
   0x00, 0x1d, 0x1c, 0x00, 0x1d, 0x08]

/-- Three constraints per dyadic place on two blocks of twelve variables. -/
def dyadic : List ℕ :=
  [0x000818, 0x0007d5, 0x818000,
   0x000910, 0x0004b5, 0x910000,
   0x000420, 0x420000, 0x9e3000,
   0x000d48, 0x2e72e7, 0xd48000,
   0x0004a8, 0x4a8000, 0xb33000,
   0x000cc0, 0x157157, 0xcc0000]

/-- Append the ramified condition to the dyadic rows. -/
def constraints : List ℕ := dyadic ++ [0xa00865]

private def leftClasses : List ℕ :=
  [0x008e8, 0x00904, 0x00024, 0x00b40, 0x000f0, 0x02347,
   0x02abf, 0x0086c, 0x00b49, 0x002a3, 0x02307, 0x00bb1]

private def leftPoints : List ℕ :=
  [0x034, 0x410, 0x120, 0x020, 0x104]

-- The low eighteen columns of this right inverse also work for the
-- dyadic rows alone, since each of those rows has zero last output bit.
private def rightConstraints : List ℕ :=
  [0x46be9, 0x63f92, 0x00000, 0x09249, 0x4e9b0, 0x3773e,
   0x70e8f, 0x08209, 0x09240, 0x4ebe3, 0x3777e, 0x47bf8,
   0x02900, 0x00000, 0x00000, 0x228a4, 0x228a0, 0x00080,
   0x00824, 0x20824, 0x22880, 0x069a0, 0x00000, 0x00000]

theorem squareclasses_rank : (matrix squareclasses 12).rank = 12 :=
  full_columns squareclasses leftClasses (by decide)

theorem pointImages_rank : (matrix pointImages 5).rank = 5 :=
  full_columns pointImages leftPoints (by decide)

theorem dyadic_rank : (matrix dyadic 24).rank = 18 :=
  full_rows dyadic rightConstraints (by decide)

theorem constraints_rank : (matrix constraints 24).rank = 19 :=
  full_rows constraints rightConstraints (by decide)

/-- The resulting space of binary solutions has dimension five. -/
theorem constraints_nullity :
    Module.finrank (ZMod 2) (matrix constraints 24).mulVecLin.ker = 5 := by
  have h := (matrix constraints 24).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, constraints_rank, Module.finrank_pi, Fintype.card_fin] at h
  omega

#print axioms digit_mix
#print axioms product_eq_one
#print axioms squareclasses_rank
#print axioms pointImages_rank
#print axioms dyadic_rank
#print axioms constraints_rank
#print axioms constraints_nullity

/-!
## Relative descent over the degree 42 field

The two lists are the packed rows printed by
`PAPER7_BINARY_ROWS=1 gp -fq -s 64M python/scripts/verify_paper7_hilbert_selmer.gp`.
In each list the first 42 rows are dyadic and the last 42 are at 431.
The matrix containing the independent equations has a right inverse
selecting the pivot columns. Checking both row inclusions certifies
that it has exactly the same rank as the original matrix.
-/

/-- If each row of A is the indicated combination of the rows of B,
then A factors through B. -/
private theorem rank_le_of_mix (A B : List ℕ) (n : ℕ) (p : Fin A.length → ℕ)
    (check : ∀ i, mix B (p i) = A.get i) :
    (matrix A n).rank ≤ (matrix B n).rank := by
  let L : Matrix (Fin A.length) (Fin B.length) (ZMod 2) :=
    Matrix.of fun i j => digit (p i) j.val
  have factor : L * matrix B n = matrix A n := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : Fin B.length, digit (p i) k.val * digit (B.get k) j.val) =
      digit (A.get i) j.val
    rw [← digit_mix, check]
  rw [← factor]
  exact Matrix.rank_mul_le_right _ _

/-- The 84 local restriction rows on the 36 relative squareclasses. -/
def relativeRestrictions : List ℕ :=
  [0x1d2bef872, 0xe95f7c393, 0xd3d21ad81, 0x70774728f, 0x4a0d0473f, 0x4d424c189,
   0x509e86259, 0x3a57df0e4, 0xd2beb8727, 0xa7a435b02, 0xe0eece51e, 0x941a48e7e,
   0x9a84d8312, 0xa13d0c4b3, 0x74afbe1c9, 0xa57d30e4e, 0x4f482b604, 0xc1dddca3d,
   0x2834d1cfd, 0x3509f0625, 0x427a58966, 0x7d4ba70fb, 0x2fa964e1f, 0x04bc80dac,
   0xeee0f8a70, 0xcb053e711, 0xe42b08c19, 0x97908d230, 0xbea5d387d, 0x17d4b270f,
   0x825e606d6, 0x77707c538, 0x6582bf388, 0xf215a460c, 0xcbc866918, 0x5f52c9c3e,
   0x8bea79387, 0xc12f1036b, 0x3bb81e29c, 0x32c15f9c4, 0x790ad2306, 0x65e43348c,
   0x009000000, 0x6f1f49548, 0x004800000, 0xb78f84aa4, 0x002400000, 0x5bc7e2552,
   0x001200000, 0xade3f12a9, 0x000900000, 0xd6f1d8954, 0x000480000, 0x6b78cc4aa,
   0x000240000, 0xb5bc46255, 0x000100000, 0xdade2312a, 0x000080000, 0xed6f11895,
   0x000040000, 0xf6b788c4a, 0x800000000, 0xfb5be4625, 0x400000000, 0x7dadd2312,
   0x200000000, 0x3ed6e9189, 0x900000000, 0x1f6b548c4, 0x480000000, 0x8fb5aa462,
   0x240000000, 0xc7dad5231, 0x120000000, 0xe3ed6a918, 0x090000000, 0xf1f69548c,
   0x048000000, 0x78fb4aa46, 0x024000000, 0xbc7da5523, 0x012000000, 0xde3ed2a91]

/-- The 84 local equations on two copies of the 36 squareclasses. -/
def relativeEquations : List ℕ :=
  [0x1d2bef872000000000, 0xe95f7c393000000000, 0xd3d21ad81000000000,
   0x70774728f000000000, 0x4a0d0473f000000000, 0x4d424c189000000000,
   0x509e86259000000000, 0x3a57df0e43a57df0e4, 0xd2beb8727d2beb8727,
   0xa7a435b02a7a435b02, 0xe0eece51ee0eece51e, 0x941a48e7e941a48e7e,
   0x9a84d83129a84d8312, 0xa13d0c4b3a13d0c4b3, 0x00000000074afbe1c9,
   0x000000000a57d30e4e, 0x0000000004f482b604, 0x000000000c1dddca3d,
   0x0000000002834d1cfd, 0x0000000003509f0625, 0x000000000427a58966,
   0x7d4ba70fb7d4ba70fb, 0x2fa964e1f2fa964e1f, 0x04bc80dac04bc80dac,
   0xeee0f8a70eee0f8a70, 0xcb053e711cb053e711, 0xe42b08c19e42b08c19,
   0x97908d23097908d230, 0xbea5d387d000000000, 0x17d4b270f000000000,
   0x825e606d6000000000, 0x77707c538000000000, 0x6582bf388000000000,
   0xf215a460c000000000, 0xcbc866918000000000, 0x0000000005f52c9c3e,
   0x0000000008bea79387, 0x000000000c12f1036b, 0x0000000003bb81e29c,
   0x00000000032c15f9c4, 0x000000000790ad2306, 0x00000000065e43348c,
   0x000000000009000000, 0x0090000006f1f49548, 0x004800000004800000,
   0xb78f84aa4b7c784aa4, 0x002400000000000000, 0x5be3e2552002400000,
   0x000000000001200000, 0x001200000ade3f12a9, 0x000900000000900000,
   0xd6f1d8954d6f8d8954, 0x000480000000000000, 0x6b7c4c4aa000480000,
   0x000000000000240000, 0x000240000b5bc46255, 0x000100000000100000,
   0xdade2312adadf2312a, 0x000080000000000000, 0xed6f91895000080000,
   0x000000000000040000, 0x000040000f6b788c4a, 0x800000000800000000,
   0xfb5be46257b5be4625, 0x400000000000000000, 0x3dadd2312400000000,
   0x000000000200000000, 0x2000000003ed6e9189, 0x900000000900000000,
   0x1f6b548c48f6b548c4, 0x480000000000000000, 0xc7b5aa462480000000,
   0x000000000240000000, 0x240000000c7dad5231, 0x120000000120000000,
   0xe3ed6a918f1ed6a918, 0x090000000000000000, 0xf8f69548c090000000,
   0x000000000048000000, 0x04800000078fb4aa46, 0x024000000024000000,
   0xbc7da5523be3da5523, 0x012000000000000000, 0xdf1ed2a91012000000]

-- Left inverse of the restriction matrix.
private def leftRelativeRestrictions : List ℕ :=
  [0x000000000bc13532098b9, 0x000000000dc1b27e00c25, 0x000000000c43337008f10,
   0x000000000f40892218f07, 0x0000000004410a2611c1a, 0x00000000068189200c70e,
   0x0000000002c12c5618534, 0x000000000f82131a0028b, 0x000000000b42b564147a0,
   0x000000000e80b10e1d21e, 0x000000000b028b0015892, 0x0000000002c005160198d,
   0x0000000004401f5a00e92, 0x000000000683aa5c1d6b0, 0x0000000009023c7419733,
   0x0000000009822b3c1cc28, 0x000000000ac11e2008b98, 0x000000000d82384a1c93f,
   0x0000000004031b3a145a4, 0x000000000102ad0204a87, 0x0000000000433418146b3,
   0x000000000380bd5208683, 0x000000000840b0381db0f, 0x000000000583bb161d523,
   0x000000000dc0162e11b17, 0x000000000c40b0381db0f, 0x000000000483bb161d523,
   0x000000000d80162e11b17, 0x000000000bc290381d92f, 0x000000000dc3bf560c703,
   0x0000000008410d0605c89, 0x000000000581935808ea8, 0x0000000009c2b8061cbbe,
   0x0000000009428f0809fbd, 0x0000000005c31e3e114a4, 0x000000000e400d0809f1f]

-- A row basis in reduced echelon form and its expressions in the original rows.
private def equationBasis : List ℕ :=
  [0x96d201000000000001, 0xb28b2b000000000002, 0x04136f000000000004,
   0x36c355000000000008, 0x324b78000000000010, 0x800132000000000020,
   0x22d03e000000000040, 0x22c83c000000000080, 0xb40b11000000000100,
   0x96d32d000000000200, 0x16c232000000000400, 0x16431e000000000800,
   0x204b29000000001000, 0xb48a15000000002000, 0x109a6d000000004000,
   0x249b67000000008000, 0x14c254000000010000, 0x80c147000000020000,
   0x000000000000040000, 0x92d155000000080000, 0x000100000000100000,
   0x000000000000200000, 0x06426a000000400000, 0x000800000000800000,
   0x000000000001000000, 0xa2db52000002000000, 0x004000000004000000,
   0x000000000008000000, 0x840a05000010000000, 0x020000000020000000,
   0x000000000040000000, 0x14104f000080000000, 0x100000000100000000,
   0x000000000200000000, 0x26cb26000400000000, 0x800000000800000000,
   0x16815c001000000000, 0xa48965002000000000, 0xb0106e004000000000,
   0xa0926b008000000000, 0x964311010000000000, 0x829a27020000000000,
   0x068b0f040000000000, 0xa49854080000000000, 0x16c92f100000000000,
   0x36412f200000000000, 0x94d20e400000000000, 0xa2d033800000000000,
   0x000080000000000000, 0x000400000000000000, 0x002000000000000000,
   0x010000000000000000, 0x080000000000000000, 0x400000000000000000]

private def basisCoefficients : List ℕ :=
  [0x00000aa133081e3e9c20d, 0x00002a00178a02565c595, 0x000020a9955c1b3218f80,
   0x000000876ade8e68cc99c, 0x0000000108490a44949ec, 0x0000222c9d1a964a95e64,
   0x0000022dbb141b2265d2d, 0x0000200a3e4e9942144d9, 0x0000282ca0cc970c7537c,
   0x0000288f955d100e218d1, 0x00000aa66e92997a95e98, 0x00002a80f81c974a8c444,
   0x00000009a19d1a402c8dc, 0x0000088f1655910edc0d4, 0x0000002349561a2ecc5d8,
   0x00000a248dcf016ad1a35, 0x00002a234e93160e1d8e0, 0x0000028882d59630bc841,
   0x00000085241f9b447cc1c, 0x0000202525198b1a79d00, 0x00000008525e9d7e71604,
   0x00000081241f9b447cc1c, 0x00000888124f9d6eb0211, 0x00000008125e9d7e71604,
   0x00000081341f9b447cc1c, 0x000020079bc7056479d05, 0x00000008135e9d7e71604,
   0x00000081345f9b447cc1c, 0x00000007f6c38116785f4, 0x00002824b4958a14010d4,
   0x000022a12bcb9e4098f74, 0x0000088d9bc58c0ab949d, 0x0000200a129e9d6a38899,
   0x000020aa8257086e59604, 0x000000a52519971a79d7c, 0x0000020b2d1f9b2601580,
   0x0000000004000f0000071, 0x0000080d02d31f540007c, 0x0000080df9031e1c60e70,
   0x000000010000160000040, 0x0000288e7a589242a9114, 0x000000214d0e9e3660e48,
   0x00000007149c983ab0274, 0x0000288891140b3079d24, 0x000000000400070000049,
   0x000020a5dec9805219345, 0x000020837c8b9f16a913d, 0x0000000100000d000007d,
   0x00000026a6421b44b0230, 0x00000027a6421b44b0230, 0x00000027a2421b44b0230,
   0x000000265992020cd0c0c, 0x000020837c8b8416a9124, 0x0000082cb40d932a00054]

-- Select the 54 pivot columns, numbered from zero.
private def pivotColumns : List ℕ :=
  (List.range 48).map (fun i => 2 ^ i) ++
  [0, 0, 0, 0, 0, 0, 0, 2 ^ 48, 0, 0, 2 ^ 49, 0, 0, 2 ^ 50, 0, 0,
   2 ^ 51, 0, 0, 2 ^ 52, 0, 0, 2 ^ 53, 0]

theorem relativeRestrictions_rank : (matrix relativeRestrictions 36).rank = 36 :=
  full_columns relativeRestrictions leftRelativeRestrictions (by decide)

set_option maxRecDepth 2048 in
theorem relativeEquations_rank : (matrix relativeEquations 72).rank = 54 := by
  have basis : (matrix equationBasis 72).rank = 54 :=
    full_rows equationBasis pivotColumns (by decide)
  rw [← basis]
  exact Nat.le_antisymm
    (rank_le_of_mix relativeEquations equationBasis 72
      (fun i => mix pivotColumns (relativeEquations.get i)) (by decide))
    (rank_le_of_mix equationBasis relativeEquations 72 basisCoefficients.get (by decide))

theorem relativeEquations_nullity :
    Module.finrank (ZMod 2) (matrix relativeEquations 72).mulVecLin.ker = 18 := by
  have h := (matrix relativeEquations 72).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, relativeEquations_rank, Module.finrank_pi, Fintype.card_fin] at h
  omega

#print axioms relativeRestrictions_rank
#print axioms relativeEquations_rank
#print axioms relativeEquations_nullity

end SexticDescent
