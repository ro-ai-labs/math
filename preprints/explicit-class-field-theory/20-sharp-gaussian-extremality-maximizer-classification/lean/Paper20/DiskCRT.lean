import Paper20.AngularTableWeights

/-!
The CRT splits pairs of residues into pairs at each rational prime.
For the split primes we count both Gaussian divisibility bits at once.
The only computations in the local tables range over at most 37² pairs.
-/

namespace Paper20
open Paper7 Finset

/-- A common period for the parity, factors over five and angular mask. -/
def diskPeriod : ℕ := 2*5*3*13*17*37

private abbrev PairMod (n : ℕ) := Fin n × Fin n

private def coord {n : ℕ} (a : PairMod n) : GInt := (a.1.val,a.2.val)

private def residueSum {A : Type} [AddCommMonoid A] (n : ℕ) (f : GInt → A) : A :=
  ∑ a : PairMod n, f (coord a)

private def periodic {A : Type} (n : ℕ) (f : GInt → A) : Prop :=
  ∀ x y, x.1 ≡ y.1 [ZMOD n] → x.2 ≡ y.2 [ZMOD n] → f x = f y

private def splitBit (p : GInt) (b d : Bool) (z : GInt) : ℕ :=
  if angularDivides p z = b ∧ angularDivides (gconj p) z = d then 1 else 0

private def bitMass (b : Bool) (n : ℕ) : ℕ := if b then 1 else n-1

private def proj {n : ℕ} (d : ℕ) [NeZero d] (a : PairMod n) : PairMod d :=
  (Fin.ofNat d a.1.val, Fin.ofNat d a.2.val)

private lemma proj_bij {d e : ℕ} [NeZero d] [NeZero e] (hde : d.Coprime e) :
    Function.Bijective (fun a : PairMod (d*e) => (proj d a, proj e a)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    have hd := congrArg Prod.fst h
    have he := congrArg Prod.snd h
    ext
    · exact ((Nat.modEq_and_modEq_iff_modEq_mul
        (a := x.1.val) (b := y.1.val) hde).mp
        ⟨congrArg (fun a : PairMod d => a.1.val) hd, congrArg (fun a : PairMod e => a.1.val) he⟩).eq_of_lt_of_lt
          x.1.isLt y.1.isLt
    · exact ((Nat.modEq_and_modEq_iff_modEq_mul
        (a := x.2.val) (b := y.2.val) hde).mp
        ⟨congrArg (fun a : PairMod d => a.2.val) hd, congrArg (fun a : PairMod e => a.2.val) he⟩).eq_of_lt_of_lt
          x.2.isLt y.2.isLt
  · simp only [PairMod, Fintype.card_prod, Fintype.card_fin]; ring

private lemma proj_apply {A : Type} {n d : ℕ} [NeZero d] {f : GInt → A}
    (hf : periodic d f) (a : PairMod n) : f (coord a) = f (coord (proj d a)) := by
  apply hf <;> simp only [proj, coord, Fin.val_ofNat, Int.natCast_emod, Int.ModEq,
    Int.emod_emod]

private lemma residue_mul {A : Type} [CommSemiring A] {d e : ℕ} [NeZero d] [NeZero e]
    (hde : d.Coprime e) {f g : GInt → A} (hf : periodic d f) (hg : periodic e g) :
    residueSum (d*e) (fun z => f z * g z) = residueSum d f * residueSum e g := by
  let E := Equiv.ofBijective _ (proj_bij hde)
  calc
    _ = ∑ x : PairMod d × PairMod e, f (coord x.1) * g (coord x.2) := by
      unfold residueSum
      refine Fintype.sum_equiv E _ _ fun a => ?_
      exact congrArg₂ (· * ·) (proj_apply hf a) (proj_apply hg a)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold residueSum
      rw [sum_mul]; simp only [mul_sum]

private lemma period_mul {A : Type} [Mul A] {d e : ℕ} {f g : GInt → A}
    (hf : periodic d f) (hg : periodic e g) : periodic (d*e) (fun z => f z * g z) := by
  intro x y hx hy
  rw [Nat.cast_mul] at hx hy
  exact congrArg₂ (· * ·) (hf x y (hx.of_mul_right _) (hy.of_mul_right _))
    (hg x y (hx.of_mul_left _) (hy.of_mul_left _))

private lemma period_split (p : GInt) (b d : Bool) (n : ℕ) (hn : (n:ℤ) = gnorm p) :
    periodic n (splitBit p b d) := by
  intro x y hx hy
  have he (z : GInt) (hz : (n:ℤ) = gnorm z) :
      angularDivides z x = angularDivides z y := by
    unfold angularDivides
    have h1 : (gmul x (gconj z)).1 % gnorm z = (gmul y (gconj z)).1 % gnorm z := by
      rw [← hz]; exact (hx.mul_right _).sub (hy.mul_right _)
    have h2 : (gmul x (gconj z)).2 % gnorm z = (gmul y (gconj z)).2 % gnorm z := by
      rw [← hz]; exact (hx.mul_right _).add (hy.mul_right _)
    simp only [h1,h2]
  unfold splitBit
  rw [he p hn, he (gconj p) (by rwa [gnorm_conj])]

private def inertBit (b : Bool) (z : GInt) : ℕ :=
  if angularDivides (3,0) z = b then 1 else 0

private lemma period_inert (b : Bool) : periodic 3 (inertBit b) := by
  intro x y hx hy
  norm_num [Int.ModEq] at hx hy
  have he : angularDivides (3,0) x = angularDivides (3,0) y := by
    simp [angularDivides, gmul, gconj, gnorm]
    have h1 : 9 ∣ x.1 * 3 ↔ 9 ∣ y.1 * 3 := by omega
    have h2 : 9 ∣ x.2 * 3 ↔ 9 ∣ y.2 * 3 := by omega
    simp only [h1,h2]
  unfold inertBit; rw [he]

private lemma local3 (b : Bool) : residueSum 3 (inertBit b) = bitMass b 9 := by
  revert b; decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private lemma local13 (b d : Bool) :
    residueSum 13 (splitBit (3,2) b d) = bitMass b 13 * bitMass d 13 := by
  revert b d; decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private lemma local17 (b d : Bool) :
    residueSum 17 (splitBit (1,4) b d) = bitMass b 17 * bitMass d 17 := by
  revert b d; decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private lemma local37 (b d : Bool) :
    residueSum 37 (splitBit (1,6) b d) = bitMass b 37 * bitMass d 37 := by
  revert b d; decide +kernel

private lemma mask_eq (m n : Fin 128) :
    m = n ↔ ((angularBit m 0 = angularBit n 0 ∧
      (angularBit m 1 = angularBit n 1 ∧ angularBit m 2 = angularBit n 2)) ∧
      (angularBit m 3 = angularBit n 3 ∧ angularBit m 4 = angularBit n 4)) ∧
      (angularBit m 5 = angularBit n 5 ∧ angularBit m 6 = angularBit n 6) := by
  constructor
  · intro h; simp [h]
  rintro ⟨⟨⟨h0,h1,h2⟩,h3,h4⟩,h5,h6⟩
  have pack : ∀ i : Fin 128, i.val = (angularBit i 0).toNat + 2*(angularBit i 1).toNat +
      4*(angularBit i 2).toNat + 8*(angularBit i 3).toNat + 16*(angularBit i 4).toNat +
      32*(angularBit i 5).toNat + 64*(angularBit i 6).toNat := by decide +kernel
  apply Fin.ext
  rw [pack m,pack n,h0,h1,h2,h3,h4,h5,h6]

private lemma chi_mul (p q : Prop) [Decidable p] [Decidable q] :
    (if p then 1 else 0 : ℕ) * (if q then 1 else 0) = (if p ∧ q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

private def maskWeight (m : Fin 128) (z : GInt) : ℕ := if angularMask z = m then 1 else 0

private lemma weight_factor (m : Fin 128) :
    maskWeight m = fun z =>
      inertBit (angularBit m 0) z *
      splitBit (3,2) (angularBit m 1) (angularBit m 2) z *
      splitBit (1,4) (angularBit m 3) (angularBit m 4) z *
      splitBit (1,6) (angularBit m 5) (angularBit m 6) z := by
  funext z
  simp only [maskWeight,inertBit,splitBit,chi_mul]
  apply if_congr _ rfl rfl
  rw [mask_eq]
  simp only [angular_mask_bit]
  rfl

private abbrev maskPeriod : ℕ := 3*13*17*37

private lemma mask_data (m : Fin 128) :
    periodic maskPeriod (maskWeight m) ∧ residueSum maskPeriod (maskWeight m) = angularMass m := by
  have h3 := period_inert (angularBit m 0)
  have h13 := period_split (3,2) (angularBit m 1) (angularBit m 2) 13 (by decide)
  have h17 := period_split (1,4) (angularBit m 3) (angularBit m 4) 17 (by decide)
  have h37 := period_split (1,6) (angularBit m 5) (angularBit m 6) 37 (by decide)
  have h₁ := period_mul h3 h13
  have h₂ := period_mul h₁ h17
  rw [weight_factor]
  refine ⟨period_mul h₂ h37,?_⟩
  rw [residue_mul (by decide) h₂ h37,residue_mul (by decide) h₁ h17,
      residue_mul (by decide) h3 h13,local3,local13,local17,local37]
  simp only [angularMass,bitMass,mul_assoc]

private lemma mask_period : periodic maskPeriod angularMask := by
  intro z w h1 h2
  have he := (mask_data (angularMask w)).1 z w h1 h2
  simpa [maskWeight] using he

/-- Reduction modulo the common period preserves the actual angular mask. -/
theorem disk_mask_period (z : GInt) :
    angularMask (z.1 % diskPeriod,z.2 % diskPeriod) = angularMask z := by
  apply mask_period
  · exact Int.ModEq.of_dvd (by decide : (maskPeriod:ℤ) ∣ (diskPeriod:ℤ))
      (show z.1 % (diskPeriod:ℤ) ≡ z.1 [ZMOD diskPeriod] from Int.emod_emod _ _)
  · exact Int.ModEq.of_dvd (by decide : (maskPeriod:ℤ) ∣ (diskPeriod:ℤ))
      (show z.2 % (diskPeriod:ℤ) ≡ z.2 [ZMOD diskPeriod] from Int.emod_emod _ _)

private lemma cast_residueSum (n : ℕ) (g : GInt → ℕ) :
    residueSum n (fun z => (g z : ℝ)) = ((residueSum n g : ℕ) : ℝ) := by
  simp only [residueSum, Nat.cast_sum]

private lemma mask_sum (f : Fin 128 → ℝ) :
    residueSum maskPeriod (fun z => f (angularMask z)) =
      ∑ m : Fin 128, (angularMass m : ℝ) * f m := by
  have he (z : GInt) : f (angularMask z) = ∑ m, (maskWeight m z : ℝ) * f m := by
    simp [maskWeight]
  unfold residueSum
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_mul, ← (mask_data m).2, ← cast_residueSum]
  rfl

/-- Zero denotes the rejected parity classes. The other three values
distinguish P, Q and a multiple of five, respectively. -/
private def category (z : GInt) : ℕ :=
  if z.1 % 2 = 1 ∧ z.2 % 2 = 0 then
    if (z.1 - 2*z.2) % 5 ≠ 0 then 1 else if z.2 % 5 ≠ 0 then 2 else 3
  else 0

private def weight10 (k : ℕ) (z : GInt) : ℕ := if category z = k then 1 else 0

private lemma period10 (k : ℕ) : periodic 10 (fun z => (weight10 k z : ℝ)) := by
  intro z w hx hy
  norm_num [Int.ModEq] at hx hy
  have h1 : z.1%2 = w.1%2 := by omega
  have h2 : z.2%2 = w.2%2 := by omega
  have h3 : (z.1 - 2*z.2)%5 = (w.1 - 2*w.2)%5 := by omega
  have h4 : z.2%5 = w.2%5 := by omega
  simp only [weight10,category,h1,h2,h3,h4]
  rfl

private lemma counts10 :
    residueSum 10 (weight10 1) = 20 ∧ residueSum 10 (weight10 2) = 4 ∧
    residueSum 10 (weight10 3) = 1 := by decide +kernel

private lemma combine10 (k : ℕ) {g : GInt → ℝ} (hg : periodic maskPeriod g) :
    residueSum diskPeriod (fun z => (weight10 k z : ℝ) * g z) =
      ((residueSum 10 (weight10 k) : ℕ) : ℝ) * residueSum maskPeriod g := by
  rw [← cast_residueSum]
  rw [show diskPeriod = 10 * maskPeriod by decide]
  exact residue_mul (d := 10) (e := maskPeriod) (f := fun z => (weight10 k z : ℝ))
    (g := g) (by decide) (period10 k) hg

private lemma const_sum (P : ℝ) :
    residueSum maskPeriod (fun _ => P) = 601769961 * P := by
  simp only [residueSum, sum_const, card_univ, PairMod, Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num [maskPeriod]

private lemma main_sum (P Q : ℝ) (f : Fin 128 → ℝ) :
    residueSum diskPeriod (fun z =>
      (weight10 1 z : ℝ)*P + (weight10 2 z : ℝ)*Q + (weight10 3 z : ℝ)*f (angularMask z)) =
    (diskPeriod:ℝ)^2/100 *
      (20*P + 4*Q + (∑ m : Fin 128, (angularMass m : ℝ)*f m)/601769961) := by
  have hadd (g h : GInt → ℝ) :
      residueSum diskPeriod (fun z => g z + h z) = residueSum diskPeriod g + residueSum diskPeriod h :=
    sum_add_distrib
  have hp : periodic maskPeriod (fun _ => P) := by intro _ _ _ _; rfl
  have hq : periodic maskPeriod (fun _ => Q) := by intro _ _ _ _; rfl
  have hf : periodic maskPeriod (fun z => f (angularMask z)) := by
    intro x y hx hy
    exact congrArg f (mask_period x y hx hy)
  rw [hadd, hadd, combine10 1 hp, combine10 2 hq, combine10 3 hf,
    counts10.1, counts10.2.1, counts10.2.2, const_sum, const_sum, mask_sum]
  norm_num [diskPeriod]
  ring

/-- Exact average over a period, with test values P and Q for the first
two profiles and an arbitrary function on the 128 divisibility masks. -/
theorem disk_crt_average (P Q : ℝ) (f : Fin 128 → ℝ) :
    (∑ a : Fin diskPeriod, ∑ b : Fin diskPeriod,
      if (a.val:ℤ)%2 = 1 ∧ (b.val:ℤ)%2 = 0 then
        (if ((a.val:ℤ)-2*(b.val:ℤ))%5 ≠ 0 then P
          else if (b.val:ℤ)%5 ≠ 0 then Q else f (angularMask (a.val,b.val)))
      else 0) =
    (diskPeriod:ℝ)^2/100 *
      (20*P + 4*Q + (∑ m : Fin 128, (angularMass m : ℝ)*f m)/601769961) := by
  rw [← main_sum P Q f, residueSum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [coord]
  unfold weight10 category
  split_ifs <;> norm_num at *

end Paper20
