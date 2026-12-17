import Mathlib.Tactic

/-!
# Paper 07, Module 1a: Exact Gaussian Arithmetic, SL_2(Z[i]), and 192-State Sczech Tables

Contains the foundational exact types (`GInt`, `SL2Zi`, `Fin 8` arithmetic in `Z[i]/(2+2i)`),
the algebraic Sczech tables on `E_{-4}[2(1+i)]`, and all 24 pure-kernel `decide`-certified
192-state generator relations. Separated so downstream proofs rebuild in seconds.
-/

namespace Paper7

/-! ## 1. Exact Gaussian Integer Arithmetic and Euclidean Division -/

abbrev GInt := ℤ × ℤ

@[inline] def gadd (a b : GInt) : GInt := (a.1 + b.1, a.2 + b.2)
@[inline] def gsub (a b : GInt) : GInt := (a.1 - b.1, a.2 - b.2)
@[inline] def gneg (a : GInt) : GInt := (-a.1, -a.2)
@[inline] def gconj (a : GInt) : GInt := (a.1, -a.2)
@[inline] def gmul (a b : GInt) : GInt := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
@[inline] def gnorm (a : GInt) : ℤ := a.1 * a.1 + a.2 * a.2
@[inline] def gnormNat (a : GInt) : ℕ := (a.1 * a.1 + a.2 * a.2).toNat

lemma gadd_assoc (a b c : GInt) : gadd (gadd a b) c = gadd a (gadd b c) := by
  ext <;> simp [gadd] <;> ring
lemma gadd_comm (a b : GInt) : gadd a b = gadd b a := by ext <;> simp [gadd] <;> ring
lemma gadd_zero (a : GInt) : gadd a (0, 0) = a := by ext <;> simp [gadd]
lemma zero_gadd (a : GInt) : gadd (0, 0) a = a := by ext <;> simp [gadd]
lemma gneg_gneg (a : GInt) : gneg (gneg a) = a := by ext <;> simp [gneg]

lemma gnorm_nonneg (a : GInt) : 0 ≤ gnorm a := by unfold gnorm; nlinarith

lemma gnorm_eq_zero_iff (a : GInt) : gnorm a = 0 ↔ a = (0, 0) := by
  unfold gnorm
  constructor
  · intro h; exact Prod.ext (by nlinarith) (by nlinarith)
  · rintro rfl; norm_num

lemma gnorm_pos_iff (a : GInt) : 0 < gnorm a ↔ a ≠ (0, 0) := by
  constructor
  · intro h heq; subst heq; simp [gnorm] at h
  · intro h
    have h0 := gnorm_nonneg a
    have hne : gnorm a ≠ 0 := fun hz => h ((gnorm_eq_zero_iff a).mp hz)
    omega

lemma gnorm_mul (a b : GInt) : gnorm (gmul a b) = gnorm a * gnorm b := by unfold gnorm gmul; ring
lemma gnorm_conj (a : GInt) : gnorm (gconj a) = gnorm a := by unfold gnorm gconj; ring
lemma gnorm_neg (a : GInt) : gnorm (gneg a) = gnorm a := by unfold gnorm gneg; ring
lemma gnormNat_coe (a : GInt) : (gnormNat a : ℤ) = gnorm a := Int.toNat_of_nonneg (gnorm_nonneg a)

lemma gnormNat_eq_zero_iff (a : GInt) : gnormNat a = 0 ↔ a = (0, 0) := by
  rw [← gnorm_eq_zero_iff, ← gnormNat_coe]; omega
lemma gnormNat_pos_iff (a : GInt) : 0 < gnormNat a ↔ a ≠ (0, 0) := by
  rw [← gnorm_pos_iff, ← gnormNat_coe]; omega
lemma gnormNat_neg (a : GInt) : gnormNat (gneg a) = gnormNat a := by
  unfold gnormNat; change ((-a.1) * (-a.1) + (-a.2) * (-a.2)).toNat = _; congr 1; ring
lemma gnormNat_mul (a b : GInt) : gnormNat (gmul a b) = gnormNat a * gnormNat b := by
  have h : ((gnormNat (gmul a b) : ℤ)) = (gnormNat a : ℤ) * (gnormNat b : ℤ) := by
    rw [gnormNat_coe, gnormNat_coe, gnormNat_coe, gnorm_mul]
  exact_mod_cast h

lemma gmul_assoc (a b c : GInt) : gmul (gmul a b) c = gmul a (gmul b c) := by
  ext <;> simp [gmul] <;> ring
lemma gmul_comm (a b : GInt) : gmul a b = gmul b a := by ext <;> simp [gmul] <;> ring
lemma gmul_one (a : GInt) : gmul a (1, 0) = a := by ext <;> simp [gmul]
lemma one_gmul (a : GInt) : gmul (1, 0) a = a := by ext <;> simp [gmul]
lemma gmul_zero (a : GInt) : gmul a (0, 0) = (0, 0) := by ext <;> simp [gmul]
lemma zero_gmul (a : GInt) : gmul (0, 0) a = (0, 0) := by ext <;> simp [gmul]
lemma gmul_add (a b c : GInt) : gmul a (gadd b c) = gadd (gmul a b) (gmul a c) := by
  ext <;> simp [gmul, gadd] <;> ring
lemma add_gmul (a b c : GInt) : gmul (gadd a b) c = gadd (gmul a c) (gmul b c) := by
  ext <;> simp [gmul, gadd] <;> ring
lemma gmul_sub (a b c : GInt) : gmul a (gsub b c) = gsub (gmul a b) (gmul a c) := by
  ext <;> simp [gmul, gsub] <;> ring
lemma gmul_conj_self (a : GInt) : gmul a (gconj a) = (gnorm a, 0) := by
  ext <;> simp [gmul, gconj, gnorm] <;> ring

def divmodNearest (a b : GInt) : GInt × GInt :=
  let nb := gnorm b
  let num := gmul a (gconj b)
  let qr := (2 * num.1 + nb) / (2 * nb)
  let qi := (2 * num.2 + nb) / (2 * nb)
  let q := (qr, qi)
  (q, gsub a (gmul q b))

lemma divmodNearest_spec (a b : GInt) :
    gadd (gmul (divmodNearest a b).1 b) (divmodNearest a b).2 = a := by
  unfold divmodNearest gadd gsub gmul; ext <;> (dsimp; ring)

lemma divmodNearest_norm_le (a b : GInt) (hb : b ≠ (0, 0)) :
    2 * gnorm (divmodNearest a b).2 ≤ gnorm b := by
  have hnb : 0 < gnorm b := (gnorm_pos_iff b).mpr hb
  unfold divmodNearest; dsimp only
  set nb := gnorm b
  set num := gmul a (gconj b)
  set qr := (2 * num.1 + nb) / (2 * nb)
  set qi := (2 * num.2 + nb) / (2 * nb)
  have h2nb : 0 < 2 * nb := by omega
  have hr1 : 0 ≤ (2 * num.1 + nb) % (2 * nb) ∧ (2 * num.1 + nb) % (2 * nb) < 2 * nb :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h2nb⟩
  have hr2 : 0 ≤ (2 * num.2 + nb) % (2 * nb) ∧ (2 * num.2 + nb) % (2 * nb) < 2 * nb :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h2nb⟩
  have hdiv1 : 2 * nb * qr + (2 * num.1 + nb) % (2 * nb) = 2 * num.1 + nb := by
    have := Int.emod_add_mul_ediv (2 * num.1 + nb) (2 * nb); linarith
  have hdiv2 : 2 * nb * qi + (2 * num.2 + nb) % (2 * nb) = 2 * num.2 + nb := by
    have := Int.emod_add_mul_ediv (2 * num.2 + nb) (2 * nb); linarith
  have hsq1 : 4 * (num.1 - qr * nb) ^ 2 ≤ nb ^ 2 := by nlinarith
  have hsq2 : 4 * (num.2 - qi * nb) ^ 2 ≤ nb ^ 2 := by nlinarith
  have hmul : gnorm (gsub a (gmul (qr, qi) b)) * nb =
      (num.1 - qr * nb) ^ 2 + (num.2 - qi * nb) ^ 2 := by
    unfold num nb gnorm gsub gmul gconj; ring
  nlinarith

lemma divmodNearest_normNat_lt (a b : GInt) (hb : b ≠ (0, 0)) :
    gnormNat (divmodNearest a b).2 < gnormNat b := by
  have hle := divmodNearest_norm_le a b hb
  have hpos := (gnorm_pos_iff b).mpr hb
  rw [← gnormNat_coe (divmodNearest a b).2, ← gnormNat_coe b] at hle
  rw [← gnormNat_coe b] at hpos
  omega

lemma divmodNearest_add_mul (a b k : GInt) (hb : b ≠ (0, 0)) :
    divmodNearest (gadd a (gmul k b)) b = (gadd (divmodNearest a b).1 k, (divmodNearest a b).2) := by
  have hnb : 0 < gnorm b := (gnorm_pos_iff b).mpr hb
  have h2nb : (2 * gnorm b) ≠ 0 := by omega
  unfold divmodNearest
  have hnum : gmul (gadd a (gmul k b)) (gconj b) =
      ((gmul a (gconj b)).1 + k.1 * gnorm b, (gmul a (gconj b)).2 + k.2 * gnorm b) := by
    ext <;> simp [gmul, gadd, gconj, gnorm] <;> ring
  rw [hnum]
  have h1 : (2 * ((gmul a (gconj b)).1 + k.1 * gnorm b) + gnorm b) / (2 * gnorm b) =
      (2 * (gmul a (gconj b)).1 + gnorm b) / (2 * gnorm b) + k.1 := by
    have heq : 2 * ((gmul a (gconj b)).1 + k.1 * gnorm b) + gnorm b =
        (2 * (gmul a (gconj b)).1 + gnorm b) + k.1 * (2 * gnorm b) := by ring
    rw [heq, Int.add_mul_ediv_right _ _ h2nb]
  have h2 : (2 * ((gmul a (gconj b)).2 + k.2 * gnorm b) + gnorm b) / (2 * gnorm b) =
      (2 * (gmul a (gconj b)).2 + gnorm b) / (2 * gnorm b) + k.2 := by
    have heq : 2 * ((gmul a (gconj b)).2 + k.2 * gnorm b) + gnorm b =
        (2 * (gmul a (gconj b)).2 + gnorm b) + k.2 * (2 * gnorm b) := by ring
    rw [heq, Int.add_mul_ediv_right _ _ h2nb]
  simp only [h1, h2]
  ext <;> simp [gadd, gsub, gmul] <;> ring

@[inline] def idx8 (z : GInt) : Fin 8 :=
  let u0 := (z.1 % 4).toNat
  let v0 := (z.2 % 4).toNat
  let u := if v0 ≥ 2 then (u0 + 2) % 4 else u0
  let v := if v0 ≥ 2 then v0 - 2 else v0
  ⟨(4 * v + u) % 8, Nat.mod_lt _ (by decide)⟩

def IsPrimary (z : GInt) : Prop := idx8 z = 1

instance (z : GInt) : Decidable (IsPrimary z) := inferInstanceAs (Decidable (idx8 z = 1))

/-! ## 2. Exact SL_2(Z[i]) Matrices and Generator Words -/

structure SL2Zi where
  a : GInt
  b : GInt
  c : GInt
  d : GInt
  det_eq : gsub (gmul a d) (gmul b c) = (1, 0)
  deriving DecidableEq

namespace SL2Zi

@[ext] lemma ext {M N : SL2Zi} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) :
    M = N := by
  cases M; cases N; simp only at ha hb hc hd; subst ha hb hc hd; rfl

def one : SL2Zi := ⟨(1, 0), (0, 0), (0, 0), (1, 0), by decide⟩
def S : SL2Zi := ⟨(0, 0), (-1, 0), (1, 0), (0, 0), by decide⟩
def T (q : GInt) : SL2Zi :=
  ⟨(1, 0), q, (0, 0), (1, 0), by ext <;> simp [gsub, gmul]⟩

def Dm1 : SL2Zi := ⟨(-1, 0), (0, 0), (0, 0), (-1, 0), by decide⟩
def Di : SL2Zi := ⟨(0, 1), (0, 0), (0, 0), (0, -1), by decide⟩
def Dmi : SL2Zi := ⟨(0, -1), (0, 0), (0, 0), (0, 1), by decide⟩

def mul (M N : SL2Zi) : SL2Zi :=
  ⟨gadd (gmul M.a N.a) (gmul M.b N.c),
   gadd (gmul M.a N.b) (gmul M.b N.d),
   gadd (gmul M.c N.a) (gmul M.d N.c),
   gadd (gmul M.c N.b) (gmul M.d N.d),
   by
     have hM1 : M.a.1 * M.d.1 - M.a.2 * M.d.2 - (M.b.1 * M.c.1 - M.b.2 * M.c.2) = 1 :=
       congrArg Prod.fst M.det_eq
     have hM2 : M.a.1 * M.d.2 + M.a.2 * M.d.1 - (M.b.1 * M.c.2 + M.b.2 * M.c.1) = 0 :=
       congrArg Prod.snd M.det_eq
     have hN1 : N.a.1 * N.d.1 - N.a.2 * N.d.2 - (N.b.1 * N.c.1 - N.b.2 * N.c.2) = 1 :=
       congrArg Prod.fst N.det_eq
     have hN2 : N.a.1 * N.d.2 + N.a.2 * N.d.1 - (N.b.1 * N.c.2 + N.b.2 * N.c.1) = 0 :=
       congrArg Prod.snd N.det_eq
     ext <;> simp only [gsub, gmul, gadd]
     · linear_combination (N.a.1 * N.d.1 - N.a.2 * N.d.2 - (N.b.1 * N.c.1 - N.b.2 * N.c.2)) * hM1 -
         (N.a.1 * N.d.2 + N.a.2 * N.d.1 - (N.b.1 * N.c.2 + N.b.2 * N.c.1)) * hM2 + hN1
     · linear_combination (N.a.1 * N.d.2 + N.a.2 * N.d.1 - (N.b.1 * N.c.2 + N.b.2 * N.c.1)) * hM1 +
         (N.a.1 * N.d.1 - N.a.2 * N.d.2 - (N.b.1 * N.c.1 - N.b.2 * N.c.2)) * hM2 + hN2⟩

def inv (M : SL2Zi) : SL2Zi :=
  ⟨M.d, gneg M.b, gneg M.c, M.a, by
    have hM1 : M.a.1 * M.d.1 - M.a.2 * M.d.2 - (M.b.1 * M.c.1 - M.b.2 * M.c.2) = 1 :=
      congrArg Prod.fst M.det_eq
    have hM2 : M.a.1 * M.d.2 + M.a.2 * M.d.1 - (M.b.1 * M.c.2 + M.b.2 * M.c.1) = 0 :=
      congrArg Prod.snd M.det_eq
    ext <;> simp only [gsub, gmul, gneg] <;> linarith⟩

instance : Mul SL2Zi := ⟨SL2Zi.mul⟩
instance : One SL2Zi := ⟨SL2Zi.one⟩

lemma mul_def (A B : SL2Zi) : A * B = SL2Zi.mul A B := rfl
lemma one_def : (1 : SL2Zi) = SL2Zi.one := rfl

lemma mul_assoc' (A B C : SL2Zi) : A * B * C = A * (B * C) := by
  ext <;> (simp only [mul_def, SL2Zi.mul, gadd, gmul]; ring)

lemma one_mul' (A : SL2Zi) : (1 : SL2Zi) * A = A := by
  ext <;> (simp only [mul_def, one_def, SL2Zi.one, SL2Zi.mul, gadd, gmul]; ring)

lemma mul_one' (A : SL2Zi) : A * (1 : SL2Zi) = A := by
  ext <;> (simp only [mul_def, one_def, SL2Zi.one, SL2Zi.mul, gadd, gmul]; ring)

lemma T_zero : T (0, 0) = 1 := by ext <;> rfl

lemma T_mul (q1 q2 : GInt) : T q1 * T q2 = T (gadd q1 q2) := by
  ext <;> (simp only [mul_def, SL2Zi.mul, SL2Zi.T, gadd, gmul]; ring)

lemma mul_inv_self (M : SL2Zi) : M * M.inv = 1 := by
  have hM1 : M.a.1 * M.d.1 - M.a.2 * M.d.2 - (M.b.1 * M.c.1 - M.b.2 * M.c.2) = 1 :=
    congrArg Prod.fst M.det_eq
  have hM2 : M.a.1 * M.d.2 + M.a.2 * M.d.1 - (M.b.1 * M.c.2 + M.b.2 * M.c.1) = 0 :=
    congrArg Prod.snd M.det_eq
  ext <;> (simp only [mul_def, one_def, SL2Zi.one, SL2Zi.mul, SL2Zi.inv, gadd, gmul, gneg]; linarith)

lemma inv_mul_self (M : SL2Zi) : M.inv * M = 1 := by
  have hM1 : M.a.1 * M.d.1 - M.a.2 * M.d.2 - (M.b.1 * M.c.1 - M.b.2 * M.c.2) = 1 :=
    congrArg Prod.fst M.det_eq
  have hM2 : M.a.1 * M.d.2 + M.a.2 * M.d.1 - (M.b.1 * M.c.2 + M.b.2 * M.c.1) = 0 :=
    congrArg Prod.snd M.det_eq
  ext <;> (simp only [mul_def, one_def, SL2Zi.one, SL2Zi.mul, SL2Zi.inv, gadd, gmul, gneg]; linarith)

inductive Gen where
  | S : Gen
  | T : GInt → Gen
  deriving DecidableEq, Repr

def genMat : Gen → SL2Zi
  | Gen.S => SL2Zi.S
  | Gen.T q => SL2Zi.T q

def wordMat : List Gen → SL2Zi
  | [] => 1
  | g :: gs => genMat g * wordMat gs

lemma wordMat_append (w1 w2 : List Gen) : wordMat (w1 ++ w2) = wordMat w1 * wordMat w2 := by
  induction w1 with
  | nil => simp [wordMat, one_mul']
  | cons g gs ih => simp [wordMat, ih, mul_assoc']

end SL2Zi

/-! ## 3. Fast Pure-`Fin 8` Ring Ops & Exact Sczech Tables on E_{-4}[2(1+i)] -/

@[inline] def neg8 : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩ | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨4, by decide⟩ | ⟨7, _⟩ => ⟨7, by decide⟩

@[inline] def idx8Mod4 (u0 v0 : Fin 4) : Fin 8 :=
  let u := if v0.1 ≥ 2 then (u0.1 + 2) % 4 else u0.1
  let v := if v0.1 ≥ 2 then v0.1 - 2 else v0.1
  ⟨(4 * v + u) % 8, Nat.mod_lt _ (by decide)⟩

@[inline] def add8 (x y : Fin 8) : Fin 8 :=
  let ux := x.1 % 4; let vx := x.1 / 4
  let uy := y.1 % 4; let vy := y.1 / 4
  idx8Mod4 ⟨(ux + uy) % 4, Nat.mod_lt _ (by decide)⟩ ⟨(vx + vy) % 4, Nat.mod_lt _ (by decide)⟩

@[inline] def mul8 (x y : Fin 8) : Fin 8 :=
  let ux := x.1 % 4; let vx := x.1 / 4
  let uy := y.1 % 4; let vy := y.1 / 4
  idx8Mod4 ⟨(ux * uy + 4 - (vx * vy) % 4) % 4, Nat.mod_lt _ (by decide)⟩
           ⟨(ux * vy + vx * uy) % 4, Nat.mod_lt _ (by decide)⟩

def wp4Tab : Fin 8 → GInt
  | ⟨0, _⟩ => (0, 0)  | ⟨1, _⟩ => (0, 4)  | ⟨2, _⟩ => (0, 0)  | ⟨3, _⟩ => (0, 4)
  | ⟨4, _⟩ => (0, -4) | ⟨5, _⟩ => (4, 0)  | ⟨6, _⟩ => (0, -4) | ⟨7, _⟩ => (-4, 0)

def z2Tab : Fin 8 → GInt
  | ⟨0, _⟩ => (0, 0)  | ⟨1, _⟩ => (1, 1)  | ⟨2, _⟩ => (0, 0)  | ⟨3, _⟩ => (-1, -1)
  | ⟨4, _⟩ => (1, -1) | ⟨5, _⟩ => (0, 0)  | ⟨6, _⟩ => (-1, 1) | ⟨7, _⟩ => (0, 0)

def f24Tab : Fin 8 → GInt
  | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, -1) | ⟨2, _⟩ => (0, 0) | ⟨3, _⟩ => (0, -1)
  | ⟨4, _⟩ => (0, 1) | ⟨5, _⟩ => (-2, 0) | ⟨6, _⟩ => (0, 1) | ⟨7, _⟩ => (2, 0)

def facDiv4 : Fin 3 → GInt
  | ⟨0, _⟩ => (2, 0) | ⟨1, _⟩ => (-1, -1) | ⟨2, _⟩ => (-1, 1)

@[inline] def F2Tab (j : Fin 3) (e : Fin 8) : GInt := gmul (facDiv4 j) (f24Tab e)
@[inline] def WPTab (j : Fin 3) (e : Fin 8) : GInt := gmul (facDiv4 j) (wp4Tab e)
@[inline] def ZZTab (j : Fin 3) (eu ev : Fin 8) : GInt :=
  gmul (facDiv4 j) (gmul (z2Tab eu) (z2Tab ev))

def stepAct (g : SL2Zi.Gen) (uv : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  match g with
  | .S => (uv.2, neg8 uv.1)
  | .T q => (uv.1, add8 (mul8 (idx8 q) uv.1) uv.2)

def stepVal (g : SL2Zi.Gen) (j : Fin 3) (uv : Fin 8 × Fin 8) : GInt :=
  match g with
  | .S => ZZTab j uv.1 uv.2
  | .T q =>
    if uv.1 ≠ 0 then
      let f := F2Tab j uv.1
      (-(q.1 * f.1 + q.2 * f.2), -(q.1 * f.2 - q.2 * f.1))
    else if uv.2 ≠ 0 then
      let w := WPTab j uv.2
      (-(q.1 * w.1 - q.2 * w.2), -(q.1 * w.2 + q.2 * w.1))
    else
      (0, 0)

def wordAct : List SL2Zi.Gen → Fin 8 × Fin 8 → Fin 8 × Fin 8
  | [], uv => uv
  | g :: gs, uv => wordAct gs (stepAct g uv)

def matAct (M : SL2Zi) (uv : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  (add8 (mul8 (idx8 M.a) uv.1) (mul8 (idx8 M.c) uv.2),
   add8 (mul8 (idx8 M.b) uv.1) (mul8 (idx8 M.d) uv.2))

def evalScalar : List SL2Zi.Gen → Fin 3 → Fin 8 × Fin 8 → GInt
  | [], _, _ => (0, 0)
  | g :: gs, j, uv => gadd (stepVal g j uv) (evalScalar gs j (stepAct g uv))

lemma wordAct_append (w1 w2 : List SL2Zi.Gen) (uv : Fin 8 × Fin 8) :
    wordAct (w1 ++ w2) uv = wordAct w2 (wordAct w1 uv) := by
  induction w1 generalizing uv with
  | nil => rfl
  | cons g gs ih => simp [wordAct, ih]

lemma evalScalar_append (w1 w2 : List SL2Zi.Gen) (j : Fin 3) (uv : Fin 8 × Fin 8) :
    evalScalar (w1 ++ w2) j uv =
      gadd (evalScalar w1 j uv) (evalScalar w2 j (wordAct w1 uv)) := by
  induction w1 generalizing uv with
  | nil => simp [evalScalar, wordAct, gadd]
  | cons g gs ih =>
    simp only [List.cons_append, evalScalar, wordAct, ih]
    ext <;> simp [gadd] <;> ring

@[inline] def mod4Fin (x : ℤ) : Fin 4 :=
  ⟨(x % 4).toNat, by
    have h1 : 0 ≤ x % 4 := Int.emod_nonneg x (by decide)
    have h2 : x % 4 < 4 := Int.emod_lt_of_pos x (by decide)
    omega⟩

lemma idx8_eq_mod4 (z : GInt) : idx8 z = idx8Mod4 (mod4Fin z.1) (mod4Fin z.2) := rfl

lemma mod4Fin_add (x y : ℤ) :
    mod4Fin (x + y) = ⟨((mod4Fin x).1 + (mod4Fin y).1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  unfold mod4Fin; ext; simp only
  have h1 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  have h3 := Int.emod_nonneg y (by decide : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 4)
  rw [Int.add_emod]; omega

lemma mod4Fin_sub (x y : ℤ) :
    mod4Fin (x - y) = ⟨((mod4Fin x).1 + 4 - (mod4Fin y).1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  unfold mod4Fin; ext; simp only
  have h1 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  have h3 := Int.emod_nonneg y (by decide : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 4)
  rw [Int.sub_emod]; omega

lemma mod4Fin_neg (x : ℤ) :
    mod4Fin (-x) = ⟨(4 - (mod4Fin x).1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  simpa [mod4Fin] using mod4Fin_sub 0 x

lemma mod4Fin_mul (x y : ℤ) :
    mod4Fin (x * y) = ⟨((mod4Fin x).1 * (mod4Fin y).1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  unfold mod4Fin; ext; simp only
  have h1 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  have h3 := Int.emod_nonneg y (by decide : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 4)
  rw [Int.mul_emod]
  have hx : ((x % 4).toNat : ℤ) = x % 4 := Int.toNat_of_nonneg h1
  have hy : ((y % 4).toNat : ℤ) = y % 4 := Int.toNat_of_nonneg h3
  have hxy : (((x % 4).toNat * (y % 4).toNat : ℕ) : ℤ) = (x % 4) * (y % 4) := by
    push_cast; rw [hx, hy]
  rw [← hxy]; omega

private lemma idx8Mod4_add (u1 v1 u2 v2 : Fin 4) :
    idx8Mod4 ⟨(u1.1 + u2.1) % 4, Nat.mod_lt _ (by decide)⟩
             ⟨(v1.1 + v2.1) % 4, Nat.mod_lt _ (by decide)⟩ =
      add8 (idx8Mod4 u1 v1) (idx8Mod4 u2 v2) := by revert u1 v1 u2 v2; decide

private lemma idx8Mod4_neg (u1 v1 : Fin 4) :
    idx8Mod4 ⟨(4 - u1.1) % 4, Nat.mod_lt _ (by decide)⟩
             ⟨(4 - v1.1) % 4, Nat.mod_lt _ (by decide)⟩ =
      neg8 (idx8Mod4 u1 v1) := by revert u1 v1; decide

private lemma idx8Mod4_mul (u1 v1 u2 v2 : Fin 4) :
    idx8Mod4 ⟨((u1.1 * u2.1) % 4 + 4 - (v1.1 * v2.1) % 4) % 4, Nat.mod_lt _ (by decide)⟩
             ⟨((u1.1 * v2.1) % 4 + (v1.1 * u2.1) % 4) % 4, Nat.mod_lt _ (by decide)⟩ =
      mul8 (idx8Mod4 u1 v1) (idx8Mod4 u2 v2) := by revert u1 v1 u2 v2; decide

lemma idx8_gadd (x y : GInt) : idx8 (gadd x y) = add8 (idx8 x) (idx8 y) := by
  rw [idx8_eq_mod4, idx8_eq_mod4, idx8_eq_mod4]; simp only [gadd, mod4Fin_add]; exact idx8Mod4_add _ _ _ _

lemma idx8_gneg (x : GInt) : idx8 (gneg x) = neg8 (idx8 x) := by
  rw [idx8_eq_mod4, idx8_eq_mod4]; simp only [gneg, mod4Fin_neg]; exact idx8Mod4_neg _ _

lemma idx8_gmul (x y : GInt) : idx8 (gmul x y) = mul8 (idx8 x) (idx8 y) := by
  rw [idx8_eq_mod4, idx8_eq_mod4, idx8_eq_mod4]
  simp only [gmul, mod4Fin_sub, mod4Fin_add, mod4Fin_mul]; exact idx8Mod4_mul _ _ _ _

lemma idx8_gsub (x y : GInt) : idx8 (gsub x y) = add8 (idx8 x) (neg8 (idx8 y)) := by
  have h : gsub x y = gadd x (gneg y) := by ext <;> (simp [gsub, gadd, gneg]; ring)
  rw [h, idx8_gadd, idx8_gneg]

private lemma fin8_add_assoc (a b c : Fin 8) : add8 (add8 a b) c = add8 a (add8 b c) := by
  revert a b c; decide
private lemma fin8_add_comm (a b : Fin 8) : add8 a b = add8 b a := by revert a b; decide
private lemma fin8_mul_add (a b c : Fin 8) : mul8 a (add8 b c) = add8 (mul8 a b) (mul8 a c) := by
  revert a b c; decide
private lemma fin8_add_mul (a b c : Fin 8) : mul8 (add8 a b) c = add8 (mul8 a c) (mul8 b c) := by
  revert a b c; decide
private lemma fin8_mul_assoc (a b c : Fin 8) : mul8 (mul8 a b) c = mul8 a (mul8 b c) := by
  revert a b c; decide
private lemma fin8_mul_left_comm (a b c : Fin 8) : mul8 a (mul8 b c) = mul8 b (mul8 a c) := by
  revert a b c; decide

lemma matAct_mul (M N : SL2Zi) (uv : Fin 8 × Fin 8) :
    matAct (M * N) uv = matAct N (matAct M uv) := by
  unfold matAct
  simp only [SL2Zi.mul_def, SL2Zi.mul, idx8_gadd, idx8_gmul]
  generalize idx8 M.a = ma; generalize idx8 M.b = mb; generalize idx8 M.c = mc; generalize idx8 M.d = md
  generalize idx8 N.a = na; generalize idx8 N.b = nb; generalize idx8 N.c = nc; generalize idx8 N.d = nd
  cases uv with | mk u v =>
  ext1
  · simp only [fin8_add_mul, fin8_mul_add, fin8_mul_assoc]
    rw [fin8_mul_left_comm na ma u, fin8_mul_left_comm nc mb u,
        fin8_mul_left_comm na mc v, fin8_mul_left_comm nc md v]
    simp only [fin8_add_assoc]
    congr 1; rw [← fin8_add_assoc, fin8_add_comm (mul8 mb (mul8 nc u)), fin8_add_assoc]
  · simp only [fin8_add_mul, fin8_mul_add, fin8_mul_assoc]
    rw [fin8_mul_left_comm nb ma u, fin8_mul_left_comm nd mb u,
        fin8_mul_left_comm nb mc v, fin8_mul_left_comm nd md v]
    simp only [fin8_add_assoc]
    congr 1; rw [← fin8_add_assoc, fin8_add_comm (mul8 mb (mul8 nd u)), fin8_add_assoc]

lemma matAct_one (uv : Fin 8 × Fin 8) : matAct 1 uv = uv := by
  unfold matAct; cases uv with | mk u v =>
  change (add8 (mul8 1 u) (mul8 0 v), add8 (mul8 0 u) (mul8 1 v)) = (u, v)
  revert u v; decide

lemma stepAct_eq_matAct (g : SL2Zi.Gen) (uv : Fin 8 × Fin 8) :
    stepAct g uv = matAct (SL2Zi.genMat g) uv := by
  cases g with
  | S =>
    unfold stepAct matAct SL2Zi.genMat SL2Zi.S; cases uv with | mk u v =>
    change (v, neg8 u) = (add8 (mul8 0 u) (mul8 1 v), add8 (mul8 3 u) (mul8 0 v))
    revert u v; decide
  | T q =>
    unfold stepAct matAct SL2Zi.genMat SL2Zi.T; cases uv with | mk u v =>
    change (u, add8 (mul8 (idx8 q) u) v) =
      (add8 (mul8 1 u) (mul8 0 v), add8 (mul8 (idx8 q) u) (mul8 1 v))
    generalize idx8 q = iq; revert iq u v; decide

lemma wordAct_eq_matAct (w : List SL2Zi.Gen) (uv : Fin 8 × Fin 8) :
    wordAct w uv = matAct (SL2Zi.wordMat w) uv := by
  induction w generalizing uv with
  | nil => simp [wordAct, SL2Zi.wordMat, matAct_one]
  | cons g gs ih => simp only [wordAct, SL2Zi.wordMat, ih, stepAct_eq_matAct, matAct_mul]

/-! ## 4. Exact Word Equivalence & Kernel-Verified 192-State Generator Relations -/

def WordEquiv (w1 w2 : List SL2Zi.Gen) : Prop :=
  (∀ uv, wordAct w1 uv = wordAct w2 uv) ∧
  (∀ j uv, evalScalar w1 j uv = evalScalar w2 j uv)

lemma WordEquiv.refl (w : List SL2Zi.Gen) : WordEquiv w w := ⟨fun _ => rfl, fun _ _ => rfl⟩
lemma WordEquiv.symm {w1 w2 : List SL2Zi.Gen} (h : WordEquiv w1 w2) : WordEquiv w2 w1 :=
  ⟨fun uv => (h.1 uv).symm, fun j uv => (h.2 j uv).symm⟩
lemma WordEquiv.trans {w1 w2 w3 : List SL2Zi.Gen} (h1 : WordEquiv w1 w2) (h2 : WordEquiv w2 w3) :
    WordEquiv w1 w3 :=
  ⟨fun uv => (h1.1 uv).trans (h2.1 uv), fun j uv => (h1.2 j uv).trans (h2.2 j uv)⟩
lemma WordEquiv.append {a1 a2 b1 b2 : List SL2Zi.Gen}
    (ha : WordEquiv a1 a2) (hb : WordEquiv b1 b2) : WordEquiv (a1 ++ b1) (a2 ++ b2) :=
  ⟨fun uv => by simp only [wordAct_append, ha.1 uv, hb.1],
   fun j uv => by simp only [evalScalar_append, ha.1 uv, ha.2 j uv, hb.2]⟩

lemma wordEquiv_T_add (q1 q2 : GInt) : WordEquiv [.T q1, .T q2] [.T (gadd q1 q2)] := by
  constructor
  · intro uv; simp only [wordAct, stepAct, idx8_gadd]
    generalize idx8 q1 = i1; generalize idx8 q2 = i2
    cases uv with | mk u v => revert i1 i2 u v; decide
  · intro j uv; cases uv with | mk u v =>
    simp only [evalScalar, stepVal, stepAct, gadd_zero]
    by_cases hu : u = 0
    · subst hu
      have h0 : add8 (mul8 (idx8 q1) 0) v = v := by
        generalize idx8 q1 = iq; revert iq v; decide
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, h0]
      by_cases hv : v = 0
      · subst hv; simp [gadd]
      · simp only [hv, not_false_eq_true, ↓reduceIte]; ext <;> simp [gadd] <;> ring
    · simp only [ne_eq, hu, not_false_eq_true, ↓reduceIte]; ext <;> simp [gadd] <;> ring

lemma wordEquiv_T_zero : WordEquiv [.T (0, 0)] [] := by
  constructor
  · intro uv; cases uv with | mk u v =>
    change (u, add8 (mul8 0 u) v) = (u, v); revert u v; decide
  · intro j uv; simp [evalScalar, stepVal, gadd]

def wordDm1 : List SL2Zi.Gen := [.S, .S]
def wordDi  : List SL2Zi.Gen := [.T (0, -1), .S, .T (0, 1), .S, .T (0, -1), .S]
def wordDmi : List SL2Zi.Gen := [.T (0, 1), .S, .T (0, -1), .S, .T (0, 1), .S]

def unitWord (a : GInt) : List SL2Zi.Gen :=
  if a = (1, 0) then []
  else if a = (-1, 0) then wordDm1
  else if a = (0, 1) then wordDi
  else wordDmi

lemma wordMat_wordDm1 : SL2Zi.wordMat wordDm1 = SL2Zi.Dm1 := by decide
lemma wordMat_wordDi  : SL2Zi.wordMat wordDi  = SL2Zi.Di  := by decide
lemma wordMat_wordDmi : SL2Zi.wordMat wordDmi = SL2Zi.Dmi := by decide

def checkWordEquiv (w1 w2 : List SL2Zi.Gen) : Bool :=
  (List.finRange 8).all fun u =>
    (List.finRange 8).all fun v =>
      (wordAct w1 (u, v) == wordAct w2 (u, v)) &&
      (List.finRange 3).all fun j =>
        (evalScalar w1 j (u, v) == evalScalar w2 j (u, v))

lemma wordEquiv_of_check {w1 w2 : List SL2Zi.Gen} (h : checkWordEquiv w1 w2 = true) :
    WordEquiv w1 w2 := by
  unfold checkWordEquiv at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fun ⟨u, v⟩ => (h u v).1, fun j ⟨u, v⟩ => (h u v).2 j⟩

/-- All 24 core generator relations verified across all 192 states by pure kernel `decide`. -/
lemma rel_S4 : WordEquiv [.S, .S, .S, .S] [] := wordEquiv_of_check (by decide)
lemma rel_ST1S : WordEquiv [.S, .T (1, 0), .S] [.T (-1, 0), .S, .T (-1, 0)] := wordEquiv_of_check (by decide)
lemma rel_STm1S : WordEquiv [.S, .T (-1, 0), .S] (wordDm1 ++ [.T (1, 0), .S, .T (1, 0)]) := wordEquiv_of_check (by decide)
lemma rel_STmiS : WordEquiv [.S, .T (0, -1), .S] (wordDi ++ [.T (0, 1), .S, .T (0, -1)]) := wordEquiv_of_check (by decide)
lemma rel_STiS : WordEquiv [.S, .T (0, 1), .S] (wordDmi ++ [.T (0, -1), .S, .T (0, 1)]) := wordEquiv_of_check (by decide)
lemma rel_Dm1_S : WordEquiv (wordDm1 ++ [.S]) ([.S] ++ wordDm1) := wordEquiv_of_check (by decide)
lemma rel_Di_S : WordEquiv (wordDi ++ [.S]) ([.S] ++ wordDmi) := wordEquiv_of_check (by decide)
lemma rel_Dmi_S : WordEquiv (wordDmi ++ [.S]) ([.S] ++ wordDi) := wordEquiv_of_check (by decide)
lemma rel_Di_Dmi : WordEquiv (wordDi ++ wordDmi) [] := wordEquiv_of_check (by decide)
lemma rel_Dmi_Di : WordEquiv (wordDmi ++ wordDi) [] := wordEquiv_of_check (by decide)
lemma rel_Di_Di : WordEquiv (wordDi ++ wordDi) wordDm1 := wordEquiv_of_check (by decide)
lemma rel_Dmi_Dmi : WordEquiv (wordDmi ++ wordDmi) wordDm1 := wordEquiv_of_check (by decide)
lemma rel_STm1iS : WordEquiv [.S, .T (-1, 1), .S] ([.T (1, 1), .S, .T (1, -1), .S] ++ wordDm1 ++ [.T (1, 1)]) :=
  wordEquiv_of_check (by decide)

lemma rel_Dm1_Di : WordEquiv (wordDm1 ++ wordDi) wordDmi := by
  have s1 := rel_Dmi_Dmi.symm.append (WordEquiv.refl wordDi)
  have s2 : WordEquiv ((wordDmi ++ wordDmi) ++ wordDi) (wordDmi ++ (wordDmi ++ wordDi)) := by
    simp; exact WordEquiv.refl _
  have s3 := (WordEquiv.refl wordDmi).append rel_Dmi_Di
  have s4 : WordEquiv (wordDmi ++ []) wordDmi := by simp; exact WordEquiv.refl _
  exact s1.trans (s2.trans (s3.trans s4))

lemma rel_Dm1_Dmi : WordEquiv (wordDm1 ++ wordDmi) wordDi := by
  have s1 := rel_Di_Di.symm.append (WordEquiv.refl wordDmi)
  have s2 : WordEquiv ((wordDi ++ wordDi) ++ wordDmi) (wordDi ++ (wordDi ++ wordDmi)) := by
    simp; exact WordEquiv.refl _
  have s3 := (WordEquiv.refl wordDi).append rel_Di_Dmi
  have s4 : WordEquiv (wordDi ++ []) wordDi := by simp; exact WordEquiv.refl _
  exact s1.trans (s2.trans (s3.trans s4))

private lemma rel_Dm1_T1 : WordEquiv (wordDm1 ++ [.T (1, 0)]) ([.T (1, 0)] ++ wordDm1) := wordEquiv_of_check (by decide)
private lemma rel_Dm1_Tm1 : WordEquiv (wordDm1 ++ [.T (-1, 0)]) ([.T (-1, 0)] ++ wordDm1) := wordEquiv_of_check (by decide)
private lemma rel_Dm1_Ti : WordEquiv (wordDm1 ++ [.T (0, 1)]) ([.T (0, 1)] ++ wordDm1) := wordEquiv_of_check (by decide)
private lemma rel_Dm1_Tmi : WordEquiv (wordDm1 ++ [.T (0, -1)]) ([.T (0, -1)] ++ wordDm1) := wordEquiv_of_check (by decide)

private lemma rel_Di_T1 : WordEquiv (wordDi ++ [.T (1, 0)]) ([.T (-1, 0)] ++ wordDi) := wordEquiv_of_check (by decide)
private lemma rel_Di_Tm1 : WordEquiv (wordDi ++ [.T (-1, 0)]) ([.T (1, 0)] ++ wordDi) := wordEquiv_of_check (by decide)
private lemma rel_Di_Ti : WordEquiv (wordDi ++ [.T (0, 1)]) ([.T (0, -1)] ++ wordDi) := wordEquiv_of_check (by decide)
private lemma rel_Di_Tmi : WordEquiv (wordDi ++ [.T (0, -1)]) ([.T (0, 1)] ++ wordDi) := wordEquiv_of_check (by decide)

private lemma rel_Dmi_T1 : WordEquiv (wordDmi ++ [.T (1, 0)]) ([.T (-1, 0)] ++ wordDmi) := wordEquiv_of_check (by decide)
private lemma rel_Dmi_Tm1 : WordEquiv (wordDmi ++ [.T (-1, 0)]) ([.T (1, 0)] ++ wordDmi) := wordEquiv_of_check (by decide)
private lemma rel_Dmi_Ti : WordEquiv (wordDmi ++ [.T (0, 1)]) ([.T (0, -1)] ++ wordDmi) := wordEquiv_of_check (by decide)
private lemma rel_Dmi_Tmi : WordEquiv (wordDmi ++ [.T (0, -1)]) ([.T (0, 1)] ++ wordDmi) := wordEquiv_of_check (by decide)

private lemma wordEquiv_T_zmul (n : ℤ) (e : GInt)
    (D : List SL2Zi.Gen) (e' : GInt)
    (h1 : WordEquiv (D ++ [.T e]) ([.T e'] ++ D))
    (hm1 : WordEquiv (D ++ [.T (gneg e)]) ([.T (gneg e')] ++ D)) :
    WordEquiv (D ++ [.T (n * e.1, n * e.2)]) ([.T (n * e'.1, n * e'.2)] ++ D) := by
  induction n using Int.induction_on with
  | zero =>
    have h0a : ((0 : ℤ) * e.1, (0 : ℤ) * e.2) = (0, 0) := by simp
    have h0b : ((0 : ℤ) * e'.1, (0 : ℤ) * e'.2) = (0, 0) := by simp
    rw [h0a, h0b]
    have s1 := (WordEquiv.refl D).append wordEquiv_T_zero
    have s2 : WordEquiv (D ++ []) ([] ++ D) := by simp; exact WordEquiv.refl D
    have s3 := wordEquiv_T_zero.symm.append (WordEquiv.refl D)
    exact s1.trans (s2.trans s3)
  | succ k ih =>
    have ha : (((k : ℤ) + 1) * e.1, ((k : ℤ) + 1) * e.2) = gadd ((k : ℤ) * e.1, (k : ℤ) * e.2) e := by
      ext <;> simp [gadd] <;> ring
    have hb : (((k : ℤ) + 1) * e'.1, ((k : ℤ) + 1) * e'.2) = gadd ((k : ℤ) * e'.1, (k : ℤ) * e'.2) e' := by
      ext <;> simp [gadd] <;> ring
    rw [ha, hb]
    have s1 := (WordEquiv.refl D).append (wordEquiv_T_add ((k : ℤ) * e.1, (k : ℤ) * e.2) e).symm
    have s2 : WordEquiv (D ++ [.T ((k : ℤ) * e.1, (k : ℤ) * e.2), .T e])
                        ((D ++ [.T ((k : ℤ) * e.1, (k : ℤ) * e.2)]) ++ [.T e]) := by
      simp [List.append_assoc]; exact WordEquiv.refl _
    have s3 := ih.append (WordEquiv.refl [.T e])
    have s4 : WordEquiv (([.T ((k : ℤ) * e'.1, (k : ℤ) * e'.2)] ++ D) ++ [.T e])
                        ([.T ((k : ℤ) * e'.1, (k : ℤ) * e'.2)] ++ (D ++ [.T e])) := by
      simp; exact WordEquiv.refl _
    have s5 := (WordEquiv.refl [.T ((k : ℤ) * e'.1, (k : ℤ) * e'.2)]).append h1
    have s6 : WordEquiv ([.T ((k : ℤ) * e'.1, (k : ℤ) * e'.2)] ++ ([.T e'] ++ D))
                        ([.T ((k : ℤ) * e'.1, (k : ℤ) * e'.2), .T e'] ++ D) := by
      simp; exact WordEquiv.refl _
    have s7 := (wordEquiv_T_add ((k : ℤ) * e'.1, (k : ℤ) * e'.2) e').append (WordEquiv.refl D)
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
  | pred k ih =>
    have ha : ((-(k : ℤ) - 1) * e.1, (-(k : ℤ) - 1) * e.2) =
        gadd ((-(k : ℤ)) * e.1, (-(k : ℤ)) * e.2) (gneg e) := by
      ext <;> simp [gadd, gneg] <;> ring
    have hb : ((-(k : ℤ) - 1) * e'.1, (-(k : ℤ) - 1) * e'.2) =
        gadd ((-(k : ℤ)) * e'.1, (-(k : ℤ)) * e'.2) (gneg e') := by
      ext <;> simp [gadd, gneg] <;> ring
    rw [ha, hb]
    have s1 := (WordEquiv.refl D).append (wordEquiv_T_add ((-(k : ℤ)) * e.1, (-(k : ℤ)) * e.2) (gneg e)).symm
    have s2 : WordEquiv (D ++ [.T ((-(k : ℤ)) * e.1, (-(k : ℤ)) * e.2), .T (gneg e)])
                        ((D ++ [.T ((-(k : ℤ)) * e.1, (-(k : ℤ)) * e.2)]) ++ [.T (gneg e)]) := by
      simp [List.append_assoc]; exact WordEquiv.refl _
    have s3 := ih.append (WordEquiv.refl [.T (gneg e)])
    have s4 : WordEquiv (([.T ((-(k : ℤ)) * e'.1, (-(k : ℤ)) * e'.2)] ++ D) ++ [.T (gneg e)])
                        ([.T ((-(k : ℤ)) * e'.1, (-(k : ℤ)) * e'.2)] ++ (D ++ [.T (gneg e)])) := by
      simp; exact WordEquiv.refl _
    have s5 := (WordEquiv.refl [.T ((-(k : ℤ)) * e'.1, (-(k : ℤ)) * e'.2)]).append hm1
    have s6 : WordEquiv ([.T ((-(k : ℤ)) * e'.1, (-(k : ℤ)) * e'.2)] ++ ([.T (gneg e')] ++ D))
                        ([.T ((-(k : ℤ)) * e'.1, (-(k : ℤ)) * e'.2), .T (gneg e')] ++ D) := by
      simp; exact WordEquiv.refl _
    have s7 := (wordEquiv_T_add ((-(k : ℤ)) * e'.1, (-(k : ℤ)) * e'.2) (gneg e')).append (WordEquiv.refl D)
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

private lemma rel_D_Tq_gen (D : List SL2Zi.Gen) (sgn : ℤ) (q : GInt)
    (h1 : WordEquiv (D ++ [.T (1, 0)]) ([.T (sgn, 0)] ++ D))
    (hm1 : WordEquiv (D ++ [.T (-1, 0)]) ([.T (-sgn, 0)] ++ D))
    (hi : WordEquiv (D ++ [.T (0, 1)]) ([.T (0, sgn)] ++ D))
    (hmi : WordEquiv (D ++ [.T (0, -1)]) ([.T (0, -sgn)] ++ D)) :
    WordEquiv (D ++ [.T q]) ([.T (sgn * q.1, sgn * q.2)] ++ D) := by
  have hq : q = gadd (q.1 * 1, q.1 * 0) (q.2 * 0, q.2 * 1) := by ext <;> simp [gadd]
  have hsq : (sgn * q.1, sgn * q.2) = gadd (q.1 * sgn, q.1 * 0) (q.2 * 0, q.2 * sgn) := by
    ext <;> simp [gadd] <;> ring
  have hz1 := wordEquiv_T_zmul q.1 (1, 0) D (sgn, 0) h1 (by simpa [gneg] using hm1)
  have hz2 := wordEquiv_T_zmul q.2 (0, 1) D (0, sgn) hi (by simpa [gneg] using hmi)
  conv_lhs => rw [hq]
  conv_rhs => rw [hsq]
  have s1 := (WordEquiv.refl D).append (wordEquiv_T_add (q.1 * 1, q.1 * 0) (q.2 * 0, q.2 * 1)).symm
  have s2 : WordEquiv (D ++ [.T (q.1 * 1, q.1 * 0), .T (q.2 * 0, q.2 * 1)])
                      ((D ++ [.T (q.1 * 1, q.1 * 0)]) ++ [.T (q.2 * 0, q.2 * 1)]) := by
    simp [List.append_assoc]; exact WordEquiv.refl _
  have s3 := hz1.append (WordEquiv.refl [.T (q.2 * 0, q.2 * 1)])
  have s4 : WordEquiv (([.T (q.1 * sgn, q.1 * 0)] ++ D) ++ [.T (q.2 * 0, q.2 * 1)])
                      ([.T (q.1 * sgn, q.1 * 0)] ++ (D ++ [.T (q.2 * 0, q.2 * 1)])) := by
    simp; exact WordEquiv.refl _
  have s5 := (WordEquiv.refl [.T (q.1 * sgn, q.1 * 0)]).append hz2
  have s6 : WordEquiv ([.T (q.1 * sgn, q.1 * 0)] ++ ([.T (q.2 * 0, q.2 * sgn)] ++ D))
                      ([.T (q.1 * sgn, q.1 * 0), .T (q.2 * 0, q.2 * sgn)] ++ D) := by
    simp; exact WordEquiv.refl _
  have s7 := (wordEquiv_T_add (q.1 * sgn, q.1 * 0) (q.2 * 0, q.2 * sgn)).append (WordEquiv.refl D)
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

lemma rel_Dm1_Tq (q : GInt) : WordEquiv (wordDm1 ++ [.T q]) ([.T q] ++ wordDm1) := by
  simpa using rel_D_Tq_gen wordDm1 1 q rel_Dm1_T1 rel_Dm1_Tm1 rel_Dm1_Ti rel_Dm1_Tmi

lemma rel_Di_Tq (q : GInt) : WordEquiv (wordDi ++ [.T q]) ([.T (gneg q)] ++ wordDi) := by
  simpa [gneg] using rel_D_Tq_gen wordDi (-1) q rel_Di_T1 rel_Di_Tm1 rel_Di_Ti rel_Di_Tmi

lemma rel_Dmi_Tq (q : GInt) : WordEquiv (wordDmi ++ [.T q]) ([.T (gneg q)] ++ wordDmi) := by
  simpa [gneg] using rel_D_Tq_gen wordDmi (-1) q rel_Dmi_T1 rel_Dmi_Tm1 rel_Dmi_Ti rel_Dmi_Tmi

end Paper7
