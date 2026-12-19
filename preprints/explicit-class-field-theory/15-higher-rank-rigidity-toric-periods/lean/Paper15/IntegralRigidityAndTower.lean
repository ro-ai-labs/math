import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Paper15.CompactCocycleAndDescent

/-!
# Paper 15: Integral Congruence Rigidity, Finite Congruence Kernels, and Higher-Rank Eisenstein Towers

Formalizes the universal algebraic core of the upgraded rigidity and higher-degree existence
theorems in Paper 15:

1. **Integral central-scalar annihilation** over an arbitrary commutative ring `R` (e.g. `ℤ[ζ_m]`):
   `(ζ - 1) • f g = act g (f c) - f c` for every 1-cocycle `f : G → M`, giving **complete integral
   vanishing** whenever `IsUnit (ζ - 1)` (order `m` divisible by at least two distinct primes),
   annihilation by `2` for quadratic twists (`ζ = -1`), and uniqueness of primitives in torsion-free `R`-modules.
2. **Finite trivially acting subgroup vanishing:** any finite subgroup `C` acting trivially on a
   `ℤ`-torsion-free abelian group `W` lies in `ker f` for every 1-cocycle `f` (yielding descent
   to `G / C` whenever `C ◁ G`, e.g. for finite congruence kernels such as `C(SL_3(𝒪_{H_j})) ≅ {±1}`).
3. **Universal general-rank `(d, p, n)` Eisenstein tower divisor and primitive-generator identities:**
   for all `d ≥ 2`, all primes `p`, all `n ≥ 1`, and every `v ∈ (ℤ/p^(n+1)ℤ)^d`,
   `∑_{a ∈ (ℤ/pℤ)^(d-1)} 1_{g_a^(n) v ∈ L_{n+1}} = p^(d-1) 1_{v ∈ L_n} + 1_{p v ∈ L_n} - 1_{p v ∈ L_{n-1}}`
   and `∑_{a ∈ (ℤ/pℤ)^(d-1)} 1_{g_a^(n) v ∈ L_{n+1}^×} = 1_{p v ∈ L_n^×}`.
4. **Conditional additive consequences & cusp-period nonvanishing:** conditional additive deductions
   for `cores(κ^(n+1)) = κ^(n)` and `cores(κ^(1)) = 0`, nonvanishing of the primitive-generator
   level-1 cusp period `((p - 1) / d) * B_{d, χ} ≠ 0`, and nonvanishing of the separate stabilized
   difference cusp period `(1 - p^(d-1)) * perB1 ≠ 0`.
-/

namespace Paper15

/-- **Integral Central-Scalar Annihilation:** Over ANY commutative ring `R` and any `R`-linear
    left `G`-module `M`, if a central element `c ∈ G` acts as scalar multiplication by `ζ ∈ R`,
    then `(ζ - 1) • f g = act g (f c) - f c` for every 1-cocycle `f : G → M`. -/
theorem central_scalar_integral_annihilation {G R M : Type*} [Group G] [CommRing R]
    [AddCommGroup M] [Module R M] {act : G → M → M}
    {f : G → M} (hf : IsOneCocycle act f)
    {c : G} (hcent : ∀ g : G, g * c = c * g)
    {ζ : R} (hc : ∀ x : M, act c x = ζ • x) (g : G) :
    (ζ - 1) • f g = act g (f c) - f c := by
  have h1 := hf g c
  have h2 := hf c g
  rw [hcent g] at h1
  have h3 : f g + act g (f c) = f c + ζ • f g := by
    rw [← h1, h2, hc]
  rw [sub_smul, one_smul]
  exact eq_sub_of_add_eq (by
    calc ζ • f g - f g + f c = (f c + ζ • f g) - f g := by abel
      _ = (f g + act g (f c)) - f g := by rw [← h3]
      _ = act g (f c) := by abel)

/-- **Complete Integral Coboundary for Unit `(ζ - 1)`:** Whenever `ζ - 1` is a unit in `R`
    (for instance in `R = ℤ[ζ_m]` when `m` has at least two distinct prime factors),
    every 1-cocycle `f : G → M` is an integral coboundary over `R`. -/
theorem central_scalar_integral_coboundary_of_isUnit {G R M : Type*} [Group G] [CommRing R]
    [AddCommGroup M] [Module R M] {act : G → M → M}
    (hlin : ∀ (g : G) (a : R) (x : M), act g (a • x) = a • act g x)
    {f : G → M} (hf : IsOneCocycle act f)
    {c : G} (hcent : ∀ g : G, g * c = c * g)
    {ζ : R} (hu : IsUnit (ζ - 1)) (hc : ∀ x : M, act c x = ζ • x) :
    IsCoboundary act f := by
  rcases hu with ⟨u, hu_eq⟩
  refine ⟨(u⁻¹ : Rˣ) • f c, ?_⟩
  intro g
  have hann := central_scalar_integral_annihilation hf hcent hc g
  rw [← hu_eq] at hann
  calc f g = (u⁻¹ : Rˣ) • ((u : Rˣ) • f g) := by
        rw [← mul_smul, inv_mul_cancel, one_smul]
    _ = (u⁻¹ : Rˣ) • (act g (f c) - f c) := by
        simpa [Units.smul_def] using congrArg (fun x => (u⁻¹ : Rˣ) • x) hann
    _ = (u⁻¹ : Rˣ) • act g (f c) - (u⁻¹ : Rˣ) • f c := smul_sub _ _ _
    _ = act g ((u⁻¹ : Rˣ) • f c) - (u⁻¹ : Rˣ) • f c := by
        simp only [Units.smul_def, hlin]

/-- **Integral Uniqueness of Primitives:** Over a ring `R` and torsion-free `R`-module `M`
    (`NoZeroSMulDivisors R M`) with `ζ ≠ 1`, any two primitives of the same twisted cocycle coincide. -/
theorem central_scalar_integral_uniqueness {G R M : Type*} [Group G] [CommRing R]
    [AddCommGroup M] [Module R M] [NoZeroSMulDivisors R M] {act : G → M → M}
    {c : G} {ζ : R} (hζ : ζ ≠ 1) (hc : ∀ x : M, act c x = ζ • x)
    {b₁ b₂ : M} (h : ∀ g : G, act g b₁ - b₁ = act g b₂ - b₂) : b₁ = b₂ := by
  have hc' := h c
  rw [hc b₁, hc b₂] at hc'
  have hsub : (ζ - 1) • (b₁ - b₂) = 0 := by
    rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]
    exact sub_eq_zero.mpr hc'
  exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_smul_eq_zero hsub).resolve_left (sub_ne_zero.mpr hζ))

/-- **Pointwise Vanishing on a Finite Trivially Acting Subgroup:** If a finite subgroup `C` acts
    trivially on a `ℤ`-torsion-free additive group `W`, then every 1-cocycle `f : G → W` vanishes
    pointwise on `C` (when `C` is normal in `G`, e.g. a finite congruence kernel `C(Δ) ◁ Δ̂`,
    this yields descent of `f` to `G / C`). -/
theorem finite_congruence_kernel_vanishes {G W : Type*} [Group G] [AddCommGroup W]
    {act : G → W → W} (hact : LeftActionProps G W act)
    (htf : ∀ (n : ℕ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    {f : G → W} (hf : IsOneCocycle act f)
    {C : Subgroup G} [Fintype C] (htriv : ∀ c ∈ C, ∀ w : W, act c w = w)
    (c : C) : f c = 0 := by
  have hpow : ∀ n : ℕ, f ((c : G) ^ n) = n • f c := by
    intro n
    induction n with
    | zero =>
      simp [cocycle_one hact hf]
    | succ k ih =>
      rw [pow_succ, hf ((c : G) ^ k) c, htriv ((c : G) ^ k) (Subgroup.pow_mem C c.property k),
          ih, succ_nsmul]
  have hord : orderOf c ≠ 0 := Nat.ne_of_gt (orderOf_pos c)
  have hpow_one : (c : G) ^ orderOf c = 1 := by
    have hc_pow : c ^ orderOf c = 1 := pow_orderOf_eq_one c
    exact_mod_cast congrArg Subtype.val hc_pow
  have hzero : (orderOf c) • f c = 0 := by
    rw [← hpow (orderOf c), hpow_one, cocycle_one hact hf]
  exact htf (orderOf c) (f c) hord hzero

/-! ### Universal General-Rank `(d, p, n)` Eisenstein Tower Divisor Identity -/

/-- Membership in the cyclic subgroup `L_k ⊂ (ℤ/p^(n+1)ℤ)^d` (`0 ≤ k ≤ n + 1`):
    coordinates `1, …, d - 1` vanish modulo `p^(n+1)` and coordinate `0` is divisible by `p^(n + 1 - k)`. -/
def inLineSubgroup (d p n k : ℕ) (x0 : ZMod (p ^ (n + 1))) (xt : Fin (d - 1) → ZMod (p ^ (n + 1))) : Prop :=
  (∀ i : Fin (d - 1), xt i = 0) ∧ ((p ^ (n + 1 - k) : ℕ) : ZMod (p ^ (n + 1))) ∣ x0

/-- Membership in `[p]^* L_k`: multiplication by `p` lands in `L_k`. -/
def inPullbackLine (d p n k : ℕ) (x0 : ZMod (p ^ (n + 1))) (xt : Fin (d - 1) → ZMod (p ^ (n + 1))) : Prop :=
  inLineSubgroup d p n k ((p : ZMod (p ^ (n + 1))) * x0) (fun i => (p : ZMod (p ^ (n + 1))) * xt i)

/-- Lower unipotent coset action `g_a^(n) · (x0, xt) = (x0, xt_i + p^n * a_i * x0)` in `(ℤ/p^(n+1)ℤ)^d`. -/
def cosetTailAct (d p n : ℕ) (a : Fin (d - 1) → ZMod p)
    (x0 : ZMod (p ^ (n + 1))) (xt : Fin (d - 1) → ZMod (p ^ (n + 1))) : Fin (d - 1) → ZMod (p ^ (n + 1)) :=
  fun i => xt i + ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((a i).val : ZMod (p ^ (n + 1))) * x0

private lemma zmod_mul_p_eq_zero_iff {p n : ℕ} (hp : 0 < p) (y : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * y = 0 ↔ ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) ∣ y := by
  have : NeZero (p ^ (n + 1)) := ⟨Nat.ne_of_gt (pow_pos hp (n + 1))⟩
  constructor
  · intro h
    have hmod : (p * y.val) % (p ^ (n + 1)) = 0 := by
      have hv := congrArg ZMod.val h
      simpa [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod] using hv
    have hdvd : p ^ (n + 1) ∣ p * y.val := Nat.dvd_of_mod_eq_zero hmod
    have hdvd2 : p * p ^ n ∣ p * y.val := by rwa [← pow_succ']
    have hpn : p ^ n ∣ y.val := Nat.dvd_of_mul_dvd_mul_left hp hdvd2
    rcases hpn with ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ (n + 1))), ?_⟩
    have hy : y = (y.val : ZMod (p ^ (n + 1))) := (ZMod.natCast_zmod_val y).symm
    rw [hy, hq, Nat.cast_mul]
  · rintro ⟨q, rfl⟩
    rw [← mul_assoc, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self, zero_mul]

private lemma zmod_dvd_pow_iff_val {p n m : ℕ} (hp : 0 < p) (hm : m ≤ n + 1)
    (x : ZMod (p ^ (n + 1))) :
    ((p ^ m : ℕ) : ZMod (p ^ (n + 1))) ∣ x ↔ p ^ m ∣ x.val := by
  have : NeZero (p ^ (n + 1)) := ⟨Nat.ne_of_gt (pow_pos hp (n + 1))⟩
  have hpm_dvd : p ^ m ∣ p ^ (n + 1) := Nat.pow_dvd_pow p hm
  constructor
  · rintro ⟨q, hq⟩
    have hcast := congrArg (ZMod.castHom hpm_dvd (ZMod (p ^ m))) hq
    simp only [map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hcast
    have hval : ((x.val : ℕ) : ZMod (p ^ m)) = 0 := by
      have hx : ZMod.castHom hpm_dvd (ZMod (p ^ m)) x = (x.val : ZMod (p ^ m)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        simp
      rw [← hx, hcast]
    exact (ZMod.natCast_eq_zero_iff x.val (p ^ m)).mp hval
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ (n + 1))), ?_⟩
    have hx : x = (x.val : ZMod (p ^ (n + 1))) := (ZMod.natCast_zmod_val x).symm
    rw [hx, hq, Nat.cast_mul]

private lemma zmod_pn_mul_eq_zero_of_p_dvd {p n : ℕ}
    {x : ZMod (p ^ (n + 1))} (hx : ((p : ℕ) : ZMod (p ^ (n + 1))) ∣ x) :
    ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * x = 0 := by
  rcases hx with ⟨q, rfl⟩
  rw [← mul_assoc, ← Nat.cast_mul, ← pow_succ, ZMod.natCast_self, zero_mul]

private lemma zmod_pn_eq_zero_iff_mod_p {p n : ℕ} (hp : 0 < p) (c : ℕ) :
    ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * (c : ZMod (p ^ (n + 1))) = 0 ↔ (c : ZMod p) = 0 := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff, pow_succ]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (pow_pos hp n), fun h => Nat.mul_dvd_mul_left (p ^ n) h⟩

open Classical in
/-- **Universal General-Rank `(d, p, n)` Eisenstein Tower Divisor Identity:**
    For EVERY rank `d ≥ 2`, EVERY prime `p`, EVERY level `n ≥ 1`, and EVERY point
    `(x0, xt) ∈ (ℤ/p^(n+1)ℤ)^d`, the number of lower-unipotent coset representatives
    `a ∈ (ℤ/pℤ)^(d-1)` mapping `(x0, xt)` into `L_{n+1}` equals
    `p^(d-1) · 1_{v ∈ L_n} + 1_{p v ∈ L_n} - 1_{p v ∈ L_{n-1}}`. -/
theorem eisenstein_tower_divisor_identity (d p n : ℕ) [hp : Fact (Nat.Prime p)] (hn : 1 ≤ n)
    (x0 : ZMod (p ^ (n + 1))) (xt : Fin (d - 1) → ZMod (p ^ (n + 1))) :
    ((Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
      inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt))).card : ℤ) =
    (p ^ (d - 1) : ℤ) * (if inLineSubgroup d p n n x0 xt then 1 else 0) +
      (if inPullbackLine d p n n x0 xt then 1 else 0) -
      (if inPullbackLine d p n (n - 1) x0 xt then 1 else 0) := by
  have hp_pos : 0 < p := hp.out.pos
  have : NeZero (p ^ (n + 1)) := ⟨Nat.ne_of_gt (pow_pos hp_pos (n + 1))⟩
  have hsub_n : n + 1 - n = 1 := by omega
  have hsub_nm1 : n + 1 - (n - 1) = 2 := by omega
  have hL_n1 : ∀ y : Fin (d - 1) → ZMod (p ^ (n + 1)),
      inLineSubgroup d p n (n + 1) x0 y ↔ ∀ i, y i = 0 := by
    intro y; simp [inLineSubgroup]
  have hL_n : inLineSubgroup d p n n x0 xt ↔ (∀ i, xt i = 0) ∧ ((p : ℕ) : ZMod (p ^ (n + 1))) ∣ x0 := by
    simp [inLineSubgroup, hsub_n]
  have hPL_n : inPullbackLine d p n n x0 xt ↔ ∀ i, ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) ∣ xt i := by
    simp only [inPullbackLine, inLineSubgroup, hsub_n, pow_one, zmod_mul_p_eq_zero_iff hp_pos]
    exact ⟨fun h => h.1, fun h => ⟨h, ⟨x0, rfl⟩⟩⟩
  have hPL_nm1 : inPullbackLine d p n (n - 1) x0 xt ↔
      (∀ i, ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) ∣ xt i) ∧ ((p : ℕ) : ZMod (p ^ (n + 1))) ∣ x0 := by
    simp only [inPullbackLine, inLineSubgroup, hsub_nm1, zmod_mul_p_eq_zero_iff hp_pos]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h2_val : p ^ 2 ∣ ((p : ZMod (p ^ (n + 1))) * x0).val :=
        (zmod_dvd_pow_iff_val hp_pos (by omega : 2 ≤ n + 1) _).mp h2
      have hpn2 : p ^ 2 ∣ p ^ (n + 1) := Nat.pow_dvd_pow p (by omega)
      have hcast_lhs : ZMod.castHom hpn2 (ZMod (p ^ 2)) ((p : ZMod (p ^ (n + 1))) * x0) =
          ((p * x0.val : ℕ) : ZMod (p ^ 2)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x0]
        simp [map_mul, map_natCast, Nat.cast_mul]
      have hcast_zero : ZMod.castHom hpn2 (ZMod (p ^ 2)) ((p : ZMod (p ^ (n + 1))) * x0) = 0 := by
        rw [← ZMod.natCast_zmod_val ((p : ZMod (p ^ (n + 1))) * x0), map_natCast]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr h2_val
      have hdvd2 : p ^ 2 ∣ p * x0.val :=
        (ZMod.natCast_eq_zero_iff _ _).mp (hcast_lhs.symm.trans hcast_zero)
      rw [sq] at hdvd2
      have hdvd1 : p ∣ x0.val := Nat.dvd_of_mul_dvd_mul_left hp_pos hdvd2
      simpa [pow_one] using (zmod_dvd_pow_iff_val hp_pos (by omega : 1 ≤ n + 1) x0).mpr (by simpa [pow_one] using hdvd1)
    · rintro ⟨h1, ⟨q, rfl⟩⟩
      refine ⟨h1, ⟨q, ?_⟩⟩
      rw [← mul_assoc, ← Nat.cast_mul, sq]
  by_cases hx0 : ((p : ℕ) : ZMod (p ^ (n + 1))) ∣ x0
  · -- Case 1: p ∣ x0. Coset shifts vanish identically; [p]^* L_n and [p]^* L_{n-1} agree and cancel!
    have hshift_zero : ∀ a, cosetTailAct d p n a x0 xt = xt := by
      intro a
      funext i
      unfold cosetTailAct
      have h0 : ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((a i).val : ZMod (p ^ (n + 1))) * x0 = 0 := by
        calc ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((a i).val : ZMod (p ^ (n + 1))) * x0
            = ((a i).val : ZMod (p ^ (n + 1))) * (((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * x0) := by ring
          _ = ((a i).val : ZMod (p ^ (n + 1))) * 0 := by rw [zmod_pn_mul_eq_zero_of_p_dvd hx0]
          _ = 0 := mul_zero _
      rw [h0, add_zero]
    have hcancel : inPullbackLine d p n n x0 xt ↔ inPullbackLine d p n (n - 1) x0 xt := by
      rw [hPL_n, hPL_nm1]; exact ⟨fun h => ⟨h, hx0⟩, fun h => h.1⟩
    by_cases hxt : ∀ i, xt i = 0
    · have hLn_true : inLineSubgroup d p n n x0 xt := hL_n.mpr ⟨hxt, hx0⟩
      have hfilt : Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
          inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt)) = Finset.univ := by
        ext a
        simp [hL_n1, hshift_zero, hxt]
      rw [hfilt, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      simp [hLn_true, hcancel]
    · have hLn_false : ¬ inLineSubgroup d p n n x0 xt := fun h => hxt (hL_n.mp h).1
      have hfilt : Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
          inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt)) = ∅ := by
        ext a
        simp [hL_n1, hshift_zero, hxt]
      rw [hfilt, Finset.card_empty]
      simp [hLn_false, hcancel]
  · -- Case 2: p ∤ x0. Then v ∉ L_n and p*v ∉ L_{n-1}; unique solution iff p^n ∣ xt i for all i!
    have hLn_false : ¬ inLineSubgroup d p n n x0 xt := fun h => hx0 (hL_n.mp h).2
    have hPLnm1_false : ¬ inPullbackLine d p n (n - 1) x0 xt := fun h => hx0 (hPL_nm1.mp h).2
    have hx0_mod_ne : (x0.val : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ x0.val := (ZMod.natCast_eq_zero_iff x0.val p).mp h0
      exact hx0 (by simpa [pow_one] using (zmod_dvd_pow_iff_val hp_pos (by omega : 1 ≤ n + 1) x0).mpr (by simpa [pow_one] using hdvd))
    by_cases hdiv : ∀ i, ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) ∣ xt i
    · have hPLn_true : inPullbackLine d p n n x0 xt := hPL_n.mpr hdiv
      have hc_ex : ∀ i, ∃ c : ℕ, xt i = ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * (c : ZMod (p ^ (n + 1))) := by
        intro i
        have hvd : p ^ n ∣ (xt i).val := (zmod_dvd_pow_iff_val hp_pos (by omega : n ≤ n + 1) (xt i)).mp (hdiv i)
        rcases hvd with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        conv_lhs => rw [← ZMod.natCast_zmod_val (xt i)]
        rw [hc, Nat.cast_mul]
      choose c hc using hc_ex
      let a0 : Fin (d - 1) → ZMod p := fun i => -((c i : ZMod p) * (x0.val : ZMod p)⁻¹)
      have huniq : ∀ a : Fin (d - 1) → ZMod p,
          inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt) ↔ a = a0 := by
        intro a
        rw [hL_n1]
        constructor
        · intro ha
          funext i
          have hi := ha i
          unfold cosetTailAct at hi
          rw [hc i] at hi
          have hfac : ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) *
              (((c i + (a i).val * x0.val : ℕ) : ZMod (p ^ (n + 1)))) = 0 := by
            push_cast
            simpa [ZMod.natCast_zmod_val, mul_add, add_mul, mul_assoc] using hi
          have hmodp : ((c i + (a i).val * x0.val : ℕ) : ZMod p) = 0 :=
            (zmod_pn_eq_zero_iff_mod_p hp_pos _).mp hfac
          push_cast at hmodp
          rw [ZMod.natCast_zmod_val] at hmodp
          have hsolve : a i * (x0.val : ZMod p) = -(c i : ZMod p) := eq_neg_of_add_eq_zero_right hmodp
          calc a i = (a i * (x0.val : ZMod p)) * (x0.val : ZMod p)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hx0_mod_ne, mul_one]
            _ = -((c i : ZMod p) * (x0.val : ZMod p)⁻¹) := by rw [hsolve, neg_mul]
        · rintro rfl i
          unfold cosetTailAct
          rw [hc i]
          have hmodp : ((c i + (a0 i).val * x0.val : ℕ) : ZMod p) = 0 := by
            push_cast
            rw [ZMod.natCast_zmod_val]
            simp only [a0, neg_mul, mul_assoc, inv_mul_cancel₀ hx0_mod_ne, mul_one, add_neg_cancel]
          have hfac := (zmod_pn_eq_zero_iff_mod_p (n := n) hp_pos _).mpr hmodp
          push_cast at hfac
          simpa [ZMod.natCast_zmod_val, mul_add, add_mul, mul_assoc] using hfac
      have hfilt : Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
          inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt)) = {a0} := by
        ext a; simp [huniq]
      rw [hfilt, Finset.card_singleton]
      simp [hLn_false, hPLn_true, hPLnm1_false]
    · have hPLn_false : ¬ inPullbackLine d p n n x0 xt := fun h => hdiv (hPL_n.mp h)
      have hfilt : Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
          inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt)) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hmem
        apply hdiv
        intro i
        have hi : xt i + ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((a i).val : ZMod (p ^ (n + 1))) * x0 = 0 :=
          (hL_n1 _).mp hmem i
        refine ⟨-(((a i).val : ZMod (p ^ (n + 1))) * x0), ?_⟩
        have heq : xt i = -(((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((a i).val : ZMod (p ^ (n + 1))) * x0) :=
          eq_neg_of_add_eq_zero_left hi
        rw [heq]; ring
      rw [hfilt, Finset.card_empty]
      simp [hLn_false, hPLn_false, hPLnm1_false]

open Classical in
/-- **Universal General-Rank `(d, p, n)` Primitive-Generator Tower Identity:**
    Writing `L_k^× := L_k \ L_{k-1}` for the primitive generators of the cyclic subgroup
    `L_k ⊂ (ℤ/p^(n+1)ℤ)^d` of order `p^k`, for EVERY rank `d ≥ 2`, EVERY prime `p`,
    EVERY level `n ≥ 1`, and EVERY `(x0, xt) ∈ (ℤ/p^(n+1)ℤ)^d`,
    `∑_{a ∈ (ℤ/pℤ)^(d-1)} 1_{g_a^(n) v ∈ L_{n+1}^×} = 1_{p v ∈ L_n^×}`. -/
theorem eisenstein_primitive_generator_tower_identity (d p n : ℕ) [hp : Fact (Nat.Prime p)] (hn : 1 ≤ n)
    (x0 : ZMod (p ^ (n + 1))) (xt : Fin (d - 1) → ZMod (p ^ (n + 1))) :
    ((Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
      inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt) ∧
        ¬ inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt))).card : ℤ) =
    (if inPullbackLine d p n n x0 xt ∧ ¬ inPullbackLine d p n (n - 1) x0 xt then 1 else 0) := by
  have hp_pos : 0 < p := hp.out.pos
  have : NeZero (p ^ (n + 1)) := ⟨Nat.ne_of_gt (pow_pos hp_pos (n + 1))⟩
  have hsub_n : n + 1 - n = 1 := by omega
  have hL_n_sub : ∀ y : Fin (d - 1) → ZMod (p ^ (n + 1)),
      inLineSubgroup d p n n x0 y → inLineSubgroup d p n (n + 1) x0 y := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    simp
  have hL_n_inv : ∀ a : Fin (d - 1) → ZMod p,
      inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt) ↔ inLineSubgroup d p n n x0 xt := by
    intro a
    simp only [inLineSubgroup, hsub_n, pow_one]
    constructor <;> rintro ⟨h1, hx0⟩
    · refine ⟨fun i => ?_, hx0⟩
      have h0 : ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((a i).val : ZMod (p ^ (n + 1))) * x0 = 0 := by
        calc ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((a i).val : ZMod (p ^ (n + 1))) * x0
            = ((a i).val : ZMod (p ^ (n + 1))) * (((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * x0) := by ring
          _ = ((a i).val : ZMod (p ^ (n + 1))) * 0 := by rw [zmod_pn_mul_eq_zero_of_p_dvd hx0]
          _ = 0 := mul_zero _
      have hi := h1 i
      unfold cosetTailAct at hi
      rw [h0, add_zero] at hi
      exact hi
    · refine ⟨fun i => ?_, hx0⟩
      unfold cosetTailAct
      have h0 : ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((a i).val : ZMod (p ^ (n + 1))) * x0 = 0 := by
        calc ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((a i).val : ZMod (p ^ (n + 1))) * x0
            = ((a i).val : ZMod (p ^ (n + 1))) * (((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * x0) := by ring
          _ = ((a i).val : ZMod (p ^ (n + 1))) * 0 := by rw [zmod_pn_mul_eq_zero_of_p_dvd hx0]
          _ = 0 := mul_zero _
      rw [h1 i, h0, add_zero]
  have hPL_sub : inPullbackLine d p n (n - 1) x0 xt → inPullbackLine d p n n x0 xt := by
    rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hsub_nm1 : n + 1 - (n - 1) = 2 := by omega
    rw [hsub_nm1] at h2
    rw [hsub_n, pow_one]
    rcases h2 with ⟨q, hq⟩
    refine ⟨((p : ℕ) : ZMod (p ^ (n + 1))) * q, ?_⟩
    rw [hq, sq, Nat.cast_mul, mul_assoc]
  have hS_split :
      (Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
        inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt) ∧
          ¬ inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt))).card +
      (Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
        inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt))).card =
      (Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
        inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt))).card := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
          inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt) ∧
            ¬ inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt)))
        (Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
          inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt))) := by
      rw [Finset.disjoint_filter]
      intro a _ h1 h2
      exact h1.2 h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hL_n_sub _ h
    · intro h
      by_cases hn' : inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt)
      · exact Or.inr hn'
      · exact Or.inl ⟨h, hn'⟩
  have hLn_card :
      ((Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
        inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt))).card : ℤ) =
      (p ^ (d - 1) : ℤ) * (if inLineSubgroup d p n n x0 xt then 1 else 0) := by
    have hfilt_eq : Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
        inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt)) =
      Finset.univ.filter (fun _ : Fin (d - 1) → ZMod p => inLineSubgroup d p n n x0 xt) := by
      ext a; simp [hL_n_inv]
    rw [hfilt_eq]
    by_cases h : inLineSubgroup d p n n x0 xt
    · simp [h, Fintype.card_pi, ZMod.card]
    · simp [h]
  have hmain := eisenstein_tower_divisor_identity d p n hn x0 xt
  have hcast_split :
      ((Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
        inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt) ∧
          ¬ inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt))).card : ℤ) +
      ((Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
        inLineSubgroup d p n n x0 (cosetTailAct d p n a x0 xt))).card : ℤ) =
      ((Finset.univ.filter (fun a : Fin (d - 1) → ZMod p =>
        inLineSubgroup d p n (n + 1) x0 (cosetTailAct d p n a x0 xt))).card : ℤ) := by
    exact_mod_cast hS_split
  have hrhs :
      (if inPullbackLine d p n n x0 xt then (1 : ℤ) else 0) -
      (if inPullbackLine d p n (n - 1) x0 xt then 1 else 0) =
      (if inPullbackLine d p n n x0 xt ∧ ¬ inPullbackLine d p n (n - 1) x0 xt then 1 else 0) := by
    by_cases h1 : inPullbackLine d p n n x0 xt <;> by_cases h2 : inPullbackLine d p n (n - 1) x0 xt
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (hPL_sub h2) h1
    · simp [h1, h2]
  linarith

/-! ### Abstract Cohomological Norm Compatibility and Nonvanishing Cusp Period -/

/-- **Conditional Additive Norm Compatibility:**
    Elementary additive deduction: given any additive map `cores` and elements satisfying
    `cores(E_{n+1}) = q • E_n + (E_n - E_{n-1})` and `cores(E_n) = q • E_n`, the differences
    `κ_n = E_n - E_{n-1}` satisfy `cores(κ_{n+1}) = κ_n`. -/
theorem eisenstein_tower_cores_compatible {M : Type*} [AddCommGroup M]
    (cores : M →+ M) (q : ℤ) (E_prev E_curr E_next : M)
    (hnext : cores E_next = q • E_curr + (E_curr - E_prev))
    (hcurr : cores E_curr = q • E_curr) :
    cores (E_next - E_curr) = E_curr - E_prev := by
  rw [map_sub, hnext, hcurr]
  abel

/-- **Conditional Additive Level-1 Mass-Zero:**
    Elementary additive deduction: given `cores₁(E_1) = m • E_0 + E_0` and
    `cores₁(E_0) = (m + 1) • E_0`, the difference `E_1 - E_0` satisfies `cores₁(E_1 - E_0) = 0`. -/
theorem eisenstein_level_one_mass_zero {M : Type*} [AddCommGroup M]
    (cores₁ : M →+ M) (m : ℤ) (E₀ E₁ : M)
    (hE₁ : cores₁ E₁ = m • E₀ + E₀)
    (hE₀ : cores₁ E₀ = (m + 1) • E₀) :
    cores₁ (E₁ - E₀) = 0 := by
  rw [map_sub, hE₁, hE₀, add_smul, one_smul, sub_self]

/-- **Primitive-Generator Level-1 Cusp Period Nonvanishing (Theorem 1.4(b)):**
    For every prime (or integer) `p ≥ 2`, every rank `d ≥ 1`, and every nonzero Bernoulli value
    `B ≠ 0` in a characteristic-zero field `F`, the level-1 primitive-generator cusp period
    `((p - 1 : ℕ) : F) * (B / (d : F)) = (((p - 1 : ℕ) : F) / (d : F)) * B` is nonzero. -/
theorem eisenstein_primitive_cusp_period_nonzero {F : Type*} [Field F] [CharZero F]
    {d p : ℕ} (hd : 1 ≤ d) (hp : 2 ≤ p) {B : F} (hB : B ≠ 0) :
    (((p - 1 : ℕ) : F) / (d : F)) * B ≠ 0 := by
  have hp1 : ((p - 1 : ℕ) : F) ≠ 0 := by
    have : p - 1 ≠ 0 := by omega
    exact_mod_cast this
  have hd0 : (d : F) ≠ 0 := by
    have : d ≠ 0 := by omega
    exact_mod_cast this
  exact mul_ne_zero (div_ne_zero hp1 hd0) hB

/-- **Stabilized-Difference Cusp Period Nonvanishing (Separate Algebraic Formula):**
    Conditional scalar identity for a stabilized difference with `perE1 = perB1` and
    `perE0 = p^(d-1) * perB1`: `perE1 - perE0 = (1 - p^(d-1)) * perB1 ≠ 0` for `d ≥ 2, p ≥ 2, perB1 ≠ 0`. -/
theorem eisenstein_cusp_period_nonzero {F : Type*} [Field F] [CharZero F]
    {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p)
    {perE0 perE1 perB1 : F}
    (hE1 : perE1 = perB1)
    (hE0 : perE0 = ((p ^ (d - 1) : ℕ) : F) * perB1)
    (hB1 : perB1 ≠ 0) :
    perE1 - perE0 = (1 - ((p ^ (d - 1) : ℕ) : F)) * perB1 ∧ perE1 - perE0 ≠ 0 := by
  have hformula : perE1 - perE0 = (1 - ((p ^ (d - 1) : ℕ) : F)) * perB1 := by
    rw [hE1, hE0]; ring
  refine ⟨hformula, ?_⟩
  rw [hformula]
  apply mul_ne_zero _ hB1
  have hgt : 1 < p ^ (d - 1) := by
    have h1 : 1 ≤ d - 1 := by omega
    calc 1 < p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (d - 1) := Nat.pow_le_pow_right (by omega) h1
  intro hzero
  have hcast : ((p ^ (d - 1) : ℕ) : F) = (1 : F) := (sub_eq_zero.mp hzero).symm
  have hnat : p ^ (d - 1) = 1 := by exact_mod_cast hcast
  omega

end Paper15
