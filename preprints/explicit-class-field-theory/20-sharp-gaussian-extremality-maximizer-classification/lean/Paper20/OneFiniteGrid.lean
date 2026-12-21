import Paper20.SharpGrid

/-! A disk certificate for an arbitrary integral upper bound on 20|K|.
The walk has 21 available halvings, hence covers the full range up to
squared modulus one million. -/
namespace Paper20
open Paper7

private def divides (c k : GInt) : Bool := (divmodNearest k c).2 == (0,0)

private def test (c k : GInt) (target : ℤ) : Bool :=
  if 2*gnorm k > gnorm c then true else
  match gridLong c k with
  | none => true
  | some v => 5 * |v| ≤ target ||
    divides c (gsub k (-1,0)) || divides c (gsub k (0,1)) || divides c (gsub k (0,-1)) ||
    divides c (gsub (gmul (0,2) k) (1,0)) || divides c (gsub (gmul (0,-2) k) (1,0))

def exactDisk (c : GInt) (n : ℕ) (target : ℤ) : Bool :=
  let axis := (List.range (2*n+1)).map fun i => (i:ℤ)-(n:ℤ)
  decide (gnorm c < 2 * ((n:ℤ)+1)^2) && axis.all fun i => axis.all fun j => test c (i,j) target

private lemma grid_axes (c k : GInt) (n : ℕ) (target : ℤ) (hg : exactDisk c n target = true)
    (hk : 2 * gnorm k ≤ gnorm c) :
    test c k target = true := by
  simp only [exactDisk, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hs,hg⟩ := hg
  have member : ∀ x : ℤ, x*x ≤ gnorm k →
      x ∈ (List.range (2*n+1)).map fun i => (i:ℤ)-(n:ℤ) := by
    intro x hx
    have hlo : -(n:ℤ) ≤ x := by
      by_contra! h
      have hy : x ≤ -(n:ℤ) - 1 := by omega
      nlinarith
    have hhi : x ≤ (n:ℤ) := by
      by_contra! h
      have hy : (n:ℤ) + 1 ≤ x := by omega
      nlinarith
    rw [List.mem_map]
    refine ⟨x + n, ?_, by omega⟩
    simp
    exact ⟨(x + n).toNat, by omega, by omega⟩
  have hx := member k.1 (by unfold gnorm; nlinarith)
  have hy := member k.2 (by unfold gnorm; nlinarith)
  exact List.all_eq_true.mp (List.all_eq_true.mp hg _ hx) _ hy


private lemma grid_div {c x : GInt} (h : divides c x = true) : GDiv c x := by
  have h0 : (divmodNearest x c).2 = (0,0) := beq_iff_eq.mp h
  have he := divmodNearest_spec x c
  rw [h0, gadd_zero] at he
  exact ⟨_, he.symm⟩

private lemma grid_class {a c k : GInt} (hk : GCong c a k) (u : GInt)
    (hu : divides c (gsub k u) = true) : GCong c a u := by
  obtain ⟨q, hq⟩ := hk
  obtain ⟨r, hr⟩ := grid_div hu
  refine ⟨gadd q r, ?_⟩
  rw [add_gmul, ← hq, ← hr]
  ext <;> (simp only [gadd, gsub]; ring)

private lemma grid_inverse {a c k : GInt} (hk : GCong c a k) (u : GInt)
    (hu : divides c (gsub (gmul u k) (1,0)) = true) : GInvCong c a u := by
  obtain ⟨q, hq⟩ := hk
  obtain ⟨r, hr⟩ := grid_div hu
  refine ⟨gadd (gmul u q) r, ?_⟩
  rw [add_gmul, gmul_assoc, ← hq, ← hr]
  ext <;> (simp only [gadd, gsub, gmul]; ring)


theorem exact_disk_sound (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hnot : ¬ InS5 M.a M.c) (hu : gnorm M.c ≤ 1000000)
    (n : ℕ) (target : ℤ) (hd : exactDisk M.c n target = true) :
    20 * |KPlusMat M| ≤ target := by
  have hn : M.c ≠ (0,0) := by
    intro h
    rw [h] at hc
    revert hc
    decide
  let k := (divmodNearest M.a M.c).2
  have hk : 2 * gnorm k ≤ gnorm M.c :=
    divmodNearest_norm_le M.a M.c hn
  have hclass : GCong M.c M.a k := by
    refine ⟨(divmodNearest M.a M.c).1, ?_⟩
    have he := divmodNearest_spec M.a M.c
    change gadd _ k = M.a at he
    conv_lhs => rw [← he]
    ext <;> simp [gsub, gadd]
  have hv := grid_axes _ _ _ _ hd hk
  unfold test at hv
  rw [ite_eq_right (not_lt.mpr hk)] at hv
  have heval := gridLong_eq M ha hc hu k hclass
  simp only [heval, Bool.or_eq_true, decide_eq_true_eq,
    abs_mul, abs_of_pos (by decide : (0:ℤ) < 4), or_assoc] at hv
  rcases hv with hlt | h1 | h2 | h3 | h4 | h5
  · omega
  · exact absurd (Or.inl (grid_class hclass _ h1)) hnot
  · exact absurd (Or.inr (Or.inl (grid_class hclass _ h2))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inl (grid_class hclass _ h3)))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (grid_inverse hclass _ h4))))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (grid_inverse hclass _ h5))))) hnot

end Paper20
