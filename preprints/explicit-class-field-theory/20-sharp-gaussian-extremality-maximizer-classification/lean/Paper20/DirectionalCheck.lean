import Paper20.DirectionalGrid

/-! A disk check supplies both the directional and the radial comparison.
The latter is kept in squared integer form until the final theorem. -/
namespace Paper20
open Paper7

private def exDiv (c k : GInt) : Bool := (divmodNearest k c).2 == (0,0)

private lemma ex_div {c x : GInt} (h : exDiv c x = true) : GDiv c x := by
  have h0 : (divmodNearest x c).2 = (0,0) := beq_iff_eq.mp h
  have he := divmodNearest_spec x c
  rw [h0, gadd_zero] at he
  exact ⟨_, he.symm⟩

private lemma ex_class {a c k : GInt} (hk : GCong c a k) (u : GInt)
    (hu : exDiv c (gsub k u) = true) : GCong c a u := by
  obtain ⟨q, hq⟩ := hk
  obtain ⟨r, hr⟩ := ex_div hu
  refine ⟨gadd q r, ?_⟩
  rw [add_gmul, ← hq, ← hr]
  ext <;> (simp only [gadd, gsub]; ring)

private lemma ex_inverse {a c k : GInt} (hk : GCong c a k) (u : GInt)
    (hu : exDiv c (gsub (gmul u k) (1,0)) = true) : GInvCong c a u := by
  obtain ⟨q, hq⟩ := hk
  obtain ⟨r, hr⟩ := ex_div hu
  refine ⟨gadd (gmul u q) r, ?_⟩
  rw [add_gmul, gmul_assoc, ← hq, ← hr]
  ext <;> (simp only [gadd, gsub, gmul]; ring)


private lemma disk_axes (c k : GInt) (n : ℕ) (hg : dirDisk (c,n) = true)
    (hk : 2 * gnorm k ≤ gnorm c) :
    (
      if 2*gnorm k > gnorm c then true else
      match gridValue c k with
      | none => true
      | some v =>
        let w := 5*|v|
        (decide (w ≤ dirTarget c) &&
          (decide (w < 16 ∨ (w-16)^2 < 20*gnorm c) ||
           [(1,1),(1,-1),(-1,1),(-1,-1),(2,0),(-2,0)].any fun u =>
             exDiv c (gsub (gmul u k) (1,0)))) ||
        exDiv c (gsub k (-1,0)) || exDiv c (gsub k (0,1)) || exDiv c (gsub k (0,-1)) ||
        exDiv c (gsub (gmul (0,2) k) (1,0)) || exDiv c (gsub (gmul (0,-2) k) (1,0))) = true := by
  unfold dirDisk at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hs,hg⟩ := hg
  have hs : gnorm c < 2*((n:ℤ)+1)^2 := of_decide_eq_true hs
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



/-- The reduction disk covers the residue class of every primary numerator. -/
theorem dir_disk_sound (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (hnot : ¬ InS5 M.a M.c) (hu : gnorm M.c ≤ 2025)
    (n : ℕ) (hd : dirDisk (M.c,n) = true) :
    20*|KPlusMat M| ≤ dirTarget M.c ∧ (¬ InTwelve M.a M.c →
      20*|KPlusMat M| < 16 ∨ (20*|KPlusMat M|-16)^2 < 20*gnorm M.c) := by
  let k := (divmodNearest M.a M.c).2
  have hk : 2 * gnorm k ≤ gnorm M.c :=
    divmodNearest_norm_le M.a M.c ((gnorm_pos_iff M.c).mp (by omega))
  have hclass : GCong M.c M.a k := by
    refine ⟨(divmodNearest M.a M.c).1, ?_⟩
    have he := divmodNearest_spec M.a M.c
    change gadd _ k = M.a at he
    conv_lhs => rw [← he]
    ext <;> simp [gsub, gadd]
  have hv := disk_axes _ _ _ hd hk
  rw [ite_eq_right (not_lt.mpr hk), gridValue_eq M ha hc hu k hclass] at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, abs_mul,
    abs_of_pos (by decide : (0:ℤ)<4), or_assoc, ← mul_assoc, show (5:ℤ)*4 = 20 by decide] at hv
  rcases hv with ⟨ht,hv⟩ | h1 | h2 | h3 | h4 | h5
  · refine ⟨ht, fun h => ?_⟩
    rcases hv with hrad | hrad | hrest
    · exact Or.inl hrad
    · exact Or.inr hrad
    obtain ⟨u,hmem,he⟩ := List.any_eq_true.mp hrest
    have hu : gnorm u = 2 ∨ gnorm u = 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact absurd (Or.inr (Or.inr ⟨u,hu,ex_inverse hclass u he⟩)) h
  · exact absurd (Or.inl (ex_class hclass _ h1)) hnot
  · exact absurd (Or.inr (Or.inl (ex_class hclass _ h2))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inl (ex_class hclass _ h3)))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (ex_inverse hclass _ h4))))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (ex_inverse hclass _ h5))))) hnot

end Paper20
