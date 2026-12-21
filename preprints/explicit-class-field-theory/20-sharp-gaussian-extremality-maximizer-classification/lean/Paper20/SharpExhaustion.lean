import Paper20.SharpRows

/-! Exhaustion of the exceptional maximizers. The signed value of the symbol
and the congruence class must match the same row of the census. -/
namespace Paper20
open Paper7

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def exDiv (c k : GInt) : Bool := (divmodNearest k c).2 == (0,0)

private def exVerify (c k : GInt) : Bool :=
  if 2 * gnorm k > gnorm c then true else
  match gridValue c k with
  | none => true
  | some v => if |v| = 4 * MVal c then
      exDiv c (gsub k (-1,0)) || exDiv c (gsub k (0,1)) || exDiv c (gsub k (0,-1)) ||
      exDiv c (gsub (gmul (0,2) k) (1,0)) || exDiv c (gsub (gmul (0,-2) k) (1,0)) ||
      sporadicRows.any fun row =>
        row.1 == c && v == 4 * row.2.2 && exDiv c (gsub k row.2.1)
    else true

private def exAxis (n : ℕ) : List ℤ :=
  (List.range (2*n+1)).map fun i : ℕ => (i:ℤ)-(n:ℤ)

private def exModulus (c : GInt) : Bool :=
  if IsPrimary c ∧ 5 ≤ gnorm c ∧ (MVal c ≤ 3 ∨ c = (17,0)) then
    (exAxis 12).all fun i => (exAxis 12).all fun j => exVerify c (i,j)
  else true

private def exGrid : Bool :=
  (exAxis 17).all fun r => (exAxis 17).all fun s => exModulus (r,s)

set_option maxHeartbeats 20000000 in
private lemma exGrid_eq : exGrid = true := by decide +kernel

private lemma exAxes {c : GInt} {n : ℕ} (h : gnorm c < ((n:ℤ)+1)^2) :
    c.1 ∈ exAxis n ∧ c.2 ∈ exAxis n := by
  have member : ∀ x : ℤ, x*x ≤ gnorm c → x ∈ exAxis n := by
    intro x hx
    have hlo : -(n:ℤ) ≤ x := by
      by_contra! h'
      have hy : x ≤ -(n:ℤ) - 1 := by omega
      nlinarith
    have hhi : x ≤ (n:ℤ) := by
      by_contra! h'
      have hy : (n:ℤ) + 1 ≤ x := by omega
      nlinarith
    rw [exAxis, List.mem_map]
    exact ⟨(x + n).toNat, by rw [List.mem_range]; omega, by omega⟩
  exact ⟨member _ (by unfold gnorm; nlinarith), member _ (by unfold gnorm; nlinarith)⟩

private lemma exBound (c : GInt) (hc : IsPrimary c)
    (hsmall : MVal c ≤ 3 ∨ c = (17,0)) : gnorm c ≤ 289 := by
  rcases hsmall with h | rfl
  · have hM : (MVal c : ℝ) ≤ 3 := by exact_mod_cast h
    have hroot : Real.sqrt (gnorm c : ℝ) ≤ 13 := by linarith [MVal_lower_bound c hc]
    have hn : (gnorm c : ℝ) ≤ 289 := by linarith [(Real.sqrt_le_iff.mp hroot).2]
    exact_mod_cast hn
  · decide

private lemma exCheck (c k : GInt) (hc : IsPrimary c) (hN : 5 ≤ gnorm c)
    (hsmall : MVal c ≤ 3 ∨ c = (17,0)) (hu : gnorm c ≤ 289)
    (hk : 2 * gnorm k ≤ gnorm c) : exVerify c k = true := by
  obtain ⟨hx,hy⟩ := exAxes (c := c) (n := 17) (by norm_num; omega)
  obtain ⟨hi,hj⟩ := exAxes (c := k) (n := 12) (by norm_num; omega)
  have he : exModulus c = true :=
    List.all_eq_true.mp (List.all_eq_true.mp exGrid_eq _ hx) _ hy
  rw [exModulus, ite_eq_left ⟨hc, hN, hsmall⟩] at he
  exact List.all_eq_true.mp (List.all_eq_true.mp he _ hi) _ hj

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

/-- Every maximizer outside S₅ in the remaining small range belongs to the
signed list of exceptional classes. -/
theorem sharp_exhaustion (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) (hmax : |KPlusMat M| = MVal M.c)
    (hsmall : MVal M.c ≤ 3 ∨ M.c = (17,0)) :
    ∃ k, (M.c,k,KPlusMat M) ∈ sporadicRows ∧ GCong M.c M.a k := by
  let k := (divmodNearest M.a M.c).2
  have hk : 2 * gnorm k ≤ gnorm M.c :=
    divmodNearest_norm_le M.a M.c ((gnorm_pos_iff M.c).mp (by omega))
  have hclass : GCong M.c M.a k := by
    refine ⟨(divmodNearest M.a M.c).1, ?_⟩
    have he := divmodNearest_spec M.a M.c
    change gadd _ k = M.a at he
    conv_lhs => rw [← he]
    ext <;> simp [gsub, gadd]
  have hu := exBound M.c hc hsmall
  have hv := exCheck _ _ hc hN hsmall hu hk
  unfold exVerify at hv
  rw [ite_eq_right (not_lt.mpr hk)] at hv
  have heval := gridValue_eq M ha hc (by omega) k hclass
  simp only [heval, Bool.or_eq_true, abs_mul, abs_of_pos (by decide : (0:ℤ) < 4),
    hmax, ite_true, or_assoc] at hv
  rcases hv with h1 | h2 | h3 | h4 | h5 | hrow
  · exact absurd (Or.inl (ex_class hclass _ h1)) hnot
  · exact absurd (Or.inr (Or.inl (ex_class hclass _ h2))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inl (ex_class hclass _ h3)))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (ex_inverse hclass _ h4))))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (ex_inverse hclass _ h5))))) hnot
  · obtain ⟨⟨c',k',v⟩, hmem, he⟩ := List.any_eq_true.mp hrow
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at he
    obtain ⟨hec, hev, hed⟩ := he
    refine ⟨k', ?_, ex_class hclass _ hed⟩
    rw [← hec, show KPlusMat M = v by omega]
    exact hmem

end Paper20
