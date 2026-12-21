import Paper20.SharpRows

/-!
The sporadic table consists of signed residue classes. For each row we check
a Bézout identity, lift the residue to a primary column, and recover the
signed value by the certified Euclidean evaluator. Nonmembership in S₅ and
distinctness are both tested modulo the Gaussian modulus.
-/

namespace Paper20
open Paper7

-- Only a witness generator. Acceptance requires checking the identity itself.
private def bezoutRows : ℕ → GInt → GInt → GInt × GInt
  | 0, _, _ => ((0,0), (0,0))
  | t+1, a, b =>
    if b == (0,0) then (gconj a, (0,0))
    else
      let qr := divmodNearest a b
      let w := bezoutRows t b qr.2
      (w.2, gsub w.1 (gmul qr.1 w.2))

-- If c divides z, both coordinates of z * conj(c) vanish modulo N(c).
private def separated (c z : GInt) : Bool :=
  let w := gmul z (gconj c)
  w.1 % gnorm c != 0 || w.2 % gnorm c != 0

private lemma separated_sound {c z : GInt} (h : separated c z = true) : ¬ GDiv c z := by
  rintro ⟨q, rfl⟩
  simp only [separated, gmul_assoc, gmul_conj_self] at h
  simp [gmul] at h

private def checkRow (row : GInt × GInt × ℤ) : Bool :=
  let (c,k,v) := row
  let w := bezoutRows 12 k c
  decide (IsPrimary c) && decide (5 ≤ gnorm c) && decide (gnorm c ≤ 289) &&
  |v| == MVal c && gadd (gmul k w.1) (gmul c w.2) == (1,0) &&
  separated c (gsub k (-1,0)) && separated c (gsub k (0,1)) &&
  separated c (gsub k (0,-1)) &&
  separated c (gsub (gmul (0,2) k) (1,0)) &&
  separated c (gsub (gmul (0,-2) k) (1,0)) &&
  gridValue c k == some (4*v)

set_option maxHeartbeats 1000000 in
private lemma rows_ok : sporadicRows.all checkRow = true := by decide

private lemma row_not_congruent {c a k u : GInt} (ha : GCong c a k)
    (hu : separated c (gsub k u) = true) : ¬ GCong c a u := by
  obtain ⟨p,hp⟩ := ha
  rintro ⟨q,hq⟩
  apply separated_sound hu
  refine ⟨gsub q p, ?_⟩
  rw [gmul_comm, gmul_sub, gmul_comm c q, gmul_comm c p, ← hq, ← hp]
  ext <;> (simp only [gsub]; ring)

private lemma row_not_inverse {c a k u : GInt} (ha : GCong c a k)
    (hu : separated c (gsub (gmul u k) (1,0)) = true) : ¬ GInvCong c a u := by
  obtain ⟨p,hp⟩ := ha
  rintro ⟨q,hq⟩
  apply separated_sound hu
  refine ⟨gsub q (gmul u p), ?_⟩
  rw [gmul_comm (gsub q (gmul u p)) c, gmul_sub, gmul_comm c q, gmul_comm c (gmul u p),
      gmul_assoc, ← hq, ← hp]
  ext <;> (simp only [gsub, gmul]; ring)

/-- Every signed row is attained by a primary lift outside the five special classes. -/
theorem sharp_witnesses (c k : GInt) (v : ℤ) (h : (c,k,v) ∈ sporadicRows) :
    IsPrimary c ∧ 5 ≤ gnorm c ∧ gnorm c ≤ 289 ∧ |v| = MVal c ∧
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a k ∧
      ¬ InS5 M.a c ∧ KPlusMat M = v := by
  have ht := List.all_eq_true.mp rows_ok _ h
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at ht
  obtain ⟨hc,hl,hh,hv,hbez,h1,h2,h3,h4,h5,hval⟩ := ht
  have hunit : ∃ d : GInt, GInvCong c k d := by
    refine ⟨(bezoutRows 12 k c).1, gneg (bezoutRows 12 k c).2, ?_⟩
    rw [← hbez]
    ext <;> (simp only [gneg, gsub, gmul, gadd]; ring)
  obtain ⟨M, ha, he, hk⟩ := lift_coprime_to_primary_SL2 c k hc hunit
  refine ⟨hc,hl,hh,hv,M,ha,he,hk,?_,?_⟩
  · rintro (h' | h' | h' | h' | h')
    · exact row_not_congruent hk h1 h'
    · exact row_not_congruent hk h2 h'
    · exact row_not_congruent hk h3 h'
    · exact row_not_inverse hk h4 h'
    · exact row_not_inverse hk h5 h'
  · have eval := gridValue_eq M ha (he.symm ▸ hc) (by rw [he]; omega) k (he.symm ▸ hk)
    rw [he, hval] at eval
    have := Option.some.inj eval
    omega

/-- Count the moduli and the classes, ruling out different representatives
of the same residue even if their signed values were to differ. -/
theorem sharp_counts :
    sporadicRows.length = 36 ∧ (sporadicRows.map Prod.fst).dedup.length = 13 ∧
    sporadicRows.Pairwise (fun p q => p.1 = q.1 → ¬ GCong p.1 p.2.1 q.2.1) := by
  have h : sporadicRows.Pairwise
      (fun p q => p.1 = q.1 → separated p.1 (gsub p.2.1 q.2.1) = true) := by decide
  exact ⟨by decide, by decide, h.imp (fun hp he => separated_sound (hp he))⟩

end Paper20
