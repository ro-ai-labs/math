import Lean
import Paper20

open Lean Paper7

/-- Strict axiom, inventory, pure-kernel (`by decide`) Paper 07 table equality proofs
    (`AuditTable.Paper7.*_eq`), 100% mechanically-linked structural public-definition pinning
    (`AuditPin.*_pin`: exact binder count, binder metadata `BinderInfo`, and binder types
    matching `defInfo.type`, exact LHS target application `dname x₁ … xₖ` or complete 4-field
    `.a/.b/.c/.d` projection coverage, transitive non-self-reference of `dname` across
    audit-local aliases and `Paper20` definitions for all 45 non-recursive defs, and exact
    `Paper20.egcdG.eq_def` match for recursive `egcdG`), and 100% mechanically-linked typed
    signature-stability audit (`AuditSig.*_sig`) across all declarations in `Paper20`.
    Run via `scripts/run_audit.sh` (which executes `lake build`, enforces zero `Paper20/` warnings,
    runs `lake env lean scripts/Audit.lean` under `set -euo pipefail`, and verifies exactly one
    exact `AUDIT INVENTORY OK` record before printing `AUDIT PASS`). -/
def expectedTheorems : List Name := [
  -- Module 1: StateCocycle384 (54)
  `Paper20.idx8_gconj,
  `Paper20.isOdd8_iff_gnorm_odd,
  `Paper20.SL2Mod8.ext,
  `Paper20.SL2Mod8.mul_assoc,
  `Paper20.SL2Mod8.one_mul,
  `Paper20.SL2Mod8.mul_one,
  `Paper20.SL2Mod8.act_one,
  `Paper20.SL2Mod8.act_mul,
  `Paper20.SL2Mod8.conjMat8_mul,
  `Paper20.SL2Mod8.card_SL2Mod8,
  `Paper20.mod8_one,
  `Paper20.mod8_S,
  `Paper20.mod8_T,
  `Paper20.mod8_Dm1,
  `Paper20.mod8_Di,
  `Paper20.mod8_Dmi,
  `Paper20.mod8_mul,
  `Paper20.act_mod8,
  `Paper20.mod8_conjMat,
  `Paper20.conjMat_mul,
  `Paper20.conjMat_S,
  `Paper20.conjMat_T,
  `Paper20.W128g_one,
  `Paper20.W128g_mul,
  `Paper20.W128g_S_exact,
  `Paper20.W128g_T_exact,
  `Paper20.sVal4_bound,
  `Paper20.LVal4_norm_bound,
  `Paper20.LVal4_odd_odd_zero,
  `Paper20.LVal4_one_zero,
  `Paper20.LVal4_mul_T,
  `Paper20.LVal4_mul_Dm1,
  `Paper20.LVal4_mul_Di,
  `Paper20.LVal4_mul_Dmi,
  `Paper20.W128g_eq_32_W4g,
  `Paper20.W4g_one_mat,
  `Paper20.W4g_S,
  `Paper20.W4g_T,
  `Paper20.W4g_mul,
  `Paper20.W4g_one_eq_four_KPlus,
  `Paper20.W4g_Du_zero,
  `Paper20.W4g_left_S,
  `Paper20.W4g_left_Di,
  `Paper20.W4g_conj,
  `Paper20.card_orbitReps48,
  `Paper20.W4g_leftSym_action,
  `Paper20.LVal4_leftSym_action,
  `Paper20.exists_orbitRep48,
  `Paper20.allSL2Mod8_length,
  `Paper20.mem_allSL2Mod8,
  `Paper20.allSL2Mod8_nodup,
  `Paper20.sVal4_counts_exact,
  `Paper20.LVal4_counts_exact,
  `Paper20.orbit_partition_384,
  -- Module 2: NormalizedRemainder (35)
  `Paper20.L4_add,
  `Paper20.L4_sub,
  `Paper20.L4_neg,
  `Paper20.L4_smul_int,
  `Paper20.L4_mul_T,
  `Paper20.L4_mul_Dm1,
  `Paper20.L4_mul_Di,
  `Paper20.L4_mul_Dmi,
  `Paper20.L4_conj,
  `Paper20.L4_leftSym,
  `Paper20.L4_one,
  `Paper20.L4_odd_odd_zero,
  `Paper20.L4_sq_le,
  `Paper20.abs_L4_le_two_sqrt,
  `Paper20.F4N_mul_T_right,
  `Paper20.F4N_T_mul_left,
  `Paper20.F4N_eq_of_same_col,
  `Paper20.F4N_mul_Dm1_right,
  `Paper20.F4N_mul_Di_right,
  `Paper20.F4N_mul_Dmi_right,
  `Paper20.F4N_conj,
  `Paper20.F4N_leftSym,
  `Paper20.FReal_S_recurrence,
  `Paper20.F4N_base_le_20,
  `Paper20.F4N_bound_N1,
  `Paper20.F4N_bound_N2,
  `Paper20.F4N_bound_N4,
  `Paper20.F4N_bound_N5,
  `Paper20.abs_FReal_bound_N1,
  `Paper20.abs_FReal_bound_N2,
  `Paper20.abs_FReal_bound_N4,
  `Paper20.abs_FReal_bound_N5,
  `Paper20.FReal_global_bound,
  `Paper20.F4N_global_bound,
  `Paper20.F4N_sharp_attained_N1_N2_N4_N5,
  -- Module 3: ShortestVectorSplitting (11)
  `Paper20.egcdG_spec,
  `Paper20.exists_short_gaussian_vector,
  `Paper20.short_vector_both_nonzero,
  `Paper20.KPlus_splitting_identity,
  `Paper20.KPlus_splitting_bound,
  `Paper20.even_rprime_odd_col,
  `Paper20.splitting_even_rprime_bound,
  `Paper20.norm2_norm2_impossible,
  `Paper20.even_rprime_norm1_le_one,
  `Paper20.splitting_bound_norm5,
  `Paper20.splitting_bound_generic,
  -- Module 4: ClosedFormsAndClassification (33)
  `Paper20.MVal_lower_bound,
  `Paper20.idx8_rep8G,
  `Paper20.matInvWitness_col1,
  `Paper20.W4g_matInvWitness,
  `Paper20.KPlusMat_eq_of_cong,
  `Paper20.GDiv_cancel_two,
  `Paper20.GDiv_cancel_of_norm124,
  `Paper20.matInvWitness_valid,
  `Paper20.KPlus_unit_exact,
  `Paper20.KPlus_norm2_inv_exact,
  `Paper20.KPlus_norm4_inv_exact,
  `Paper20.MVal_attained_on_units,
  `Paper20.exists_S5_witnesses,
  `Paper20.KPlus_pm2i_bound,
  `Paper20.KPlus_nonS5_norm24_bound,
  `Paper20.KPlus_nonS5_norm24_lt_M,
  `Paper20.s5_pairwise_distinct,
  `Paper20.LVal4_seven_values,
  `Paper20.L4_norm5_sharp_bound,
  `Paper20.sharp_extremality_and_classification_master,
  `Paper20.sharp_gaussian_extremality_large,
  `Paper20.maximizer_classification_large,
  `Paper20.maximizer_iff_large,
  `Paper20.maximizer_purely_unit_of_abs_s_ge_4,
  `Paper20.maximizer_five_regimes_large,
  `Paper20.second_tier_four_fifths_upper_all,
  `Paper20.second_tier_four_fifths_attained,
  `Paper20.second_tier_strict_gap_large,
  `Paper20.lift_coprime_to_primary_SL2,
  `Paper20.exists_unique_KPlus_of_coprime,
  `Paper20.one_not_in_S5_of_gnorm_gt_5,
  `Paper20.second_tier_asymptotic_four_fifths,
  `Paper20.second_tier_limsup_eq_four_fifths
]

def expectedPublicDefs : List Name := [
  `Paper20.isDet1,
  `Paper20.conj8,
  `Paper20.isOdd8,
  `Paper20.SL2Mod8.one,
  `Paper20.SL2Mod8.S,
  `Paper20.SL2Mod8.Dm1,
  `Paper20.SL2Mod8.Di,
  `Paper20.SL2Mod8.Dmi,
  `Paper20.SL2Mod8.J,
  `Paper20.SL2Mod8.T,
  `Paper20.SL2Mod8.mul,
  `Paper20.SL2Mod8.act,
  `Paper20.SL2Mod8.conjMat8,
  `Paper20.SL2Mod8.countDet1Cell,
  `Paper20.SL2Mod8.countDet1Row,
  `Paper20.SL2Mod8.countDet1,
  `Paper20.mod8,
  `Paper20.conjMat,
  `Paper20.deltaS,
  `Paper20.sVal4,
  `Paper20.lPair,
  `Paper20.L4Col1,
  `Paper20.L1Val4,
  `Paper20.LiVal4,
  `Paper20.W128g,
  `Paper20.W4g,
  `Paper20.leftSymGroup,
  `Paper20.orbitReps48,
  `Paper20.L4,
  `Paper20.F4N,
  `Paper20.FReal,
  `Paper20.baseBoundSq,
  `Paper20.egcdG,
  `Paper20.MVal,
  `Paper20.eps4,
  `Paper20.delta2Twice,
  `Paper20.GDiv,
  `Paper20.GCong,
  `Paper20.GInvCong,
  `Paper20.InS5,
  `Paper20.InUnits3,
  `Paper20.rep8G,
  `Paper20.matPn,
  `Paper20.matInvWitness,
  `Paper20.allSL2Mod8,
  `Paper20.secondTierTailSup
]

def expectedCompilerAuxDefs : List Name := [
  `Paper20.KPlus_nonS5_norm24_lt_M.match_1_5,
  `Paper20.SL2Mod8.casesOn,
  `Paper20.SL2Mod8.ctorIdx,
  `Paper20.SL2Mod8.mk.noConfusion,
  `Paper20.SL2Mod8.noConfusion,
  `Paper20.SL2Mod8.noConfusionType,
  `Paper20.SL2Mod8.recOn,
  `Paper20.conj8.match_1,
  `Paper20.deltaS.match_1,
  `Paper20.instDecidableEqSL2Mod8,
  `Paper20.instDecidableEqSL2Mod8.decEq,
  `Paper20.instDecidableEqSL2Mod8.decEq.match_1,
  `Paper20.maximizer_five_regimes_large.match_1_21,
  `Paper20.maximizer_five_regimes_large.match_1_60,
  `Paper20.maximizer_five_regimes_large.match_1_66,
  `Paper20.one_not_in_S5_of_gnorm_gt_5.match_1_1,
  `Paper20.rep8G.match_1,
  `Paper20.s5_pairwise_distinct.match_1_1,
  `Paper20.s5_pairwise_distinct.match_1_11,
  `Paper20.s5_pairwise_distinct.match_1_13,
  `Paper20.s5_pairwise_distinct.match_1_15,
  `Paper20.s5_pairwise_distinct.match_1_17,
  `Paper20.s5_pairwise_distinct.match_1_19,
  `Paper20.s5_pairwise_distinct.match_1_21,
  `Paper20.s5_pairwise_distinct.match_1_3,
  `Paper20.s5_pairwise_distinct.match_1_5,
  `Paper20.s5_pairwise_distinct.match_1_7,
  `Paper20.s5_pairwise_distinct.match_1_9,
  `Paper20.second_tier_four_fifths_attained.match_1_9
]

def expectedCompilerAuxThms : List Name := [
  `Paper20.L1Val4.eq_1,
  `Paper20.L4.eq_1,
  `Paper20.LiVal4.eq_1,
  `Paper20.SL2Mod8.Di.eq_1,
  `Paper20.SL2Mod8.Dm1.eq_1,
  `Paper20.SL2Mod8.Dmi.eq_1,
  `Paper20.SL2Mod8.S.eq_1,
  `Paper20.SL2Mod8.T.eq_1,
  `Paper20.SL2Mod8.conjMat8.eq_1,
  `Paper20.SL2Mod8.det_eq,
  `Paper20.SL2Mod8.ext_iff,
  `Paper20.SL2Mod8.mk.congr_simp,
  `Paper20.SL2Mod8.mk.inj,
  `Paper20.SL2Mod8.mk.injEq,
  `Paper20.SL2Mod8.mk.sizeOf_spec,
  `Paper20.SL2Mod8.mul.eq_1,
  `Paper20.W128g.eq_1,
  `Paper20.conjMat.eq_1,
  `Paper20.egcdG.eq_def,
  `Paper20.leftSymGroup.eq_1,
  `Paper20.matInvWitness.eq_1,
  `Paper20.matPn.eq_1,
  `Paper20.mod8.eq_1,
  `Paper20.sVal4.eq_1
]

def allowedAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

section AuditPin

open Paper20

-- === Mechanically-Linked Public Mathematical Definition Pinning (46/46) ===

theorem AuditPin.Paper20.isDet1_pin (a b c d : Fin 8) :
    isDet1 a b c d = (add8 (mul8 a d) (neg8 (mul8 b c)) == 1) := rfl

theorem AuditPin.Paper20.conj8_pin (x : Fin 8) :
    conj8 x = (match x with
      | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
      | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩
      | ⟨4, _⟩ => ⟨6, by decide⟩ | ⟨5, _⟩ => ⟨7, by decide⟩
      | ⟨6, _⟩ => ⟨4, by decide⟩ | ⟨7, _⟩ => ⟨5, by decide⟩) := by
  fin_cases x <;> rfl

theorem AuditPin.Paper20.isOdd8_pin (x : Fin 8) :
    isOdd8 x = (x == 1 || x == 3 || x == 4 || x == 6) := rfl

theorem AuditPin.Paper20.SL2Mod8.one_pin : SL2Mod8.one = ⟨1, 0, 0, 1, by decide⟩ := rfl

theorem AuditPin.Paper20.SL2Mod8.S_pin : SL2Mod8.S = ⟨0, 3, 1, 0, by decide⟩ := rfl

theorem AuditPin.Paper20.SL2Mod8.Dm1_pin : SL2Mod8.Dm1 = ⟨3, 0, 0, 3, by decide⟩ := rfl

theorem AuditPin.Paper20.SL2Mod8.Di_pin : SL2Mod8.Di = ⟨4, 0, 0, 6, by decide⟩ := rfl

theorem AuditPin.Paper20.SL2Mod8.Dmi_pin : SL2Mod8.Dmi = ⟨6, 0, 0, 4, by decide⟩ := rfl

theorem AuditPin.Paper20.SL2Mod8.J_pin : SL2Mod8.J = ⟨0, 4, 4, 0, by decide⟩ := rfl

theorem AuditPin.Paper20.SL2Mod8.T_pin (q : Fin 8) : SL2Mod8.T q = ⟨1, q, 0, 1, by revert q; decide⟩ := rfl

theorem AuditPin.Paper20.SL2Mod8.mul_pin (g1 g2 : SL2Mod8) :
    (g1.mul g2).a = add8 (mul8 g1.a g2.a) (mul8 g1.b g2.c) ∧
    (g1.mul g2).b = add8 (mul8 g1.a g2.b) (mul8 g1.b g2.d) ∧
    (g1.mul g2).c = add8 (mul8 g1.c g2.a) (mul8 g1.d g2.c) ∧
    (g1.mul g2).d = add8 (mul8 g1.c g2.b) (mul8 g1.d g2.d) := ⟨rfl, rfl, rfl, rfl⟩

theorem AuditPin.Paper20.SL2Mod8.act_pin (g : SL2Mod8) (uv : Fin 8 × Fin 8) :
    g.act uv = (add8 (mul8 g.a uv.1) (mul8 g.c uv.2),
                add8 (mul8 g.b uv.1) (mul8 g.d uv.2)) := rfl

theorem AuditPin.Paper20.SL2Mod8.conjMat8_pin (g : SL2Mod8) :
    g.conjMat8.a = conj8 g.a ∧ g.conjMat8.b = conj8 g.b ∧
    g.conjMat8.c = conj8 g.c ∧ g.conjMat8.d = conj8 g.d := ⟨rfl, rfl, rfl, rfl⟩

theorem AuditPin.Paper20.SL2Mod8.countDet1Cell_pin (a b : Fin 8) :
    SL2Mod8.countDet1Cell a b =
      (List.finRange 8).foldl (fun acc3 c =>
        (List.finRange 8).foldl (fun acc4 d =>
          if isDet1 a b c d then acc4 + 1 else acc4) acc3) 0 := rfl

theorem AuditPin.Paper20.SL2Mod8.countDet1Row_pin (a : Fin 8) :
    SL2Mod8.countDet1Row a =
      SL2Mod8.countDet1Cell a 0 + SL2Mod8.countDet1Cell a 1 +
      SL2Mod8.countDet1Cell a 2 + SL2Mod8.countDet1Cell a 3 +
      SL2Mod8.countDet1Cell a 4 + SL2Mod8.countDet1Cell a 5 +
      SL2Mod8.countDet1Cell a 6 + SL2Mod8.countDet1Cell a 7 := rfl

theorem AuditPin.Paper20.SL2Mod8.countDet1_pin :
    SL2Mod8.countDet1 =
      SL2Mod8.countDet1Row 0 + SL2Mod8.countDet1Row 1 +
      SL2Mod8.countDet1Row 2 + SL2Mod8.countDet1Row 3 +
      SL2Mod8.countDet1Row 4 + SL2Mod8.countDet1Row 5 +
      SL2Mod8.countDet1Row 6 + SL2Mod8.countDet1Row 7 := rfl

theorem AuditPin.Paper20.mod8_pin (M : SL2Zi) :
    (mod8 M).a = idx8 M.a ∧ (mod8 M).b = idx8 M.b ∧
    (mod8 M).c = idx8 M.c ∧ (mod8 M).d = idx8 M.d := ⟨rfl, rfl, rfl, rfl⟩

theorem AuditPin.Paper20.conjMat_pin (M : SL2Zi) :
    (conjMat M).a = gconj M.a ∧ (conjMat M).b = gconj M.b ∧
    (conjMat M).c = gconj M.c ∧ (conjMat M).d = gconj M.d := ⟨rfl, rfl, rfl, rfl⟩

theorem AuditPin.Paper20.deltaS_pin (x : Fin 8) :
    deltaS x = (match x.1 with | 4 => -1 | 6 => 1 | _ => 0) := rfl

theorem AuditPin.Paper20.sVal4_pin (g : SL2Mod8) :
    sVal4 g = deltaS (mul8 g.a g.b) + deltaS (mul8 g.c g.d) := rfl

theorem AuditPin.Paper20.lPair_pin (odd ev : Fin 8) :
    lPair odd ev =
      (let sgn : ℤ := if odd == 1 || odd == 3 then 1 else if odd == 4 || odd == 6 then -1 else 0
       if sgn == 0 then (0, 0)
       else if ev == 2 then (0, 2 * sgn)
       else if ev == 5 then (-1, sgn)
       else if ev == 7 then (1, sgn)
       else (0, 0)) := rfl

theorem AuditPin.Paper20.L4Col1_pin (a c : Fin 8) :
    L4Col1 a c = ((lPair a c).1 + (lPair c a).1, (lPair a c).2 + (lPair c a).2) := rfl

theorem AuditPin.Paper20.L1Val4_pin (g : SL2Mod8) : L1Val4 g = (L4Col1 g.a g.c).1 := rfl

theorem AuditPin.Paper20.LiVal4_pin (g : SL2Mod8) : LiVal4 g = (L4Col1 g.a g.c).2 := rfl

theorem AuditPin.Paper20.W128g_pin (g : SL2Mod8) (P : SL2Zi) :
    W128g g P = sumSt11 (fun j uv => evalMat P j (g.act uv)) := rfl

theorem AuditPin.Paper20.W4g_pin (g : SL2Mod8) (P : SL2Zi) :
    W4g g P = (W128g g P).1 / 32 := rfl

theorem AuditPin.Paper20.leftSymGroup_pin :
    leftSymGroup = [
      (SL2Mod8.one, false),
      (SL2Mod8.S, false),
      (SL2Mod8.S.mul SL2Mod8.S, false),
      (SL2Mod8.S.mul (SL2Mod8.S.mul SL2Mod8.S), false),
      (SL2Mod8.Di, true),
      (SL2Mod8.Di.mul SL2Mod8.S, true),
      (SL2Mod8.Di.mul (SL2Mod8.S.mul SL2Mod8.S), true),
      (SL2Mod8.Di.mul (SL2Mod8.S.mul (SL2Mod8.S.mul SL2Mod8.S)), true)
    ] := rfl

theorem AuditPin.Paper20.orbitReps48_pin :
    orbitReps48 = [
      ⟨0, 1, 3, 0, by decide⟩, ⟨0, 1, 3, 1, by decide⟩, ⟨0, 1, 3, 2, by decide⟩, ⟨0, 1, 3, 3, by decide⟩, ⟨0, 1, 3, 4, by decide⟩, ⟨0, 1, 3, 5, by decide⟩,
      ⟨0, 1, 3, 6, by decide⟩, ⟨0, 1, 3, 7, by decide⟩, ⟨1, 0, 1, 1, by decide⟩, ⟨1, 0, 2, 1, by decide⟩, ⟨1, 0, 3, 1, by decide⟩, ⟨1, 0, 4, 1, by decide⟩,
      ⟨1, 0, 5, 1, by decide⟩, ⟨1, 0, 6, 1, by decide⟩, ⟨1, 0, 7, 1, by decide⟩, ⟨1, 1, 1, 2, by decide⟩, ⟨1, 1, 2, 3, by decide⟩, ⟨1, 1, 4, 5, by decide⟩,
      ⟨1, 1, 5, 6, by decide⟩, ⟨1, 1, 6, 7, by decide⟩, ⟨1, 1, 7, 4, by decide⟩, ⟨1, 2, 1, 3, by decide⟩, ⟨1, 2, 2, 1, by decide⟩, ⟨1, 2, 4, 3, by decide⟩,
      ⟨1, 2, 5, 1, by decide⟩, ⟨1, 2, 6, 3, by decide⟩, ⟨1, 2, 7, 1, by decide⟩, ⟨1, 3, 2, 3, by decide⟩, ⟨1, 3, 4, 7, by decide⟩, ⟨1, 3, 5, 6, by decide⟩,
      ⟨1, 3, 6, 5, by decide⟩, ⟨1, 3, 7, 4, by decide⟩, ⟨1, 4, 1, 5, by decide⟩, ⟨1, 4, 2, 3, by decide⟩, ⟨1, 4, 3, 7, by decide⟩, ⟨1, 4, 5, 4, by decide⟩,
      ⟨1, 4, 7, 6, by decide⟩, ⟨1, 5, 1, 6, by decide⟩, ⟨1, 5, 2, 1, by decide⟩, ⟨1, 5, 5, 3, by decide⟩, ⟨1, 5, 7, 3, by decide⟩, ⟨1, 6, 1, 7, by decide⟩,
      ⟨1, 6, 2, 3, by decide⟩, ⟨1, 6, 5, 4, by decide⟩, ⟨1, 6, 7, 6, by decide⟩, ⟨1, 7, 2, 1, by decide⟩, ⟨1, 7, 5, 3, by decide⟩, ⟨1, 7, 7, 3, by decide⟩
    ] := rfl

theorem AuditPin.Paper20.L4_pin (g : SL2Mod8) (z : GInt) : L4 g z = z.1 * L1Val4 g + z.2 * LiVal4 g := rfl

theorem AuditPin.Paper20.F4N_pin (g : SL2Mod8) (P : SL2Zi) :
    F4N g P =
      gnorm P.c * W4g g P - L4 g (gmul P.a (gconj P.c)) -
      L4 (g.mul (mod8 P)) (gmul P.d (gconj P.c)) := rfl

theorem AuditPin.Paper20.FReal_pin (g : SL2Mod8) (P : SL2Zi) :
    FReal g P = (F4N g P : ℝ) / (4 * (gnorm P.c : ℝ)) := rfl

theorem AuditPin.Paper20.baseBoundSq_pin (nc : ℤ) :
    baseBoundSq nc =
      (if nc == 1 then 1
       else if nc == 2 then 36
       else if nc == 4 then 576
       else if nc == 5 then 576
       else 16 * nc * nc * nc) := rfl

theorem AuditPin.Paper20.egcdG_pin (a b : GInt) :
    egcdG a b =
      (if b = (0, 0) then (a, (1, 0), (0, 0))
       else
         let qr := divmodNearest a b
         let res := egcdG b qr.2
         (res.1, res.2.2, gsub res.2.1 (gmul qr.1 res.2.2))) := egcdG.eq_def a b

theorem AuditPin.Paper20.MVal_pin (c : GInt) :
    MVal c = max (|c.2| / 2) (max (|c.1 - c.2 - 1| / 4) (|-c.1 - c.2 + 1| / 4)) := rfl

theorem AuditPin.Paper20.eps4_pin (c : GInt) :
    eps4 c = (if c.2 % 4 = 0 then 0 else 1) := rfl

theorem AuditPin.Paper20.delta2Twice_pin (c : GInt) :
    delta2Twice c =
      (if c.2 % 4 = 0 then 0
       else if ((c.1 - c.2 - 1) / 4) % 2 = 0 then 1 else -1) := rfl

theorem AuditPin.Paper20.GDiv_pin (c z : GInt) : GDiv c z = (∃ q : GInt, z = gmul q c) := rfl

theorem AuditPin.Paper20.GCong_pin (c a k : GInt) : GCong c a k = GDiv c (gsub a k) := rfl

theorem AuditPin.Paper20.GInvCong_pin (c a n : GInt) : GInvCong c a n = GDiv c (gsub (gmul n a) (1, 0)) := rfl

theorem AuditPin.Paper20.InS5_pin (a c : GInt) :
    InS5 a c =
      (GCong c a (-1, 0) ∨ GCong c a (0, 1) ∨ GCong c a (0, -1) ∨
       GInvCong c a (0, 2) ∨ GInvCong c a (0, -2)) := rfl

theorem AuditPin.Paper20.InUnits3_pin (a c : GInt) :
    InUnits3 a c = (GCong c a (-1, 0) ∨ GCong c a (0, 1) ∨ GCong c a (0, -1)) := rfl

theorem AuditPin.Paper20.rep8G_pin (k : Fin 8) :
    rep8G k =
      (match k.1 with
       | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (-1, 0)
       | 4 => (0, 1) | 5 => (1, 1) | 6 => (0, -1) | _ => (-1, 1)) := rfl

theorem AuditPin.Paper20.matPn_pin (n : GInt) :
    (matPn n).a = (-1, 0) ∧ (matPn n).b = (0, 0) ∧
    (matPn n).c = n ∧ (matPn n).d = (-1, 0) := ⟨rfl, rfl, rfl, rfl⟩

theorem AuditPin.Paper20.matInvWitness_pin (u n t : GInt) :
    matInvWitness u n t = SL2Zi.T u * matPn n * SL2Zi.T (gneg t) * SL2Zi.S.inv := rfl

theorem AuditPin.Paper20.allSL2Mod8_pin :
    _root_.Paper20.allSL2Mod8 =
      (List.finRange 8).flatMap fun a =>
        (List.finRange 8).flatMap fun b =>
          (List.finRange 8).flatMap fun c =>
            (List.finRange 8).filterMap fun d =>
              if h : isDet1 a b c d = true then some ⟨a, b, c, d, h⟩ else none := rfl

theorem AuditPin.Paper20.secondTierTailSup_pin (N0 : ℕ) :
    _root_.Paper20.secondTierTailSup N0 =
      sSup { r : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ IsPrimary M.c ∧
        (max N0 5 : ℤ) ≤ gnorm M.c ∧ ¬ InS5 M.a M.c ∧
        r = |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) } := rfl

end AuditPin

section AuditSig

open Paper20

-- === Mechanically-Linked Typed Theorem Signature Stability Checks (133/133) ===

-- Module 1: StateCocycle384 (54)
theorem AuditSig.Paper20.idx8_gconj_sig (z : GInt) : idx8 (gconj z) = conj8 (idx8 z) := _root_.Paper20.idx8_gconj z
theorem AuditSig.Paper20.isOdd8_iff_gnorm_odd_sig (z : GInt) : isOdd8 (idx8 z) = true ↔ gnorm z % 2 = 1 := _root_.Paper20.isOdd8_iff_gnorm_odd z
theorem AuditSig.Paper20.SL2Mod8.ext_sig {g1 g2 : SL2Mod8} (ha : g1.a = g2.a) (hb : g1.b = g2.b) (hc : g1.c = g2.c) (hd : g1.d = g2.d) :
    g1 = g2 := _root_.Paper20.SL2Mod8.ext ha hb hc hd
theorem AuditSig.Paper20.SL2Mod8.mul_assoc_sig (g1 g2 g3 : SL2Mod8) : (g1.mul g2).mul g3 = g1.mul (g2.mul g3) := _root_.Paper20.SL2Mod8.mul_assoc g1 g2 g3
theorem AuditSig.Paper20.SL2Mod8.one_mul_sig (g : SL2Mod8) : SL2Mod8.one.mul g = g := _root_.Paper20.SL2Mod8.one_mul g
theorem AuditSig.Paper20.SL2Mod8.mul_one_sig (g : SL2Mod8) : g.mul SL2Mod8.one = g := _root_.Paper20.SL2Mod8.mul_one g
theorem AuditSig.Paper20.SL2Mod8.act_one_sig (uv : Fin 8 × Fin 8) : SL2Mod8.one.act uv = uv := _root_.Paper20.SL2Mod8.act_one uv
theorem AuditSig.Paper20.SL2Mod8.act_mul_sig (g1 g2 : SL2Mod8) (uv : Fin 8 × Fin 8) : (g1.mul g2).act uv = g2.act (g1.act uv) :=
  _root_.Paper20.SL2Mod8.act_mul g1 g2 uv
theorem AuditSig.Paper20.SL2Mod8.conjMat8_mul_sig (g1 g2 : SL2Mod8) : (g1.mul g2).conjMat8 = g1.conjMat8.mul g2.conjMat8 :=
  _root_.Paper20.SL2Mod8.conjMat8_mul g1 g2
theorem AuditSig.Paper20.SL2Mod8.card_SL2Mod8_sig : SL2Mod8.countDet1 = 384 := _root_.Paper20.SL2Mod8.card_SL2Mod8
theorem AuditSig.Paper20.mod8_one_sig : mod8 1 = SL2Mod8.one := _root_.Paper20.mod8_one
theorem AuditSig.Paper20.mod8_S_sig : mod8 SL2Zi.S = SL2Mod8.S := _root_.Paper20.mod8_S
theorem AuditSig.Paper20.mod8_T_sig (q : GInt) : mod8 (SL2Zi.T q) = SL2Mod8.T (idx8 q) := _root_.Paper20.mod8_T q
theorem AuditSig.Paper20.mod8_Dm1_sig : mod8 SL2Zi.Dm1 = SL2Mod8.Dm1 := _root_.Paper20.mod8_Dm1
theorem AuditSig.Paper20.mod8_Di_sig : mod8 SL2Zi.Di = SL2Mod8.Di := _root_.Paper20.mod8_Di
theorem AuditSig.Paper20.mod8_Dmi_sig : mod8 SL2Zi.Dmi = SL2Mod8.Dmi := _root_.Paper20.mod8_Dmi
theorem AuditSig.Paper20.mod8_mul_sig (M N : SL2Zi) : mod8 (M * N) = (mod8 M).mul (mod8 N) := _root_.Paper20.mod8_mul M N
theorem AuditSig.Paper20.act_mod8_sig (M : SL2Zi) (uv : Fin 8 × Fin 8) : (mod8 M).act uv = matAct M uv := _root_.Paper20.act_mod8 M uv
theorem AuditSig.Paper20.mod8_conjMat_sig (M : SL2Zi) : mod8 (conjMat M) = (mod8 M).conjMat8 := _root_.Paper20.mod8_conjMat M
theorem AuditSig.Paper20.conjMat_mul_sig (M N : SL2Zi) : conjMat (M * N) = conjMat M * conjMat N := _root_.Paper20.conjMat_mul M N
theorem AuditSig.Paper20.conjMat_S_sig : conjMat SL2Zi.S = SL2Zi.S := _root_.Paper20.conjMat_S
theorem AuditSig.Paper20.conjMat_T_sig (q : GInt) : conjMat (SL2Zi.T q) = SL2Zi.T (gconj q) := _root_.Paper20.conjMat_T q
theorem AuditSig.Paper20.W128g_one_sig (P : SL2Zi) : W128g SL2Mod8.one P = W128 P := _root_.Paper20.W128g_one P
theorem AuditSig.Paper20.W128g_mul_sig (g : SL2Mod8) (P Q : SL2Zi) : W128g g (P * Q) = gadd (W128g g P) (W128g (g.mul (mod8 P)) Q) :=
  _root_.Paper20.W128g_mul g P Q
theorem AuditSig.Paper20.W128g_S_exact_sig (g : SL2Mod8) : W128g g SL2Zi.S = (32 * sVal4 g, 0) := _root_.Paper20.W128g_S_exact g
theorem AuditSig.Paper20.W128g_T_exact_sig (g : SL2Mod8) (q : GInt) : W128g g (SL2Zi.T q) = (32 * (q.1 * L1Val4 g + q.2 * LiVal4 g), 0) :=
  _root_.Paper20.W128g_T_exact g q
theorem AuditSig.Paper20.sVal4_bound_sig (g : SL2Mod8) : -1 ≤ sVal4 g ∧ sVal4 g ≤ 1 := _root_.Paper20.sVal4_bound g
theorem AuditSig.Paper20.LVal4_norm_bound_sig (g : SL2Mod8) : (L1Val4 g) ^ 2 + (LiVal4 g) ^ 2 ≤ 4 := _root_.Paper20.LVal4_norm_bound g
theorem AuditSig.Paper20.LVal4_odd_odd_zero_sig (g : SL2Mod8) (ha : isOdd8 g.a = true) (hc : isOdd8 g.c = true) : L1Val4 g = 0 ∧ LiVal4 g = 0 :=
  _root_.Paper20.LVal4_odd_odd_zero g ha hc
theorem AuditSig.Paper20.LVal4_one_zero_sig : L1Val4 SL2Mod8.one = 0 ∧ LiVal4 SL2Mod8.one = 0 := _root_.Paper20.LVal4_one_zero
theorem AuditSig.Paper20.LVal4_mul_T_sig (g : SL2Mod8) (q : Fin 8) : L1Val4 (g.mul (SL2Mod8.T q)) = L1Val4 g ∧ LiVal4 (g.mul (SL2Mod8.T q)) = LiVal4 g :=
  _root_.Paper20.LVal4_mul_T g q
theorem AuditSig.Paper20.LVal4_mul_Dm1_sig (g : SL2Mod8) : L1Val4 (g.mul SL2Mod8.Dm1) = L1Val4 g ∧ LiVal4 (g.mul SL2Mod8.Dm1) = LiVal4 g :=
  _root_.Paper20.LVal4_mul_Dm1 g
theorem AuditSig.Paper20.LVal4_mul_Di_sig (g : SL2Mod8) : L1Val4 (g.mul SL2Mod8.Di) = -L1Val4 g ∧ LiVal4 (g.mul SL2Mod8.Di) = -LiVal4 g :=
  _root_.Paper20.LVal4_mul_Di g
theorem AuditSig.Paper20.LVal4_mul_Dmi_sig (g : SL2Mod8) : L1Val4 (g.mul SL2Mod8.Dmi) = -L1Val4 g ∧ LiVal4 (g.mul SL2Mod8.Dmi) = -LiVal4 g :=
  _root_.Paper20.LVal4_mul_Dmi g
theorem AuditSig.Paper20.W128g_eq_32_W4g_sig (g : SL2Mod8) (P : SL2Zi) : W128g g P = (32 * W4g g P, 0) := _root_.Paper20.W128g_eq_32_W4g g P
theorem AuditSig.Paper20.W4g_one_mat_sig (g : SL2Mod8) : W4g g 1 = 0 := _root_.Paper20.W4g_one_mat g
theorem AuditSig.Paper20.W4g_S_sig (g : SL2Mod8) : W4g g SL2Zi.S = sVal4 g := _root_.Paper20.W4g_S g
theorem AuditSig.Paper20.W4g_T_sig (g : SL2Mod8) (q : GInt) : W4g g (SL2Zi.T q) = q.1 * L1Val4 g + q.2 * LiVal4 g := _root_.Paper20.W4g_T g q
theorem AuditSig.Paper20.W4g_mul_sig (g : SL2Mod8) (P Q : SL2Zi) : W4g g (P * Q) = W4g g P + W4g (g.mul (mod8 P)) Q := _root_.Paper20.W4g_mul g P Q
theorem AuditSig.Paper20.W4g_one_eq_four_KPlus_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) : W4g SL2Mod8.one M = 4 * KPlusMat M :=
  _root_.Paper20.W4g_one_eq_four_KPlus M ha hc
theorem AuditSig.Paper20.W4g_Du_zero_sig (g : SL2Mod8) : W4g g SL2Zi.Dm1 = 0 ∧ W4g g SL2Zi.Di = 0 ∧ W4g g SL2Zi.Dmi = 0 := _root_.Paper20.W4g_Du_zero g
theorem AuditSig.Paper20.W4g_left_S_sig (g : SL2Mod8) (P : SL2Zi) : W4g (SL2Mod8.S.mul g) P = W4g g P := _root_.Paper20.W4g_left_S g P
theorem AuditSig.Paper20.W4g_left_Di_sig (g : SL2Mod8) (P : SL2Zi) : W4g (SL2Mod8.Di.mul g) P = -W4g g P := _root_.Paper20.W4g_left_Di g P
theorem AuditSig.Paper20.W4g_conj_sig (g : SL2Mod8) (P : SL2Zi) : W4g g.conjMat8 (conjMat P) = -W4g g P := _root_.Paper20.W4g_conj g P
theorem AuditSig.Paper20.card_orbitReps48_sig : orbitReps48.length = 48 := _root_.Paper20.card_orbitReps48
theorem AuditSig.Paper20.W4g_leftSym_action_sig (g : SL2Mod8) (hs : SL2Mod8 × Bool) (hmem : hs ∈ leftSymGroup) (P : SL2Zi) :
    W4g (hs.1.mul g) P = if hs.2 then -W4g g P else W4g g P := _root_.Paper20.W4g_leftSym_action g hs hmem P
theorem AuditSig.Paper20.LVal4_leftSym_action_sig (g : SL2Mod8) (hs : SL2Mod8 × Bool) (hmem : hs ∈ leftSymGroup) :
    L1Val4 (hs.1.mul g) = (if hs.2 then -L1Val4 g else L1Val4 g) ∧
    LiVal4 (hs.1.mul g) = (if hs.2 then -LiVal4 g else LiVal4 g) := _root_.Paper20.LVal4_leftSym_action g hs hmem
theorem AuditSig.Paper20.exists_orbitRep48_sig (g : SL2Mod8) : ∃ r ∈ orbitReps48, ∃ hs ∈ leftSymGroup, hs.1.mul g = r := _root_.Paper20.exists_orbitRep48 g
theorem AuditSig.Paper20.allSL2Mod8_length_sig : allSL2Mod8.length = 384 := _root_.Paper20.allSL2Mod8_length
theorem AuditSig.Paper20.mem_allSL2Mod8_sig (g : SL2Mod8) : g ∈ allSL2Mod8 := _root_.Paper20.mem_allSL2Mod8 g
theorem AuditSig.Paper20.allSL2Mod8_nodup_sig : allSL2Mod8.Nodup := _root_.Paper20.allSL2Mod8_nodup
theorem AuditSig.Paper20.sVal4_counts_exact_sig :
    allSL2Mod8.countP (fun g => sVal4 g == -1) = 64 ∧
    allSL2Mod8.countP (fun g => sVal4 g == 0) = 256 ∧
    allSL2Mod8.countP (fun g => sVal4 g == 1) = 64 := _root_.Paper20.sVal4_counts_exact
theorem AuditSig.Paper20.LVal4_counts_exact_sig :
    allSL2Mod8.countP (fun g => L1Val4 g == 0 && LiVal4 g == 0) = 192 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == 0 && LiVal4 g == 2) = 32 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == 0 && LiVal4 g == -2) = 32 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == 1 && LiVal4 g == 1) = 32 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == 1 && LiVal4 g == -1) = 32 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == -1 && LiVal4 g == 1) = 32 ∧
    allSL2Mod8.countP (fun g => L1Val4 g == -1 && LiVal4 g == -1) = 32 := _root_.Paper20.LVal4_counts_exact
theorem AuditSig.Paper20.orbit_partition_384_sig :
    leftSymGroup.length = 8 ∧
    orbitReps48.length = 48 ∧
    orbitReps48.Nodup ∧
    (∀ g : SL2Mod8, ∃! p : (SL2Mod8 × Bool) × SL2Mod8,
      p.1 ∈ leftSymGroup ∧ p.2 ∈ orbitReps48 ∧ p.1.1.mul p.2 = g) := _root_.Paper20.orbit_partition_384

-- Module 2: NormalizedRemainder (35)
theorem AuditSig.Paper20.L4_add_sig (g : SL2Mod8) (z w : GInt) : L4 g (gadd z w) = L4 g z + L4 g w := _root_.Paper20.L4_add g z w
theorem AuditSig.Paper20.L4_sub_sig (g : SL2Mod8) (z w : GInt) : L4 g (gsub z w) = L4 g z - L4 g w := _root_.Paper20.L4_sub g z w
theorem AuditSig.Paper20.L4_neg_sig (g : SL2Mod8) (z : GInt) : L4 g (gneg z) = -L4 g z := _root_.Paper20.L4_neg g z
theorem AuditSig.Paper20.L4_smul_int_sig (g : SL2Mod8) (k : ℤ) (z : GInt) : L4 g (k * z.1, k * z.2) = k * L4 g z := _root_.Paper20.L4_smul_int g k z
theorem AuditSig.Paper20.L4_mul_T_sig (g : SL2Mod8) (q : Fin 8) (z : GInt) : L4 (g.mul (SL2Mod8.T q)) z = L4 g z := _root_.Paper20.L4_mul_T g q z
theorem AuditSig.Paper20.L4_mul_Dm1_sig (g : SL2Mod8) (z : GInt) : L4 (g.mul SL2Mod8.Dm1) z = L4 g z := _root_.Paper20.L4_mul_Dm1 g z
theorem AuditSig.Paper20.L4_mul_Di_sig (g : SL2Mod8) (z : GInt) : L4 (g.mul SL2Mod8.Di) z = -L4 g z := _root_.Paper20.L4_mul_Di g z
theorem AuditSig.Paper20.L4_mul_Dmi_sig (g : SL2Mod8) (z : GInt) : L4 (g.mul SL2Mod8.Dmi) z = -L4 g z := _root_.Paper20.L4_mul_Dmi g z
theorem AuditSig.Paper20.L4_conj_sig (g : SL2Mod8) (z : GInt) : L4 g.conjMat8 (gconj z) = -L4 g z := _root_.Paper20.L4_conj g z
theorem AuditSig.Paper20.L4_leftSym_sig (g : SL2Mod8) (hs : SL2Mod8 × Bool) (hmem : hs ∈ leftSymGroup) (z : GInt) :
    L4 (hs.1.mul g) z = if hs.2 then -L4 g z else L4 g z := _root_.Paper20.L4_leftSym g hs hmem z
theorem AuditSig.Paper20.L4_one_sig (z : GInt) : L4 SL2Mod8.one z = 0 := _root_.Paper20.L4_one z
theorem AuditSig.Paper20.L4_odd_odd_zero_sig (g : SL2Mod8) (ha : isOdd8 g.a = true) (hc : isOdd8 g.c = true) (z : GInt) : L4 g z = 0 :=
  _root_.Paper20.L4_odd_odd_zero g ha hc z
theorem AuditSig.Paper20.L4_sq_le_sig (g : SL2Mod8) (z : GInt) : (L4 g z) ^ 2 ≤ 4 * gnorm z := _root_.Paper20.L4_sq_le g z
theorem AuditSig.Paper20.abs_L4_le_two_sqrt_sig (g : SL2Mod8) (z : GInt) : |(L4 g z : ℝ)| ≤ 2 * Real.sqrt (gnorm z : ℝ) := _root_.Paper20.abs_L4_le_two_sqrt g z
theorem AuditSig.Paper20.F4N_mul_T_right_sig (g : SL2Mod8) (P : SL2Zi) (q : GInt) : F4N g (P * SL2Zi.T q) = F4N g P := _root_.Paper20.F4N_mul_T_right g P q
theorem AuditSig.Paper20.F4N_T_mul_left_sig (g : SL2Mod8) (q : GInt) (P : SL2Zi) : F4N g (SL2Zi.T q * P) = F4N (g.mul (SL2Mod8.T (idx8 q))) P :=
  _root_.Paper20.F4N_T_mul_left g q P
theorem AuditSig.Paper20.F4N_eq_of_same_col_sig (g : SL2Mod8) (P Q : SL2Zi) (ha : P.a = Q.a) (hc : P.c = Q.c) : F4N g P = F4N g Q :=
  _root_.Paper20.F4N_eq_of_same_col g P Q ha hc
theorem AuditSig.Paper20.F4N_mul_Dm1_right_sig (g : SL2Mod8) (P : SL2Zi) : F4N g (P * SL2Zi.Dm1) = F4N g P := _root_.Paper20.F4N_mul_Dm1_right g P
theorem AuditSig.Paper20.F4N_mul_Di_right_sig (g : SL2Mod8) (P : SL2Zi) : F4N g (P * SL2Zi.Di) = F4N g P := _root_.Paper20.F4N_mul_Di_right g P
theorem AuditSig.Paper20.F4N_mul_Dmi_right_sig (g : SL2Mod8) (P : SL2Zi) : F4N g (P * SL2Zi.Dmi) = F4N g P := _root_.Paper20.F4N_mul_Dmi_right g P
theorem AuditSig.Paper20.F4N_conj_sig (g : SL2Mod8) (P : SL2Zi) : F4N g.conjMat8 (conjMat P) = -F4N g P := _root_.Paper20.F4N_conj g P
theorem AuditSig.Paper20.F4N_leftSym_sig (g : SL2Mod8) (hs : SL2Mod8 × Bool) (hmem : hs ∈ leftSymGroup) (P : SL2Zi) :
    F4N (hs.1.mul g) P = if hs.2 then -F4N g P else F4N g P := _root_.Paper20.F4N_leftSym g hs hmem P
theorem AuditSig.Paper20.FReal_S_recurrence_sig (g : SL2Mod8) (P : SL2Zi) (ha : P.a ≠ (0, 0)) (hc : P.c ≠ (0, 0)) :
    FReal g P =
      (sVal4 g : ℝ) / 4 + FReal (g.mul SL2Mod8.S) (SL2Zi.S.inv * P) -
      (L4 g (gmul P.a (gconj P.c)) : ℝ) / (4 * (gnorm P.c : ℝ)) -
      (L4 (g.mul SL2Mod8.S) (gmul P.c (gconj P.a)) : ℝ) / (4 * (gnorm P.a : ℝ)) -
      (L4 (g.mul (mod8 P)) (gconj (gmul P.a P.c)) : ℝ) / (4 * (gnorm P.a : ℝ) * (gnorm P.c : ℝ)) :=
  _root_.Paper20.FReal_S_recurrence g P ha hc
theorem AuditSig.Paper20.F4N_base_le_20_sig (g : SL2Mod8) (P : SL2Zi) (hlo : 1 ≤ gnorm P.c) (hhi : gnorm P.c ≤ 20) :
    (F4N g P) ^ 2 ≤ baseBoundSq (gnorm P.c) := _root_.Paper20.F4N_base_le_20 g P hlo hhi
theorem AuditSig.Paper20.F4N_bound_N1_sig (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 1) : (F4N g P) ^ 2 ≤ 1 := _root_.Paper20.F4N_bound_N1 g P hN
theorem AuditSig.Paper20.F4N_bound_N2_sig (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 2) : (F4N g P) ^ 2 ≤ 36 := _root_.Paper20.F4N_bound_N2 g P hN
theorem AuditSig.Paper20.F4N_bound_N4_sig (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 4) : (F4N g P) ^ 2 ≤ 576 := _root_.Paper20.F4N_bound_N4 g P hN
theorem AuditSig.Paper20.F4N_bound_N5_sig (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 5) : (F4N g P) ^ 2 ≤ 576 := _root_.Paper20.F4N_bound_N5 g P hN
theorem AuditSig.Paper20.abs_FReal_bound_N1_sig (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 1) : |FReal g P| ≤ 1 / 4 := _root_.Paper20.abs_FReal_bound_N1 g P hN
theorem AuditSig.Paper20.abs_FReal_bound_N2_sig (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 2) : |FReal g P| ≤ 3 / 4 := _root_.Paper20.abs_FReal_bound_N2 g P hN
theorem AuditSig.Paper20.abs_FReal_bound_N4_sig (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 4) : |FReal g P| ≤ 3 / 2 := _root_.Paper20.abs_FReal_bound_N4 g P hN
theorem AuditSig.Paper20.abs_FReal_bound_N5_sig (g : SL2Mod8) (P : SL2Zi) (hN : gnorm P.c = 5) : |FReal g P| ≤ 6 / 5 := _root_.Paper20.abs_FReal_bound_N5 g P hN
theorem AuditSig.Paper20.FReal_global_bound_sig (g : SL2Mod8) (P : SL2Zi) (hc : P.c ≠ (0, 0)) : |FReal g P| ≤ Real.sqrt (gnorm P.c : ℝ) :=
  _root_.Paper20.FReal_global_bound g P hc
theorem AuditSig.Paper20.F4N_global_bound_sig (g : SL2Mod8) (P : SL2Zi) (hc : P.c ≠ (0, 0)) : (F4N g P) ^ 2 ≤ 16 * (gnorm P.c) ^ 3 :=
  _root_.Paper20.F4N_global_bound g P hc
theorem AuditSig.Paper20.F4N_sharp_attained_N1_N2_N4_N5_sig :
    (∃ g : SL2Mod8, ∃ P : SL2Zi, gnorm P.c = 1 ∧ (F4N g P) ^ 2 = 1 ∧ |FReal g P| = 1 / 4) ∧
    (∃ g : SL2Mod8, ∃ P : SL2Zi, gnorm P.c = 2 ∧ (F4N g P) ^ 2 = 36 ∧ |FReal g P| = 3 / 4) ∧
    (∃ g : SL2Mod8, ∃ P : SL2Zi, gnorm P.c = 4 ∧ (F4N g P) ^ 2 = 576 ∧ |FReal g P| = 3 / 2) ∧
    (∃ g : SL2Mod8, ∃ P : SL2Zi, gnorm P.c = 5 ∧ (F4N g P) ^ 2 = 576 ∧ |FReal g P| = 6 / 5) :=
  _root_.Paper20.F4N_sharp_attained_N1_N2_N4_N5

-- Module 3: ShortestVectorSplitting (11)
theorem AuditSig.Paper20.egcdG_spec_sig (a b : GInt) :
    let res := egcdG a b
    gadd (gmul a res.2.1) (gmul b res.2.2) = res.1 ∧
    (∃ qa : GInt, a = gmul res.1 qa) ∧
    (∃ qb : GInt, b = gmul res.1 qb) := _root_.Paper20.egcdG_spec a b
theorem AuditSig.Paper20.exists_short_gaussian_vector_sig (a c : GInt) (hc : c ≠ (0, 0)) :
    ∃ P : SL2Zi,
      let r' := gsub (gmul P.a c) (gmul P.c a)
      (P.c ≠ (0, 0) ∨ r' ≠ (0, 0)) ∧
      (gnorm P.c + gnorm r') ^ 2 ≤ 2 * gnorm c := _root_.Paper20.exists_short_gaussian_vector a c hc
theorem AuditSig.Paper20.short_vector_both_nonzero_sig (M P : SL2Zi) (hN : 5 ≤ gnorm M.c)
    (hnz : P.c ≠ (0, 0) ∨ gsub (gmul P.a M.c) (gmul P.c M.a) ≠ (0, 0))
    (hshort : (gnorm P.c + gnorm (gsub (gmul P.a M.c) (gmul P.c M.a))) ^ 2 ≤ 2 * gnorm M.c) :
    P.c ≠ (0, 0) ∧ gsub (gmul P.a M.c) (gmul P.c M.a) ≠ (0, 0) :=
  _root_.Paper20.short_vector_both_nonzero M P hN hnz hshort
theorem AuditSig.Paper20.KPlus_splitting_identity_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0)) :
    (KPlusMat M : ℝ) =
      FReal SL2Mod8.one P + FReal (mod8 P) (P.inv * M) +
      (L4 (mod8 P) (gmul M.c (gconj (gmul P.c (P.inv * M).c))) : ℝ) /
        (4 * (gnorm P.c : ℝ) * (gnorm (P.inv * M).c : ℝ)) :=
  _root_.Paper20.KPlus_splitting_identity M P ha hc hn hr
theorem AuditSig.Paper20.KPlus_splitting_bound_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0)) :
    |(KPlusMat M : ℝ)| ≤
      |FReal SL2Mod8.one P| + |FReal (mod8 P) (P.inv * M)| +
      Real.sqrt (gnorm M.c : ℝ) / (2 * Real.sqrt ((gnorm P.c : ℝ) * (gnorm (P.inv * M).c : ℝ))) :=
  _root_.Paper20.KPlus_splitting_bound M P ha hc hn hr
theorem AuditSig.Paper20.even_rprime_odd_col_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (heven : gnorm (P.inv * M).c % 2 = 0) :
    isOdd8 (idx8 P.a) = true ∧ isOdd8 (idx8 P.c) = true := _root_.Paper20.even_rprime_odd_col M P ha hc heven
theorem AuditSig.Paper20.splitting_even_rprime_bound_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0))
    (heven : gnorm (P.inv * M).c % 2 = 0) :
    |(KPlusMat M : ℝ)| ≤ |FReal SL2Mod8.one P| + |FReal (mod8 P) (P.inv * M)| :=
  _root_.Paper20.splitting_even_rprime_bound M P ha hc hn hr heven
theorem AuditSig.Paper20.norm2_norm2_impossible_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn2 : gnorm P.c = 2) (hr2 : gnorm (P.inv * M).c = 2) : False :=
  _root_.Paper20.norm2_norm2_impossible M P ha hc hn2 hr2
theorem AuditSig.Paper20.even_rprime_norm1_le_one_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn1 : gnorm P.c = 1) (hr24 : gnorm (P.inv * M).c = 2 ∨ gnorm (P.inv * M).c = 4) :
    |KPlusMat M| ≤ 1 := _root_.Paper20.even_rprime_norm1_le_one M P ha hc hn1 hr24
theorem AuditSig.Paper20.splitting_bound_norm5_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) (hprod5 : gnorm P.c * gnorm (P.inv * M).c = 5) :
    |(KPlusMat M : ℝ)| < (Real.sqrt (gnorm M.c : ℝ) - 1) / 4 :=
  _root_.Paper20.splitting_bound_norm5 M P ha hc hN hprod5
theorem AuditSig.Paper20.splitting_bound_generic_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0))
    (hshort : (gnorm P.c + gnorm (P.inv * M).c) ^ 2 ≤ 2 * gnorm M.c)
    (hprod8 : 8 ≤ gnorm P.c * gnorm (P.inv * M).c) :
    |(KPlusMat M : ℝ)| < (Real.sqrt (gnorm M.c : ℝ) - 1) / 4 :=
  _root_.Paper20.splitting_bound_generic M P ha hc hN hn hr hshort hprod8

-- Module 4: ClosedFormsAndClassification (33)
theorem AuditSig.Paper20.MVal_lower_bound_sig (c : GInt) (hc : IsPrimary c) : (Real.sqrt (gnorm c : ℝ) - 1) / 4 ≤ (MVal c : ℝ) :=
  _root_.Paper20.MVal_lower_bound c hc
theorem AuditSig.Paper20.idx8_rep8G_sig (k : Fin 8) : idx8 (rep8G k) = k := _root_.Paper20.idx8_rep8G k
theorem AuditSig.Paper20.matInvWitness_col1_sig (u n t : GInt) :
    (matInvWitness u n t).a = gsub (gmul u (gadd (gmul n t) (1, 0))) t ∧
    (matInvWitness u n t).c = gadd (gmul n t) (1, 0) := _root_.Paper20.matInvWitness_col1 u n t
theorem AuditSig.Paper20.W4g_matInvWitness_sig (u n t : GInt) :
    let gu := SL2Mod8.T (idx8 u)
    let guS := (gu.mul SL2Mod8.S).mul SL2Mod8.Dm1
    let gun := ((guS.mul (SL2Mod8.T (idx8 n))).mul SL2Mod8.S).mul SL2Mod8.Dm1
    let gunt := gun.mul (SL2Mod8.T (idx8 (gneg t)))
    W4g SL2Mod8.one (matInvWitness u n t) =
      sVal4 gu + (n.1 * L1Val4 guS + n.2 * LiVal4 guS) +
      sVal4 (guS.mul (SL2Mod8.T (idx8 n))) +
      ((-t.1) * L1Val4 gun + (-t.2) * LiVal4 gun) + sVal4 gunt := _root_.Paper20.W4g_matInvWitness u n t
theorem AuditSig.Paper20.KPlusMat_eq_of_cong_sig (M1 M2 : SL2Zi) (ha1 : IsPrimary M1.a) (hc1 : IsPrimary M1.c)
    (ha2 : IsPrimary M2.a) (hc_eq : M1.c = M2.c) (hcong : GCong M1.c M1.a M2.a) :
    KPlusMat M1 = KPlusMat M2 := _root_.Paper20.KPlusMat_eq_of_cong M1 M2 ha1 hc1 ha2 hc_eq hcong
theorem AuditSig.Paper20.GDiv_cancel_two_sig (c z : GInt) (hc : IsPrimary c) (h2 : GDiv c (gmul (2, 0) z)) : GDiv c z :=
  _root_.Paper20.GDiv_cancel_two c z hc h2
theorem AuditSig.Paper20.GDiv_cancel_of_norm124_sig (c n z : GInt) (hc : IsPrimary c)
    (hn : gnorm n = 1 ∨ gnorm n = 2 ∨ gnorm n = 4) (h : GDiv c (gmul n z)) : GDiv c z :=
  _root_.Paper20.GDiv_cancel_of_norm124 c n z hc hn h
theorem AuditSig.Paper20.matInvWitness_valid_sig (n t : GInt) (hc : IsPrimary (gadd (gmul n t) (1, 0))) :
    let u := rep8G (idx8 (gadd (1, 0) t))
    let W := matInvWitness u n t
    IsPrimary W.a ∧ W.c = gadd (gmul n t) (1, 0) ∧ GInvCong W.c W.a n :=
  _root_.Paper20.matInvWitness_valid n t hc
theorem AuditSig.Paper20.KPlus_unit_exact_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    (GCong M.c M.a (1, 0) → KPlusMat M = 0) ∧
    (GCong M.c M.a (-1, 0) → KPlusMat M = M.c.2 / 2) ∧
    (GCong M.c M.a (0, 1) → KPlusMat M = (M.c.1 - M.c.2 - 1) / 4) ∧
    (GCong M.c M.a (0, -1) → KPlusMat M = (-M.c.1 - M.c.2 + 1) / 4) :=
  _root_.Paper20.KPlus_unit_exact M ha hc
theorem AuditSig.Paper20.KPlus_norm2_inv_exact_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    (GInvCong M.c M.a (1, 1) → KPlusMat M = (M.c.2 + 2 * eps4 M.c) / 4) ∧
    (GInvCong M.c M.a (1, -1) → KPlusMat M = (M.c.2 - 2 * eps4 M.c) / 4) ∧
    (GInvCong M.c M.a (-1, 1) → KPlusMat M = (-M.c.2 - 2 * eps4 M.c) / 4) ∧
    (GInvCong M.c M.a (-1, -1) → KPlusMat M = (-M.c.2 + 2 * eps4 M.c) / 4) :=
  _root_.Paper20.KPlus_norm2_inv_exact M ha hc
theorem AuditSig.Paper20.KPlus_norm4_inv_exact_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    (GInvCong M.c M.a (2, 0) → KPlusMat M = (-M.c.2 + 2 * delta2Twice M.c) / 4) ∧
    (GInvCong M.c M.a (-2, 0) → KPlusMat M = (M.c.2 + 2 * delta2Twice M.c) / 4) ∧
    (GInvCong M.c M.a (0, 2) → KPlusMat M = (M.c.1 - 1 - 2 * delta2Twice M.c) / 4) ∧
    (GInvCong M.c M.a (0, -2) → KPlusMat M = (1 - M.c.1 - 2 * delta2Twice M.c) / 4) :=
  _root_.Paper20.KPlus_norm4_inv_exact M ha hc
theorem AuditSig.Paper20.MVal_attained_on_units_sig (c : GInt) (hc : IsPrimary c) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ InUnits3 M.a c ∧ |KPlusMat M| = MVal c :=
  _root_.Paper20.MVal_attained_on_units c hc
theorem AuditSig.Paper20.exists_S5_witnesses_sig (c : GInt) (hc : IsPrimary c) :
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a (-1, 0)) ∧
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a (0, 1)) ∧
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a (0, -1)) ∧
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GInvCong c M.a (0, 2)) ∧
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GInvCong c M.a (0, -2)) :=
  _root_.Paper20.exists_S5_witnesses c hc
theorem AuditSig.Paper20.KPlus_pm2i_bound_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (h2i : GInvCong M.c M.a (0, 2) ∨ GInvCong M.c M.a (0, -2)) :
    |KPlusMat M| ≤ MVal M.c ∧ (4 ≤ |M.c.2| → |KPlusMat M| < MVal M.c) :=
  _root_.Paper20.KPlus_pm2i_bound M ha hc h2i
theorem AuditSig.Paper20.KPlus_nonS5_norm24_bound_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : GInvCong M.c M.a (1, 1) ∨ GInvCong M.c M.a (1, -1) ∨
          GInvCong M.c M.a (-1, 1) ∨ GInvCong M.c M.a (-1, -1) ∨
          GInvCong M.c M.a (2, 0) ∨ GInvCong M.c M.a (-2, 0)) :
    4 * |KPlusMat M| ≤ |M.c.2| + (if M.c.2 % 4 = 0 then 0 else 2) :=
  _root_.Paper20.KPlus_nonS5_norm24_bound M ha hc hn
theorem AuditSig.Paper20.KPlus_nonS5_norm24_lt_M_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) (hN : 13 < gnorm M.c)
    (hn : GInvCong M.c M.a (1, 1) ∨ GInvCong M.c M.a (1, -1) ∨
          GInvCong M.c M.a (-1, 1) ∨ GInvCong M.c M.a (-1, -1) ∨
          GInvCong M.c M.a (2, 0) ∨ GInvCong M.c M.a (-2, 0)) :
    4 * |KPlusMat M| ≤ |M.c.2| + 2 ∧ |KPlusMat M| < MVal M.c :=
  _root_.Paper20.KPlus_nonS5_norm24_lt_M M ha hc hN hn
theorem AuditSig.Paper20.s5_pairwise_distinct_sig (c a : GInt) (hN : 9 < gnorm c) :
    ¬ (GCong c a (-1, 0) ∧ GCong c a (0, 1)) ∧
    ¬ (GCong c a (-1, 0) ∧ GCong c a (0, -1)) ∧
    ¬ (GCong c a (0, 1) ∧ GCong c a (0, -1)) ∧
    ¬ (GInvCong c a (0, 2) ∧ GInvCong c a (0, -2)) ∧
    ¬ (GCong c a (-1, 0) ∧ GInvCong c a (0, 2)) ∧
    ¬ (GCong c a (-1, 0) ∧ GInvCong c a (0, -2)) ∧
    ¬ (GCong c a (0, 1) ∧ GInvCong c a (0, 2)) ∧
    ¬ (GCong c a (0, 1) ∧ GInvCong c a (0, -2)) ∧
    ¬ (GCong c a (0, -1) ∧ GInvCong c a (0, 2)) ∧
    ¬ (GCong c a (0, -1) ∧ GInvCong c a (0, -2)) :=
  _root_.Paper20.s5_pairwise_distinct c a hN
theorem AuditSig.Paper20.LVal4_seven_values_sig (g : SL2Mod8) :
    (L1Val4 g = 0 ∧ LiVal4 g = 0) ∨
    (L1Val4 g = 0 ∧ LiVal4 g = 2) ∨ (L1Val4 g = 0 ∧ LiVal4 g = -2) ∨
    (L1Val4 g = 1 ∧ LiVal4 g = 1) ∨ (L1Val4 g = 1 ∧ LiVal4 g = -1) ∨
    (L1Val4 g = -1 ∧ LiVal4 g = 1) ∨ (L1Val4 g = -1 ∧ LiVal4 g = -1) :=
  _root_.Paper20.LVal4_seven_values g
theorem AuditSig.Paper20.L4_norm5_sharp_bound_sig (g : SL2Mod8) (c w : GInt) (hc : IsPrimary c) (hw : gnorm w = 5) :
    |L4 g (gmul c (gconj w))| ≤ 16 * MVal c + 4 :=
  _root_.Paper20.L4_norm5_sharp_bound g c w hc hw
theorem AuditSig.Paper20.sharp_extremality_and_classification_master_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) (hN : 4225 ≤ gnorm M.c) :
    |KPlusMat M| ≤ MVal M.c ∧ (¬ InS5 M.a M.c → |KPlusMat M| < MVal M.c) :=
  _root_.Paper20.sharp_extremality_and_classification_master M ha hc hN
theorem AuditSig.Paper20.sharp_gaussian_extremality_large_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) (hN : 4225 ≤ gnorm M.c) :
    |KPlusMat M| ≤ MVal M.c :=
  _root_.Paper20.sharp_gaussian_extremality_large M ha hc hN
theorem AuditSig.Paper20.maximizer_classification_large_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) (hmax : |KPlusMat M| = MVal M.c) :
    InS5 M.a M.c :=
  _root_.Paper20.maximizer_classification_large M ha hc hN hmax
theorem AuditSig.Paper20.maximizer_iff_large_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) (hN : 4225 ≤ gnorm M.c) :
    |KPlusMat M| = MVal M.c ↔
      (GCong M.c M.a (-1, 0) ∧ |M.c.2| / 2 = MVal M.c) ∨
      (GCong M.c M.a (0, 1) ∧ |M.c.1 - M.c.2 - 1| / 4 = MVal M.c) ∨
      (GCong M.c M.a (0, -1) ∧ |-M.c.1 - M.c.2 + 1| / 4 = MVal M.c) ∨
      (GInvCong M.c M.a (0, 2) ∧ |M.c.1 - 1 - 2 * delta2Twice M.c| / 4 = MVal M.c) ∨
      (GInvCong M.c M.a (0, -2) ∧ |1 - M.c.1 - 2 * delta2Twice M.c| / 4 = MVal M.c) :=
  _root_.Paper20.maximizer_iff_large M ha hc hN
theorem AuditSig.Paper20.maximizer_purely_unit_of_abs_s_ge_4_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) (hs : 4 ≤ |M.c.2|) (hmax : |KPlusMat M| = MVal M.c) :
    InUnits3 M.a M.c :=
  _root_.Paper20.maximizer_purely_unit_of_abs_s_ge_4 M ha hc hN hs hmax
theorem AuditSig.Paper20.maximizer_five_regimes_large_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) (hN : 4225 ≤ gnorm M.c) :
    (M.c.2 = 0 →
      (|KPlusMat M| = MVal M.c ↔
        GCong M.c M.a (0, 1) ∨ GCong M.c M.a (0, -1) ∨
        GInvCong M.c M.a (0, 2) ∨ GInvCong M.c M.a (0, -2))) ∧
    (|M.c.2| = 2 →
      (|KPlusMat M| = MVal M.c ↔
        (if (M.c.1 - 1) * M.c.2 < 0 then GCong M.c M.a (0, 1) else GCong M.c M.a (0, -1)) ∨
        (if (M.c.1 - 1) * delta2Twice M.c < 0 then GInvCong M.c M.a (0, 2) else GInvCong M.c M.a (0, -2)))) ∧
    (4 ≤ |M.c.2| → |M.c.2| < |M.c.1 - 1| →
      (|KPlusMat M| = MVal M.c ↔
        if (M.c.1 - 1) * M.c.2 < 0 then GCong M.c M.a (0, 1) else GCong M.c M.a (0, -1))) ∧
    (4 ≤ |M.c.2| → |M.c.1 - 1| = |M.c.2| →
      (|KPlusMat M| = MVal M.c ↔
        GCong M.c M.a (-1, 0) ∨
        if (M.c.1 - 1) * M.c.2 < 0 then GCong M.c M.a (0, 1) else GCong M.c M.a (0, -1))) ∧
    (4 ≤ |M.c.2| → |M.c.1 - 1| < |M.c.2| →
      (|KPlusMat M| = MVal M.c ↔ GCong M.c M.a (-1, 0))) :=
  _root_.Paper20.maximizer_five_regimes_large M ha hc hN
theorem AuditSig.Paper20.second_tier_four_fifths_upper_all_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    |(KPlusMat M : ℝ)| ≤
      (4 / 5 : ℝ) * (MVal M.c : ℝ) + 2 * Real.sqrt (Real.sqrt (gnorm M.c : ℝ)) + 2 :=
  _root_.Paper20.second_tier_four_fifths_upper_all M ha hc hN hnot
theorem AuditSig.Paper20.second_tier_four_fifths_attained_sig (m : ℤ) (hm : 1 ≤ m) :
    let c : GInt := (1 + 20 * m, 0)
    IsPrimary c ∧ MVal c = 5 * m ∧
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GInvCong c M.a (1, 2) ∧ ¬ InS5 M.a c ∧
      KPlusMat M = 4 * m ∧ 5 * KPlusMat M = 4 * MVal c :=
  _root_.Paper20.second_tier_four_fifths_attained m hm
theorem AuditSig.Paper20.second_tier_strict_gap_large_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 4225 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    |KPlusMat M| < MVal M.c ∧
    |(KPlusMat M : ℝ)| ≤
      (4 / 5 : ℝ) * (MVal M.c : ℝ) + 2 * Real.sqrt (Real.sqrt (gnorm M.c : ℝ)) + 2 :=
  _root_.Paper20.second_tier_strict_gap_large M ha hc hN hnot
theorem AuditSig.Paper20.lift_coprime_to_primary_SL2_sig (c k : GInt) (hc : IsPrimary c)
    (hu : ∃ d : GInt, GInvCong c k d) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a k :=
  _root_.Paper20.lift_coprime_to_primary_SL2 c k hc hu
theorem AuditSig.Paper20.exists_unique_KPlus_of_coprime_sig (c k : GInt) (hc : IsPrimary c)
    (hu : ∃ d : GInt, GInvCong c k d) :
    ∃ v : ℤ,
      (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a k ∧ KPlusMat M = v) ∧
      (∀ M : SL2Zi, IsPrimary M.a → M.c = c → GCong c M.a k → KPlusMat M = v) :=
  _root_.Paper20.exists_unique_KPlus_of_coprime c k hc hu
theorem AuditSig.Paper20.one_not_in_S5_of_gnorm_gt_5_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    ¬ InS5 (1, 0) c := _root_.Paper20.one_not_in_S5_of_gnorm_gt_5 c hc hN
theorem AuditSig.Paper20.second_tier_asymptotic_four_fifths_sig :
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℤ, 5 ≤ N0 ∧
      ∀ M : SL2Zi, IsPrimary M.a → IsPrimary M.c → N0 ≤ gnorm M.c → ¬ InS5 M.a M.c →
        0 < (MVal M.c : ℝ) ∧ |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) < (4 / 5 : ℝ) + ε) ∧
    (∀ N0 : ℤ, ∃ M : SL2Zi, IsPrimary M.a ∧ IsPrimary M.c ∧ N0 ≤ gnorm M.c ∧
      ¬ InS5 M.a M.c ∧ 0 < (MVal M.c : ℝ) ∧ |(KPlusMat M : ℝ)| / (MVal M.c : ℝ) = (4 / 5 : ℝ)) :=
  _root_.Paper20.second_tier_asymptotic_four_fifths
theorem AuditSig.Paper20.second_tier_limsup_eq_four_fifths_sig :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      |secondTierTailSup n - (4 / 5 : ℝ)| < ε :=
  _root_.Paper20.second_tier_limsup_eq_four_fifths

end AuditSig

section AuditTable

-- === Pure-Kernel (`by decide`, zero `Lean.ofReduceBool`) Paper 07 Lookup Table Proofs (5/5) ===

theorem AuditTable.Paper7.wp4Tab_eq :
    (List.finRange 8).map Paper7.wp4Tab =
      [(0, 0), (0, 4), (0, 0), (0, 4), (0, -4), (4, 0), (0, -4), (-4, 0)] := by decide

theorem AuditTable.Paper7.z2Tab_eq :
    (List.finRange 8).map Paper7.z2Tab =
      [(0, 0), (1, 1), (0, 0), (-1, -1), (1, -1), (0, 0), (-1, 1), (0, 0)] := by decide

theorem AuditTable.Paper7.f24Tab_eq :
    (List.finRange 8).map Paper7.f24Tab =
      [(0, 0), (0, -1), (0, 0), (0, -1), (0, 1), (-2, 0), (0, 1), (2, 0)] := by decide

theorem AuditTable.Paper7.facDiv4_eq :
    (List.finRange 3).map Paper7.facDiv4 =
      [(2, 0), (-1, -1), (-1, 1)] := by decide

theorem AuditTable.Paper7.st11_eq :
    Paper7.st11 = [
      (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, -4),
      (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 2),
      (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, 2),
      (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, 2),
      (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, -1),
      (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, -1),
      (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 2),
      (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, -1),
      (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, -1),
      (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, -4),
      (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, 2),
      (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, 2),
      (⟨1, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, 2),
      (⟨1, by decide⟩, ⟨6, by decide⟩, ⟨6, by decide⟩, -1),
      (⟨1, by decide⟩, ⟨6, by decide⟩, ⟨4, by decide⟩, -1),
      (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, 2),
      (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, -1),
      (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨4, by decide⟩, -1),
      (⟨2, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, -4),
      (⟨2, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩, 2),
      (⟨2, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, 2),
      (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, 2),
      (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨4, by decide⟩, -1),
      (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, -1),
      (⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, 2),
      (⟨2, by decide⟩, ⟨6, by decide⟩, ⟨4, by decide⟩, -1),
      (⟨2, by decide⟩, ⟨6, by decide⟩, ⟨6, by decide⟩, -1)
    ] := by decide

end AuditTable

def expectedTableTheorems : List Name := [
  `AuditTable.Paper7.wp4Tab_eq,
  `AuditTable.Paper7.z2Tab_eq,
  `AuditTable.Paper7.f24Tab_eq,
  `AuditTable.Paper7.facDiv4_eq,
  `AuditTable.Paper7.st11_eq
]

def expectedInternalDefs : List Name := [
  `Paper20.SL2Mod8._sizeOf_1,
  `Paper20.SL2Mod8._sizeOf_inst,
  `Paper20.SL2Mod8.mk._flat_ctor,
  `Paper20.egcdG._unary,
  `Paper20.egcdG._unsafe_rec
]

def expectedInternalThms : List Name := [
`Paper20.F4N_base_le_20._proof_1_1,
  `Paper20.F4N_base_le_20._proof_1_2,
  `Paper20.F4N_base_le_20._proof_1_3,
  `Paper20.F4N_bound_N1._proof_1_1,
  `Paper20.F4N_bound_N1._proof_1_2,
  `Paper20.F4N_bound_N2._proof_1_1,
  `Paper20.F4N_bound_N2._proof_1_2,
  `Paper20.F4N_bound_N4._proof_1_1,
  `Paper20.F4N_bound_N4._proof_1_2,
  `Paper20.F4N_bound_N5._proof_1_1,
  `Paper20.F4N_bound_N5._proof_1_2,
  `Paper20.FReal._proof_1,
  `Paper20.FReal_S_recurrence._simp_1_1,
  `Paper20.GDiv_cancel_two._proof_1_1,
  `Paper20.GDiv_cancel_two._proof_1_2,
  `Paper20.GDiv_cancel_two._proof_1_3,
  `Paper20.GDiv_cancel_two._proof_1_4,
  `Paper20.GDiv_cancel_two._proof_1_5,
  `Paper20.GDiv_cancel_two._proof_1_6,
  `Paper20.GDiv_cancel_two._proof_1_7,
  `Paper20.GDiv_cancel_two._proof_1_8,
  `Paper20.GDiv_cancel_two._proof_1_9,
  `Paper20.KPlusMat_eq_of_cong._proof_1_1,
  `Paper20.KPlusMat_eq_of_cong._proof_1_2,
  `Paper20.KPlusMat_eq_of_cong._proof_1_3,
  `Paper20.KPlusMat_eq_of_cong._proof_1_4,
  `Paper20.KPlus_nonS5_norm24_bound._proof_1_1,
  `Paper20.KPlus_nonS5_norm24_bound._proof_1_2,
  `Paper20.KPlus_nonS5_norm24_bound._proof_1_3,
  `Paper20.KPlus_nonS5_norm24_bound._proof_1_4,
  `Paper20.KPlus_nonS5_norm24_bound._proof_1_5,
  `Paper20.KPlus_nonS5_norm24_bound._proof_1_6,
  `Paper20.KPlus_nonS5_norm24_bound._proof_1_7,
  `Paper20.KPlus_nonS5_norm24_bound._proof_1_8,
  `Paper20.KPlus_nonS5_norm24_lt_M._proof_1_1,
  `Paper20.KPlus_nonS5_norm24_lt_M._proof_1_2,
  `Paper20.KPlus_nonS5_norm24_lt_M._proof_1_3,
  `Paper20.KPlus_nonS5_norm24_lt_M._proof_1_4,
  `Paper20.KPlus_nonS5_norm24_lt_M._proof_1_7,
  `Paper20.KPlus_nonS5_norm24_lt_M._proof_1_8,
  `Paper20.KPlus_norm2_inv_exact._proof_1_1,
  `Paper20.KPlus_norm2_inv_exact._proof_1_10,
  `Paper20.KPlus_norm2_inv_exact._proof_1_11,
  `Paper20.KPlus_norm2_inv_exact._proof_1_12,
  `Paper20.KPlus_norm2_inv_exact._proof_1_13,
  `Paper20.KPlus_norm2_inv_exact._proof_1_14,
  `Paper20.KPlus_norm2_inv_exact._proof_1_15,
  `Paper20.KPlus_norm2_inv_exact._proof_1_16,
  `Paper20.KPlus_norm2_inv_exact._proof_1_17,
  `Paper20.KPlus_norm2_inv_exact._proof_1_18,
  `Paper20.KPlus_norm2_inv_exact._proof_1_19,
  `Paper20.KPlus_norm2_inv_exact._proof_1_2,
  `Paper20.KPlus_norm2_inv_exact._proof_1_20,
  `Paper20.KPlus_norm2_inv_exact._proof_1_21,
  `Paper20.KPlus_norm2_inv_exact._proof_1_22,
  `Paper20.KPlus_norm2_inv_exact._proof_1_23,
  `Paper20.KPlus_norm2_inv_exact._proof_1_24,
  `Paper20.KPlus_norm2_inv_exact._proof_1_25,
  `Paper20.KPlus_norm2_inv_exact._proof_1_26,
  `Paper20.KPlus_norm2_inv_exact._proof_1_27,
  `Paper20.KPlus_norm2_inv_exact._proof_1_28,
  `Paper20.KPlus_norm2_inv_exact._proof_1_3,
  `Paper20.KPlus_norm2_inv_exact._proof_1_4,
  `Paper20.KPlus_norm2_inv_exact._proof_1_5,
  `Paper20.KPlus_norm2_inv_exact._proof_1_6,
  `Paper20.KPlus_norm2_inv_exact._proof_1_7,
  `Paper20.KPlus_norm2_inv_exact._proof_1_8,
  `Paper20.KPlus_norm2_inv_exact._proof_1_9,
  `Paper20.KPlus_norm4_inv_exact._proof_1_1,
  `Paper20.KPlus_norm4_inv_exact._proof_1_10,
  `Paper20.KPlus_norm4_inv_exact._proof_1_11,
  `Paper20.KPlus_norm4_inv_exact._proof_1_12,
  `Paper20.KPlus_norm4_inv_exact._proof_1_13,
  `Paper20.KPlus_norm4_inv_exact._proof_1_14,
  `Paper20.KPlus_norm4_inv_exact._proof_1_15,
  `Paper20.KPlus_norm4_inv_exact._proof_1_16,
  `Paper20.KPlus_norm4_inv_exact._proof_1_17,
  `Paper20.KPlus_norm4_inv_exact._proof_1_18,
  `Paper20.KPlus_norm4_inv_exact._proof_1_19,
  `Paper20.KPlus_norm4_inv_exact._proof_1_2,
  `Paper20.KPlus_norm4_inv_exact._proof_1_20,
  `Paper20.KPlus_norm4_inv_exact._proof_1_21,
  `Paper20.KPlus_norm4_inv_exact._proof_1_22,
  `Paper20.KPlus_norm4_inv_exact._proof_1_23,
  `Paper20.KPlus_norm4_inv_exact._proof_1_24,
  `Paper20.KPlus_norm4_inv_exact._proof_1_25,
  `Paper20.KPlus_norm4_inv_exact._proof_1_26,
  `Paper20.KPlus_norm4_inv_exact._proof_1_27,
  `Paper20.KPlus_norm4_inv_exact._proof_1_28,
  `Paper20.KPlus_norm4_inv_exact._proof_1_29,
  `Paper20.KPlus_norm4_inv_exact._proof_1_3,
  `Paper20.KPlus_norm4_inv_exact._proof_1_30,
  `Paper20.KPlus_norm4_inv_exact._proof_1_31,
  `Paper20.KPlus_norm4_inv_exact._proof_1_32,
  `Paper20.KPlus_norm4_inv_exact._proof_1_33,
  `Paper20.KPlus_norm4_inv_exact._proof_1_34,
  `Paper20.KPlus_norm4_inv_exact._proof_1_35,
  `Paper20.KPlus_norm4_inv_exact._proof_1_36,
  `Paper20.KPlus_norm4_inv_exact._proof_1_4,
  `Paper20.KPlus_norm4_inv_exact._proof_1_5,
  `Paper20.KPlus_norm4_inv_exact._proof_1_6,
  `Paper20.KPlus_norm4_inv_exact._proof_1_7,
  `Paper20.KPlus_norm4_inv_exact._proof_1_8,
  `Paper20.KPlus_norm4_inv_exact._proof_1_9,
  `Paper20.KPlus_pm2i_bound._proof_1_1,
  `Paper20.KPlus_pm2i_bound._proof_1_2,
  `Paper20.KPlus_pm2i_bound._proof_1_3,
  `Paper20.KPlus_pm2i_bound._proof_1_4,
  `Paper20.KPlus_pm2i_bound._proof_1_5,
  `Paper20.KPlus_pm2i_bound._proof_1_6,
  `Paper20.KPlus_pm2i_bound._proof_1_7,
  `Paper20.KPlus_pm2i_bound._proof_1_8,
  `Paper20.KPlus_splitting_identity._simp_1_1,
  `Paper20.KPlus_unit_exact._proof_1_1,
  `Paper20.KPlus_unit_exact._proof_1_2,
  `Paper20.KPlus_unit_exact._proof_1_3,
  `Paper20.KPlus_unit_exact._proof_1_4,
  `Paper20.L4_norm5_sharp_bound._proof_1_1,
  `Paper20.L4_norm5_sharp_bound._proof_1_2,
  `Paper20.L4_norm5_sharp_bound._proof_1_3,
  `Paper20.L4_norm5_sharp_bound._proof_1_4,
  `Paper20.MVal_attained_on_units._proof_1_1,
  `Paper20.MVal_lower_bound._proof_1_1,
  `Paper20.MVal_lower_bound._proof_1_2,
  `Paper20.MVal_lower_bound._proof_1_3,
  `Paper20.MVal_lower_bound._proof_1_4,
  `Paper20.SL2Mod8.Di._proof_1,
  `Paper20.SL2Mod8.Dm1._proof_1,
  `Paper20.SL2Mod8.Dmi._proof_1,
  `Paper20.SL2Mod8.J._proof_1,
  `Paper20.SL2Mod8.S._proof_1,
  `Paper20.SL2Mod8.T._proof_1,
  `Paper20.SL2Mod8.conjMat8._proof_1,
  `Paper20.SL2Mod8.mul._proof_1,
  `Paper20.SL2Mod8.one._proof_1,
  `Paper20.W128g_eq_32_W4g._proof_1_1,
  `Paper20.W4g_Du_zero._simp_1_1,
  `Paper20.W4g_S._proof_1_1,
  `Paper20.W4g_T._proof_1_1,
  `Paper20.W4g_leftSym_action._simp_1_2,
  `Paper20.W4g_leftSym_action._simp_1_3,
  `Paper20.W4g_matInvWitness._simp_1_2,
  `Paper20.W4g_matInvWitness._simp_1_3,
  `Paper20.W4g_matInvWitness._simp_1_4,
  `Paper20.W4g_mul._proof_1_1,
  `Paper20.W4g_one_eq_four_KPlus._proof_1_1,
  `Paper20.conj8._proof_1,
  `Paper20.conj8._proof_2,
  `Paper20.conj8._proof_3,
  `Paper20.conj8._proof_4,
  `Paper20.conj8._proof_5,
  `Paper20.conj8._proof_6,
  `Paper20.conj8._proof_7,
  `Paper20.conj8._proof_8,
  `Paper20.conjMat._proof_1,
  `Paper20.egcdG._unary._proof_1,
  `Paper20.egcdG._unary.eq_def,
  `Paper20.egcdG_spec._unary,
  `Paper20.even_rprime_norm1_le_one._proof_1_1,
  `Paper20.even_rprime_norm1_le_one._proof_1_2,
  `Paper20.even_rprime_norm1_le_one._proof_1_3,
  `Paper20.even_rprime_norm1_le_one._proof_1_4,
  `Paper20.even_rprime_norm1_le_one._proof_1_5,
  `Paper20.even_rprime_norm1_le_one._proof_1_6,
  `Paper20.even_rprime_odd_col._proof_1_1,
  `Paper20.exists_S5_witnesses._proof_1_1,
  `Paper20.exists_S5_witnesses._proof_1_2,
  `Paper20.exists_S5_witnesses._proof_1_3,
  `Paper20.exists_S5_witnesses._proof_1_4,
  `Paper20.exists_short_gaussian_vector._proof_1_1,
  `Paper20.exists_short_gaussian_vector._proof_1_2,
  `Paper20.exists_short_gaussian_vector._proof_1_3,
  `Paper20.exists_short_gaussian_vector._proof_1_4,
  `Paper20.exists_short_gaussian_vector._proof_1_5,
  `Paper20.exists_short_gaussian_vector._proof_1_6,
  `Paper20.exists_short_gaussian_vector._proof_1_7,
  `Paper20.idx8_gconj._proof_1_1,
  `Paper20.idx8_gconj._proof_1_2,
  `Paper20.instDecidableEqSL2Mod8.decEq._proof_1,
  `Paper20.instDecidableEqSL2Mod8.decEq._proof_2,
  `Paper20.instDecidableEqSL2Mod8.decEq._proof_3,
  `Paper20.instDecidableEqSL2Mod8.decEq._proof_4,
  `Paper20.instDecidableEqSL2Mod8.decEq._proof_5,
  `Paper20.instDecidableEqSL2Mod8.decEq._proof_6,
  `Paper20.isDet1._proof_1,
  `Paper20.isOdd8_iff_gnorm_odd._proof_1_1,
  `Paper20.isOdd8_iff_gnorm_odd._proof_1_2,
  `Paper20.isOdd8_iff_gnorm_odd._proof_1_3,
  `Paper20.isOdd8_iff_gnorm_odd._proof_1_4,
  `Paper20.isOdd8_iff_gnorm_odd._proof_1_5,
  `Paper20.matPn._proof_1,
  `Paper20.maximizer_classification_large._proof_1_1,
  `Paper20.maximizer_five_regimes_large._proof_1_1,
  `Paper20.maximizer_five_regimes_large._proof_1_10,
  `Paper20.maximizer_five_regimes_large._proof_1_11,
  `Paper20.maximizer_five_regimes_large._proof_1_12,
  `Paper20.maximizer_five_regimes_large._proof_1_13,
  `Paper20.maximizer_five_regimes_large._proof_1_14,
  `Paper20.maximizer_five_regimes_large._proof_1_15,
  `Paper20.maximizer_five_regimes_large._proof_1_16,
  `Paper20.maximizer_five_regimes_large._proof_1_17,
  `Paper20.maximizer_five_regimes_large._proof_1_18,
  `Paper20.maximizer_five_regimes_large._proof_1_19,
  `Paper20.maximizer_five_regimes_large._proof_1_2,
  `Paper20.maximizer_five_regimes_large._proof_1_20,
  `Paper20.maximizer_five_regimes_large._proof_1_23,
  `Paper20.maximizer_five_regimes_large._proof_1_24,
  `Paper20.maximizer_five_regimes_large._proof_1_25,
  `Paper20.maximizer_five_regimes_large._proof_1_26,
  `Paper20.maximizer_five_regimes_large._proof_1_27,
  `Paper20.maximizer_five_regimes_large._proof_1_28,
  `Paper20.maximizer_five_regimes_large._proof_1_29,
  `Paper20.maximizer_five_regimes_large._proof_1_3,
  `Paper20.maximizer_five_regimes_large._proof_1_30,
  `Paper20.maximizer_five_regimes_large._proof_1_31,
  `Paper20.maximizer_five_regimes_large._proof_1_32,
  `Paper20.maximizer_five_regimes_large._proof_1_33,
  `Paper20.maximizer_five_regimes_large._proof_1_34,
  `Paper20.maximizer_five_regimes_large._proof_1_35,
  `Paper20.maximizer_five_regimes_large._proof_1_36,
  `Paper20.maximizer_five_regimes_large._proof_1_37,
  `Paper20.maximizer_five_regimes_large._proof_1_38,
  `Paper20.maximizer_five_regimes_large._proof_1_39,
  `Paper20.maximizer_five_regimes_large._proof_1_4,
  `Paper20.maximizer_five_regimes_large._proof_1_40,
  `Paper20.maximizer_five_regimes_large._proof_1_41,
  `Paper20.maximizer_five_regimes_large._proof_1_42,
  `Paper20.maximizer_five_regimes_large._proof_1_43,
  `Paper20.maximizer_five_regimes_large._proof_1_44,
  `Paper20.maximizer_five_regimes_large._proof_1_45,
  `Paper20.maximizer_five_regimes_large._proof_1_46,
  `Paper20.maximizer_five_regimes_large._proof_1_47,
  `Paper20.maximizer_five_regimes_large._proof_1_48,
  `Paper20.maximizer_five_regimes_large._proof_1_49,
  `Paper20.maximizer_five_regimes_large._proof_1_5,
  `Paper20.maximizer_five_regimes_large._proof_1_50,
  `Paper20.maximizer_five_regimes_large._proof_1_51,
  `Paper20.maximizer_five_regimes_large._proof_1_52,
  `Paper20.maximizer_five_regimes_large._proof_1_53,
  `Paper20.maximizer_five_regimes_large._proof_1_54,
  `Paper20.maximizer_five_regimes_large._proof_1_55,
  `Paper20.maximizer_five_regimes_large._proof_1_56,
  `Paper20.maximizer_five_regimes_large._proof_1_57,
  `Paper20.maximizer_five_regimes_large._proof_1_58,
  `Paper20.maximizer_five_regimes_large._proof_1_59,
  `Paper20.maximizer_five_regimes_large._proof_1_6,
  `Paper20.maximizer_five_regimes_large._proof_1_62,
  `Paper20.maximizer_five_regimes_large._proof_1_63,
  `Paper20.maximizer_five_regimes_large._proof_1_64,
  `Paper20.maximizer_five_regimes_large._proof_1_65,
  `Paper20.maximizer_five_regimes_large._proof_1_68,
  `Paper20.maximizer_five_regimes_large._proof_1_69,
  `Paper20.maximizer_five_regimes_large._proof_1_7,
  `Paper20.maximizer_five_regimes_large._proof_1_70,
  `Paper20.maximizer_five_regimes_large._proof_1_71,
  `Paper20.maximizer_five_regimes_large._proof_1_72,
  `Paper20.maximizer_five_regimes_large._proof_1_73,
  `Paper20.maximizer_five_regimes_large._proof_1_74,
  `Paper20.maximizer_five_regimes_large._proof_1_75,
  `Paper20.maximizer_five_regimes_large._proof_1_76,
  `Paper20.maximizer_five_regimes_large._proof_1_77,
  `Paper20.maximizer_five_regimes_large._proof_1_78,
  `Paper20.maximizer_five_regimes_large._proof_1_79,
  `Paper20.maximizer_five_regimes_large._proof_1_8,
  `Paper20.maximizer_five_regimes_large._proof_1_80,
  `Paper20.maximizer_five_regimes_large._proof_1_81,
  `Paper20.maximizer_five_regimes_large._proof_1_82,
  `Paper20.maximizer_five_regimes_large._proof_1_83,
  `Paper20.maximizer_five_regimes_large._proof_1_84,
  `Paper20.maximizer_five_regimes_large._proof_1_9,
  `Paper20.maximizer_iff_large._proof_1_1,
  `Paper20.maximizer_iff_large._proof_1_2,
  `Paper20.maximizer_iff_large._proof_1_3,
  `Paper20.maximizer_iff_large._proof_1_4,
  `Paper20.maximizer_purely_unit_of_abs_s_ge_4._proof_1_1,
  `Paper20.mod8._proof_1,
  `Paper20.norm2_norm2_impossible._proof_1_1,
  `Paper20.orbitReps48._proof_1,
  `Paper20.orbitReps48._proof_10,
  `Paper20.orbitReps48._proof_11,
  `Paper20.orbitReps48._proof_12,
  `Paper20.orbitReps48._proof_13,
  `Paper20.orbitReps48._proof_14,
  `Paper20.orbitReps48._proof_15,
  `Paper20.orbitReps48._proof_16,
  `Paper20.orbitReps48._proof_17,
  `Paper20.orbitReps48._proof_18,
  `Paper20.orbitReps48._proof_19,
  `Paper20.orbitReps48._proof_2,
  `Paper20.orbitReps48._proof_20,
  `Paper20.orbitReps48._proof_21,
  `Paper20.orbitReps48._proof_22,
  `Paper20.orbitReps48._proof_23,
  `Paper20.orbitReps48._proof_24,
  `Paper20.orbitReps48._proof_25,
  `Paper20.orbitReps48._proof_26,
  `Paper20.orbitReps48._proof_27,
  `Paper20.orbitReps48._proof_28,
  `Paper20.orbitReps48._proof_29,
  `Paper20.orbitReps48._proof_3,
  `Paper20.orbitReps48._proof_30,
  `Paper20.orbitReps48._proof_31,
  `Paper20.orbitReps48._proof_32,
  `Paper20.orbitReps48._proof_33,
  `Paper20.orbitReps48._proof_34,
  `Paper20.orbitReps48._proof_35,
  `Paper20.orbitReps48._proof_36,
  `Paper20.orbitReps48._proof_37,
  `Paper20.orbitReps48._proof_38,
  `Paper20.orbitReps48._proof_39,
  `Paper20.orbitReps48._proof_4,
  `Paper20.orbitReps48._proof_40,
  `Paper20.orbitReps48._proof_41,
  `Paper20.orbitReps48._proof_42,
  `Paper20.orbitReps48._proof_43,
  `Paper20.orbitReps48._proof_44,
  `Paper20.orbitReps48._proof_45,
  `Paper20.orbitReps48._proof_46,
  `Paper20.orbitReps48._proof_47,
  `Paper20.orbitReps48._proof_48,
  `Paper20.orbitReps48._proof_5,
  `Paper20.orbitReps48._proof_6,
  `Paper20.orbitReps48._proof_7,
  `Paper20.orbitReps48._proof_8,
  `Paper20.orbitReps48._proof_9,
  `Paper20.orbit_partition_384._simp_1_1,
  `Paper20.sVal4_counts_exact._proof_1_1,
  `Paper20.sVal4_counts_exact._proof_1_2,
  `Paper20.second_tier_asymptotic_four_fifths._proof_1_1,
  `Paper20.second_tier_four_fifths_attained._proof_1_1,
  `Paper20.second_tier_four_fifths_attained._proof_1_11,
  `Paper20.second_tier_four_fifths_attained._proof_1_2,
  `Paper20.second_tier_four_fifths_attained._proof_1_3,
  `Paper20.second_tier_four_fifths_attained._proof_1_4,
  `Paper20.second_tier_four_fifths_attained._proof_1_5,
  `Paper20.second_tier_four_fifths_attained._proof_1_6,
  `Paper20.second_tier_four_fifths_attained._proof_1_7,
  `Paper20.second_tier_four_fifths_attained._proof_1_8,
  `Paper20.second_tier_four_fifths_upper_all._proof_1_1,
  `Paper20.second_tier_four_fifths_upper_all._proof_1_10,
  `Paper20.second_tier_four_fifths_upper_all._proof_1_2,
  `Paper20.second_tier_four_fifths_upper_all._proof_1_3,
  `Paper20.second_tier_four_fifths_upper_all._proof_1_4,
  `Paper20.second_tier_four_fifths_upper_all._proof_1_5,
  `Paper20.second_tier_four_fifths_upper_all._proof_1_6,
  `Paper20.second_tier_four_fifths_upper_all._proof_1_7,
  `Paper20.second_tier_four_fifths_upper_all._proof_1_8,
  `Paper20.second_tier_four_fifths_upper_all._proof_1_9,
  `Paper20.second_tier_limsup_eq_four_fifths._proof_1_1,
  `Paper20.second_tier_limsup_eq_four_fifths._proof_1_2,
  `Paper20.second_tier_limsup_eq_four_fifths._proof_1_3,
  `Paper20.second_tier_limsup_eq_four_fifths._proof_1_4,
  `Paper20.second_tier_strict_gap_large._proof_1_1,
  `Paper20.sharp_extremality_and_classification_master._proof_1_1,
  `Paper20.sharp_extremality_and_classification_master._proof_1_2,
  `Paper20.sharp_extremality_and_classification_master._proof_1_3,
  `Paper20.sharp_extremality_and_classification_master._proof_1_4,
  `Paper20.sharp_extremality_and_classification_master._proof_1_5,
  `Paper20.sharp_extremality_and_classification_master._proof_1_6,
  `Paper20.sharp_extremality_and_classification_master._proof_1_7,
  `Paper20.sharp_extremality_and_classification_master._proof_1_8,
  `Paper20.splitting_bound_generic._proof_1_1,
  `Paper20.splitting_bound_norm5._proof_1_1,
  `Paper20.splitting_bound_norm5._proof_1_2,
  `Paper20.splitting_bound_norm5._proof_1_3,
  `Paper20.splitting_bound_norm5._proof_1_4,
  `Paper20.splitting_bound_norm5._proof_1_5,
  `Paper20.splitting_bound_norm5._proof_1_6,
  `Paper20.splitting_bound_norm5._proof_1_7
]

#eval show MetaM Unit from do
  let env ← getEnv
  -- Helper identifying any declaration local to Audit.lean OR belonging to Paper20 / Paper7
  -- (whether public or `private`, via both `privateToUserName` and module-root inspection).
  let isLocalOrPaperDecl (c : Name) : Bool :=
    if env.constants.map₂.contains c then
      true
    else
      let ur := (Lean.privateToUserName c).getRoot
      if ur == `Paper20 || ur == `Paper7 then
        true
      else
        match env.getModuleIdxFor? c with
        | some idx =>
          let mr := env.header.moduleNames[idx.toNat]!.getRoot
          mr == `Paper20 || mr == `Paper7
        | none => false
  -- Transitive dependency checker traversing ALL audit-local declarations (including `opaque`
  -- via `allowOpaque := true`), and ALL imported `Paper20` / `Paper7` declarations (including `private`).
  let mentionsTransitive (target : Name) (e : Expr) : Bool := Id.run do
    let mut visited : Std.HashSet Name := {}
    let mut stack : List Name := e.getUsedConstants.toList
    while !stack.isEmpty do
      match stack with
      | [] => break
      | c :: rest =>
        stack := rest
        if c == target then
          return true
        if !visited.contains c then
          visited := visited.insert c
          if isLocalOrPaperDecl c then
            if let some cinfo := env.find? c then
              if let some val := cinfo.value? (allowOpaque := true) then
                stack := val.getUsedConstants.toList ++ stack
              stack := cinfo.type.getUsedConstants.toList ++ stack
    return false
  -- Exact canonical kernel-AST builders for all 5 `AuditTable.Paper7.*_eq` RHSs:
  -- verifies bit-for-bit structural `Expr` equality (`rhs == expCanonExpr`) covering
  -- every `List.cons`/`List.nil` element type, nested `Prod.mk` type arguments, canonical
  -- `OfNat`/`Neg` instances (`instOfNatNat`, `instOfNat`, `Int.instNegInt`), and canonical
  -- `Fin.mk` bounds, values, and `of_decide_eq_true` proofs.
  let mkCanonNatExpr (k : Nat) : Expr :=
    mkApp3 (Expr.const ``OfNat.ofNat [Level.zero]) (Expr.const ``Nat [])
      (Expr.lit (.natVal k)) (mkApp (Expr.const ``instOfNatNat []) (Expr.lit (.natVal k)))
  let mkCanonNonnegIntExpr (k : Nat) : Expr :=
    mkApp3 (Expr.const ``OfNat.ofNat [Level.zero]) (Expr.const ``Int [])
      (Expr.lit (.natVal k)) (mkApp (Expr.const ``instOfNat []) (Expr.lit (.natVal k)))
  let mkCanonIntExpr (z : ℤ) : Expr :=
    if 0 ≤ z then mkCanonNonnegIntExpr z.toNat
    else mkApp3 (Expr.const ``Neg.neg [Level.zero]) (Expr.const ``Int [])
      (Expr.const ``Int.instNegInt []) (mkCanonNonnegIntExpr (-z).toNat)
  let mkCanonGIntTypeExpr : Expr :=
    mkApp2 (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const ``Int []) (Expr.const ``Int [])
  let mkCanonGIntListExpr (xs : List (ℤ × ℤ)) : Expr :=
    xs.foldr (fun (x, y) acc =>
      let pair := mkApp4 (Expr.const ``Prod.mk [Level.zero, Level.zero])
        (Expr.const ``Int []) (Expr.const ``Int []) (mkCanonIntExpr x) (mkCanonIntExpr y)
      mkApp3 (Expr.const ``List.cons [Level.zero]) mkCanonGIntTypeExpr pair acc)
      (mkApp (Expr.const ``List.nil [Level.zero]) mkCanonGIntTypeExpr)
  let mkCanonFinTypeExpr (b : Nat) : Expr :=
    mkApp (Expr.const ``Fin []) (mkCanonNatExpr b)
  let mkCanonFinExpr (b v : Nat) : Expr :=
    let eb := mkCanonNatExpr b
    let ev := mkCanonNatExpr v
    let ltProp := mkApp4 (Expr.const ``LT.lt [Level.zero]) (Expr.const ``Nat [])
      (Expr.const ``instLTNat []) ev eb
    let decInst := mkApp2 (Expr.const ``Nat.decLt []) ev eb
    let decEqTrue := mkApp3 (Expr.const ``Eq [Level.succ Level.zero]) (Expr.const ``Bool [])
      (mkApp2 (Expr.const ``Decidable.decide []) ltProp decInst) (Expr.const ``Bool.true [])
    let prf := mkApp3 (Expr.const ``of_decide_eq_true []) ltProp decInst
      (mkApp2 (Expr.const ``id [Level.zero]) decEqTrue
        (mkApp2 (Expr.const ``Eq.refl [Level.succ Level.zero]) (Expr.const ``Bool []) (Expr.const ``Bool.true [])))
    mkApp3 (Expr.const ``Fin.mk []) eb ev prf
  let mkCanonSt11ListExpr (xs : List (Nat × Nat × Nat × ℤ)) : Expr :=
    let tFin3 := mkCanonFinTypeExpr 3
    let tFin8 := mkCanonFinTypeExpr 8
    let tInt := Expr.const ``Int []
    let tP2 := mkApp2 (Expr.const ``Prod [Level.zero, Level.zero]) tFin8 tInt
    let tP1 := mkApp2 (Expr.const ``Prod [Level.zero, Level.zero]) tFin8 tP2
    let tEntry := mkApp2 (Expr.const ``Prod [Level.zero, Level.zero]) tFin3 tP1
    xs.foldr (fun (j, u, v, w) acc =>
      let e2 := mkApp4 (Expr.const ``Prod.mk [Level.zero, Level.zero]) tFin8 tInt (mkCanonFinExpr 8 v) (mkCanonIntExpr w)
      let e1 := mkApp4 (Expr.const ``Prod.mk [Level.zero, Level.zero]) tFin8 tP2 (mkCanonFinExpr 8 u) e2
      let e0 := mkApp4 (Expr.const ``Prod.mk [Level.zero, Level.zero]) tFin3 tP1 (mkCanonFinExpr 3 j) e1
      mkApp3 (Expr.const ``List.cons [Level.zero]) tEntry e0 acc)
      (mkApp (Expr.const ``List.nil [Level.zero]) tEntry)
  let expWP4 : List (ℤ × ℤ) := [(0, 0), (0, 4), (0, 0), (0, 4), (0, -4), (4, 0), (0, -4), (-4, 0)]
  let expZ2  : List (ℤ × ℤ) := [(0, 0), (1, 1), (0, 0), (-1, -1), (1, -1), (0, 0), (-1, 1), (0, 0)]
  let expF24 : List (ℤ × ℤ) := [(0, 0), (0, -1), (0, 0), (0, -1), (0, 1), (-2, 0), (0, 1), (2, 0)]
  let expFAC : List (ℤ × ℤ) := [(2, 0), (-1, -1), (-1, 1)]
  let expST11Raw : List (Nat × Nat × Nat × ℤ) := [
    (0, 2, 2, -4), (0, 2, 3, 2), (0, 2, 1, 2),
    (0, 3, 2, 2),  (0, 3, 3, -1), (0, 3, 1, -1),
    (0, 1, 2, 2),  (0, 1, 3, -1), (0, 1, 1, -1),
    (1, 5, 5, -4), (1, 5, 6, 2), (1, 5, 4, 2),
    (1, 6, 5, 2),  (1, 6, 6, -1), (1, 6, 4, -1),
    (1, 4, 5, 2),  (1, 4, 6, -1), (1, 4, 4, -1),
    (2, 7, 7, -4), (2, 7, 4, 2), (2, 7, 6, 2),
    (2, 4, 7, 2),  (2, 4, 4, -1), (2, 4, 6, -1),
    (2, 6, 7, 2),  (2, 6, 4, -1), (2, 6, 6, -1)
  ]
  let tableChecks : List (Name × Name × Option Nat × Expr) := [
    (`AuditTable.Paper7.wp4Tab_eq, `Paper7.wp4Tab, some 8, mkCanonGIntListExpr expWP4),
    (`AuditTable.Paper7.z2Tab_eq, `Paper7.z2Tab, some 8, mkCanonGIntListExpr expZ2),
    (`AuditTable.Paper7.f24Tab_eq, `Paper7.f24Tab, some 8, mkCanonGIntListExpr expF24),
    (`AuditTable.Paper7.facDiv4_eq, `Paper7.facDiv4, some 3, mkCanonGIntListExpr expFAC),
    (`AuditTable.Paper7.st11_eq, `Paper7.st11, none, mkCanonSt11ListExpr expST11Raw)
  ]
  let st11EntryType : Expr :=
    let tFin3 := mkCanonFinTypeExpr 3
    let tFin8 := mkCanonFinTypeExpr 8
    let tInt := Expr.const ``Int []
    mkApp2 (Expr.const ``Prod [Level.zero, Level.zero]) tFin3
      (mkApp2 (Expr.const ``Prod [Level.zero, Level.zero]) tFin8
        (mkApp2 (Expr.const ``Prod [Level.zero, Level.zero]) tFin8 tInt))
  for (thmName, targetConst, finN?, expCanonRhs) in tableChecks do
    let some (.thmInfo tInfo) := env.find? thmName
      | throwError "AUDIT FAILURE: missing pure-kernel table proof {thmName}"
    let tAxs ← collectAxioms thmName
    for ax in tAxs do
      if !allowedAxioms.contains ax then
        throwError "AUDIT FAILURE: kernel table proof {thmName} uses disallowed axiom {ax}"
    if !tInfo.type.isAppOfArity ``Eq 3 then
      throwError "AUDIT FAILURE: kernel table proof {thmName} is not an equality"
    let rhs := tInfo.type.getArg! 2
    if mentionsTransitive targetConst rhs then
      throwError "AUDIT FAILURE: kernel table proof {thmName} RHS directly or transitively self-references {targetConst}"
    if rhs.getUsedConstants.any isLocalOrPaperDecl then
      throwError "AUDIT FAILURE: kernel table proof {thmName} RHS must be a pure literal without local/Paper7/Paper20 constants"
    let expCanonType : Expr :=
      match finN? with
      | none =>
        let expCarrier := mkApp (Expr.const ``List [Level.zero]) st11EntryType
        mkApp3 (Expr.const ``Eq [Level.succ Level.zero]) expCarrier (mkConst targetConst) expCanonRhs
      | some n =>
        let expCarrier := mkApp (Expr.const ``List [Level.zero]) (Expr.const ``Paper7.GInt [])
        let expLhs := mkApp4 (Expr.const ``List.map [Level.zero, Level.zero])
          (mkCanonFinTypeExpr n) (Expr.const ``Paper7.GInt []) (mkConst targetConst)
          (mkApp (Expr.const ``List.finRange []) (mkCanonNatExpr n))
        mkApp3 (Expr.const ``Eq [Level.succ Level.zero]) expCarrier expLhs expCanonRhs
    if tInfo.type != expCanonType then
      throwError "AUDIT FAILURE: kernel table proof {thmName} type is not structurally identical to the canonical equality AST"
  if expectedTheorems.eraseDups.length != expectedTheorems.length then
    throwError "AUDIT FAILURE: duplicate theorem names in expectedTheorems"
  if expectedTheorems.length != 133 then
    throwError "AUDIT FAILURE: expected 133 explicit theorem statements, got {expectedTheorems.length}"
  if expectedPublicDefs.eraseDups.length != expectedPublicDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedPublicDefs"
  if expectedPublicDefs.length != 46 then
    throwError "AUDIT FAILURE: expected 46 public definitions, got {expectedPublicDefs.length}"
  if expectedCompilerAuxDefs.eraseDups.length != expectedCompilerAuxDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedCompilerAuxDefs"
  if expectedCompilerAuxDefs.length != 29 then
    throwError "AUDIT FAILURE: expected 29 compiler auxiliary definitions, got {expectedCompilerAuxDefs.length}"
  if expectedCompilerAuxThms.eraseDups.length != expectedCompilerAuxThms.length then
    throwError "AUDIT FAILURE: duplicate names in expectedCompilerAuxThms"
  if expectedCompilerAuxThms.length != 24 then
    throwError "AUDIT FAILURE: expected 24 compiler auxiliary theorems, got {expectedCompilerAuxThms.length}"
  -- Verify every expected theorem exists, uses only allowed axioms, AND has a mechanically
  -- linked `AuditSig.<decl>` check referencing `decl` with definitionally equal type!
  let mut checked := 0
  for decl in expectedTheorems do
    let some (.thmInfo declInfo) := env.find? decl
      | throwError "AUDIT FAILURE: declaration {decl} is missing or is not a theorem"
    let axioms ← collectAxioms decl
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError "AUDIT FAILURE: {decl} depends on disallowed axiom {ax}"
    let sigName : Name := (`AuditSig ++ decl).appendAfter "_sig"
    let some (.thmInfo sigInfo) := env.find? sigName
      | throwError "AUDIT FAILURE: missing mechanically-linked signature check {sigName} for {decl}"
    let sigAxioms ← collectAxioms sigName
    for ax in sigAxioms do
      if !allowedAxioms.contains ax then
        throwError "AUDIT FAILURE: signature check {sigName} depends on disallowed axiom {ax}"
    if !sigInfo.value.getUsedConstants.contains decl then
      throwError "AUDIT FAILURE: signature check {sigName} proof does not reference {decl}"
    let eqType ← Lean.Meta.isDefEq sigInfo.type declInfo.type
    if !eqType then
      throwError "AUDIT FAILURE: signature type mismatch between {sigName} and {decl}"
    checked := checked + 1
  -- Verify every expected public definition exists AND has a mechanically linked,
  -- structurally verified `AuditPin.<dname>_pin`:
  --   * exact binder count, exact `BinderInfo` metadata, and exact binder types matching `defInfo.type`,
  --   * exact LHS = `dname x₁ … xₖ` (41 direct pins) OR complete 4-field `.a/.b/.c/.d`
  --     projection coverage of `dname x₁ … xₖ` (5 structure-valued pins),
  --   * transitive absence of `dname` from the RHS across audit-local aliases and `Paper20` defs
  --     (all 45 non-recursive defs),
  --   * exact `Paper20.egcdG.eq_def` type match + transitive non-self-referential base branch for `egcdG`.
  let rec splitAndEqs (e : Expr) : Option (List (Expr × Expr)) :=
    if e.isAppOfArity ``And 2 then do
      let l ← splitAndEqs (e.getArg! 0)
      let r ← splitAndEqs (e.getArg! 1)
      return l ++ r
    else if e.isAppOfArity ``Eq 3 then
      some [(e.getArg! 1, e.getArg! 2)]
    else
      none
  let mut pinned := 0
  for dname in expectedPublicDefs do
    let some (.defnInfo defInfo) := env.find? dname
      | throwError "AUDIT FAILURE: public definition {dname} is missing or is not a def"
    let pinName : Name := (`AuditPin ++ dname).appendAfter "_pin"
    let some (.thmInfo pinInfo) := env.find? pinName
      | throwError "AUDIT FAILURE: missing mechanically-linked definition pin {pinName} for {dname}"
    let pinAxioms ← collectAxioms pinName
    for ax in pinAxioms do
      if !allowedAxioms.contains ax then
        throwError "AUDIT FAILURE: definition pin {pinName} depends on disallowed axiom {ax}"
    Lean.Meta.forallTelescope defInfo.type fun defArgs _ => do
      Lean.Meta.forallTelescope pinInfo.type fun pinArgs pinBody => do
        if pinArgs.size != defArgs.size then
          throwError "AUDIT FAILURE: definition pin {pinName} has {pinArgs.size} binders, expected {defArgs.size} matching {dname}"
        let mut defTyInst := defInfo.type
        let mut pinTyInst := pinInfo.type
        for i in [:pinArgs.size] do
          let .forallE _ dom body defBi := defTyInst
            | throwError "AUDIT FAILURE: internal arity mismatch checking {pinName}"
          let .forallE _ pinDom pinBodyRest pinBi := pinTyInst
            | throwError "AUDIT FAILURE: internal pin arity mismatch checking {pinName}"
          if pinBi != defBi then
            throwError "AUDIT FAILURE: definition pin {pinName} binder #{i} binder-info mismatch vs {dname}"
          if !(← Lean.Meta.isDefEq pinDom dom) then
            throwError "AUDIT FAILURE: definition pin {pinName} binder #{i} type mismatch vs {dname}"
          defTyInst := body.instantiate1 pinArgs[i]!
          pinTyInst := pinBodyRest.instantiate1 pinArgs[i]!
        let expectedApp : Expr := mkAppN (mkConst dname) pinArgs
        let some eqs := splitAndEqs pinBody
          | throwError "AUDIT FAILURE: definition pin {pinName} conclusion is not an equality (or conjunction of equalities)"
        let projSpec? : Option (Name × List (Nat × Name)) :=
          if dname == `Paper20.SL2Mod8.mul || dname == `Paper20.SL2Mod8.conjMat8 || dname == `Paper20.mod8 then
            some (`Paper20.SL2Mod8, [(0, `Paper20.SL2Mod8.a), (1, `Paper20.SL2Mod8.b), (2, `Paper20.SL2Mod8.c), (3, `Paper20.SL2Mod8.d)])
          else if dname == `Paper20.conjMat || dname == `Paper20.matPn then
            some (`Paper7.SL2Zi, [(0, `Paper7.SL2Zi.a), (1, `Paper7.SL2Zi.b), (2, `Paper7.SL2Zi.c), (3, `Paper7.SL2Zi.d)])
          else
            none
        match projSpec? with
        | some (structName, pspecs) =>
          if eqs.length != 4 then
            throwError "AUDIT FAILURE: componentwise pin {pinName} must have 4 component equations (.a, .b, .c, .d), got {eqs.length}"
          for ((pidx, pname), (lhs, rhs)) in pspecs.zip eqs do
            let expFn : Expr := mkApp (mkConst pname) expectedApp
            let expProj : Expr := Expr.proj structName pidx expectedApp
            if lhs != expFn && lhs != expProj then
              throwError "AUDIT FAILURE: componentwise pin {pinName} LHS mismatch for projection {pname}"
            if mentionsTransitive dname rhs then
              throwError "AUDIT FAILURE: direct or transitive self-reference in componentwise pin {pinName} for {dname}"
        | none =>
          if eqs.length != 1 then
            throwError "AUDIT FAILURE: direct pin {pinName} must be a single equality, got {eqs.length}"
          let (lhs, rhs) := eqs.head!
          if lhs != expectedApp then
            throwError "AUDIT FAILURE: direct pin {pinName} LHS is not exact application of {dname} to its binders"
          if dname == `Paper20.egcdG then
            let some (.thmInfo eqDefInfo) := env.find? `Paper20.egcdG.eq_def
              | throwError "AUDIT FAILURE: missing Paper20.egcdG.eq_def"
            if !(← Lean.Meta.isDefEq pinInfo.type eqDefInfo.type) then
              throwError "AUDIT FAILURE: recursive pin {pinName} type does not match Paper20.egcdG.eq_def"
            if !pinInfo.value.getUsedConstants.contains `Paper20.egcdG.eq_def then
              throwError "AUDIT FAILURE: recursive pin {pinName} proof does not reference Paper20.egcdG.eq_def"
            if !rhs.isAppOfArity ``ite 5 then
              throwError "AUDIT FAILURE: recursive pin {pinName} RHS is not an if-then-else unfolding"
            if mentionsTransitive dname (rhs.getArg! 3) then
              throwError "AUDIT FAILURE: recursive pin {pinName} base branch self-references {dname}"
          else
            if mentionsTransitive dname rhs then
              throwError "AUDIT FAILURE: direct or transitive self-reference in direct pin {pinName} for {dname}"
    pinned := pinned + 1
  for aname in expectedCompilerAuxDefs do
    unless (env.find? aname).any (fun c => c matches .defnInfo _) do
      throwError "AUDIT FAILURE: expected compiler auxiliary def {aname} is missing"
  for atname in expectedCompilerAuxThms do
    unless (env.find? atname).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: expected compiler auxiliary theorem {atname} is missing"
  -- Verify zero stray `AuditSig.*`, `AuditPin.*`, or `AuditTable.*` declarations (public, private, or underscore-prefixed)
  let expectedSigNames : List Name := expectedTheorems.map (fun d => (`AuditSig ++ d).appendAfter "_sig")
  let expectedPinNames : List Name := expectedPublicDefs.map (fun d => (`AuditPin ++ d).appendAfter "_pin")
  for (n, _) in env.constants.map₂.toList do
    let un := Lean.privateToUserName n
    if un.getRoot == `AuditSig && !Lean.Meta.isMatcherCore env n && !expectedSigNames.contains n then
      throwError "AUDIT FAILURE: unexpected stray AuditSig declaration {n}"
    if un.getRoot == `AuditPin && !Lean.Meta.isMatcherCore env n && !expectedPinNames.contains n then
      throwError "AUDIT FAILURE: unexpected stray AuditPin declaration {n}"
    if un.getRoot == `AuditTable && !Lean.Meta.isMatcherCore env n && !expectedTableTheorems.contains n then
      throwError "AUDIT FAILURE: unexpected stray AuditTable declaration {n}"
  -- Verify exact internal declaration inventories (5 non-private internal defs, 369 internal thms)
  if expectedInternalDefs.eraseDups.length != expectedInternalDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedInternalDefs"
  if expectedInternalDefs.length != 5 then
    throwError "AUDIT FAILURE: expected 5 internal definitions, got {expectedInternalDefs.length}"
  for idn in expectedInternalDefs do
    unless (env.find? idn).any (fun c => c matches .defnInfo _) do
      throwError "AUDIT FAILURE: expected internal def {idn} is missing"
  if expectedInternalThms.eraseDups.length != expectedInternalThms.length then
    throwError "AUDIT FAILURE: duplicate names in expectedInternalThms"
  if expectedInternalThms.length != 369 then
    throwError "AUDIT FAILURE: expected 369 internal theorems, got {expectedInternalThms.length}"
  for itn in expectedInternalThms do
    unless (env.find? itn).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: expected internal theorem {itn} is missing"
  -- Complete bijective inventory & axiom traversal across ALL declarations originating in Paper20 modules:
  --   * EVERY private declaration must have canonical compiler-generated private name
  --     `n == mkPrivateNameCore modName (privateToUserName n)` (rejects fabricated `_root_._private.*`),
  --   * EVERY non-private declaration must match an exact name and declaration kind in the
  --     enumerated inventories (zero prefix heuristics; 613 exact non-private + 409 canonical private = 1022).
  let expectedStructProjs : List Name := [
    `Paper20.SL2Mod8.a, `Paper20.SL2Mod8.b, `Paper20.SL2Mod8.c, `Paper20.SL2Mod8.d
  ]
  let mut totalThms : Nat := 0
  let mut totalDecls : Nat := 0
  let mut privateDecls : Nat := 0
  let mut nonPrivateDecls : Nat := 0
  let mut unpinnedDefs : List Name := []
  let mut unlistedPublicThms : List Name := []
  let mut unexpectedPublicDecls : List Name := []
  for (n, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if modName.getRoot == `Paper20 then
      totalDecls := totalDecls + 1
      let isGenuinePrivate : Bool :=
        if isPrivateName n then
          n == mkPrivateNameCore modName (privateToUserName n)
        else false
      if isPrivateName n && !isGenuinePrivate then
        throwError "AUDIT FAILURE: fabricated or malformed private name {n} in {modName}"
      if isGenuinePrivate then
        privateDecls := privateDecls + 1
        match info with
        | .axiomInfo _ =>
          throwError "AUDIT FAILURE: unapproved local axiom {n} in {modName}"
        | .quotInfo _ =>
          throwError "AUDIT FAILURE: unexpected quotient declaration {n} in {modName}"
        | _ => pure ()
      else
        nonPrivateDecls := nonPrivateDecls + 1
        match info with
        | .axiomInfo _ =>
          throwError "AUDIT FAILURE: unapproved local axiom {n} in {modName}"
        | .quotInfo _ =>
          throwError "AUDIT FAILURE: unexpected quotient declaration {n} in {modName}"
        | .opaqueInfo _ =>
          throwError "AUDIT FAILURE: unapproved public opaque declaration {n} in {modName}"
        | .inductInfo _ =>
          if n != `Paper20.SL2Mod8 then
            unexpectedPublicDecls := n :: unexpectedPublicDecls
        | .ctorInfo _ =>
          if n != `Paper20.SL2Mod8.mk then
            unexpectedPublicDecls := n :: unexpectedPublicDecls
        | .recInfo _ =>
          if n != `Paper20.SL2Mod8.rec then
            unexpectedPublicDecls := n :: unexpectedPublicDecls
        | .thmInfo _ =>
          if n.getRoot != `Paper20 then
            unexpectedPublicDecls := n :: unexpectedPublicDecls
          else
            totalThms := totalThms + 1
            if !expectedTheorems.contains n && !expectedCompilerAuxThms.contains n && !expectedInternalThms.contains n then
              unlistedPublicThms := n :: unlistedPublicThms
        | .defnInfo _ =>
          if n.getRoot != `Paper20 then
            unexpectedPublicDecls := n :: unexpectedPublicDecls
          else if env.isProjectionFn n then
            if !expectedStructProjs.contains n then
              unexpectedPublicDecls := n :: unexpectedPublicDecls
          else if !expectedPublicDefs.contains n && !expectedCompilerAuxDefs.contains n && !expectedInternalDefs.contains n then
            unpinnedDefs := n :: unpinnedDefs
      let axs ← collectAxioms n
      for ax in axs do
        if !allowedAxioms.contains ax then
          throwError "AUDIT FAILURE: declaration {n} in {modName} uses disallowed axiom {ax}"
  if !unexpectedPublicDecls.isEmpty then
    throwError "AUDIT FAILURE: unexpected public declarations in Paper20 modules: {unexpectedPublicDecls}"
  if !unpinnedDefs.isEmpty then
    throwError "AUDIT FAILURE: unpinned public definitions in Paper20: {unpinnedDefs}"
  if !unlistedPublicThms.isEmpty then
    throwError "AUDIT FAILURE: unlisted public theorems in Paper20: {unlistedPublicThms}"
  if privateDecls != 409 then
    throwError "AUDIT FAILURE: expected 409 canonical private declarations in Paper20, got {privateDecls}"
  if nonPrivateDecls != 613 then
    throwError "AUDIT FAILURE: expected 613 exact non-private declarations in Paper20, got {nonPrivateDecls}"
  if totalThms != 526 then
    throwError "AUDIT FAILURE: expected 526 namespace theorems in Paper20, got {totalThms} (totalDecls={totalDecls})"
  if totalDecls != 1022 then
    throwError "AUDIT FAILURE: expected 1022 imported Paper20 declarations, got {totalDecls}"
  IO.println s!"AUDIT INVENTORY OK: {checked}/{expectedTheorems.length} mechanically-linked named theorems, {pinned}/{expectedPublicDefs.length} mechanically-linked pinned public definitions, {expectedCompilerAuxDefs.length}/{expectedCompilerAuxDefs.length} compiler-aux defs, {expectedCompilerAuxThms.length}/{expectedCompilerAuxThms.length} compiler-aux thms ({totalThms} namespace theorems, {totalDecls} imported Paper20 declarations; axioms subset of [propext, Classical.choice, Quot.sound])."
