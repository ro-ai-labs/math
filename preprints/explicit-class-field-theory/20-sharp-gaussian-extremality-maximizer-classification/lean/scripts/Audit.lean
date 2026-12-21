import Lean
import Paper20

open Lean Paper7

/-- Strict axiom, inventory, pure-kernel (`by decide`) Paper 07 table equality proofs
    (`AuditTable.Paper7.*_eq`), 100% mechanically-linked structural public-definition pinning
    (`AuditPin.*_pin`: exact binder count, binder metadata `BinderInfo`, and binder types
    matching `defInfo.type`, exact LHS target application `dname x₁ … xₖ` or complete 4-field
    `.a/.b/.c/.d` projection coverage, transitive non-self-reference of `dname` across
    audit-local aliases and `Paper20` definitions for all 159 non-recursive defs, and exact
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
  `Paper20.second_tier_limsup_eq_four_fifths,
  `Paper20.F4N_base_attained,
  `Paper20.FReal_three_quarters,
  `Paper20.gridValue_eq,
  `Paper20.sharp_bound,
  `Paper20.sharp_cells,
  `Paper20.sharp_counts,
  `Paper20.sharp_equality_iff,
  `Paper20.sharp_exhaustion,
  `Paper20.sharp_filter,
  `Paper20.sharp_five,
  `Paper20.sharp_four_attained,
  `Paper20.sharp_four_distinct,
  `Paper20.sharp_four_suffices,
  `Paper20.sharp_grid,
  `Paper20.sharp_maximum,
  `Paper20.sharp_middle,
  `Paper20.sharp_real,
  `Paper20.sharp_record,
  `Paper20.sharp_regimes,
  `Paper20.sharp_small,
  `Paper20.sharp_sporadic_iff,
  `Paper20.sharp_strict_gap,
  `Paper20.sharp_tail,
  `Paper20.sharp_witnesses,
  `Paper20.dir_aligned_attained,
  `Paper20.dir_attained,
  `Paper20.dir_base_attained,
  `Paper20.dir_batch_0,
  `Paper20.dir_batch_1,
  `Paper20.dir_batch_2,
  `Paper20.dir_batch_3,
  `Paper20.dir_batch_4,
  `Paper20.dir_batch_5,
  `Paper20.dir_conj_symbol,
  `Paper20.dir_conj_twelve,
  `Paper20.dir_cover,
  `Paper20.dir_disk_sound,
  `Paper20.dir_eight,
  `Paper20.dir_endpoints,
  `Paper20.dir_exact,
  `Paper20.dir_filter,
  `Paper20.dir_five,
  `Paper20.dir_large,
  `Paper20.dir_large_strong,
  `Paper20.dir_limit,
  `Paper20.dir_lower,
  `Paper20.dir_multiple,
  `Paper20.dir_multiple_strong,
  `Paper20.dir_peak_lift,
  `Paper20.dir_peak_lift_of_not_dvd,
  `Paper20.dir_peak_outside,
  `Paper20.dir_radial,
  `Paper20.dir_radial_family,
  `Paper20.dir_radial_limit,
  `Paper20.dir_small,
  `Paper20.dir_upper,
  `Paper20.middle_remainders,
  `Paper20.scaled_split,
  `Paper20.axis_error,
  `Paper20.axis_limit,
  `Paper20.product_axis_cap,
  `Paper20.product_bound,
  `Paper20.product_cut,
  `Paper20.product_edge,
  `Paper20.product_five_witness,
  `Paper20.product_real_cap,
  `Paper20.product_real_witness,
  `Paper20.product_slopes,
  `Paper20.product_witness,
  `Paper20.angularSupport_le,
  `Paper20.angular_A_le,
  `Paper20.angular_B_le,
  `Paper20.angular_cut,
  `Paper20.angular_direct_le,
  `Paper20.angular_divides_iff,
  `Paper20.angular_envelope_le,
  `Paper20.angular_error,
  `Paper20.angular_fits_bound,
  `Paper20.angular_five,
  `Paper20.angular_floor,
  `Paper20.angular_fold_div,
  `Paper20.angular_fold_dot,
  `Paper20.angular_line_le,
  `Paper20.angular_mask_bit,
  `Paper20.angular_mass_total,
  `Paper20.angular_one_ray,
  `Paper20.angular_pair_bound,
  `Paper20.angular_profile_eq,
  `Paper20.angular_profile_knots,
  `Paper20.angular_profile_mass,
  `Paper20.angular_profile_mass_total,
  `Paper20.angular_profile_weight,
  `Paper20.angular_profile_weight_total,
  `Paper20.angular_profiles_distinct,
  `Paper20.angular_reflect_div,
  `Paper20.angular_reflect_mul,
  `Paper20.angular_reflect_norm,
  `Paper20.angular_reflect_twice,
  `Paper20.angular_support_profile,
  `Paper20.angular_transfer,
  `Paper20.angular_two_rays,
  `Paper20.angular_upper,
  `Paper20.axis_estimate,
  `Paper20.complete_five,
  `Paper20.diskValue_continuous,
  `Paper20.disk_abs_continuous,
  `Paper20.disk_actual_count,
  `Paper20.disk_area_holder,
  `Paper20.disk_base,
  `Paper20.disk_cdf,
  `Paper20.disk_cdf_bounds,
  `Paper20.disk_cdf_holder,
  `Paper20.disk_cdf_null,
  `Paper20.disk_cdf_support,
  `Paper20.disk_conj_le,
  `Paper20.disk_crt_average,
  `Paper20.disk_denominator,
  `Paper20.disk_direct,
  `Paper20.disk_edge_count,
  `Paper20.disk_edge_law,
  `Paper20.disk_endpoint_rate,
  `Paper20.disk_envelope,
  `Paper20.disk_finite,
  `Paper20.disk_floor,
  `Paper20.disk_fold_count,
  `Paper20.disk_index_inl_iff,
  `Paper20.disk_index_period,
  `Paper20.disk_law,
  `Paper20.disk_le_iff,
  `Paper20.disk_lift_le,
  `Paper20.disk_mask_period,
  `Paper20.disk_mix_const,
  `Paper20.disk_mix_mono,
  `Paper20.disk_mixture,
  `Paper20.disk_model_count,
  `Paper20.disk_multiple_frequency,
  `Paper20.disk_null,
  `Paper20.disk_open_frequency,
  `Paper20.disk_pointwise,
  `Paper20.disk_pq_error,
  `Paper20.disk_probability,
  `Paper20.disk_profile_frequency,
  `Paper20.disk_sector,
  `Paper20.disk_sector_count,
  `Paper20.disk_signed_frequency,
  `Paper20.disk_small_split,
  `Paper20.disk_support,
  `Paper20.disk_tail,
  `Paper20.disk_tail_iff,
  `Paper20.disk_top,
  `Paper20.disk_uniform_rate,
  `Paper20.disk_value_eq,
  `Paper20.disk_value_profile,
  `Paper20.multiple_product_dvd,
  `Paper20.product_gap,
  `Paper20.exact_batch0,
  `Paper20.exact_batch1,
  `Paper20.exact_batch2,
  `Paper20.exact_batch3,
  `Paper20.exact_batch4,
  `Paper20.exact_batch5,
  `Paper20.exact_batch6,
  `Paper20.exact_disk_sound,
  `Paper20.gridLong_eq,
  `Paper20.gridValue_eq_8191,
  `Paper20.list_affine,
  `Paper20.list_attained,
  `Paper20.list_auto,
  `Paper20.list_base_le,
  `Paper20.list_coarse,
  `Paper20.list_conj_le,
  `Paper20.list_cover,
  `Paper20.list_disk_verified,
  `Paper20.list_exact,
  `Paper20.list_exact_affine,
  `Paper20.list_finite_formula,
  `Paper20.list_five,
  `Paper20.list_floor,
  `Paper20.list_large,
  `Paper20.list_le_disk,
  `Paper20.list_le_iff,
  `Paper20.list_lift_iff,
  `Paper20.list_lift_le,
  `Paper20.list_maximum,
  `Paper20.list_price_bound,
  `Paper20.list_reduce,
  `Paper20.list_representatives,
  `Paper20.list_seventeen,
  `Paper20.one_attained,
  `Paper20.one_batch0,
  `Paper20.one_batch1,
  `Paper20.one_batch2,
  `Paper20.one_batch3,
  `Paper20.one_disk_verified,
  `Paper20.one_exact,
  `Paper20.one_exception_505,
  `Paper20.one_exception_85,
  `Paper20.one_finite,
  `Paper20.one_five,
  `Paper20.one_height,
  `Paper20.one_large,
  `Paper20.one_limit,
  `Paper20.one_lower,
  `Paper20.one_medium,
  `Paper20.one_price,
  `Paper20.one_rows,
  `Paper20.one_second_lift,
  `Paper20.one_target_attained,
  `Paper20.one_target_limit,
  `Paper20.cmCompleted_add,
  `Paper20.cmCompleted_double,
  `Paper20.cmCompleted_neg,
  `Paper20.cmCompleted_zero,
  `Paper20.cmCorrection_unique,
  `Paper20.cmZeta_add,
  `Paper20.cmZeta_hasDerivAt,
  `Paper20.cmZeta_hasSum,
  `Paper20.cmZeta_hasSumLocallyUniformly,
  `Paper20.cmZeta_neg,
  `Paper20.cm_add,
  `Paper20.cm_analytic_ann,
  `Paper20.cm_analytic_residue,
  `Paper20.cm_analytic_tables,
  `Paper20.cm_ann,
  `Paper20.cm_arctan,
  `Paper20.cm_completed_scaled,
  `Paper20.cm_correction,
  `Paper20.cm_correction_i,
  `Paper20.cm_correction_square,
  `Paper20.cm_curve,
  `Paper20.cm_deriv_wp_i,
  `Paper20.cm_disk_eq,
  `Paper20.cm_embed_add,
  `Paper20.cm_embed_mul,
  `Paper20.cm_embed_neg,
  `Paper20.cm_embed_sub,
  `Paper20.cm_eta_pi,
  `Paper20.cm_f_table,
  `Paper20.cm_foundation,
  `Paper20.cm_g2_ne,
  `Paper20.cm_generate,
  `Paper20.cm_germ,
  `Paper20.cm_germ_general,
  `Paper20.cm_injective,
  `Paper20.cm_interpolation,
  `Paper20.cm_kernel,
  `Paper20.cm_lattice_i,
  `Paper20.cm_lift,
  `Paper20.cm_marked,
  `Paper20.cm_neg,
  `Paper20.cm_on,
  `Paper20.cm_param_add,
  `Paper20.cm_param_neg,
  `Paper20.cm_param_some,
  `Paper20.cm_regular_analytic,
  `Paper20.cm_regular_eq,
  `Paper20.cm_rep,
  `Paper20.cm_residue_table,
  `Paper20.cm_roots,
  `Paper20.cm_rotate,
  `Paper20.cm_rows,
  `Paper20.cm_rows_cancel,
  `Paper20.cm_scalar,
  `Paper20.cm_square,
  `Paper20.cm_states,
  `Paper20.cm_states_support,
  `Paper20.cm_step,
  `Paper20.cm_symbol,
  `Paper20.cm_three_lifts,
  `Paper20.cm_times,
  `Paper20.cm_total,
  `Paper20.cm_total_integral,
  `Paper20.cm_word,
  `Paper20.cm_word_independent,
  `Paper20.cm_wp_deriv,
  `Paper20.cm_wp_double,
  `Paper20.cm_wp_gaussian,
  `Paper20.cm_wp_half,
  `Paper20.cm_wp_i,
  `Paper20.cm_wp_lift,
  `Paper20.cm_wp_surjective,
  `Paper20.cm_wp_table,
  `Paper20.cm_wp_tangent,
  `Paper20.cm_z_table,
  `Paper20.cm_zeta_dup,
  `Paper20.cm_zeta_i,
  `Paper20.cm_zeta_value,
  `Paper20.cm_chord_zeta,
  `Paper20.cm_cost_add,
  `Paper20.cm_cost_even,
  `Paper20.cm_cost_even_right,
  `Paper20.cm_cost_neg,
  `Paper20.cm_d_disk,
  `Paper20.cm_d_maximum,
  `Paper20.cm_d_reciprocity,
  `Paper20.cm_d_regular,
  `Paper20.cm_d_reps,
  `Paper20.cm_d_symbol,
  `Paper20.cm_delta_period,
  `Paper20.cm_det,
  `Paper20.cm_double_cross,
  `Paper20.cm_double_prod,
  `Paper20.cm_double_sum,
  `Paper20.cm_end_embed,
  `Paper20.cm_end_sub,
  `Paper20.cm_exceptional,
  `Paper20.cm_f_i,
  `Paper20.cm_f_period,
  `Paper20.cm_frob_all,
  `Paper20.cm_frob_corrected,
  `Paper20.cm_frob_zeta,
  `Paper20.cm_good,
  `Paper20.cm_index,
  `Paper20.cm_ker,
  `Paper20.cm_ker_crt,
  `Paper20.cm_ker_eq,
  `Paper20.cm_ker_map,
  `Paper20.cm_ker_mem,
  `Paper20.cm_ker_shift,
  `Paper20.cm_kernel_exists,
  `Paper20.cm_log_ne,
  `Paper20.cm_partial,
  `Paper20.cm_partial_zero,
  `Paper20.cm_phi_boundary,
  `Paper20.cm_phi_cocycle,
  `Paper20.cm_phi_period,
  `Paper20.cm_phi_shear,
  `Paper20.cm_phi_swap,
  `Paper20.cm_phi_word,
  `Paper20.cm_primary_fix,
  `Paper20.cm_primary_ne,
  `Paper20.cm_reciprocity,
  `Paper20.cm_start_ne,
  `Paper20.cm_terminal,
  `Paper20.cm_trace_delta,
  `Paper20.cm_trace_f_all,
  `Paper20.cm_trace_reps,
  `Paper20.cm_trace_x,
  `Paper20.cm_trace_z,
  `Paper20.cm_translated,
  `Paper20.cm_weighted,
  `Paper20.cm_word_translated,
  `Paper20.cm_wp_fiber_all,
  `Paper20.cm_x_dist,
  `Paper20.cm_x_period,
  `Paper20.cm_z_add_all,
  `Paper20.cm_z_dist,
  `Paper20.cm_zeta_regular,
  `Paper20.cm_zstar_neg,
  `Paper20.cm_zstar_period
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
  `Paper20.secondTierTailSup,
  `Paper20.gridCut,
  `Paper20.gridValue,
  `Paper20.grid,
  `Paper20.sporadicRows,
  `Paper20.InTwelve,
  `Paper20.dirBase,
  `Paper20.dirCut,
  `Paper20.dirDisk,
  `Paper20.dirHeight,
  `Paper20.dirMax,
  `Paper20.dirPeak,
  `Paper20.dirTarget,
  `Paper20.dirValue,
  `Paper20.dirWork,
  `Paper20.normTable,
  `Paper20.axisMax,
  `Paper20.axisSlope,
  `Paper20.productRealCap,
  `Paper20.productSlopes,
  `Paper20.AngularLine.eval,
  `Paper20.angularPrime,
  `Paper20.angularDivides,
  `Paper20.angularBit,
  `Paper20.angularMask,
  `Paper20.angularDirect,
  `Paper20.angularTag,
  `Paper20.angularVector,
  `Paper20.angularRow,
  `Paper20.angularRows,
  `Paper20.angularEnvelope,
  `Paper20.angularFold,
  `Paper20.angularSupport,
  `Paper20.angularReflect,
  `Paper20.angularLast,
  `Paper20.angularProfile,
  `Paper20.angularProfileValue,
  `Paper20.AngularLine.dot,
  `Paper20.angularFits,
  `Paper20.angularMass,
  `Paper20.angularProfileIndex,
  `Paper20.angularProfileMass,
  `Paper20.angularProfileWeight,
  `Paper20.angularSplitVector,
  `Paper20.angularSplitLine,
  `Paper20.diskPeriod,
  `Paper20.diskMax,
  `Paper20.diskPQ,
  `Paper20.diskIndex,
  `Paper20.diskRows,
  `Paper20.diskLines,
  `Paper20.diskAngle,
  `Paper20.diskModel,
  `Paper20.diskMix,
  `Paper20.diskCDF,
  `Paper20.diskSample,
  `Paper20.diskEmpirical,
  `Paper20.diskValue,
  `Paper20.diskArea,
  `Paper20.diskLimit,
  `Paper20.gridLong,
  `Paper20.exactDisk,
  `Paper20.oneValue,
  `Paper20.oneQ,
  `Paper20.oneHeight,
  `Paper20.oneTarget,
  `Paper20.oneDisks,
  `Paper20.onePrices,
  `Paper20.listLift,
  `Paper20.listMax,
  `Paper20.listCut,
  `Paper20.listDisks,
  `Paper20.cmCurve,
  `Paper20.cmNeg,
  `Paper20.cmI,
  `Paper20.cmPlus,
  `Paper20.cmPoint,
  `Paper20.cmTimes,
  `Paper20.cmScalar,
  `Paper20.cmRoot,
  `Paper20.cmShift,
  `Paper20.cmWeight,
  `Paper20.cmEmbed,
  `Paper20.cmX,
  `Paper20.cmZ,
  `Paper20.cmF,
  `Paper20.cmResidue,
  `Paper20.cmRegular,
  `Paper20.cmZeta,
  `Paper20.cmCorrection,
  `Paper20.cmCompleted,
  `Paper20.cmParam,
  `Paper20.cmZStar,
  `Paper20.cmRep,
  `Paper20.cmMarked,
  `Paper20.cmR,
  `Paper20.cmStep,
  `Paper20.cmWord,
  `Paper20.cmTwistWord,
  `Paper20.cmTotal,
  `Paper20.cmEnd,
  `Paper20.cmFiber,
  `Paper20.cmKer,
  `Paper20.cmGood,
  `Paper20.cmFStar,
  `Paper20.cmDelta,
  `Paper20.cmCost,
  `Paper20.cmProd,
  `Paper20.cmPhi,
  `Paper20.cmLog,
  `Paper20.cmU,
  `Paper20.cmT,
  `Paper20.cmD,
  `Paper20.cmTranslated,
  `Paper20.cmPhiMat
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
  `Paper20.second_tier_four_fifths_attained.match_1_9,
  `Paper20.F4N_base_attained.match_1_3,
  `Paper20.productRealCap.match_1,
  `Paper20.productSlopes.match_1,
  `Paper20.AngularLine.casesOn,
  `Paper20.AngularLine.ctorIdx,
  `Paper20.AngularLine.mk.noConfusion,
  `Paper20.AngularLine.noConfusion,
  `Paper20.AngularLine.noConfusionType,
  `Paper20.AngularLine.recOn,
  `Paper20.AngularProfile.casesOn,
  `Paper20.AngularProfile.ctorIdx,
  `Paper20.AngularProfile.mk.noConfusion,
  `Paper20.AngularProfile.noConfusion,
  `Paper20.AngularProfile.noConfusionType,
  `Paper20.AngularProfile.recOn,
  `Paper20.angularProfile.match_1,
  `Paper20.diskRows.match_1,
  `Paper20.instDecidableEqAngularLine,
  `Paper20.instDecidableEqAngularLine.decEq,
  `Paper20.instDecidableEqAngularLine.decEq.match_1,
  `Paper20.instReprAngularLine,
  `Paper20.instReprAngularLine.repr,
  `Paper20.cmCurve.match_1,
  `Paper20.cmPlus.match_1,
  `Paper20.cmPoint.match_1,
  `Paper20.cmStep.match_1,
  `Paper20.cmX.match_1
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
  `Paper20.sVal4.eq_1,
  `Paper20.F4N.eq_1,
  `Paper20.dirBase.eq_1,
  `Paper20.dirHeight.eq_1,
  `Paper20.dirPeak.eq_1,
  `Paper20.dirValue.eq_1,
  `Paper20.dirWork.eq_1,
  `Paper20.eps4.eq_1,
  `Paper20.AngularLine.dot.eq_1,
  `Paper20.AngularLine.eval.eq_1,
  `Paper20.AngularLine.mk.inj,
  `Paper20.AngularLine.mk.injEq,
  `Paper20.AngularLine.mk.sizeOf_spec,
  `Paper20.AngularProfile.mk.inj,
  `Paper20.AngularProfile.mk.injEq,
  `Paper20.AngularProfile.mk.sizeOf_spec,
  `Paper20.angularDirect.eq_1,
  `Paper20.angularDivides.eq_1,
  `Paper20.angularFits.eq_1,
  `Paper20.angularFold.eq_1,
  `Paper20.angularMass.eq_1,
  `Paper20.angularPrime.eq_1,
  `Paper20.angularProfileValue.eq_1,
  `Paper20.angularReflect.eq_1,
  `Paper20.angularRow.eq_1,
  `Paper20.angularRows.eq_1,
  `Paper20.angularSplitLine.eq_1,
  `Paper20.angularSplitVector.eq_1,
  `Paper20.angularTag.eq_1,
  `Paper20.diskAngle.eq_1,
  `Paper20.diskArea.eq_1,
  `Paper20.diskCDF.eq_1,
  `Paper20.diskIndex.eq_1,
  `Paper20.diskLimit.eq_1,
  `Paper20.diskMix.eq_1,
  `Paper20.diskModel.eq_1,
  `Paper20.diskPeriod.eq_1,
  `Paper20.diskRows.eq_1,
  `Paper20.diskRows.eq_2,
  `Paper20.diskRows.eq_3,
  `Paper20.diskSample.eq_1,
  `Paper20.diskValue.eq_1,
  `Paper20.FReal.eq_1,
  `Paper20.GCong.eq_1,
  `Paper20.GInvCong.eq_1,
  `Paper20.InS5.eq_1,
  `Paper20.exactDisk.eq_1,
  `Paper20.listDisks.eq_1,
  `Paper20.oneDisks.eq_1,
  `Paper20.oneHeight.eq_1,
  `Paper20.oneTarget.eq_1,
  `Paper20.oneValue.eq_1,
  `Paper20.productSlopes.eq_1,
  `Paper20.productSlopes.eq_10,
  `Paper20.productSlopes.eq_11,
  `Paper20.productSlopes.eq_12,
  `Paper20.productSlopes.eq_13,
  `Paper20.productSlopes.eq_14,
  `Paper20.productSlopes.eq_15,
  `Paper20.productSlopes.eq_16,
  `Paper20.productSlopes.eq_17,
  `Paper20.productSlopes.eq_18,
  `Paper20.productSlopes.eq_19,
  `Paper20.productSlopes.eq_2,
  `Paper20.productSlopes.eq_20,
  `Paper20.productSlopes.eq_21,
  `Paper20.productSlopes.eq_3,
  `Paper20.productSlopes.eq_4,
  `Paper20.productSlopes.eq_5,
  `Paper20.productSlopes.eq_6,
  `Paper20.productSlopes.eq_7,
  `Paper20.productSlopes.eq_8,
  `Paper20.productSlopes.eq_9,
  `Paper20.cmCompleted.eq_1,
  `Paper20.cmCurve.eq_1,
  `Paper20.cmCurve.eq_2,
  `Paper20.cmEmbed.eq_1,
  `Paper20.cmF.eq_1,
  `Paper20.cmI.eq_1,
  `Paper20.cmI.eq_2,
  `Paper20.cmNeg.eq_1,
  `Paper20.cmNeg.eq_2,
  `Paper20.cmParam.eq_1,
  `Paper20.cmPlus.eq_1,
  `Paper20.cmPlus.eq_2,
  `Paper20.cmPlus.eq_3,
  `Paper20.cmPoint.eq_1,
  `Paper20.cmPoint.eq_2,
  `Paper20.cmPoint.eq_3,
  `Paper20.cmPoint.eq_4,
  `Paper20.cmPoint.eq_5,
  `Paper20.cmPoint.eq_6,
  `Paper20.cmPoint.eq_7,
  `Paper20.cmPoint.eq_8,
  `Paper20.cmR.eq_1,
  `Paper20.cmRegular.eq_1,
  `Paper20.cmRep.eq_1,
  `Paper20.cmResidue.eq_1,
  `Paper20.cmRoot.eq_1,
  `Paper20.cmStep.eq_1,
  `Paper20.cmStep.eq_2,
  `Paper20.cmWeight.eq_1,
  `Paper20.cmWord.eq_1,
  `Paper20.cmX.eq_1,
  `Paper20.cmX.eq_2,
  `Paper20.cmZ.eq_1,
  `Paper20.cmZ.eq_2,
  `Paper20.cmZStar.eq_1,
  `Paper20.SL2Mod8.one.eq_1,
  `Paper20.cmCost.eq_1,
  `Paper20.cmDelta.eq_1,
  `Paper20.cmFStar.eq_1,
  `Paper20.cmKer.eq_1,
  `Paper20.cmLog.eq_1,
  `Paper20.cmPhi.eq_1,
  `Paper20.cmPhiMat.eq_1,
  `Paper20.cmProd.eq_1,
  `Paper20.cmShift.eq_1,
  `Paper20.cmT.eq_1,
  `Paper20.cmTranslated.eq_1,
  `Paper20.cmTwistWord.eq_1,
  `Paper20.cmU.eq_1
]

def allowedAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

section AuditPin

open Paper20

-- === Mechanically-Linked Public Mathematical Definition Pinning (160/160) ===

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
       else if nc == 8 then 32^2
       else if nc == 9 then 63^2
       else if nc == 10 then 70^2
       else if nc == 13 then 88^2
       else if nc == 16 then 128^2
       else if nc == 17 then 148^2
       else if nc == 18 then 126^2
       else if nc == 20 then 200^2
       else 0) := rfl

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

namespace AuditGrid
private def walk : ℕ → GInt → GInt → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℤ → Option ℤ
  | 0, _, _, _, _, _, _, _ => some 100000
  | t+1, a, c, u, v, w, z, k =>
    if c == (0,0) then if gnorm a == 1 then some k else none
    else
      let qr := divmodNearest a c
      let q := qr.1
      let x := idx8 q
      let v' := add8 (mul8 u x) v
      let z' := add8 (mul8 w x) z
      let b := L4Col1 u w
      let d := q.1*b.1 + q.2*b.2 + (deltaS (mul8 u v') + deltaS (mul8 w z'))
      walk t c (gneg qr.2) v' (neg8 u) z' (neg8 w) (k + d)

private def divides (c k : GInt) : Bool := (divmodNearest k c).2 == (0,0)
private def verify (c k : GInt) : Bool :=
  if 2*gnorm k > gnorm c then true else
  match gridValue c k with
  | none => true
  | some v => 5 * |v| < 16 * MVal c + 16 ||
    divides c (gsub k (-1,0)) || divides c (gsub k (0,1)) || divides c (gsub k (0,-1)) ||
    divides c (gsub (gmul (0,2) k) (1,0)) || divides c (gsub (gmul (0,-2) k) (1,0)) ||
    (5 * |v| == 16 * MVal c + 16 && c.2 == 0 && c.1 % 20 == 17 && decide (1 < c.1) &&
     (divides c (gsub k (1,2)) || divides c (gsub k (1,-2)) ||
     divides c (gsub (gmul (1,2) k) (1,0)) || divides c (gsub (gmul (1,-2) k) (1,0))))

end AuditGrid

theorem AuditPin.Paper20.grid_pin (c : GInt) (n : ℕ) :
    grid c n =
      (let axis := (List.range (2*n+1)).map fun i => (i:ℤ)-(n:ℤ)
       axis.all fun i => axis.all fun j => AuditGrid.verify c (i,j)) := rfl

theorem AuditPin.Paper20.gridValue_pin (c k : GInt) :
    gridValue c k = AuditGrid.walk 14 (gadd k (gmul (gsub (1,0) k) c)) c 1 0 0 1 0 := rfl

theorem AuditPin.Paper20.gridCut_pin (m : ℤ) :
    gridCut m = [0,18,32,85,85,324,386,722,1090,1250,1682,2026].getD m.toNat 0 := rfl

theorem AuditPin.Paper20.sporadicRows_pin :
    sporadicRows =
      [((3, -2), (6, 0), -1),
       ((3, -2), (10, 0), 1),
       ((3, -2), (11, 0), -1),
       ((3, 2), (6, 0), 1),
       ((3, 2), (10, 0), -1),
       ((3, 2), (11, 0), 1),
       ((5, -4), (12, 0), 2),
       ((5, -4), (24, 0), 2),
       ((5, 4), (12, 0), -2),
       ((5, 4), (24, 0), -2),
       ((-7, 0), (2, 1), -2),
       ((-7, 0), (2, 6), 2),
       ((-7, 0), (3, 1), -2),
       ((-7, 0), (3, 6), 2),
       ((7, -2), (8, 0), 2),
       ((7, -2), (43, 0), -2),
       ((7, 2), (8, 0), -2),
       ((7, 2), (43, 0), 2),
       ((9, 0), (2, 4), -2),
       ((9, 0), (2, 5), 2),
       ((9, 0), (5, 2), 2),
       ((9, 0), (5, 7), -2),
       ((-11, 0), (1, 2), -3),
       ((-11, 0), (1, 9), 3),
       ((11, -2), (12, 0), 3),
       ((11, -2), (73, 0), 3),
       ((11, 2), (12, 0), -3),
       ((11, 2), (73, 0), -3),
       ((13, 0), (1, 2), 3),
       ((13, 0), (1, 11), -3),
       ((13, 0), (12, 4), 3),
       ((13, 0), (12, 9), -3),
       ((17, 0), (1, 2), 4),
       ((17, 0), (1, 15), -4),
       ((17, 0), (7, 3), 4),
       ((17, 0), (7, 14), -4)] := rfl

namespace AuditDisk
private def remZero (c z : GInt) : Bool := (divmodNearest z c).2 == (0,0)

private def diskEntry (c k : GInt) : Bool :=
  if 2*gnorm k > gnorm c then true else
  match gridValue c k with
  | none => true
  | some v =>
    let w := 5*|v|
    (decide (w ≤ dirTarget c) &&
      (decide (w < 16 ∨ (w-16)^2 < 20*gnorm c) ||
       [(1,1),(1,-1),(-1,1),(-1,-1),(2,0),(-2,0)].any fun u =>
         remZero c (gsub (gmul u k) (1,0)))) ||
    remZero c (gsub k (-1,0)) || remZero c (gsub k (0,1)) || remZero c (gsub k (0,-1)) ||
    remZero c (gsub (gmul (0,2) k) (1,0)) || remZero c (gsub (gmul (0,-2) k) (1,0))

end AuditDisk

theorem AuditPin.Paper20.InTwelve_pin (a c : GInt) :
    InTwelve a c =
      (InS5 a c ∨ GCong c a (1,0) ∨ ∃ n : GInt, (gnorm n = 2 ∨ gnorm n = 4) ∧ GInvCong c a n) := rfl

theorem AuditPin.Paper20.dirBase_pin (c : GInt) :
    dirBase c =
      (5*(|c.2| + 2*eps4 c)) := rfl

theorem AuditPin.Paper20.dirCut_pin (k : ℤ) :
    dirCut k =
      ([25,25,41,85,324,386,722,1250,1764,2304,2916,3600,4356,5184,6084,7056,8100].getD k.toNat 0) := rfl

theorem AuditPin.Paper20.dirDisk_pin (p : GInt × ℕ) :
    dirDisk p =
      (let axis := (List.range (2*p.2+1)).map fun i => (i:ℤ)-(p.2:ℤ)
       decide (gnorm p.1 < 2*((p.2:ℤ)+1)^2) &&
         axis.all fun i => axis.all fun j => AuditDisk.diskEntry p.1 (i,j)) := rfl

theorem AuditPin.Paper20.dirHeight_pin (c : GInt) :
    dirHeight c =
      (max (4*|c.1-1| + 2*|c.2|) (5*|c.2|)) := rfl

theorem AuditPin.Paper20.dirMax_pin (c : GInt) :
    dirMax c =
      (if gnorm c = 29 then dirBase c
       else max (dirBase c) (max (dirPeak c) (dirPeak (gconj c)))) := rfl

theorem AuditPin.Paper20.dirPeak_pin (c : GInt) :
    dirPeak c =
      (max |dirValue c false| |dirValue c true|) := rfl

theorem AuditPin.Paper20.dirTarget_pin (c : GInt) :
    dirTarget c =
      (if gnorm c % 5 = 0 then dirHeight c + 16 else dirMax c) := rfl

theorem AuditPin.Paper20.dirValue_pin (c : GInt) (inv : Bool) :
    dirValue c inv =
      (4*(c.1-1)-2*c.2 +
         (if (c.1+2*c.2)%5 = 2 then 16
          else if (c.1+2*c.2)%5 = 3 then (if inv then -8 else 12)
          else if (c.1+2*c.2)%5 = 4 then (if inv then 8 else -12)
          else 0)) := rfl

theorem AuditPin.Paper20.dirWork_pin (i : ℕ) :
    dirWork i =
      (if i = 0 then
         [((-43, 0), 30), ((-19, 20), 19), ((-25, 10), 19), ((13, 20), 16),
          ((15, 18), 16), ((-5, 22), 15), ((-1, 22), 15), ((-7, 20), 14),
          ((-19, 8), 14), ((19, 6), 14), ((-17, 6), 12), ((15, 10), 12),
          ((5, 12), 9), ((9, 8), 8), ((-7, 8), 7), ((7, 6), 6),
          ((7, 2), 5), ((-3, 4), 3), ((1, 4), 2)] else
       if i = 1 then
         [((-25, 26), 25), ((-15, 24), 20), ((-9, 26), 19), ((7, 26), 19),
          ((23, 6), 16), ((-23, 0), 16), ((3, 22), 15), ((19, 10), 15),
          ((17, 12), 14), ((-9, 18), 14), ((-19, 0), 13), ((-1, 18), 12),
          ((-1, 14), 9), ((-13, 2), 9), ((1, 12), 8), ((-9, 6), 7),
          ((-9, 2), 6), ((-5, 6), 5), ((5, 0), 3), ((3, 2), 2)] else
       if i = 2 then
         [((-31, 4), 22), ((29, 0), 20), ((27, 6), 19), ((-27, 0), 19),
          ((25, 0), 17), ((7, 22), 16), ((21, 8), 15), ((9, 20), 15),
          ((11, 18), 14), ((13, 16), 14), ((19, 2), 13), ((17, 8), 13),
          ((-13, 10), 11), ((-9, 10), 9), ((7, 10), 8), ((-11, 0), 7),
          ((5, 8), 6), ((-3, 8), 6), ((5, 4), 4)] else
       if i = 3 then
         [((-23, 20), 21), ((21, 20), 20), ((-21, 18), 19), ((27, 2), 19),
          ((-21, 14), 17), ((17, 16), 16), ((-11, 20), 16), ((-15, 16), 15),
          ((-21, 2), 14), ((5, 20), 14), ((-17, 10), 13), ((9, 16), 12),
          ((15, 2), 10), ((13, 4), 9), ((11, 6), 8), ((-5, 10), 7),
          ((3, 10), 7), ((-7, 4), 5), ((-7, 0), 4)] else
       if i = 4 then
         [((-27, 12), 20), ((19, 22), 20), ((-17, 22), 19), ((-27, 4), 19),
          ((23, 14), 19), ((23, 2), 16), ((-13, 18), 15), ((-21, 6), 15),
          ((21, 0), 14), ((-3, 20), 14), ((1, 20), 14), ((3, 18), 12),
          ((9, 12), 10), ((-11, 8), 9), ((13, 0), 9), ((11, 2), 7),
          ((-1, 10), 7), ((1, 8), 5), ((3, 6), 4)] else
       if i = 5 then
         [((17, 24), 20), ((29, 4), 20), ((25, 12), 19), ((13, 24), 19),
          ((-25, 6), 18), ((19, 14), 16), ((-19, 12), 15), ((-17, 14), 15),
          ((21, 4), 15), ((15, 14), 14), ((-11, 16), 13), ((-5, 18), 13),
          ((11, 10), 10), ((-7, 12), 9), ((-3, 12), 8), ((-11, 4), 8),
          ((9, 4), 6), ((9, 0), 6), ((-5, 2), 3), ((-3, 0), 2)] else
       []) := rfl

theorem AuditPin.Paper20.normTable_pin :
    normTable =
      ([
       (1,250), (2,750), (4,1500), (5,1200), (8,1000), (9,1750), (10,1750),
       (13,1693), (16,2000), (17,2177), (18,1750), (20,2500), (25,3750),
       (26,3825), (29,4039), (32,4243), (34,4374), (36,4500), (37,4563),
       (40,4744), (41,4803), (45,5032), (49,5250), (50,5304), (52,5409),
       (53,5461), (58,5712), (61,5858), (64,6000), (65,6047), (68,6185),
       (72,6364), (73,6409), (74,6452), (80,6709), (81,6750), (82,6792),
       (85,6915), (89,7076), (90,7116), (97,7387), (98,7425), (100,7500),
       (101,7538), (104,7649), (106,7722), (109,7831), (113,7973),
       (116,8078), (117,8113), (121,8250), (122,8285), (125,8386)]) := rfl

theorem AuditPin.Paper20.axisMax_pin (r : ℤ) :
    axisMax r = (
      sSup {v : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (r,0) ∧
        ¬ InS5 M.a (r,0) ∧ v = |(KPlusMat M : ℝ)|}) := rfl

theorem AuditPin.Paper20.axisSlope_pin (r : ℤ) :
    axisSlope r = (
      if ¬17 ∣ r then 2/17 else if ¬13 ∣ r then 5/52 else if ¬3 ∣ r then 1/12
      else if ¬37 ∣ r then 3/37 else 2/25) := rfl

theorem AuditPin.Paper20.productRealCap_pin (p : ℤ) :
    productRealCap p = (match p with
     | 9 => 3
     | 13 => 5
     | 17 => 8
     | 25 => 8
     | 26 => 4
     | 29 => 7
     | 34 => 8
     | 36 => 12
     | 37 => 12
     | _ => 0) := rfl

theorem AuditPin.Paper20.productSlopes_pin (p : ℤ) :
    productSlopes p = (match p with
     | 0 => [(0,0)]
     | 1 => [(-1,-1), (0,0), (0,2), (1,-1)]
     | 2 => [(0,-2), (0,0), (0,2)]
     | 4 => [(-4,0), (0,-4), (0,0), (0,4), (4,0)]
     | 5 => [(-4,-2), (-3,-1), (-1,3), (0,0), (1,3), (3,-1), (4,-2)]
     | 8 => [(0,0)]
     | 9 => [(-3,3), (0,-6), (0,0), (3,3)]
     | 10 => [(-4,-2), (-4,2), (0,0), (4,-2), (4,2)]
     | 13 => [(-5,-1), (-4,6), (-1,-5), (0,0), (1,-5), (4,6), (5,-1)]
     | 16 => [(0,0)]
     | 17 => [(-8,2), (-5,3), (-3,-5), (0,0), (3,-5), (5,3), (8,2)]
     | 18 => [(0,-6), (0,0), (0,6)]
     | 20 => [(-8,-4), (-8,4), (-4,-8), (-4,8), (0,0), (4,-8), (4,8), (8,-4), (8,4)]
     | 25 => [(-8,-6), (-7,-1), (-5,-5), (-1,7), (0,0), (0,10), (1,7), (5,-5), (7,-1), (8,-6)]
     | 26 => [(-4,-6), (-4,6), (0,0), (4,-6), (4,6)]
     | 29 => [(-7,3), (-4,-10), (-3,7), (0,0), (3,7), (4,-10), (7,3)]
     | 32 => [(0,0)]
     | 34 => [(-8,-2), (-8,2), (0,0), (8,-2), (8,2)]
     | 36 => [(-12,0), (0,-12), (0,0), (0,12), (12,0)]
     | 37 => [(-12,-2), (-7,-5), (-5,7), (0,0), (5,7), (7,-5), (12,-2)]
     | _ => []) := rfl

end AuditPin

section AuditPin
open Paper7 Paper20 Complex
open scoped Classical PeriodPair ComplexConjugate

theorem AuditPin.Paper20.cmEnd_pin (L : PeriodPair) (c : ℂ) :
    cmEnd L c = (∀ t ∈ L.lattice, c*t ∈ L.lattice) := rfl

theorem AuditPin.Paper20.cmFiber_pin (L : PeriodPair) (c x : ℂ) (s : Finset ℂ) :
    cmFiber L c x s = ((∀ p ∈ s, c*p-x ∈ L.lattice) ∧
      ∀ t : ℂ, c*t-x ∈ L.lattice → ∃! p, p ∈ s ∧ t-p ∈ L.lattice) := rfl

theorem AuditPin.Paper20.cmKer_pin (L : PeriodPair) (c : ℂ) :
    cmKer L c = (if h : ∃ s : Finset ℂ, cmFiber L c 0 s ∧ (s.card : ℂ) = c * star c
      then h.choose else ∅) := rfl

theorem AuditPin.Paper20.cmGood_pin (L : PeriodPair) (c : ℂ) :
    cmGood L c = (c ≠ 0 ∧ cmEnd L c ∧ cmFiber L c 0 (cmKer L c) ∧
      ((cmKer L c).card : ℂ) = c * star c) := rfl

theorem AuditPin.Paper20.cmFStar_pin (L : PeriodPair) (z : ℂ) :
    cmFStar L z = ((cmZStar L z)^2 - ℘[L] z)/2 := rfl

theorem AuditPin.Paper20.cmDelta_pin (L : PeriodPair) (z : ℂ) :
    cmDelta L z = (if z ∈ L.lattice then 1 else 0) := rfl

theorem AuditPin.Paper20.cmCost_pin (L : PeriodPair) (q x y : ℂ) :
    cmCost L q x y = conj q * cmFStar L x + q * cmDelta L x * ℘[L] y := rfl

theorem AuditPin.Paper20.cmProd_pin (L : PeriodPair) (a c x y : ℂ) :
    cmProd L a c x y =
      (∑ p ∈ cmKer L c, cmZStar L (x/c+p) * cmZStar L (a*(x/c+p)+y)) / c := rfl

theorem AuditPin.Paper20.cmPhi_pin (L : PeriodPair) (a b c d x y : ℂ) :
    cmPhi L a b c d x y = (if c = 0 then -cmCost L (a*b) x y
      else cmProd L a c x y - cmCost L (a/c) x y - cmCost L (d/c) (a*x+c*y) (b*x+d*y)) := rfl

theorem AuditPin.Paper20.cmLog_pin (L : PeriodPair) (u z : ℂ) :
    cmLog L u z = ℘'[L] z / (2*(℘[L] z - ℘[L] u)) := rfl

theorem AuditPin.Paper20.cmU_pin (u : ℂ) (k : Fin 3) :
    cmU u k = cmEmbed (cmRep (cmShift k))*u := rfl

theorem AuditPin.Paper20.cmT_pin (u : ℂ) (j : Fin 3) :
    cmT u j = cmEmbed (cmRep (cmRoot j))*u := rfl

theorem AuditPin.Paper20.cmD_pin (L : PeriodPair) (u a c : ℂ) :
    cmD L u a c = (let R (z : ℂ) := cmLog L u (a*z) / cmLog L u z
                    ∑ p ∈ (cmKer L c).filter (fun p => p ∉ L.lattice),
                      (R p - (R (p+u) + R (p-u))/2)) := rfl

theorem AuditPin.Paper20.cmTranslated_pin (L : PeriodPair) (u a b c d : ℂ) :
    cmTranslated L u a b c d = ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (-8 * cmR L u j / I * cmWeight k * cmWeight l) *
        cmPhi L a b c d (cmU u k - cmT u j) (cmT u j + cmU u l) := rfl

theorem AuditPin.Paper20.cmPhiMat_pin (L : PeriodPair) (M : SL2Zi) (x y : ℂ) :
    cmPhiMat L M x y =
      cmPhi L (cmEmbed M.a) (cmEmbed M.b) (cmEmbed M.c) (cmEmbed M.d) x y := rfl

end AuditPin


section AuditPin
open Paper7 Paper20 Complex
open scoped PeriodPair

theorem AuditPin.Paper20.cmCurve_pin (P : Option (ℂ × ℂ)) :
    cmCurve P = (match P with
      | none => True
      | some (x,y) => y^2 = 4*x^3 - 4*x) := rfl

theorem AuditPin.Paper20.cmNeg_pin (P : Option (ℂ × ℂ)) :
    cmNeg P = (match P with
      | none => none
      | some (x,y) => some (x,-y)) := rfl

theorem AuditPin.Paper20.cmI_pin (P : Option (ℂ × ℂ)) :
    cmI P = (match P with
      | none => none
      | some (x,y) => some (-x,I*y)) := rfl

theorem AuditPin.Paper20.cmPlus_pin (P Q : Option (ℂ × ℂ)) :
    cmPlus P Q = (match P, Q with
      | none, R => R
      | R, none => R
      | some (x,y), some (u,v) =>
        if x = u ∧ y + v = 0 then none else
        let m := if x = u then (3*x^2-1)/y else (v-y)/(2*(u-x))
        let t := m^2-x-u
        some (t,2*m*(x-t)-y)) := rfl

theorem AuditPin.Paper20.cmPoint_pin (a : Fin 8) :
    cmPoint a = (match a with
      | 0 => none
      | 1 => some (I,2-2*I)
      | 2 => some (0,0)
      | 3 => some (I,-(2-2*I))
      | 4 => some (-I,2+2*I)
      | 5 => some (1,0)
      | 6 => some (-I,-(2+2*I))
      | 7 => some (-1,0)) := rfl

theorem AuditPin.Paper20.cmTimes_pin (n : ℤ) (P : Option (ℂ × ℂ)) :
    cmTimes n P =
      (let Q := (cmPlus P)^[n.natAbs] none
       if n < 0 then cmNeg Q else Q) := rfl

theorem AuditPin.Paper20.cmScalar_pin (z : GInt) (P : Option (ℂ × ℂ)) :
    cmScalar z P = cmPlus (cmTimes z.1 P) (cmI (cmTimes z.2 P)) := rfl

theorem AuditPin.Paper20.cmRoot_pin (j : Fin 3) : cmRoot j = ![2,5,7] j := rfl

theorem AuditPin.Paper20.cmShift_pin (a : Fin 3) : cmShift a = ![0,1,3] a := rfl

theorem AuditPin.Paper20.cmWeight_pin (a : Fin 3) :
    cmWeight a = (if a = 0 then 2 else -1) := rfl

theorem AuditPin.Paper20.cmEmbed_pin (q : GInt) :
    cmEmbed q = (q.1:ℂ) + q.2*I := rfl

theorem AuditPin.Paper20.cmX_pin (P : Option (ℂ × ℂ)) :
    cmX P = (match P with
      | none => 0
      | some (x,_) => x) := rfl

theorem AuditPin.Paper20.cmZ_pin (P : Option (ℂ × ℂ)) :
    cmZ P = (match P with
      | none => 0
      | some (x,y) => -((3*x^2-1)/(2*y))) := rfl

theorem AuditPin.Paper20.cmF_pin (P : Option (ℂ × ℂ)) :
    cmF P = ((cmZ P)^2 - cmX P)/2 := rfl

theorem AuditPin.Paper20.cmResidue_pin (j : Fin 3) :
    cmResidue j =
      (let e := cmX (cmPoint (cmRoot j))
       (e-I)/(3*e^2-1)) := rfl

theorem AuditPin.Paper20.cmRegular_pin (L : PeriodPair) (z : ℂ) :
    cmRegular L z = 1 + z^2 * L.weierstrassPExcept 0 z := rfl

theorem AuditPin.Paper20.cmZeta_pin (L : PeriodPair) (z : ℂ) :
    cmZeta L z = ∑' l : L.lattice, (1/(z-l) + 1/(l:ℂ) + z/(l:ℂ)^2) := rfl

theorem AuditPin.Paper20.cmCorrection_pin (L : PeriodPair) :
    cmCorrection L =
      L.basis.constr ℝ (fun i => cmZeta L (L.ω₁/2+L.basis i) - cmZeta L (L.ω₁/2)) := rfl

theorem AuditPin.Paper20.cmCompleted_pin (L : PeriodPair) (z : ℂ) :
    cmCompleted L z = cmZeta L z - cmCorrection L z := rfl

open scoped Classical in
theorem AuditPin.Paper20.cmParam_pin (L : PeriodPair) (z : ℂ) :
    cmParam L z = (if z ∈ L.lattice then none else some (℘[L] z,℘'[L] z)) := rfl

open scoped Classical in
theorem AuditPin.Paper20.cmZStar_pin (L : PeriodPair) (z : ℂ) :
    cmZStar L z = (if z ∈ L.lattice then 0 else cmCompleted L z) := rfl

theorem AuditPin.Paper20.cmRep_pin (a : Fin 8) :
    cmRep a = ![(0,0),(1,0),(2,0),(-1,0),(0,1),(1,1),(0,-1),(-1,1)] a := rfl

open scoped Classical ComplexConjugate

theorem AuditPin.Paper20.cmMarked_pin (L : PeriodPair) (u : ℂ) :
    cmMarked L u = (L.ω₂ = I * L.ω₁ ∧ L.g₂ = 4 ∧ L.g₃ = 0 ∧ cmParam L u = cmPoint 1) := rfl

theorem AuditPin.Paper20.cmR_pin (L : PeriodPair) (u : ℂ) (j : Fin 3) :
    cmR L u j = (let e := ℘[L] (cmEmbed (cmRep (cmRoot j))*u)
                 (e-℘[L] u)/(3*e^2-1)) := rfl

theorem AuditPin.Paper20.cmStep_pin (L : PeriodPair) (s : SL2Zi.Gen) (p r : ℂ) :
    cmStep L s p r = (match s with
      | .S => cmZStar L p * cmZStar L r
      | .T q =>
        if p ∈ L.lattice then -cmEmbed q * ℘[L] r
        else -conj (cmEmbed q) * (((cmZStar L p)^2-℘[L] p)/2)) := rfl

theorem AuditPin.Paper20.cmWord_pin (L : PeriodPair) (w : List SL2Zi.Gen) (a b : ℂ) :
    cmWord L w a b = w.foldr (fun s tail p r => cmStep L s p r +
      match s with
      | .S => tail r (-p)
      | .T q => tail p (cmEmbed q*p+r)) (fun _ _ => 0) a b := rfl

theorem AuditPin.Paper20.cmTwistWord_pin (L : PeriodPair) (g : SL2Mod8)
    (w : List SL2Zi.Gen) (p r : ℂ) :
    cmTwistWord L g w p r =
      cmWord L w (cmEmbed (cmRep g.a)*p + cmEmbed (cmRep g.c)*r)
        (cmEmbed (cmRep g.b)*p + cmEmbed (cmRep g.d)*r) := rfl

theorem AuditPin.Paper20.cmTotal_pin (L : PeriodPair) (u : ℂ) (g : SL2Mod8)
    (w : List SL2Zi.Gen) :
    cmTotal L u g w = ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      let t := cmEmbed (cmRep (cmRoot j))*u
      (-8*cmR L u j/I * cmWeight a * cmWeight b) *
        cmTwistWord L g w (cmEmbed (cmRep (cmShift a))*u-t)
          (t+cmEmbed (cmRep (cmShift b))*u) := rfl

end AuditPin


section AuditPin

open Paper7 Paper20

namespace AuditLongGrid

private def test (c k : GInt) (target : ℤ) : Bool :=
  if 2*gnorm k > gnorm c then true else
  match gridLong c k with
  | none => true
  | some v => 5 * |v| ≤ target ||
    AuditGrid.divides c (gsub k (-1,0)) || AuditGrid.divides c (gsub k (0,1)) || AuditGrid.divides c (gsub k (0,-1)) ||
    AuditGrid.divides c (gsub (gmul (0,2) k) (1,0)) || AuditGrid.divides c (gsub (gmul (0,-2) k) (1,0))

end AuditLongGrid

theorem AuditPin.Paper20.gridLong_pin (c k : GInt) :
    gridLong c k = AuditGrid.walk 22 (gadd k (gmul (gsub (1,0) k) c)) c 1 0 0 1 0 := rfl

theorem AuditPin.Paper20.exactDisk_pin (c : GInt) (n : ℕ) (target : ℤ) :
    exactDisk c n target =
      (let axis := (List.range (2*n+1)).map fun i => (i:ℤ)-(n:ℤ)
       decide (gnorm c < 2 * ((n:ℤ)+1)^2) &&
         axis.all fun i => axis.all fun j => AuditLongGrid.test c (i,j) target) := rfl

theorem AuditPin.Paper20.oneValue_pin (c : GInt) (inv : Bool) :
    oneValue c inv =
      (-3*(c.1-1)-c.2 +
         (if (c.1+2*c.2)%5 = 2 then -12
          else if (c.1+2*c.2)%5 = 3 then (if inv then -4 else 16)
          else if (c.1+2*c.2)%5 = 4 then (if inv then -16 else 4)
          else 0)) := rfl

theorem AuditPin.Paper20.oneQ_pin (c : GInt) :
    oneQ c =
      max (max (dirBase c) (dirPeak c)) (max |oneValue c false| |oneValue c true|) := rfl

theorem AuditPin.Paper20.oneHeight_pin (c : GInt) :
    oneHeight c =
      max (max (5*|c.2|) |4*(c.1-1)-2*c.2|) |3*(c.1-1)+c.2| := rfl

theorem AuditPin.Paper20.oneTarget_pin (c : GInt) :
    oneTarget c =
      (oneQ c + if c = (-9,-2) ∨ c = (-19,-12) then 20 else 0) := rfl

theorem AuditPin.Paper20.oneDisks_pin :
    oneDisks =
      [((-37,-26),31), ((-21,-18),19), ((-19,8),14), ((-11,-8),9), ((-9,-2),6), ((3,-6),4),
       ((43,14),31), ((27,6),19), ((13,-16),14), ((13,4),9), ((7,6),6), ((-3,-4),3),
       ((-39,-12),28), ((29,12),22), ((21,8),15), ((9,12),10), ((1,-12),8),
       ((33,24),28), ((-29,-2),20), ((17,16),16), ((19,2),13), ((-7,4),5), ((1,8),5),
       ((-29,-22),25), ((-27,-16),22), ((23,14),19), ((-13,-14),13), ((9,-8),8),
       ((-33,-14),25), ((31,18),25), ((-19,-12),15), ((-17,-6),12), ((11,-2),7)] := rfl

theorem AuditPin.Paper20.onePrices_pin :
    onePrices =
      [(1,250), (2,750), (4,1500), (5,1200), (8,1000), (9,1750), (10,1750),
       (13,1693), (16,2000), (17,2177), (18,1750), (20,2500), (25,3250), (26,3270),
       (29,3379), (32,3506), (34,3587), (36,3667), (37,3706), (40,3829), (41,3858),
       (45,4004), (49,4143), (50,4575), (52,4595), (53,4598), (58,4702), (61,4711),
       (64,4828), (65,4831), (68,4909), (72,4988), (73,4990), (74,5027), (80,5149),
       (81,5151), (82,5178), (85,5219), (89,5323), (90,5349), (97,5526), (98,5551),
       (100,5893), (101,5895), (104,5913), (106,5916), (109,5921), (113,5928), (116,6019),
       (117,6021), (121,6091), (122,6114), (125,6180), (128,6246), (130,6289), (136,6417),
       (137,6438), (144,6584), (145,6604), (146,6625), (148,6665), (149,6686), (153,6766),
       (157,6845), (160,6904), (162,6943), (164,6982), (169,7077)] := rfl

theorem AuditPin.Paper20.listLift_pin (c : GInt) (M : SL2Zi) :
    listLift c M =
      (IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧ ∃ P : SL2Zi,
        5 ≤ gnorm P.c * gnorm (P.inv * M).c ∧ gnorm P.c * gnorm (P.inv * M).c ≤ 37) := rfl

theorem AuditPin.Paper20.listMax_pin (c : GInt) :
    listMax c =
      sSup (insert ((dirBase c:ℝ)/20)
        {v : ℝ | ∃ M, listLift c M ∧ v = |(KPlusMat M:ℝ)|}) := rfl

theorem AuditPin.Paper20.listCut_pin (k : ℤ) :
    listCut k =
      [113,113,113,145,365,584,1250,2017,3487,5357,7627,10215,12968,14450].getD
        (min 13 k.toNat) 0 := rfl

theorem AuditPin.Paper20.listDisks_pin : listDisks = [
    ((55,30),8,44),
    ((-35,20),5,28),
    ((5,0),0,3),
    ((65,0),8,45),
    ((35,10),5,25),
    ((-15,0),2,10),
    ((-55,0),6,38),
    ((45,20),7,34),
    ((15,10),3,12),
    ((-65,10),8,46),
    ((25,20),5,22),
    ((25,0),3,17),
    ((55,10),7,39),
    ((-45,10),5,32),
    ((-25,10),4,19),
    ((-55,20),7,41),
    ((45,0),6,31),
    ((-15,20),5,17),
    ((85,0),8,60)] := rfl

end AuditPin


section AuditPin

open Paper20 Real MeasureTheory
open scoped Classical

theorem AuditPin.Paper20.AngularLine.eval_pin (l : AngularLine) (x y : ℝ) :
    AngularLine.eval l x y =
      ((l.a*x + l.b*y) / l.den) := rfl

theorem AuditPin.Paper20.angularPrime_pin (i : Fin 7) :
    angularPrime i =
      ([(3,0),(3,2),(3,-2),(1,4),(1,-4),(1,6),(1,-6)].getD i.val (3,0)) := rfl

theorem AuditPin.Paper20.angularDivides_pin (p z : GInt) :
    angularDivides p z =
      (let v := gmul z (gconj p)
       decide (v.1 % gnorm p = 0 ∧ v.2 % gnorm p = 0)) := rfl

theorem AuditPin.Paper20.angularBit_pin (m : Fin 128) (k : Fin 7) :
    angularBit m k =
      (m.val / (2^k.val) % 2 == 1) := rfl

theorem AuditPin.Paper20.angularMask_pin (z : GInt) :
    angularMask z =
      (let f := fun i => angularDivides (angularPrime i) z
       Fin.ofNat 128 ((f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat +
         16*(f 4).toNat + 32*(f 5).toNat + 64*(f 6).toNat)) := rfl

theorem AuditPin.Paper20.angularDirect_pin :
    angularDirect =
      ([(0,-3),(0,3),(2,-3),(2,3),(3,2),(3,-2),(1,4),(1,-4),(-1,-6),(-1,6)]) := rfl

theorem AuditPin.Paper20.angularTag_pin (w : GInt) :
    angularTag w =
      (if w.1 = 0 then 0
       else if w.1 = 2 then (if w.2 < 0 then 1 else 2)
       else if w.1 = 3 then (if w.2 > 0 then 1 else 2)
       else if w.1 = 1 then (if w.2 > 0 then 3 else 4)
       else if w.2 < 0 then 5 else 6) := rfl

theorem AuditPin.Paper20.angularVector_pin (w : GInt) :
    angularVector w =
      (gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)) := rfl

theorem AuditPin.Paper20.angularRow_pin (w : GInt) :
    angularRow w =
      (⟨(angularVector w).1, (angularVector w).2, 4*gnorm w⟩) := rfl

theorem AuditPin.Paper20.angularRows_pin (m : Fin 128) :
    angularRows m =
      (⟨4,3,50⟩ :: ⟨0,1,4⟩ ::
         (angularDirect.filter (fun w => !angularBit m (angularTag w))).map angularRow) := rfl

theorem AuditPin.Paper20.angularEnvelope_pin (m : Fin 128) (x y : ℝ) :
    angularEnvelope m x y =
      ((angularRows m).foldr (fun l z => max |l.eval x y| z) 0) := rfl

theorem AuditPin.Paper20.angularFold_pin (c : GInt) :
    angularFold c =
      ((|c.1|, |c.2|)) := rfl

theorem AuditPin.Paper20.angularSupport_pin (c : GInt) :
    angularSupport c =
      (angularEnvelope (angularMask (angularFold c)) |(c.1 : ℝ)| |(c.2 : ℝ)|) := rfl

theorem AuditPin.Paper20.angularReflect_pin (c z : GInt) :
    angularReflect c z =
      (if 0 ≤ c.1 ↔ 0 ≤ c.2 then z else gconj z) := rfl

theorem AuditPin.Paper20.angularLast_pin :
    angularLast =
      (⟨0,1,4⟩) := rfl

theorem AuditPin.Paper20.angularProfile_pin (j : Fin 12) :
    angularProfile j =
      (let twoPieces (l : AngularLine) (u : GInt) : AngularProfile := ⟨l, angularLast, u, u⟩
       let A : AngularLine := ⟨4,3,50⟩
       let C : AngularLine := ⟨3,3,36⟩
       let Dp : AngularLine := ⟨5,1,52⟩
       let Dm : AngularLine := ⟨5,-1,52⟩
       let H : AngularLine := ⟨4,6,52⟩
       let Fp : AngularLine := ⟨8,2,68⟩
       let Fm : AngularLine := ⟨8,-2,68⟩
       let Gp : AngularLine := ⟨12,2,148⟩
       let Gm : AngularLine := ⟨12,-2,148⟩
       match j.val with
       | 0 => ⟨Fp, H, (19,9), (7,4)⟩
       | 1 => ⟨Fm, H, (32,9), (7,4)⟩
       | 2 => ⟨Dp, H, (5,1), (7,4)⟩
       | 3 => twoPieces Fp (15,8)
       | 4 => ⟨Fm, C, (23,7), (2,1)⟩
       | 5 => ⟨Dm, C, (8,1), (2,1)⟩
       | 6 => twoPieces C (2,1)
       | 7 => twoPieces Fm (19,8)
       | 8 => ⟨Dm, A, (103,21), (19,8)⟩
       | 9 => ⟨Gp, A, (43,1), (19,8)⟩
       | 10 => ⟨Gm, A, (68,1), (19,8)⟩
       | _ => twoPieces A (19,8)) := rfl

theorem AuditPin.Paper20.angularProfileValue_pin (j : Fin 12) (x y : ℝ) :
    angularProfileValue j x y =
      (let p := angularProfile j
       if p.left.1*y ≤ p.left.2*x then p.first.eval x y
       else if p.right.1*y ≤ p.right.2*x then p.middle.eval x y
       else angularLast.eval x y) := rfl

theorem AuditPin.Paper20.AngularLine.dot_pin (l : AngularLine) (z : GInt) :
    AngularLine.dot l z =
      (l.a*z.1 + l.b*z.2) := rfl

theorem AuditPin.Paper20.angularFits_pin (j : Fin 12) (l : AngularLine) :
    angularFits j l =
      (let atRay (v k : AngularLine) (z : GInt) : Bool :=
         decide (|v.dot z| * k.den ≤ k.dot z * v.den)
       let p := angularProfile j
       decide (0 < l.den) &&
       atRay l p.first (1,0) && atRay l p.first p.left &&
       atRay l p.middle p.left && atRay l p.middle p.right &&
       atRay l angularLast p.right && atRay l angularLast (0,1)) := rfl

theorem AuditPin.Paper20.angularMass_pin (m : Fin 128) :
    angularMass m =
      ((if angularBit m 0 then 1 else 8) *
       (if angularBit m 1 then 1 else 12) *
       (if angularBit m 2 then 1 else 12) *
       (if angularBit m 3 then 1 else 16) *
       (if angularBit m 4 then 1 else 16) *
       (if angularBit m 5 then 1 else 36) *
       (if angularBit m 6 then 1 else 36)) := rfl

theorem AuditPin.Paper20.angularProfileIndex_pin (m : Fin 128) :
    angularProfileIndex m =
      (if !angularBit m 2 then
         if !angularBit m 4 then 0 else if !angularBit m 3 then 1 else 2
       else if !angularBit m 4 then 3
       else if !angularBit m 3 then (if !angularBit m 0 then 4 else 7)
       else if !angularBit m 1 then (if !angularBit m 0 then 5 else 8)
       else if !angularBit m 0 then 6
       else if !angularBit m 6 then 9
       else if !angularBit m 5 then 10
       else 11) := rfl

theorem AuditPin.Paper20.angularProfileMass_pin (j : Fin 12) :
    angularProfileMass j =
      ([522804672, 30753216, 1922076, 43567056, 2278016, 131424, 10952,
         284752, 16428, 1332, 36, 1].getD j.val 0) := rfl

theorem AuditPin.Paper20.angularProfileWeight_pin (j : Fin 12) :
    angularProfileWeight j =
      ([(192/221 : ℚ), 192/3757, 12/3757, 16/221, 128/33813, 32/146523, 8/439569,
         16/33813, 4/146523, 4/1807117, 4/66863329, 1/601769961].getD j.val 0) := rfl

theorem AuditPin.Paper20.angularSplitVector_pin (n d : GInt) :
    angularSplitVector n d =
      (gmul (gmul n d) (L4Col1 (idx8 (gadd n d)) (idx8 n))) := rfl

theorem AuditPin.Paper20.angularSplitLine_pin (n d : GInt) :
    angularSplitLine n d =
      (let v := angularSplitVector n d
       ⟨v.1, v.2, 4*(gnorm n * gnorm d)⟩) := rfl

theorem AuditPin.Paper20.diskPeriod_pin :
    diskPeriod =
      (2*5*3*13*17*37) := rfl

theorem AuditPin.Paper20.diskMax_pin (c : GInt) :
    diskMax c =
      (sSup {v : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
         ¬ InS5 M.a c ∧ v = |(KPlusMat M : ℝ)|}) := rfl

theorem AuditPin.Paper20.diskPQ_pin (c : GInt) :
    diskPQ c =
      (let x := |(c.1 : ℝ)|
       let y := |(c.2 : ℝ)|
       if (|c.1|-2*|c.2|)%5 ≠ 0 then max (4*x+2*y) (5*y)/20
       else max (max |4*x-2*y| (3*x+y)) (5*y)/20) := rfl

theorem AuditPin.Paper20.diskIndex_pin (c : GInt) :
    diskIndex c =
      (if (c.1-2*c.2)%5 ≠ 0 then .inr true else if c.2%5 ≠ 0 then .inr false
       else .inl (angularMask c)) := rfl

theorem AuditPin.Paper20.diskRows_pin (i : Fin 128 ⊕ Bool) :
    diskRows i =
      (match i with
       | .inl m => angularRows m
       | .inr true => [⟨4,2,20⟩,⟨0,1,4⟩]
       | .inr false => [⟨4,-2,20⟩,⟨3,1,20⟩,⟨0,1,4⟩]) := rfl

theorem AuditPin.Paper20.diskLines_pin (i : Fin 128 ⊕ Bool) :
    diskLines i =
      (((diskRows i).map (fun l => ((l.a:ℝ)/l.den,(l.b:ℝ)/l.den))).toFinset) := rfl

theorem AuditPin.Paper20.diskAngle_pin (z : GInt) :
    diskAngle z =
      (arctan ((z.2:ℝ) / z.1)) := rfl

theorem AuditPin.Paper20.diskModel_pin (c : GInt) :
    diskModel c =
      (diskValue (diskLines (diskIndex c)) (diskAngle c)) := rfl

theorem AuditPin.Paper20.diskMix_pin (f : Fin 128 ⊕ Bool → ℝ) :
    diskMix f =
      ((20*f (.inr true) + 4*f (.inr false) +
         (∑ m : Fin 128, (angularMass m : ℝ)*f (.inl m))/601769961)/25) := rfl

theorem AuditPin.Paper20.diskCDF_pin (z : ℝ) :
    diskCDF z =
      (2/π * diskMix (fun i => diskArea (diskLines i) z)) := rfl

theorem AuditPin.Paper20.diskSample_pin (R : ℝ) :
    diskSample R =
      ({c : GInt | IsPrimary c ∧ 5 < gnorm c ∧ (gnorm c : ℝ) ≤ R^2}) := rfl

theorem AuditPin.Paper20.diskEmpirical_pin (R z : ℝ) :
    diskEmpirical R z =
      (({c ∈ diskSample R | diskMax c / Real.sqrt (gnorm c:ℝ) ≤ z}.ncard : ℝ) /
         (diskSample R).ncard) := rfl

theorem AuditPin.Paper20.diskValue_pin (L : Finset (ℝ × ℝ)) (θ : ℝ) :
    diskValue L θ =
      ((insert (0,0) L).sup' (Finset.insert_nonempty _ _)
         (fun v => |v.1 * cos θ + v.2 * sin θ|)) := rfl

theorem AuditPin.Paper20.diskArea_pin (L : Finset (ℝ × ℝ)) (z : ℝ) :
    diskArea L z =
      (volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π / 2) ∧ diskValue L θ ≤ z}) := rfl

end AuditPin

section AuditPin
open Paper20 Real MeasureTheory
open scoped ENNReal

set_option maxRecDepth 8192 in
theorem AuditPin.Paper20.diskLimit_pin :
    diskLimit =
      (let μ (i : Fin 128 ⊕ Bool) :=
         (volume.restrict (Set.Icc (0:ℝ) (π/2))).map (diskValue (diskLines i))
       (ENNReal.ofReal (2/π) / 25) •
         ((20:ℝ≥0∞) • μ (.inr true) + (4:ℝ≥0∞) • μ (.inr false) +
           (601769961:ℝ≥0∞)⁻¹ • (∑ m : Fin 128, (angularMass m : ℝ≥0∞) • μ (.inl m)))) := rfl

end AuditPin


section AuditSig

open Paper20

-- === Mechanically-Linked Typed Theorem Signature Stability Checks (483/483) ===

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

-- Sharp uniform bound, equality classes and finite exceptions
theorem AuditSig.Paper20.F4N_base_attained_sig (n : ℤ)
    (hn : n ∈ ([1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20] : List ℤ)) :
    ∃ g : SL2Mod8, ∃ P : SL2Zi, gnorm P.c = n ∧ (F4N g P) ^ 2 = baseBoundSq n :=
  _root_.Paper20.F4N_base_attained n hn
theorem AuditSig.Paper20.FReal_three_quarters_sig (g : SL2Mod8) (P : SL2Zi) (hc : P.c ≠ (0, 0)) :
    |FReal g P| ≤ 3/4 * Real.sqrt (gnorm P.c : ℝ) :=
  _root_.Paper20.FReal_three_quarters g P hc
theorem AuditSig.Paper20.gridValue_eq_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hu : gnorm M.c ≤ 2025) (k : GInt) (hk : GCong M.c M.a k) :
    gridValue M.c k = some (4 * KPlusMat M) :=
  _root_.Paper20.gridValue_eq M ha hc hu k hk
theorem AuditSig.Paper20.sharp_bound_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    5 * |KPlusMat M| ≤ 4 * MVal M.c + 4 :=
  _root_.Paper20.sharp_bound M ha hc hN hnot
theorem AuditSig.Paper20.sharp_cells_sig (c : GInt) (hc : IsPrimary c)
    (hl : 1 ≤ MVal c) (hu : MVal c ≤ 11) (hz : gridCut (MVal c) ≤ gnorm c) :
    ∃ n : ℕ, gnorm c < 2 * ((n:ℤ)+1)^2 ∧ grid c n = true :=
  _root_.Paper20.sharp_cells c hc hl hu hz
theorem AuditSig.Paper20.sharp_counts_sig :
    sporadicRows.length = 36 ∧ (sporadicRows.map Prod.fst).dedup.length = 13 ∧
    sporadicRows.Pairwise (fun p q => p.1 = q.1 → ¬ GCong p.1 p.2.1 q.2.1) :=
  _root_.Paper20.sharp_counts
theorem AuditSig.Paper20.sharp_equality_iff_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    5 * |KPlusMat M| = 4 * MVal M.c + 4 ↔
      M.c.2 = 0 ∧ M.c.1 % 20 = 17 ∧ 1 < M.c.1 ∧
        (GCong M.c M.a (1, 2) ∨ GCong M.c M.a (1, -2) ∨
         GInvCong M.c M.a (1, 2) ∨ GInvCong M.c M.a (1, -2)) :=
  _root_.Paper20.sharp_equality_iff M ha hc hN hnot
theorem AuditSig.Paper20.sharp_exhaustion_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) (hmax : |KPlusMat M| = MVal M.c)
    (hsmall : MVal M.c ≤ 3 ∨ M.c = (17,0)) :
    ∃ k, (M.c,k,KPlusMat M) ∈ sporadicRows ∧ GCong M.c M.a k :=
  _root_.Paper20.sharp_exhaustion M ha hc hN hnot hmax hsmall
theorem AuditSig.Paper20.sharp_filter_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0,0)) (hr : (P.inv * M).c ≠ (0,0))
    (hM : 1 ≤ MVal M.c) (hhi : MVal M.c ≤ 11)
    (hlo : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c)
    (hz : gnorm M.c < gridCut (MVal M.c)) :
    5 * |KPlusMat M| < 4 * MVal M.c + 4 :=
  _root_.Paper20.sharp_filter M P ha hc hn hr hM hhi hlo hs hz
theorem AuditSig.Paper20.sharp_five_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : gnorm P.c * gnorm (P.inv * M).c = 5) :
    5 * |KPlusMat M| ≤ 4 * MVal M.c + 4 ∧
    (5 * |KPlusMat M| = 4 * MVal M.c + 4 →
      M.c.2 = 0 ∧ M.c.1 % 20 = 17 ∧ 1 < M.c.1 ∧
        (GCong M.c M.a (1, 2) ∨ GCong M.c M.a (1, -2) ∨
         GInvCong M.c M.a (1, 2) ∨ GInvCong M.c M.a (1, -2))) :=
  _root_.Paper20.sharp_five M P ha hc hp
theorem AuditSig.Paper20.sharp_four_attained_sig (t : ℤ) (ht : 0 ≤ t) :
    let c : GInt := (17 + 20*t, 0)
    IsPrimary c ∧ MVal c = 4 + 5*t ∧
    ∀ z : GInt, z = (1, 2) ∨ z = (1, -2) → ∀ inv : Bool,
      ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
        (if inv then GInvCong c M.a z else GCong c M.a z) ∧ ¬ InS5 M.a c ∧
        KPlusMat M = z.2 * (2+2*t) ∧ 5*|KPlusMat M| = 4*MVal c + 4 :=
  _root_.Paper20.sharp_four_attained t ht
theorem AuditSig.Paper20.sharp_four_distinct_sig (c a : GInt) (hN : 32 < gnorm c) :
    ¬ (GCong c a (1, 2) ∧ GCong c a (1, -2)) ∧
    ¬ (GInvCong c a (1, 2) ∧ GInvCong c a (1, -2)) ∧
    ¬ (GCong c a (1, 2) ∧ GInvCong c a (1, 2)) ∧
    ¬ (GCong c a (1, 2) ∧ GInvCong c a (1, -2)) ∧
    ¬ (GCong c a (1, -2) ∧ GInvCong c a (1, 2)) ∧
    ¬ (GCong c a (1, -2) ∧ GInvCong c a (1, -2)) :=
  _root_.Paper20.sharp_four_distinct c a hN
theorem AuditSig.Paper20.sharp_four_suffices_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hs : M.c.2 = 0) (hr : M.c.1 % 20 = 17) (hpos : 1 < M.c.1)
    (hk : GCong M.c M.a (1, 2) ∨ GCong M.c M.a (1, -2) ∨
          GInvCong M.c M.a (1, 2) ∨ GInvCong M.c M.a (1, -2)) :
    5 * |KPlusMat M| = 4 * MVal M.c + 4 :=
  _root_.Paper20.sharp_four_suffices M ha hc hs hr hpos hk
theorem AuditSig.Paper20.sharp_grid_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) (n : ℕ)
    (hsize : gnorm M.c < 2 * ((n:ℤ)+1)^2) (hupper : gnorm M.c ≤ 2025)
    (h : grid M.c n = true) :
    5 * |KPlusMat M| ≤ 4 * MVal M.c + 4 ∧
    (5 * |KPlusMat M| = 4 * MVal M.c + 4 →
      M.c.2 = 0 ∧ M.c.1 % 20 = 17 ∧ 1 < M.c.1 ∧
      (GCong M.c M.a (1, 2) ∨ GCong M.c M.a (1, -2) ∨
       GInvCong M.c M.a (1, 2) ∨ GInvCong M.c M.a (1, -2))) :=
  _root_.Paper20.sharp_grid M ha hc hN hnot n hsize hupper h
theorem AuditSig.Paper20.sharp_maximum_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) : |KPlusMat M| ≤ MVal M.c :=
  _root_.Paper20.sharp_maximum M ha hc hN
theorem AuditSig.Paper20.sharp_middle_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0)) (hM : 12 ≤ MVal M.c)
    (hlo : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hhi : gnorm P.c * gnorm (P.inv * M).c < 16) :
    5 * |KPlusMat M| < 4 * MVal M.c + 4 :=
  _root_.Paper20.sharp_middle M P ha hc hn hr hM hlo hhi
theorem AuditSig.Paper20.sharp_real_sig (x y B : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hb : 49 ≤ B)
    (hlo : 4 ≤ x*y) (hhi : (x^2 + y^2)^2 ≤ 2*B^2) :
    3/4*(x+y) + B/(2*(x*y)) < (B+3)/5 :=
  _root_.Paper20.sharp_real x y B hx hy hb hlo hhi
theorem AuditSig.Paper20.sharp_record_sig (t : ℤ) (ht : 0 < t) (M : SL2Zi)
    (ha : IsPrimary M.a) (hc : IsPrimary M.c) (hnot : ¬ InS5 M.a M.c)
    (hN : (20*t-3)^2 < gnorm M.c) :
    |KPlusMat M| * (5*t+4) ≤ 4*(t+1)*MVal M.c ∧
    (|KPlusMat M| * (5*t+4) = 4*(t+1)*MVal M.c ↔
      M.c = (17+20*t,0) ∧ (GCong M.c M.a (1,2) ∨ GCong M.c M.a (1,-2) ∨
      GInvCong M.c M.a (1,2) ∨ GInvCong M.c M.a (1,-2))) :=
  _root_.Paper20.sharp_record t ht M ha hc hnot hN
theorem AuditSig.Paper20.sharp_regimes_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 289 < gnorm M.c) :
    |KPlusMat M| = MVal M.c ↔
      (GCong M.c M.a (-1, 0) ∧ |M.c.1 - 1| ≤ |M.c.2|) ∨
      (GCong M.c M.a (0, 1) ∧ |M.c.2| ≤ |M.c.1 - 1| ∧ (M.c.1 - 1) * M.c.2 ≤ 0) ∨
      (GCong M.c M.a (0, -1) ∧ |M.c.2| ≤ |M.c.1 - 1| ∧ 0 ≤ (M.c.1 - 1) * M.c.2) ∨
      (GInvCong M.c M.a (0, 2) ∧ |M.c.2| ≤ 2 ∧ (M.c.1 - 1) * delta2Twice M.c ≤ 0) ∨
      (GInvCong M.c M.a (0, -2) ∧ |M.c.2| ≤ 2 ∧ 0 ≤ (M.c.1 - 1) * delta2Twice M.c) :=
  _root_.Paper20.sharp_regimes M ha hc hN
theorem AuditSig.Paper20.sharp_small_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) (hn : P.c ≠ (0, 0))
    (hr : (P.inv * M).c ≠ (0, 0)) (hp : gnorm P.c * gnorm (P.inv * M).c ≤ 4) :
    5 * |KPlusMat M| < 4 * MVal M.c + 4 :=
  _root_.Paper20.sharp_small M P ha hc hN hnot hn hr hp
theorem AuditSig.Paper20.sharp_sporadic_iff_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) (v : ℤ) :
    (|KPlusMat M| = MVal M.c ∧ KPlusMat M = v) ↔
      ∃ k, (M.c,k,v) ∈ sporadicRows ∧ GCong M.c M.a k :=
  _root_.Paper20.sharp_sporadic_iff M ha hc hN hnot v
theorem AuditSig.Paper20.sharp_strict_gap_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 289 < gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    |KPlusMat M| < MVal M.c :=
  _root_.Paper20.sharp_strict_gap M ha hc hN hnot
theorem AuditSig.Paper20.sharp_tail_sig (n : ℕ) (t : ℤ) (ht : 0 ≤ t)
    (hl : t = 0 ∨ (20*t-3)^2 < (n : ℤ)) (hu : (n : ℤ) ≤ (17+20*t)^2) :
    secondTierTailSup n = 4*((t:ℝ)+1)/(5*t+4) :=
  _root_.Paper20.sharp_tail n t ht hl hu
theorem AuditSig.Paper20.sharp_witnesses_sig (c k : GInt) (v : ℤ) (h : (c,k,v) ∈ sporadicRows) :
    IsPrimary c ∧ 5 ≤ gnorm c ∧ gnorm c ≤ 289 ∧ |v| = MVal c ∧
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a k ∧
      ¬ InS5 M.a c ∧ KPlusMat M = v :=
  _root_.Paper20.sharp_witnesses c k v h

-- Directional and radial estimates
open Filter Topology

theorem AuditSig.Paper20.dir_aligned_attained_sig (c : GInt) (hc : IsPrimary c) (hN : 32 < gnorm c)
    (hor : ((c.1-1) * c.2 ≤ 0 ∧ ¬ GDiv (1,2) c) ∨
           (0 ≤ (c.1-1) * c.2 ∧ ¬ GDiv (1,-2) c)) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      dirHeight c - 16 ≤ 20 * |KPlusMat M| :=
  _root_.Paper20.dir_aligned_attained c hc hN hor
theorem AuditSig.Paper20.dir_attained_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (h5 : gnorm c % 5 ≠ 0) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧ 20*|KPlusMat M| = dirMax c :=
  _root_.Paper20.dir_attained c hc hN h5
theorem AuditSig.Paper20.dir_base_attained_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      20 * |KPlusMat M| = dirBase c :=
  _root_.Paper20.dir_base_attained c hc hN
theorem AuditSig.Paper20.dir_batch_0_sig : (dirWork 0).all dirDisk = true :=
  _root_.Paper20.dir_batch_0
theorem AuditSig.Paper20.dir_batch_1_sig : (dirWork 1).all dirDisk = true :=
  _root_.Paper20.dir_batch_1
theorem AuditSig.Paper20.dir_batch_2_sig : (dirWork 2).all dirDisk = true :=
  _root_.Paper20.dir_batch_2
theorem AuditSig.Paper20.dir_batch_3_sig : (dirWork 3).all dirDisk = true :=
  _root_.Paper20.dir_batch_3
theorem AuditSig.Paper20.dir_batch_4_sig : (dirWork 4).all dirDisk = true :=
  _root_.Paper20.dir_batch_4
theorem AuditSig.Paper20.dir_batch_5_sig : (dirWork 5).all dirDisk = true :=
  _root_.Paper20.dir_batch_5
theorem AuditSig.Paper20.dir_conj_symbol_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    IsPrimary (conjMat M).a ∧ IsPrimary (conjMat M).c ∧
    KPlusMat (conjMat M) = -KPlusMat M ∧ (¬ InS5 M.a M.c → ¬ InS5 (conjMat M).a (conjMat M).c) :=
  _root_.Paper20.dir_conj_symbol M ha hc
theorem AuditSig.Paper20.dir_conj_twelve_sig (a c : GInt) (h : InTwelve (gconj a) (gconj c)) : InTwelve a c :=
  _root_.Paper20.dir_conj_twelve a c h
theorem AuditSig.Paper20.dir_cover_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (hu : gnorm c < 8100) (hy : 0 ≤ c.2) :
    (32 < gnorm c ∧ ∃ k : ℤ, 1 ≤ k ∧ k ≤ 16 ∧ gnorm c < dirCut k ∧
      20*k ≤ dirTarget c ∧ (20*k-16)^2 < 20*gnorm c) ∨
    (gnorm c ≤ 2025 ∧ ∃ i : ℕ, i < 6 ∧ ∃ n : ℕ, (c,n) ∈ dirWork i) :=
  _root_.Paper20.dir_cover c hc hN hu hy
theorem AuditSig.Paper20.dir_disk_sound_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (hnot : ¬ InS5 M.a M.c) (hu : gnorm M.c ≤ 2025)
    (n : ℕ) (hd : dirDisk (M.c,n) = true) :
    20*|KPlusMat M| ≤ dirTarget M.c ∧ (¬ InTwelve M.a M.c →
      20*|KPlusMat M| < 16 ∨ (20*|KPlusMat M|-16)^2 < 20*gnorm M.c) :=
  _root_.Paper20.dir_disk_sound M ha hc hN hnot hu n hd
theorem AuditSig.Paper20.dir_eight_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : gnorm P.c * gnorm (P.inv * M).c = 8) : |KPlusMat M| ≤ 1 :=
  _root_.Paper20.dir_eight M P ha hc hp
theorem AuditSig.Paper20.dir_endpoints_sig (t : ℤ) (ht : 2 ≤ t) :
    let c : GInt := (17+20*t,0)
    let d : GInt := (17-20*t,0)
    (IsPrimary c ∧ 5 < gnorm c ∧ gnorm c % 5 ≠ 0 ∧ t < gnorm c ∧
      dirMax c = dirHeight c + 16) ∧
    (IsPrimary d ∧ 5 < gnorm d ∧ gnorm d % 5 ≠ 0 ∧ t < gnorm d ∧
      dirMax d = dirHeight d - 16) :=
  _root_.Paper20.dir_endpoints t ht
theorem AuditSig.Paper20.dir_exact_sig (c : GInt) (hc : IsPrimary c)
    (hN : 5 < gnorm c) (h5 : gnorm c % 5 ≠ 0) :
    IsGreatest {v : ℤ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      ¬ InS5 M.a c ∧ 20*|KPlusMat M| = v} (dirMax c) ∧
    |dirMax c - dirHeight c| ≤ 16 :=
  _root_.Paper20.dir_exact c hc hN h5
theorem AuditSig.Paper20.dir_filter_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0,0)) (hr : (P.inv * M).c ≠ (0,0))
    (hp : 9 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c)
    (k : ℤ) (hk : 0 ≤ k) (hu : k ≤ 16) (hz : gnorm M.c < dirCut k) :
    |KPlusMat M| ≤ k :=
  _root_.Paper20.dir_filter M P ha hc hn hr hp hs k hk hu hz
theorem AuditSig.Paper20.dir_five_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : gnorm P.c * gnorm (P.inv * M).c = 5) :
    20 * |KPlusMat M| ≤ dirHeight M.c + 16 ∧
    (20 * |KPlusMat M| - 16 < 0 ∨ (20 * |KPlusMat M| - 16)^2 < 20 * gnorm M.c) ∧
    (32 < gnorm M.c → gnorm M.c % 5 ≠ 0 → 20 * |KPlusMat M| ≤ dirMax M.c) :=
  _root_.Paper20.dir_five M P ha hc hp
theorem AuditSig.Paper20.dir_large_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0))
    (hp : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c)
    (hz : 8100 ≤ gnorm M.c) :
    5 * |(KPlusMat M : ℝ)| ≤ Real.sqrt (gnorm M.c : ℝ) - 5 :=
  _root_.Paper20.dir_large M P ha hc hn hr hp hs hz
theorem AuditSig.Paper20.dir_large_strong_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0))
    (hp : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c)
    (hz : 8100 ≤ gnorm M.c) :
    |(KPlusMat M : ℝ)| ≤ Real.sqrt (gnorm M.c : ℝ) / 6 + 2 :=
  _root_.Paper20.dir_large_strong M P ha hc hn hr hp hs hz
theorem AuditSig.Paper20.dir_limit_sig (c : ℕ → GInt) (x y : ℝ)
    (hc : ∀ n, IsPrimary (c n)) (hN : ∀ n, 5 < gnorm (c n))
    (h5 : ∀ n, gnorm (c n) % 5 ≠ 0)
    (hC : Tendsto (fun n => Real.sqrt (gnorm (c n) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => ((c n).1 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((c n).2 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => (dirMax (c n) : ℝ) / (20 * Real.sqrt (gnorm (c n) : ℝ)))
      atTop (𝓝 (max (4*|x| + 2*|y|) (5*|y|) / 20)) :=
  _root_.Paper20.dir_limit c x y hc hN h5 hC hx hy
theorem AuditSig.Paper20.dir_lower_sig (c : GInt) (hc : IsPrimary c) (_hn : 5 < gnorm c)
    (_h5 : gnorm c % 5 ≠ 0) : dirHeight c - 16 ≤ dirMax c :=
  _root_.Paper20.dir_lower c hc _hn _h5
theorem AuditSig.Paper20.dir_multiple_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hnot : ¬ InS5 M.a M.c) (hz : 8100 ≤ gnorm M.c) (hr : 5 ∣ M.c.1) (hs : 5 ∣ M.c.2) :
    20 * |(KPlusMat M : ℝ)| ≤
      max (dirBase M.c : ℝ) (4 * Real.sqrt (gnorm M.c : ℝ) - 20) :=
  _root_.Paper20.dir_multiple M ha hc hnot hz hr hs
theorem AuditSig.Paper20.dir_multiple_strong_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hnot : ¬ InS5 M.a M.c) (hz : 8100 ≤ gnorm M.c) (hr : 5 ∣ M.c.1) (hs : 5 ∣ M.c.2) :
    20 * |(KPlusMat M : ℝ)| ≤
      max (dirBase M.c : ℝ) (10/3 * Real.sqrt (gnorm M.c : ℝ) + 40) :=
  _root_.Paper20.dir_multiple_strong M ha hc hnot hz hr hs
theorem AuditSig.Paper20.dir_peak_lift_sig (c : GInt) (hc : IsPrimary c) (_hN : 32 < gnorm c)
    (h5 : gnorm c % 5 ≠ 0) (inv : Bool) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      (if inv then GInvCong c M.a (1,2) else GCong c M.a (1,2)) ∧
      20 * KPlusMat M = dirValue c inv :=
  _root_.Paper20.dir_peak_lift c hc _hN h5 inv
theorem AuditSig.Paper20.dir_peak_lift_of_not_dvd_sig (c : GInt) (hc : IsPrimary c)
    (hd : ¬ GDiv (1,2) c) (inv : Bool) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      (if inv then GInvCong c M.a (1,2) else GCong c M.a (1,2)) ∧
      20 * KPlusMat M = dirValue c inv :=
  _root_.Paper20.dir_peak_lift_of_not_dvd c hc hd inv
theorem AuditSig.Paper20.dir_peak_outside_sig (M : SL2Zi) (hN : 32 < gnorm M.c) (inv : Bool)
    (hk : if inv then GInvCong M.c M.a (1,2) else GCong M.c M.a (1,2)) :
    ¬ InS5 M.a M.c :=
  _root_.Paper20.dir_peak_outside M hN inv hk
theorem AuditSig.Paper20.dir_radial_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (ho : ¬ InTwelve M.a M.c) :
    |(KPlusMat M : ℝ)| < Real.sqrt (gnorm M.c : ℝ) / (2 * Real.sqrt 5) + 4/5 :=
  _root_.Paper20.dir_radial M ha hc hN ho
theorem AuditSig.Paper20.dir_radial_family_sig (t : ℤ) (ht : 1 ≤ t) :
    let c : GInt := (-5-8*t, 2+4*t)
    IsPrimary c ∧ gnorm c = 80*t^2+96*t+29 ∧
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a (1,2) ∧
      ¬ InTwelve M.a c ∧ KPlusMat M = -2-2*t :=
  _root_.Paper20.dir_radial_family t ht
theorem AuditSig.Paper20.dir_radial_limit_sig :
    Tendsto (fun t : ℕ => 2 + 2*(t : ℝ) -
        Real.sqrt (80*(t : ℝ)^2 + 96*t + 29) / (2 * Real.sqrt 5))
      atTop (𝓝 (4/5)) :=
  _root_.Paper20.dir_radial_limit
theorem AuditSig.Paper20.dir_small_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (hnot : ¬ InS5 M.a M.c) (hn : P.c ≠ (0,0))
    (hr : (P.inv * M).c ≠ (0,0)) (hp : gnorm P.c * gnorm (P.inv * M).c ≤ 4) :
    20 * |KPlusMat M| ≤ max 20 (dirBase M.c) ∧ (¬ InTwelve M.a M.c → |KPlusMat M| ≤ 1) :=
  _root_.Paper20.dir_small M P ha hc hN hnot hn hr hp
theorem AuditSig.Paper20.dir_upper_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    20 * |KPlusMat M| ≤ dirHeight M.c + 16 :=
  _root_.Paper20.dir_upper M ha hc hN hnot
theorem AuditSig.Paper20.middle_remainders_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0))
    (hlo : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hhi : gnorm P.c * gnorm (P.inv * M).c < 16) :
    let u := |FReal SL2Mod8.one P| + |FReal (mod8 P) (P.inv * M)|
    u ≤ 2 ∧ (gnorm P.c * gnorm (P.inv * M).c = 8 → u ≤ 5/4) :=
  _root_.Paper20.middle_remainders M P ha hc hn hr hlo hhi
theorem AuditSig.Paper20.scaled_split_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0,0)) (hr : (P.inv * M).c ≠ (0,0))
    (hlo : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hsum : gnorm P.c + gnorm (P.inv * M).c < 128) (target : ℤ)
    (test : ∀ a b : ℤ, (gnorm P.c,a) ∈ normTable → (gnorm (P.inv * M).c,b) ∈ normTable →
      let d := 1000*target - a - b
      0 < d ∧ (gnorm (P.inv * M).c % 2 = 0 ∨
        1000000 * gnorm M.c < d^2 * 4 * gnorm P.c * gnorm (P.inv * M).c)) :
    |KPlusMat M| < target :=
  _root_.Paper20.scaled_split M P ha hc hn hr hlo hsum target test

-- Product slopes and the real-axis law
theorem AuditSig.Paper20.axis_error_sig (r : ℤ) (hc : IsPrimary (r,0)) (hr : 5 ∣ r) (hN : 5 < gnorm (r,0)) :
    |axisMax r - axisSlope r * (|(r:ℝ)|)| ≤ 3/4*(1+Real.sqrt 37) :=
  _root_.Paper20.axis_error r hc hr hN
theorem AuditSig.Paper20.axis_limit_sig (r : ℕ → ℤ) (α : ℝ) (hc : ∀ n, IsPrimary (r n,0))
    (hr : ∀ n, 5 ∣ r n) (hN : ∀ n, 5 < gnorm (r n,0))
    (hs : ∀ n, axisSlope (r n) = α)
    (hC : Tendsto (fun n => |(r n : ℝ)|) atTop atTop) :
    Tendsto (fun n => axisMax (r n) / |(r n : ℝ)|) atTop (𝓝 α) :=
  _root_.Paper20.axis_limit r α hc hr hN hs hC
theorem AuditSig.Paper20.product_axis_cap_sig (M P : SL2Zi) (r : ℤ) (hc : M.c = (r,0)) (hr : 5 ∣ r)
    (hp : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) :
    let p := gnorm P.c * gnorm (P.inv * M).c
    ∀ v ∈ productSlopes p, |(v.1 : ℝ)| / (4*(p : ℝ)) ≤
      (if ¬ 17 ∣ r then 2/17 else if ¬ 13 ∣ r then 5/52 else if ¬ 3 ∣ r then 1/12
       else if ¬ 37 ∣ r then 3/37 else 2/25) :=
  _root_.Paper20.product_axis_cap M P r hc hr hp hu
theorem AuditSig.Paper20.product_bound_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) :
    let p := gnorm P.c * gnorm (P.inv * M).c
    ∃ v ∈ productSlopes p, |(KPlusMat M : ℝ)| ≤
      |((v.1*M.c.1 + v.2*M.c.2 : ℤ) : ℝ)| / (4*(p : ℝ)) + 3/4*(1+Real.sqrt 37) :=
  _root_.Paper20.product_bound M P ha hc hp hu
theorem AuditSig.Paper20.product_cut_sig (M P : SL2Zi) (r : ℤ) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (he : M.c = (r,0)) (hr : 5 ∣ r) (hr0 : 0 < |r|)
    (hn : P.c ≠ (0,0)) (hd : (P.inv * M).c ≠ (0,0))
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c) :
    |(KPlusMat M : ℝ)| ≤ axisSlope r * |(r:ℝ)| + 21/4 :=
  _root_.Paper20.product_cut M P r ha hc he hr hr0 hn hd hp hs
theorem AuditSig.Paper20.product_edge_sig (c : GInt) (hc : IsPrimary c) (hN : 961 ≤ gnorm c) :
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      16 * |KPlusMat M|^2 > gnorm c) ↔
    c.2 % 4 = 2 ∧ c.1^2 < 4 * (|c.2| + 1) :=
  _root_.Paper20.product_edge c hc hN
theorem AuditSig.Paper20.product_five_witness_sig (r : ℤ) (hc : IsPrimary (r,0)) (hr : 5 ∣ r)
    (hN : 196 < gnorm (r,0)) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (r,0) ∧ ¬ InS5 M.a (r,0) ∧
      2/25 * |(r : ℝ)| - 3/4 * (1 + Real.sqrt 37) ≤ |(KPlusMat M : ℝ)| :=
  _root_.Paper20.product_five_witness r hc hr hN
theorem AuditSig.Paper20.product_real_cap_sig (p : ℤ) (hp : 5 ≤ p) (hu : p ≤ 37) (h5 : p % 5 ≠ 0 ∨ p = 25)
    (v : GInt) (hv : v ∈ productSlopes p) : |v.1| ≤ productRealCap p :=
  _root_.Paper20.product_real_cap p hp hu h5 v hv
theorem AuditSig.Paper20.product_real_witness_sig (r : ℤ) (hc : IsPrimary (r,0)) (hN : 196 < r*r) :
    let witness (w : GInt) (α : ℝ) := ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (r,0) ∧
      GCong (r,0) M.a (gneg w) ∧ ¬ InS5 M.a (r,0) ∧ α * |(r : ℝ)| - 5 ≤ |(KPlusMat M : ℝ)|
    (¬ 17 ∣ r → witness (1,4) (2/17)) ∧ (¬ 13 ∣ r → witness (2,3) (5/52)) ∧
    (¬ 3 ∣ r → witness (0,3) (1/12)) ∧ (¬ 37 ∣ r → witness (-1,6) (3/37)) :=
  _root_.Paper20.product_real_witness r hc hN
theorem AuditSig.Paper20.product_slopes_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : gnorm P.c * gnorm (P.inv * M).c ≤ 37) :
    ∃ v ∈ productSlopes (gnorm P.c * gnorm (P.inv * M).c), ∀ z : GInt,
      L4 (mod8 P) (gmul z (gconj (gmul P.c (P.inv * M).c))) = v.1*z.1 + v.2*z.2 :=
  _root_.Paper20.product_slopes M P ha hc hp
theorem AuditSig.Paper20.product_witness_sig (c w : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c)
    (hl : 5 ≤ gnorm w) (hu : gnorm w ≤ 37) (hcop : ∃ d : GInt, GInvCong c w d) :
    let v := gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a (gneg w) ∧ ¬ InS5 M.a c ∧
      |((c.1*v.1 + c.2*v.2 : ℤ) : ℝ)| / (4 * (gnorm w : ℝ)) - 5 ≤ |(KPlusMat M : ℝ)| :=
  _root_.Paper20.product_witness c w hc hN hl hu hcop

-- Angular profiles and the limiting disk distribution
open Real MeasureTheory

theorem AuditSig.Paper20.angularSupport_le_sig (c : GInt) (t : ℝ)
    (hA : (4*|(c.1 : ℝ)|+3*|(c.2 : ℝ)|)/50 ≤ t) (hB : |(c.2 : ℝ)|/4 ≤ t)
    (h : ∀ w ∈ angularDirect, ¬ GDiv w c →
      let v := gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)
      |((c.1*v.1+c.2*v.2 : ℤ) : ℝ)| / (4*(gnorm w : ℝ)) ≤ t) :
    angularSupport c ≤ t :=
  _root_.Paper20.angularSupport_le c t hA hB h

theorem AuditSig.Paper20.angular_A_le_sig (c : GInt) :
    (4*|(c.1 : ℝ)| + 3*|(c.2 : ℝ)|)/50 ≤ angularSupport c :=
  _root_.Paper20.angular_A_le c

theorem AuditSig.Paper20.angular_B_le_sig (c : GInt) : |(c.2 : ℝ)|/4 ≤ angularSupport c :=
  _root_.Paper20.angular_B_le c

theorem AuditSig.Paper20.angular_cut_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hi : 5 ∣ M.c.2)
    (hn : P.c ≠ (0,0)) (hd : (P.inv * M).c ≠ (0,0))
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c) :

    |(KPlusMat M : ℝ)| ≤ angularSupport M.c + 21/4 :=
  _root_.Paper20.angular_cut M P ha hc hr hi hn hd hp hs

theorem AuditSig.Paper20.angular_direct_le_sig (c w : GInt) (hw : w ∈ angularDirect) (hd : ¬ GDiv w c) :
    let v := gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)
    |((c.1*v.1+c.2*v.2 : ℤ) : ℝ)| / (4*(gnorm w : ℝ)) ≤ angularSupport c :=
  _root_.Paper20.angular_direct_le c w hw hd

theorem AuditSig.Paper20.angular_divides_iff_sig (p z : GInt) (hp : p ≠ (0,0)) :
    angularDivides p z = true ↔ GDiv p z :=
  _root_.Paper20.angular_divides_iff p z hp

theorem AuditSig.Paper20.angular_envelope_le_sig (m : Fin 128) (x y t : ℝ) (ht : 0 ≤ t)
    (h : ∀ l ∈ angularRows m, |l.eval x y| ≤ t) : angularEnvelope m x y ≤ t :=
  _root_.Paper20.angular_envelope_le m x y t ht h

theorem AuditSig.Paper20.angular_error_sig (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2)
    (hN : 196 < gnorm c) :
    |diskMax c - (angularProfileValue (angularProfileIndex (angularMask (angularFold c)))
      |(c.1:ℝ)| |(c.2:ℝ)|)| ≤ 3/4*(1+Real.sqrt 37) :=
  _root_.Paper20.angular_error c hc hr hi hN

theorem AuditSig.Paper20.angular_fits_bound_sig (j : Fin 12) (l : AngularLine) (h : angularFits j l = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |l.eval x y| ≤ angularProfileValue j x y :=
  _root_.Paper20.angular_fits_bound j l h x y hx hy

theorem AuditSig.Paper20.angular_five_sig (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hs : 5 ∣ c.2)
    (hN : 196 < gnorm c) :
    (4*|(c.1:ℝ)|+3*|(c.2:ℝ)|)/50 ≤ diskMax c + 3/4*(1+Real.sqrt 37) :=
  _root_.Paper20.angular_five c hc hr hs hN

theorem AuditSig.Paper20.angular_floor_sig (c : GInt) : 2/25*Real.sqrt (gnorm c : ℝ) ≤ angularSupport c :=
  _root_.Paper20.angular_floor c

theorem AuditSig.Paper20.angular_fold_div_sig (c w : GInt) :
    GDiv (angularReflect c w) (angularFold c) ↔ GDiv w c :=
  _root_.Paper20.angular_fold_div c w

theorem AuditSig.Paper20.angular_fold_dot_sig (c v : GInt) :
    |((c.1*v.1+c.2*v.2 : ℤ) : ℝ)| =
      |(((angularReflect c v).1 : ℝ) * |(c.1 : ℝ)| + ((angularReflect c v).2 : ℝ) * |(c.2 : ℝ)|)| :=
  _root_.Paper20.angular_fold_dot c v

theorem AuditSig.Paper20.angular_line_le_sig (m : Fin 128) (x y : ℝ) (l : AngularLine)
    (h : l ∈ angularRows m) : |l.eval x y| ≤ angularEnvelope m x y :=
  _root_.Paper20.angular_line_le m x y l h

theorem AuditSig.Paper20.angular_mask_bit_sig (z : GInt) (k : Fin 7) :
    angularBit (angularMask z) k = angularDivides (angularPrime k) z :=
  _root_.Paper20.angular_mask_bit z k

theorem AuditSig.Paper20.angular_mass_total_sig : ∑ m : Fin 128, angularMass m = 601769961 :=
  _root_.Paper20.angular_mass_total

theorem AuditSig.Paper20.angular_one_ray_sig (s : ℝ) (hs : 0 ≤ s) :
    ¬ Function.Injective (fun j => angularProfileValue j 1 s) :=
  _root_.Paper20.angular_one_ray s hs

theorem AuditSig.Paper20.angular_pair_bound_sig (n d : GInt) (m : Fin 128)
    (hp : 5 ≤ gnorm n * gnorm d) (hu : gnorm n * gnorm d ≤ 37)
    (h5 : angularDivides (1,2) n = angularDivides (1,2) d)
    (h5' : angularDivides (1,-2) n = angularDivides (1,-2) d)
    (hm : ∀ i, angularBit m i = true →
      angularDivides (angularPrime i) n = angularDivides (angularPrime i) d)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(angularSplitLine n d).eval x y| ≤ angularEnvelope m x y :=
  _root_.Paper20.angular_pair_bound n d m hp hu h5 h5' hm x y hx hy

theorem AuditSig.Paper20.angular_profile_eq_sig (m : Fin 128) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    angularEnvelope m x y = angularProfileValue (angularProfileIndex m) x y :=
  _root_.Paper20.angular_profile_eq m x y hx hy

theorem AuditSig.Paper20.angular_profile_knots_sig (j : Fin 12) :
    let p := angularProfile j
    0 < p.left.1 ∧ 0 < p.left.2 ∧ 0 < p.right.1 ∧ 0 < p.right.2 ∧
    0 < p.first.den ∧ 0 < p.middle.den ∧
    p.first.dot p.left * p.middle.den = p.middle.dot p.left * p.first.den ∧
    p.first.b * p.middle.den < p.middle.b * p.first.den ∧
    p.middle.dot p.right * angularLast.den = angularLast.dot p.right * p.middle.den ∧
    ((p.left = p.right ∧ p.middle = angularLast) ∨
      (p.left.2 * p.right.1 < p.right.2 * p.left.1 ∧
       p.middle.b * angularLast.den < angularLast.b * p.middle.den)) :=
  _root_.Paper20.angular_profile_knots j

theorem AuditSig.Paper20.angular_profile_mass_sig (j : Fin 12) :
    (∑ m : Fin 128 with angularProfileIndex m = j, angularMass m) = angularProfileMass j :=
  _root_.Paper20.angular_profile_mass j

theorem AuditSig.Paper20.angular_profile_mass_total_sig :
    ∑ j : Fin 12, angularProfileMass j = 601769961 :=
  _root_.Paper20.angular_profile_mass_total

theorem AuditSig.Paper20.angular_profile_weight_sig (j : Fin 12) :
    angularProfileWeight j = (angularProfileMass j : ℚ) / 601769961 :=
  _root_.Paper20.angular_profile_weight j

theorem AuditSig.Paper20.angular_profile_weight_total_sig : ∑ j : Fin 12, angularProfileWeight j = 1 :=
  _root_.Paper20.angular_profile_weight_total

theorem AuditSig.Paper20.angular_profiles_distinct_sig :
    Function.Injective (fun j : Fin 12 => fun t : ℝ => angularProfileValue j 1 |t|) :=
  _root_.Paper20.angular_profiles_distinct

theorem AuditSig.Paper20.angular_reflect_div_sig (c w z : GInt) :
    GDiv (angularReflect c w) (angularReflect c z) ↔ GDiv w z :=
  _root_.Paper20.angular_reflect_div c w z

theorem AuditSig.Paper20.angular_reflect_mul_sig (c z w : GInt) :
    angularReflect c (gmul z w) = gmul (angularReflect c z) (angularReflect c w) :=
  _root_.Paper20.angular_reflect_mul c z w

theorem AuditSig.Paper20.angular_reflect_norm_sig (c z : GInt) : gnorm (angularReflect c z) = gnorm z :=
  _root_.Paper20.angular_reflect_norm c z

theorem AuditSig.Paper20.angular_reflect_twice_sig (c z : GInt) : angularReflect c (angularReflect c z) = z :=
  _root_.Paper20.angular_reflect_twice c z

theorem AuditSig.Paper20.angular_support_profile_sig (c : GInt) :
    angularSupport c = angularProfileValue (angularProfileIndex (angularMask (angularFold c)))
      |(c.1 : ℝ)| |(c.2 : ℝ)| :=
  _root_.Paper20.angular_support_profile c

theorem AuditSig.Paper20.angular_transfer_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) (t : ℝ)
    (h : ∀ n d : GInt, gnorm n * gnorm d = gnorm P.c * gnorm (P.inv * M).c →
      5 ≤ gnorm n * gnorm d → gnorm n * gnorm d ≤ 37 →
      (∀ z : GInt, z ≠ (0,0) → GDiv z (angularFold M.c) →
        angularDivides z n = angularDivides z d) →
      |(angularSplitLine n d).eval |(M.c.1 : ℝ)| (|(M.c.2 : ℝ)|)| ≤ t) :
    |(KPlusMat M : ℝ)| ≤ t + 3/4*(1+Real.sqrt 37) :=
  _root_.Paper20.angular_transfer M P ha hc hp hu t h

theorem AuditSig.Paper20.angular_two_rays_sig (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Function.Injective (fun j => (angularProfileValue j 1 s, angularProfileValue j 1 t)) ↔
      0 < s ∧ s < 1/68 ∧ 9/19 < t ∧ t < 1/2 :=
  _root_.Paper20.angular_two_rays s t hs hst

theorem AuditSig.Paper20.angular_upper_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hs : 5 ∣ M.c.2)
    (hp : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) :
    |(KPlusMat M : ℝ)| ≤ angularSupport M.c + 3/4*(1+Real.sqrt 37) :=
  _root_.Paper20.angular_upper M P ha hc hr hs hp hu

theorem AuditSig.Paper20.axis_estimate_sig (x y C : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 0 ≤ C)
    (ht : 25/4 ≤ x*y) (hs : (x^2+y^2)^2 ≤ 2*C^2) :
    3/4*(x+y)+C/(2*(x*y)) ≤ 5/52*C+21/4 :=
  _root_.Paper20.axis_estimate x y C hx hy hc ht hs

theorem AuditSig.Paper20.complete_five_sig (z : GInt) (hz : (z.1+2*z.2)%5 ≠ 0) :
    ∃ Q : SL2Zi, Q.a = z ∧ Q.c = (1,2) :=
  _root_.Paper20.complete_five z hz

theorem AuditSig.Paper20.diskValue_continuous_sig (L : Finset (ℝ × ℝ)) : Continuous (diskValue L) :=
  _root_.Paper20.diskValue_continuous L

theorem AuditSig.Paper20.disk_abs_continuous_sig : diskLimit ≪ volume :=
  _root_.Paper20.disk_abs_continuous

theorem AuditSig.Paper20.disk_actual_count_sig :
    ∃ K : ℝ, 0 < K ∧ ∀ R z : ℝ, 1 ≤ R →
      |({c ∈ diskSample R | diskMax c / √(gnorm c:ℝ) ≤ z}.ncard:ℝ)
        - π*R^2/8*diskCDF z| ≤ K*(R*√R) :=
  _root_.Paper20.disk_actual_count

theorem AuditSig.Paper20.disk_area_holder_sig (L : Finset (ℝ × ℝ))
    (h : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), 2/25 ≤ diskValue L θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, x ≤ y →
      |diskArea L y - diskArea L x| ≤ K * Real.sqrt (y-x) :=
  _root_.Paper20.disk_area_holder L h

theorem AuditSig.Paper20.disk_base_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    |(c.2 : ℝ)|/4 ≤ diskMax c :=
  _root_.Paper20.disk_base c hc hN

theorem AuditSig.Paper20.disk_cdf_sig (z : ℝ) : diskLimit.real (Set.Iic z) = diskCDF z :=
  _root_.Paper20.disk_cdf z

theorem AuditSig.Paper20.disk_cdf_bounds_sig (z : ℝ) : 0 ≤ diskCDF z ∧ diskCDF z ≤ 1 :=
  _root_.Paper20.disk_cdf_bounds z

theorem AuditSig.Paper20.disk_cdf_holder_sig : ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, x ≤ y →
    |diskCDF y - diskCDF x| ≤ K * Real.sqrt (y-x) :=
  _root_.Paper20.disk_cdf_holder

theorem AuditSig.Paper20.disk_cdf_null_sig (s : Set ℝ) (hs : volume s = 0) :
    diskMix (fun i => volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧
      diskValue (diskLines i) θ ∈ s}) = 0 :=
  _root_.Paper20.disk_cdf_null s hs

theorem AuditSig.Paper20.disk_cdf_support_sig (x y : ℝ) :
    0 < diskMix (fun i => volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧
      x < diskValue (diskLines i) θ ∧ diskValue (diskLines i) θ < y}) ↔
      x < y ∧ x < 1/4 ∧ 2/25 < y :=
  _root_.Paper20.disk_cdf_support x y

theorem AuditSig.Paper20.disk_conj_le_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    diskMax (gconj c) ≤ diskMax c :=
  _root_.Paper20.disk_conj_le c hc hN

theorem AuditSig.Paper20.disk_crt_average_sig (P Q : ℝ) (f : Fin 128 → ℝ) :
    (∑ a : Fin diskPeriod, ∑ b : Fin diskPeriod,
      if (a.val:ℤ)%2 = 1 ∧ (b.val:ℤ)%2 = 0 then
        (if ((a.val:ℤ)-2*(b.val:ℤ))%5 ≠ 0 then P
          else if (b.val:ℤ)%5 ≠ 0 then Q else f (angularMask (a.val,b.val)))
      else 0) =
    (diskPeriod:ℝ)^2/100 *
      (20*P + 4*Q + (∑ m : Fin 128, (angularMass m : ℝ)*f m)/601769961) :=
  _root_.Paper20.disk_crt_average P Q f

theorem AuditSig.Paper20.disk_denominator_sig :
    ∃ K : ℝ, 0<K ∧ ∀ R : ℝ, 1 ≤ R →
      |((diskSample R).ncard:ℝ) - π*R^2/8| ≤ K*(R+1) :=
  _root_.Paper20.disk_denominator

theorem AuditSig.Paper20.disk_direct_sig (c w : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c)
    (hw : gnorm w = 5 ∨ gnorm w = 9 ∨ gnorm w = 13 ∨ gnorm w = 17 ∨ gnorm w = 37)
    (hd : ¬ GDiv w c) :
    let v := gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)
    |((c.1*v.1+c.2*v.2 : ℤ) : ℝ)| / (4 * (gnorm w : ℝ)) ≤ diskMax c + 5 :=
  _root_.Paper20.disk_direct c w hc hN hw hd

theorem AuditSig.Paper20.disk_edge_count_sig (R : ℝ) (hR : 1000 ≤ R) :
    |((Set.ncard {c : GInt | IsPrimary c ∧ 5 < gnorm c ∧ (gnorm c : ℝ) ≤ R^2 ∧
        ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
          16 * |KPlusMat M|^2 > gnorm c} : ℕ) : ℝ) - R * Real.sqrt R / 3| ≤
      200 * Real.sqrt R :=
  _root_.Paper20.disk_edge_count R hR

theorem AuditSig.Paper20.disk_edge_law_sig :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop,
      |1 - diskEmpirical R (1/4) - 8/(3*π*√R)| ≤ K/(R*√R) :=
  _root_.Paper20.disk_edge_law

theorem AuditSig.Paper20.disk_endpoint_rate_sig
    (hd : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      |((diskSample R).ncard:ℝ) - Real.pi*R^2/8| ≤ K*(R+1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop,
      |1 - diskEmpirical R (1/4) - 8/(3*Real.pi*Real.sqrt R)| ≤ K/(R*Real.sqrt R) :=
  _root_.Paper20.disk_endpoint_rate hd

theorem AuditSig.Paper20.disk_envelope_sig (L : Finset (ℝ × ℝ)) (q a b : ℤ)
    (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q) (hb : 0 ≤ b) (hb' : b < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ R z : ℝ, 1 ≤ R →
      |((Set.ncard {c : ℤ × ℤ | 0 < c.1 ∧ 0 < c.2 ∧ ((c.1*c.1+c.2*c.2 : ℤ) : ℝ) ≤ R^2 ∧
        c.1 % q = a ∧ c.2 % q = b ∧ diskValue L (Real.arctan ((c.2:ℝ) / c.1)) ≤ z} : ℕ) : ℝ)
        - R^2 * diskArea L z / (2*(q:ℝ)^2)| ≤ K*(R+1) :=
  _root_.Paper20.disk_envelope L q a b hq ha ha' hb hb'

theorem AuditSig.Paper20.disk_finite_sig (R : ℝ) : {c : GInt | (gnorm c:ℝ) ≤ R^2}.Finite :=
  _root_.Paper20.disk_finite R

theorem AuditSig.Paper20.disk_floor_sig (i : Fin 128 ⊕ Bool) (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    2/25 ≤ diskValue (diskLines i) θ :=
  _root_.Paper20.disk_floor i θ hθ

theorem AuditSig.Paper20.disk_fold_count_sig (R : ℝ) (hR : 1 ≤ R) (p : GInt → Prop) :
    |(Set.ncard {c : GInt | IsPrimary c ∧ 5 < gnorm c ∧ (gnorm c:ℝ) ≤ R^2 ∧
        p (angularFold c)} : ℝ) -
      2 * ∑ a : Fin diskPeriod, ∑ b : Fin diskPeriod,
        if (a.val:ℤ)%2 = 1 ∧ (b.val:ℤ)%2 = 0 then
          (Set.ncard {c : GInt | 0 < c.1 ∧ 0 < c.2 ∧ (gnorm c:ℝ) ≤ R^2 ∧
            c.1 % diskPeriod = a.val ∧ c.2 % diskPeriod = b.val ∧ p c} : ℝ)
        else 0| ≤ 100 * (R+1) :=
  _root_.Paper20.disk_fold_count R hR p

theorem AuditSig.Paper20.disk_index_inl_iff_sig (c : GInt) :
    (∃ m, diskIndex (angularFold c) = .inl m) ↔ 5 ∣ c.1 ∧ 5 ∣ c.2 :=
  _root_.Paper20.disk_index_inl_iff c

theorem AuditSig.Paper20.disk_index_period_sig (c : GInt) :
    diskIndex (c.1 % diskPeriod,c.2 % diskPeriod) = diskIndex c :=
  _root_.Paper20.disk_index_period c

theorem AuditSig.Paper20.disk_law_sig :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ R : ℝ in atTop,
      k / √R ≤ (⨆ z : ℝ, |diskEmpirical R z - diskCDF z|) ∧
      (⨆ z : ℝ, |diskEmpirical R z - diskCDF z|) ≤ K / √R :=
  _root_.Paper20.disk_law

theorem AuditSig.Paper20.disk_le_iff_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) (t : ℝ) :
    diskMax c ≤ t ↔ ∀ M : SL2Zi, IsPrimary M.a → M.c = c → ¬ InS5 M.a c →
      |(KPlusMat M : ℝ)| ≤ t :=
  _root_.Paper20.disk_le_iff c hc hN t

theorem AuditSig.Paper20.disk_lift_le_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (M : SL2Zi) (ha : IsPrimary M.a) (he : M.c = c) (ho : ¬ InS5 M.a c) :
    |(KPlusMat M : ℝ)| ≤ diskMax c :=
  _root_.Paper20.disk_lift_le c hc hN M ha he ho

theorem AuditSig.Paper20.disk_mask_period_sig (z : GInt) :
    angularMask (z.1 % diskPeriod,z.2 % diskPeriod) = angularMask z :=
  _root_.Paper20.disk_mask_period z

theorem AuditSig.Paper20.disk_mix_const_sig (t : ℝ) : diskMix (fun _ => t) = t :=
  _root_.Paper20.disk_mix_const t

theorem AuditSig.Paper20.disk_mix_mono_sig (f g : Fin 128 ⊕ Bool → ℝ) (h : ∀ i, f i ≤ g i) :
    diskMix f ≤ diskMix g :=
  _root_.Paper20.disk_mix_mono f g h

theorem AuditSig.Paper20.disk_mixture_sig (z : ℝ) :
    diskCDF z = 2/π*((20*diskArea (diskLines (.inr true)) z +
      4*diskArea (diskLines (.inr false)) z +
      ∑ j : Fin 12, (angularProfileWeight j : ℝ) *
        volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧
          angularProfileValue j (cos θ) (sin θ) ≤ z})/25) :=
  _root_.Paper20.disk_mixture z

theorem AuditSig.Paper20.disk_model_count_sig :
    ∃ K : ℝ, 0 < K ∧ ∀ R z : ℝ, 1 ≤ R →
      |(Set.ncard {c ∈ diskSample R | diskModel (angularFold c) ≤ z} : ℝ) -
        π*R^2/8 * diskCDF z| ≤ K*(R+1) :=
  _root_.Paper20.disk_model_count

theorem AuditSig.Paper20.disk_multiple_frequency_sig (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R : ℝ =>
      ({c ∈ diskSample R | (5 ∣ c.1 ∧ 5 ∣ c.2) ∧ x < diskAngle (angularFold c) ∧
        diskAngle (angularFold c) ≤ y}.ncard : ℝ) /
      ({c ∈ diskSample R | x < diskAngle (angularFold c) ∧
        diskAngle (angularFold c) ≤ y}.ncard : ℝ))
      atTop (𝓝 (1/25)) :=
  _root_.Paper20.disk_multiple_frequency x y hx hxy hy

theorem AuditSig.Paper20.disk_null_sig (L : Finset (ℝ × ℝ))
    (h : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), 2/25 ≤ diskValue L θ)
    (s : Set ℝ) (hs : volume s = 0) :
    volume {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧ diskValue L θ ∈ s} = 0 :=
  _root_.Paper20.disk_null L h s hs

theorem AuditSig.Paper20.disk_open_frequency_sig (j : Fin 12) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R : ℝ =>
      ({c ∈ diskSample R | (5 ∣ c.1 ∧ 5 ∣ c.2 ∧
        angularProfileIndex (angularMask (angularFold c)) = j) ∧
        x < diskAngle (angularFold c) ∧ diskAngle (angularFold c) < y}.ncard : ℝ) /
      ({c ∈ diskSample R | (5 ∣ c.1 ∧ 5 ∣ c.2) ∧ x < diskAngle (angularFold c) ∧
        diskAngle (angularFold c) < y}.ncard : ℝ))
      atTop (𝓝 (angularProfileWeight j : ℝ)) :=
  _root_.Paper20.disk_open_frequency j x y hx hxy hy

theorem AuditSig.Paper20.disk_pointwise_sig (c : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c) :
    |diskMax c / Real.sqrt (gnorm c : ℝ) - diskModel (angularFold c)| ≤
      100 / Real.sqrt (gnorm c : ℝ) :=
  _root_.Paper20.disk_pointwise c hc hN

theorem AuditSig.Paper20.disk_pq_error_sig (c : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c)
    (h5 : ¬ (5 ∣ c.1 ∧ 5 ∣ c.2)) : |diskMax c - diskPQ c| ≤ 100 :=
  _root_.Paper20.disk_pq_error c hc hN h5

theorem AuditSig.Paper20.disk_probability_sig : IsProbabilityMeasure diskLimit :=
  _root_.Paper20.disk_probability

theorem AuditSig.Paper20.disk_profile_frequency_sig (j : Fin 12) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R : ℝ =>
      ({c ∈ diskSample R | (5 ∣ c.1 ∧ 5 ∣ c.2 ∧
        angularProfileIndex (angularMask (angularFold c)) = j) ∧
        x < diskAngle (angularFold c) ∧ diskAngle (angularFold c) ≤ y}.ncard : ℝ) /
      ({c ∈ diskSample R | (5 ∣ c.1 ∧ 5 ∣ c.2) ∧ x < diskAngle (angularFold c) ∧
        diskAngle (angularFold c) ≤ y}.ncard : ℝ))
      atTop (𝓝 (angularProfileWeight j : ℝ)) :=
  _root_.Paper20.disk_profile_frequency j x y hx hxy hy

theorem AuditSig.Paper20.disk_sector_sig (R θ : ℝ) (q a b : ℤ)
    (hR : 1 ≤ R) (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q)
    (hb : 0 ≤ b) (hb' : b < q) (hθ : 0 ≤ θ) (hu : θ ≤ π/2) :
    |((Set.ncard {c : ℤ × ℤ | 0 < c.1 ∧ 0 < c.2 ∧ ((c.1*c.1+c.2*c.2 : ℤ) : ℝ) ≤ R^2 ∧
        c.1 % q = a ∧ c.2 % q = b ∧ Real.arctan ((c.2:ℝ) / c.1) ≤ θ} : ℕ) : ℝ)
      - R^2 * θ / (2*(q:ℝ)^2)| ≤ 10*(R+1) :=
  _root_.Paper20.disk_sector R θ q a b hR hq ha ha' hb hb' hθ hu

theorem AuditSig.Paper20.disk_sector_count_sig (p : Fin 128 ⊕ Bool → Prop) [DecidablePred p] :
    ∃ K : ℝ, 0<K ∧ ∀ R θ : ℝ, 1 ≤ R → 0 ≤ θ → θ ≤ π/2 →
      |(Set.ncard {c ∈ diskSample R |
        p (diskIndex (angularFold c)) ∧ diskAngle (angularFold c) ≤ θ} : ℝ) -
        R^2/4 * diskMix (fun i => if p i then θ else 0)| ≤ K*(R+1) :=
  _root_.Paper20.disk_sector_count p

theorem AuditSig.Paper20.disk_signed_frequency_sig (j : Fin 12) (u v : Bool) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R : ℝ =>
      ({c ∈ diskSample R | ((5 ∣ c.1 ∧ 5 ∣ c.2 ∧
        angularProfileIndex (angularMask (angularFold c)) = j) ∧
        (if u then 0 < c.1 else c.1 < 0) ∧ (if v then 0 < c.2 else c.2 < 0)) ∧
        x < diskAngle (angularFold c) ∧ diskAngle (angularFold c) < y}.ncard : ℝ) /
      ({c ∈ diskSample R | ((5 ∣ c.1 ∧ 5 ∣ c.2) ∧
        (if u then 0 < c.1 else c.1 < 0) ∧ (if v then 0 < c.2 else c.2 < 0)) ∧
        x < diskAngle (angularFold c) ∧ diskAngle (angularFold c) < y}.ncard : ℝ))
      atTop (𝓝 (angularProfileWeight j : ℝ)) :=
  _root_.Paper20.disk_signed_frequency j u v x y hx hxy hy

theorem AuditSig.Paper20.disk_small_split_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : 5 < gnorm M.c) (ho : ¬ InS5 M.a M.c) (hu : P.c ≠ (0,0))
    (hd : (P.inv * M).c ≠ (0,0)) (h4 : gnorm P.c * gnorm (P.inv * M).c ≤ 4) :
    |(KPlusMat M : ℝ)| ≤ |(M.c.2:ℝ)|/4 + 1 :=
  _root_.Paper20.disk_small_split M P ha hc hn ho hu hd h4

theorem AuditSig.Paper20.disk_support_sig : diskLimit.support = Set.Icc (2/25) (1/4) :=
  _root_.Paper20.disk_support

theorem AuditSig.Paper20.disk_tail_sig (z : ℝ) (hz : 1/(2*√5) ≤ z) (hu : z ≤ 1/4) :
    diskCDF z = 2/π*arcsin (4*z) :=
  _root_.Paper20.disk_tail z hz hu

theorem AuditSig.Paper20.disk_tail_iff_sig (i : Fin 128 ⊕ Bool) (θ z : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) (π/2))
    (hz : 1/(2*√5) ≤ z) : diskValue (diskLines i) θ ≤ z ↔ sin θ ≤ 4*z :=
  _root_.Paper20.disk_tail_iff i θ z hθ hz

theorem AuditSig.Paper20.disk_top_sig : diskCDF (1/4) = 1 :=
  _root_.Paper20.disk_top

theorem AuditSig.Paper20.disk_uniform_rate_sig (F : ℝ → ℝ) (hf : F (1/4) = 1) (hb : ∀ z, 0 ≤ F z ∧ F z ≤ 1)
    (hd : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      |((diskSample R).ncard:ℝ) - Real.pi*R^2/8| ≤ K*(R+1))
    (hu : ∃ K : ℝ, 0 < K ∧ ∀ R z : ℝ, 1 ≤ R →
      |({c ∈ diskSample R | diskMax c / Real.sqrt (gnorm c:ℝ) ≤ z}.ncard:ℝ)
        - Real.pi*R^2/8*F z| ≤ K*(R*Real.sqrt R)) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ R : ℝ in atTop,
      k / Real.sqrt R ≤ (⨆ z : ℝ, |diskEmpirical R z - F z|) ∧
      (⨆ z : ℝ, |diskEmpirical R z - F z|) ≤ K / Real.sqrt R :=
  _root_.Paper20.disk_uniform_rate F hf hb hd hu

theorem AuditSig.Paper20.disk_value_eq_sig (i : Fin 128 ⊕ Bool) (θ : ℝ) :
    diskValue (diskLines i) θ =
      (diskRows i).foldr (fun l t => max |l.eval (cos θ) (sin θ)| t) 0 :=
  _root_.Paper20.disk_value_eq i θ

theorem AuditSig.Paper20.disk_value_profile_sig (m : Fin 128) (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    diskValue (diskLines (.inl m)) θ =
      angularProfileValue (angularProfileIndex m) (cos θ) (sin θ) :=
  _root_.Paper20.disk_value_profile m θ hθ

theorem AuditSig.Paper20.multiple_product_dvd_sig (M P : SL2Zi) (hr : 5 ∣ M.c.1) (hs : 5 ∣ M.c.2)
    (hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a))
    (hp : 5 ∣ gnorm P.c * gnorm (P.inv * M).c) :
    25 ∣ gnorm P.c * gnorm (P.inv * M).c :=
  _root_.Paper20.multiple_product_dvd M P hr hs hQ hp

theorem AuditSig.Paper20.product_gap_sig (z : GInt) (h : 37 < gnorm z) : 40 ≤ gnorm z :=
  _root_.Paper20.product_gap z h

-- Exact maxima at the primes above five
open Filter Topology

theorem AuditSig.Paper20.exact_batch0_sig :
    exactDisk (55,30) 44 160 = true ∧
    exactDisk (-35,20) 28 100 = true ∧
    exactDisk (5,0) 3 0 = true :=
  _root_.Paper20.exact_batch0

theorem AuditSig.Paper20.exact_batch1_sig :
    exactDisk (65,0) 45 160 = true ∧
    exactDisk (35,10) 25 100 = true ∧
    exactDisk (-15,0) 10 40 = true :=
  _root_.Paper20.exact_batch1

theorem AuditSig.Paper20.exact_batch2_sig :
    exactDisk (-55,0) 38 120 = true ∧
    exactDisk (45,20) 34 140 = true ∧
    exactDisk (15,10) 12 60 = true :=
  _root_.Paper20.exact_batch2

theorem AuditSig.Paper20.exact_batch3_sig :
    exactDisk (-65,10) 46 160 = true ∧
    exactDisk (25,20) 22 100 = true ∧
    exactDisk (25,0) 17 60 = true :=
  _root_.Paper20.exact_batch3

theorem AuditSig.Paper20.exact_batch4_sig :
    exactDisk (55,10) 39 140 = true ∧
    exactDisk (-45,10) 32 100 = true ∧
    exactDisk (-25,10) 19 80 = true :=
  _root_.Paper20.exact_batch4

theorem AuditSig.Paper20.exact_batch5_sig :
    exactDisk (-55,20) 41 140 = true ∧
    exactDisk (45,0) 31 120 = true ∧
    exactDisk (-15,20) 17 100 = true :=
  _root_.Paper20.exact_batch5

theorem AuditSig.Paper20.exact_batch6_sig :
    exactDisk (85,0) 60 160 = true :=
  _root_.Paper20.exact_batch6

theorem AuditSig.Paper20.exact_disk_sound_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hnot : ¬ InS5 M.a M.c) (hu : gnorm M.c ≤ 1000000)
    (n : ℕ) (target : ℤ) (hd : exactDisk M.c n target = true) :
    20 * |KPlusMat M| ≤ target :=
  _root_.Paper20.exact_disk_sound M ha hc hnot hu n target hd

theorem AuditSig.Paper20.gridLong_eq_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hu : gnorm M.c ≤ 1000000) (k : GInt) (hk : GCong M.c M.a k) :
    gridLong M.c k = some (4 * KPlusMat M) :=
  _root_.Paper20.gridLong_eq M ha hc hu k hk

theorem AuditSig.Paper20.gridValue_eq_8191_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hu : gnorm M.c ≤ 8191) (k : GInt) (hk : GCong M.c M.a k) :
    gridValue M.c k = some (4 * KPlusMat M) :=
  _root_.Paper20.gridValue_eq_8191 M ha hc hu k hk

theorem AuditSig.Paper20.list_affine_sig (r : GInt) :
    let q : ℤ := ((Finset.range 37).lcm (fun i => i+1) : ℕ)
    ∃ S : Set (ℤ × ℤ × ℤ), S.Finite ∧ S.Nonempty ∧
      ∀ c : GInt, IsPrimary c → 196 < gnorm c → GCong (gmul (2,2) (q,0)) c r →
        IsGreatest ((fun v : ℤ × ℤ × ℤ =>
          ((v.1*c.1+v.2.1*c.2+v.2.2 : ℤ) : ℝ)/(4*q)) '' S) (listMax c) :=
  _root_.Paper20.list_affine r

theorem AuditSig.Paper20.list_attained_sig (c : GInt) (hc : IsPrimary c) (hn : 5 < gnorm c) :
    listMax c = (dirBase c:ℝ)/20 ∨
    ∃ M : SL2Zi, listLift c M ∧ listMax c = |(KPlusMat M:ℝ)| :=
  _root_.Paper20.list_attained c hc hn

theorem AuditSig.Paper20.list_auto_sig (M P : SL2Zi) (hN : 196 < gnorm M.c)
    (hl : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) : ¬ InS5 M.a M.c :=
  _root_.Paper20.list_auto M P hN hl hu

theorem AuditSig.Paper20.list_base_le_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    (dirBase c:ℝ)/20 ≤ listMax c :=
  _root_.Paper20.list_base_le c hc hN

theorem AuditSig.Paper20.list_coarse_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hi : 5 ∣ M.c.2)
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2*gnorm M.c)
    (k : ℤ) (hk : 1456 < 320*k) (h1 : 625*gnorm M.c < (320*k-1456)^2)
    (h2 : 134^4*gnorm M.c < (100*k+25)^4) : |KPlusMat M| ≤ k :=
  _root_.Paper20.list_coarse M P ha hc hr hi hp hs k hk h1 h2

theorem AuditSig.Paper20.list_conj_le_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    listMax (gconj c) ≤ listMax c :=
  _root_.Paper20.list_conj_le c hc hN

theorem AuditSig.Paper20.list_cover_sig (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2)
    (hy : 0 ≤ c.2) (hz : gnorm c < 1000000) :
    ∃ k : ℤ,
      (k = dirBase c/20 ∨
       (196 < gnorm c ∧ ((c.1+4*c.2)%17 ≠ 0 ∧ 34*(k+5-1) < |4*c.1-c.2| ∨
          (c.1-4*c.2)%17 ≠ 0 ∧ 34*(k+5-1) < |4*c.1+c.2|)) ∨
       (196 < gnorm c ∧ ∃ M P : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
         5 ≤ gnorm P.c * gnorm (P.inv * M).c ∧ gnorm P.c * gnorm (P.inv * M).c ≤ 37 ∧
         (gridLong c M.a).map abs = some (4*k))) ∧
      ((1 ≤ k ∧ (gnorm c < listCut k ∨ (1456 < 320*k ∧
          625 * gnorm c < (320*k-1456)^2 ∧ 134^4 * gnorm c < (100*k+25)^4))) ∨
       ∃ n, (c,k,n) ∈ listDisks) :=
  _root_.Paper20.list_cover c hc hr hi hy hz

theorem AuditSig.Paper20.list_disk_verified_sig (c : GInt) (k : ℤ) (n : ℕ) (h : (c,k,n) ∈ listDisks) :
    exactDisk c n (20*k) = true :=
  _root_.Paper20.list_disk_verified c k n h

theorem AuditSig.Paper20.list_exact_sig (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2) :
    diskMax c = listMax c :=
  _root_.Paper20.list_exact c hc hr hi

theorem AuditSig.Paper20.list_exact_affine_sig (r : GInt) :
    let q : ℤ := ((Finset.range 37).lcm (fun i => i+1) : ℕ)
    ∃ S : Set (ℤ × ℤ × ℤ), S.Finite ∧ S.Nonempty ∧
      ∀ c : GInt, IsPrimary c → (5 ∣ c.1) → (5 ∣ c.2) → 196 < gnorm c →
        GCong (gmul (2,2) (q,0)) c r →
        IsGreatest ((fun v : ℤ × ℤ × ℤ =>
          ((v.1*c.1+v.2.1*c.2+v.2.2 : ℤ) : ℝ)/(4*q)) '' S) (diskMax c) :=
  _root_.Paper20.list_exact_affine r

theorem AuditSig.Paper20.list_finite_formula_sig (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2) :
    let A := {a : GInt | IsPrimary a ∧ ¬ InS5 a c ∧
      (∃ x y : GInt, gsub (gmul a y) (gmul x c) = (1,0)) ∧
      ∃ m n d : GInt, 5 ≤ gnorm (gmul n d) ∧ gnorm (gmul n d) ≤ 37 ∧
        2*gnorm m ≤ 8*gnorm n ∧ (∃ x y : GInt, gsub (gmul m y) (gmul x n) = (1,0)) ∧
        gmul n a = gsub (gmul m c) d}
    A.Finite ∧ IsGreatest (insert ((dirBase c:ℝ)/20)
      {v : ℝ | ∃ M : SL2Zi, M.c = c ∧ M.a ∈ A ∧ v = |(KPlusMat M:ℝ)|}) (diskMax c) :=
  _root_.Paper20.list_finite_formula c hc hr hi

theorem AuditSig.Paper20.list_five_sig (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hs : 5 ∣ c.2)
    (hN : 196 < gnorm c) :
    (4*|(c.1:ℝ)|+3*|(c.2:ℝ)|)/50 ≤ listMax c + 12/5 :=
  _root_.Paper20.list_five c hc hr hs hN

theorem AuditSig.Paper20.list_floor_sig (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2)
    (hN : 196 < gnorm c) :
    2/25*Real.sqrt (gnorm c:ℝ) ≤ listMax c + 12/5 ∧
    (4*|(c.1:ℝ)|+3*|(c.2:ℝ)|)/50 ≤ listMax c + 12/5 ∧ |(c.2:ℝ)|/4 ≤ listMax c :=
  _root_.Paper20.list_floor c hc hr hi hN

theorem AuditSig.Paper20.list_large_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hi : 5 ∣ M.c.2) (hN : 1000000 ≤ gnorm M.c)
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2*gnorm M.c) :
    |(KPlusMat M:ℝ)| ≤ listMax M.c :=
  _root_.Paper20.list_large M P ha hc hr hi hN hp hs

theorem AuditSig.Paper20.list_le_disk_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    listMax c ≤ diskMax c :=
  _root_.Paper20.list_le_disk c hc hN

theorem AuditSig.Paper20.list_le_iff_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) (t : ℝ) :
    listMax c ≤ t ↔ (dirBase c:ℝ)/20 ≤ t ∧
      ∀ M : SL2Zi, listLift c M → |(KPlusMat M:ℝ)| ≤ t :=
  _root_.Paper20.list_le_iff c hc hN t

theorem AuditSig.Paper20.list_lift_iff_sig (c : GInt) (M : SL2Zi) :
    listLift c M ↔ IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      ∃ m n d : GInt, 5 ≤ gnorm (gmul n d) ∧ gnorm (gmul n d) ≤ 37 ∧
        (∃ x y : GInt, gsub (gmul m y) (gmul x n) = (1,0)) ∧
        gmul n M.a = gsub (gmul m c) d :=
  _root_.Paper20.list_lift_iff c M

theorem AuditSig.Paper20.list_lift_le_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (M : SL2Zi) (hm : listLift c M) : |(KPlusMat M:ℝ)| ≤ listMax c :=
  _root_.Paper20.list_lift_le c hc hN M hm

theorem AuditSig.Paper20.list_maximum_sig (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2) :
    IsGreatest (insert ((dirBase c:ℝ)/20)
      {v : ℝ | ∃ M, listLift c M ∧ v = |(KPlusMat M:ℝ)|}) (diskMax c) :=
  _root_.Paper20.list_maximum c hc hr hi

theorem AuditSig.Paper20.list_price_bound_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hi : 5 ∣ M.c.2)
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2*gnorm M.c)
    (k : ℤ) (hk : 0 ≤ k) (hz : gnorm M.c < listCut k) : |KPlusMat M| ≤ k :=
  _root_.Paper20.list_price_bound M P ha hc hr hi hp hs k hk hz

theorem AuditSig.Paper20.list_reduce_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (ho : ¬ InS5 M.a M.c) (hl : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) :
    ∃ B R : SL2Zi, listLift M.c B ∧ GCong M.c M.a B.a ∧ KPlusMat B = KPlusMat M ∧
      R.c = P.c ∧ (R.inv * B).c = (P.inv * M).c ∧
      GCong (gmul (2,2) P.c) P.a R.a ∧
      R.a = (divmodNearest P.a (gmul (2,2) P.c)).2 ∧ 2*gnorm R.a ≤ 8*gnorm R.c :=
  _root_.Paper20.list_reduce M P ha hc ho hl hu

theorem AuditSig.Paper20.list_representatives_sig (c : GInt) :
    {a : GInt | ∃ m n d : GInt, 5 ≤ gnorm (gmul n d) ∧ gnorm (gmul n d) ≤ 37 ∧
      2*gnorm m ≤ 8*gnorm n ∧ gmul n a = gsub (gmul m c) d}.Finite :=
  _root_.Paper20.list_representatives c

theorem AuditSig.Paper20.list_seventeen_sig (c : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c) (k : ℤ)
    (h : ((c.1+4*c.2)%17 ≠ 0 ∧ 34*(k+5-1) < |4*c.1-c.2|) ∨
         ((c.1-4*c.2)%17 ≠ 0 ∧ 34*(k+5-1) < |4*c.1+c.2|)) : (k:ℝ) ≤ listMax c :=
  _root_.Paper20.list_seventeen c hc hN k h

theorem AuditSig.Paper20.one_attained_sig (c : GInt) (hc : IsPrimary c) (hN : 32 < gnorm c)
    (hp : (c.1+2*c.2)%5 ≠ 0) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧ 20*|KPlusMat M| = oneQ c :=
  _root_.Paper20.one_attained c hc hN hp

theorem AuditSig.Paper20.one_batch0_sig :
    exactDisk (33,24) 28 (oneTarget (33,24)) = true ∧
    exactDisk (-29,-22) 25 (oneTarget (-29,-22)) = true ∧
    exactDisk (-29,-2) 20 (oneTarget (-29,-2)) = true ∧
    exactDisk (17,16) 16 (oneTarget (17,16)) = true ∧
    exactDisk (-19,8) 14 (oneTarget (-19,8)) = true ∧
    exactDisk (-17,-6) 12 (oneTarget (-17,-6)) = true ∧
    exactDisk (11,-2) 7 (oneTarget (11,-2)) = true ∧
    exactDisk (3,-6) 4 (oneTarget (3,-6)) = true ∧
    exactDisk (-3,-4) 3 (oneTarget (-3,-4)) = true :=
  _root_.Paper20.one_batch0

theorem AuditSig.Paper20.one_batch1_sig :
    exactDisk (-39,-12) 28 (oneTarget (-39,-12)) = true ∧
    exactDisk (-33,-14) 25 (oneTarget (-33,-14)) = true ∧
    exactDisk (-27,-16) 22 (oneTarget (-27,-16)) = true ∧
    exactDisk (21,8) 15 (oneTarget (21,8)) = true ∧
    exactDisk (13,-16) 14 (oneTarget (13,-16)) = true ∧
    exactDisk (9,12) 10 (oneTarget (9,12)) = true ∧
    exactDisk (9,-8) 8 (oneTarget (9,-8)) = true ∧
    exactDisk (1,8) 5 (oneTarget (1,8)) = true :=
  _root_.Paper20.one_batch1

theorem AuditSig.Paper20.one_batch2_sig :
    exactDisk (43,14) 31 (oneTarget (43,14)) = true ∧
    exactDisk (31,18) 25 (oneTarget (31,18)) = true ∧
    exactDisk (27,6) 19 (oneTarget (27,6)) = true ∧
    exactDisk (-19,-12) 15 (oneTarget (-19,-12)) = true ∧
    exactDisk (-13,-14) 13 (oneTarget (-13,-14)) = true ∧
    exactDisk (13,4) 9 (oneTarget (13,4)) = true ∧
    exactDisk (-9,-2) 6 (oneTarget (-9,-2)) = true ∧
    exactDisk (-7,4) 5 (oneTarget (-7,4)) = true :=
  _root_.Paper20.one_batch2

theorem AuditSig.Paper20.one_batch3_sig :
    exactDisk (-37,-26) 31 (oneTarget (-37,-26)) = true ∧
    exactDisk (29,12) 22 (oneTarget (29,12)) = true ∧
    exactDisk (-21,-18) 19 (oneTarget (-21,-18)) = true ∧
    exactDisk (23,14) 19 (oneTarget (23,14)) = true ∧
    exactDisk (19,2) 13 (oneTarget (19,2)) = true ∧
    exactDisk (-11,-8) 9 (oneTarget (-11,-8)) = true ∧
    exactDisk (1,-12) 8 (oneTarget (1,-12)) = true ∧
    exactDisk (7,6) 6 (oneTarget (7,6)) = true :=
  _root_.Paper20.one_batch3

theorem AuditSig.Paper20.one_disk_verified_sig (x : GInt × ℕ) (hx : x ∈ oneDisks) :
    exactDisk x.1 x.2 (oneTarget x.1) = true :=
  _root_.Paper20.one_disk_verified x hx

theorem AuditSig.Paper20.one_exact_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (hp : (c.1+2*c.2)%5 ≠ 0) (hm : (c.1-2*c.2)%5 = 0) :
    20 * diskMax c = (oneTarget c:ℝ) :=
  _root_.Paper20.one_exact c hc hN hp hm

theorem AuditSig.Paper20.one_exception_505_sig :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (-19,-12) ∧ ¬ InS5 M.a M.c ∧
      GCong M.c M.a (0,3) ∧ KPlusMat M = -4 :=
  _root_.Paper20.one_exception_505

theorem AuditSig.Paper20.one_exception_85_sig :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (-9,-2) ∧ ¬ InS5 M.a M.c ∧
      GCong M.c M.a (0,3) ∧ KPlusMat M = -2 :=
  _root_.Paper20.one_exception_85

theorem AuditSig.Paper20.one_finite_sig (c : GInt) (hc : IsPrimary c)
    (hN : 5 < gnorm c) (hu : gnorm c < 8100)
    (hp : (c.1+2*c.2)%5 ≠ 0) (hm : (c.1-2*c.2)%5 = 0) :
    20 * diskMax c = (oneTarget c:ℝ) :=
  _root_.Paper20.one_finite c hc hN hu hp hm

theorem AuditSig.Paper20.one_five_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : 32 < gnorm M.c) (hp : (M.c.1+2*M.c.2)%5 ≠ 0) (hm : (M.c.1-2*M.c.2)%5 = 0)
    (h5 : gnorm P.c * gnorm (P.inv*M).c = 5) : 20 * |KPlusMat M| ≤ oneQ M.c :=
  _root_.Paper20.one_five M P ha hc hn hp hm h5

theorem AuditSig.Paper20.one_height_sig (c : GInt) : |oneQ c - oneHeight c| ≤ 16 :=
  _root_.Paper20.one_height c

theorem AuditSig.Paper20.one_large_sig (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (ho : ¬ InS5 M.a M.c) (hz : 8100 ≤ gnorm M.c)
    (hp : (M.c.1+2*M.c.2)%5 ≠ 0) (hm : (M.c.1-2*M.c.2)%5 = 0) :
    20 * |KPlusMat M| ≤ oneQ M.c :=
  _root_.Paper20.one_large M ha hc ho hz hp hm

theorem AuditSig.Paper20.one_limit_sig (c : ℕ → GInt) (x y : ℝ)
    (hc : ∀ᶠ n in atTop, IsPrimary (c n) ∧ ((c n).1+2*(c n).2)%5 ≠ 0 ∧
      ((c n).1-2*(c n).2)%5 = 0)
    (hC : Tendsto (fun n => Real.sqrt (gnorm (c n) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => ((c n).1 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((c n).2 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => diskMax (c n) / Real.sqrt (gnorm (c n) : ℝ))
      atTop (𝓝 (max (max (5*|y|) |4*x-2*y|) |3*x+y| / 20)) :=
  _root_.Paper20.one_limit c x y hc hC hx hy

theorem AuditSig.Paper20.one_lower_sig (c : GInt) :
    5 * |c.2| ≤ oneQ c ∧ 3*|c.1-1| + |c.2| ≤ oneQ c + 16 :=
  _root_.Paper20.one_lower c

theorem AuditSig.Paper20.one_medium_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : 9 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 13) :
    let p := gnorm P.c * gnorm (P.inv * M).c
    ∃ v ∈ productSlopes p, |(KPlusMat M : ℝ)| ≤
      |((v.1*M.c.1 + v.2*M.c.2 : ℤ) : ℝ)| / (4*(p : ℝ)) + 2 :=
  _root_.Paper20.one_medium M P ha hc hp hu

theorem AuditSig.Paper20.one_price_sig (g : SL2Mod8) (P : SL2Zi) (hl : 1 ≤ gnorm P.c)
    (hu : gnorm P.c ≤ 169) :
    ∃ a : ℤ, (gnorm P.c,a) ∈ onePrices ∧ 1000*|FReal g P| ≤ (a:ℝ) :=
  _root_.Paper20.one_price g P hl hu

theorem AuditSig.Paper20.one_rows_sig (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hm : (M.c.1-2*M.c.2)%5 = 0) (h5 : gnorm P.c * gnorm (P.inv*M).c = 5) :
    20 * |KPlusMat M| ≤ oneQ M.c ∨ 20 * |KPlusMat M| ≤ 20 ∨
    20 * |KPlusMat M| ≤ |M.c.1-1| + 3*|M.c.2| + 12 :=
  _root_.Paper20.one_rows M P ha hc hm h5

theorem AuditSig.Paper20.one_second_lift_sig (c : GInt) (hc : IsPrimary c)
    (hp : (c.1+2*c.2)%5 ≠ 0) (inv : Bool) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      (if inv then GInvCong c M.a (-2,1) else GCong c M.a (2,-1)) ∧
      20 * KPlusMat M = oneValue c inv :=
  _root_.Paper20.one_second_lift c hc hp inv

theorem AuditSig.Paper20.one_target_attained_sig (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (hp : (c.1+2*c.2)%5 ≠ 0) (hm : (c.1-2*c.2)%5 = 0) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧ 20*|KPlusMat M| = oneTarget c :=
  _root_.Paper20.one_target_attained c hc hN hp hm

theorem AuditSig.Paper20.one_target_limit_sig (c : ℕ → GInt) (x y : ℝ)
    (hC : Tendsto (fun n => Real.sqrt (gnorm (c n) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => ((c n).1 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((c n).2 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => (oneTarget (c n) : ℝ) / (20 * Real.sqrt (gnorm (c n) : ℝ)))
      atTop (𝓝 (max (max (5*|y|) |4*x-2*y|) |3*x+y| / 20)) :=
  _root_.Paper20.one_target_limit c x y hC hx hy

-- Analytic realization of the Gaussian divisor sum
open Filter Topology
open Complex (I)
open scoped Classical PeriodPair ComplexConjugate

theorem AuditSig.Paper20.cmCompleted_add_sig (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) (l : L.lattice) :
    cmCompleted L (z+l) = cmCompleted L z :=
  _root_.Paper20.cmCompleted_add L z hz l

theorem AuditSig.Paper20.cmCompleted_double_sig (L : PeriodPair) (z : ℂ) :
    cmCompleted L (2*z) - 2*cmCompleted L z = cmZeta L (2*z) - 2*cmZeta L z :=
  _root_.Paper20.cmCompleted_double L z

theorem AuditSig.Paper20.cmCompleted_neg_sig (L : PeriodPair) (z : ℂ) :
    cmCompleted L (-z) = -cmCompleted L z :=
  _root_.Paper20.cmCompleted_neg L z

theorem AuditSig.Paper20.cmCompleted_zero_sig (L : PeriodPair) : cmCompleted L 0 = 0 :=
  _root_.Paper20.cmCompleted_zero L

theorem AuditSig.Paper20.cmCorrection_unique_sig (L : PeriodPair) (f : ℂ →ₗ[ℝ] ℂ)
    (hf : ∀ z : ℂ, z ∉ L.lattice → ∀ l : L.lattice,
      cmZeta L (z+l) - f (z+l) = cmZeta L z - f z) : f = cmCorrection L :=
  _root_.Paper20.cmCorrection_unique L f hf

theorem AuditSig.Paper20.cmZeta_add_sig (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) (l : L.lattice) :
    cmZeta L (z+l) = cmZeta L z + cmCorrection L l :=
  _root_.Paper20.cmZeta_add L z hz l

theorem AuditSig.Paper20.cmZeta_hasDerivAt_sig (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (cmZeta L) (-(℘[L] z)) z :=
  _root_.Paper20.cmZeta_hasDerivAt L z hz

theorem AuditSig.Paper20.cmZeta_hasSum_sig (L : PeriodPair) (z : ℂ) :
    HasSum (fun l : L.lattice => 1/(z-l) + 1/(l:ℂ) + z/(l:ℂ)^2) (cmZeta L z) :=
  _root_.Paper20.cmZeta_hasSum L z

theorem AuditSig.Paper20.cmZeta_hasSumLocallyUniformly_sig (L : PeriodPair) :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) =>
      1/(z-l) + 1/(l:ℂ) + z/(l:ℂ)^2) (cmZeta L) :=
  _root_.Paper20.cmZeta_hasSumLocallyUniformly L

theorem AuditSig.Paper20.cmZeta_neg_sig (L : PeriodPair) (z : ℂ) : cmZeta L (-z) = -cmZeta L z :=
  _root_.Paper20.cmZeta_neg L z

theorem AuditSig.Paper20.cm_add_sig (a b : Fin 8) : cmPlus (cmPoint a) (cmPoint b) = cmPoint (add8 a b) :=
  _root_.Paper20.cm_add a b

theorem AuditSig.Paper20.cm_analytic_ann_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (q : GInt) :
    cmEmbed q*u ∈ L.lattice ↔ ∃ w : GInt, q = gmul w (2,2) :=
  _root_.Paper20.cm_analytic_ann L u h q

theorem AuditSig.Paper20.cm_analytic_residue_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (j : Fin 3) :
    cmEmbed (facDiv4 j) = 2*cmR L u j/I :=
  _root_.Paper20.cm_analytic_residue L u h j

theorem AuditSig.Paper20.cm_analytic_tables_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (q : GInt) :
    let z := cmEmbed q*u
    (z ∈ L.lattice ↔ idx8 q = 0) ∧
    cmEmbed (wp4Tab (idx8 q)) = 4*℘[L] z ∧
    cmEmbed (z2Tab (idx8 q)) = 2*cmZStar L z ∧
    cmEmbed (f24Tab (idx8 q)) = 4*((cmZStar L z)^2 - ℘[L] z)/2 :=
  _root_.Paper20.cm_analytic_tables L u h q

theorem AuditSig.Paper20.cm_ann_sig (z : GInt) :
    cmScalar z (cmPoint 1) = none ↔ ∃ q : GInt, z = gmul q (2,2) :=
  _root_.Paper20.cm_ann z

theorem AuditSig.Paper20.cm_arctan_sig : Tendsto (fun n : ℕ =>
    let A : ℝ := n + 1/2
    (4*∑ k ∈ Finset.range n, A/(A^2 + ((k:ℝ)+1)^2)) + 2/A) atTop (𝓝 Real.pi) :=
  _root_.Paper20.cm_arctan

theorem AuditSig.Paper20.cm_completed_scaled_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    L.ω₁ * cmCompleted L (L.ω₁*z) = L.ω₁ * cmZeta L (L.ω₁*z) -
      (Real.pi:ℂ)*z + 2*(Real.pi:ℂ)*I*z.im :=
  _root_.Paper20.cm_completed_scaled L hs z

theorem AuditSig.Paper20.cm_correction_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁)
    (h : L.ω₁ * cmCorrection L L.ω₁ = (Real.pi : ℂ)) (z : ℂ) :
    cmCorrection L z = (Real.pi : ℂ) * (star z) / (‖L.ω₁‖:ℂ)^2 :=
  _root_.Paper20.cm_correction L hs h z

theorem AuditSig.Paper20.cm_correction_i_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    cmCorrection L (I*z) = -I*cmCorrection L z :=
  _root_.Paper20.cm_correction_i L hs z

theorem AuditSig.Paper20.cm_correction_square_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    cmCorrection L z = (Real.pi : ℂ) * (star z) / (‖L.ω₁‖:ℂ)^2 :=
  _root_.Paper20.cm_correction_square L hs z

theorem AuditSig.Paper20.cm_curve_sig (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (z : ℂ) (hz : z ∉ L.lattice) : (℘'[L] z)^2 = 4*(℘[L] z)^3-4*℘[L] z :=
  _root_.Paper20.cm_curve L h2 h3 z hz

theorem AuditSig.Paper20.cm_deriv_wp_i_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    ℘'[L] (I*z) = I * ℘'[L] z :=
  _root_.Paper20.cm_deriv_wp_i L hs z

theorem AuditSig.Paper20.cm_disk_eq_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (c : GInt) (hc : IsPrimary c) :
    sSup {v : ℝ | ∃ w : List SL2Zi.Gen, IsPrimary (SL2Zi.wordMat w).a ∧
      (SL2Zi.wordMat w).c = c ∧ ¬ InS5 (SL2Zi.wordMat w).a c ∧
        v = ‖cmTotal L u SL2Mod8.one w / 128‖} = diskMax c :=
  _root_.Paper20.cm_disk_eq L u h c hc

theorem AuditSig.Paper20.cm_embed_add_sig (a b : GInt) : cmEmbed (gadd a b) = cmEmbed a + cmEmbed b :=
  _root_.Paper20.cm_embed_add a b

theorem AuditSig.Paper20.cm_embed_mul_sig (a b : GInt) : cmEmbed (gmul a b) = cmEmbed a * cmEmbed b :=
  _root_.Paper20.cm_embed_mul a b

theorem AuditSig.Paper20.cm_embed_neg_sig (a : GInt) : cmEmbed (gneg a) = -cmEmbed a :=
  _root_.Paper20.cm_embed_neg a

theorem AuditSig.Paper20.cm_embed_sub_sig (a b : GInt) : cmEmbed (gsub a b) = cmEmbed a - cmEmbed b :=
  _root_.Paper20.cm_embed_sub a b

theorem AuditSig.Paper20.cm_eta_pi_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) :
    L.ω₁ * cmCorrection L L.ω₁ = (Real.pi : ℂ) :=
  _root_.Paper20.cm_eta_pi L hs

theorem AuditSig.Paper20.cm_f_table_sig (a : Fin 8) :
    cmEmbed (f24Tab a) = 4*cmF (cmPoint a) :=
  _root_.Paper20.cm_f_table a

theorem AuditSig.Paper20.cm_foundation_sig :
    ∃ (L : PeriodPair) (u : ℂ), cmMarked L u ∧
      (∀ z : ℂ, cmZStar L z = if z ∈ L.lattice then 0 else
        cmZeta L z - (Real.pi : ℂ) * star z / (‖L.ω₁‖ : ℂ)^2) ∧
      ∀ (g : SL2Mod8) (w : List SL2Zi.Gen),
        cmTotal L u g w = 32 * (W4g g (SL2Zi.wordMat w) : ℂ) :=
  _root_.Paper20.cm_foundation

theorem AuditSig.Paper20.cm_g2_ne_sig (L : PeriodPair) (h3 : L.g₃ = 0) : L.g₂ ≠ 0 :=
  _root_.Paper20.cm_g2_ne L h3

theorem AuditSig.Paper20.cm_generate_sig (z : GInt) : cmScalar z (cmPoint 1) = cmPoint (idx8 z) :=
  _root_.Paper20.cm_generate z

theorem AuditSig.Paper20.cm_germ_sig (A B : ℂ → ℂ) (ha : AnalyticAt ℂ A 0) (hb : AnalyticAt ℂ B 0)
    (h0 : A 0 = 1) (h1 : B 0 = 1)
    (hA : ∀ᶠ z in 𝓝[≠] (0:ℂ), (z * deriv A z - 2*A z)^2 = 4*A z^3 - 64*z^4*A z)
    (hB : ∀ᶠ z in 𝓝[≠] (0:ℂ), (z * deriv B z - 2*B z)^2 = 4*B z^3 - 64*z^4*B z) :
    A =ᶠ[𝓝 (0:ℂ)] B :=
  _root_.Paper20.cm_germ A B ha hb h0 h1 hA hB

theorem AuditSig.Paper20.cm_germ_general_sig (k : ℂ) (A B : ℂ → ℂ) (ha : AnalyticAt ℂ A 0) (hb : AnalyticAt ℂ B 0)
    (h0 : A 0 = 1) (h1 : B 0 = 1)
    (hA : ∀ᶠ z in 𝓝[≠] (0:ℂ), (z * deriv A z - 2*A z)^2 = 4*A z^3 + k*z^4*A z)
    (hB : ∀ᶠ z in 𝓝[≠] (0:ℂ), (z * deriv B z - 2*B z)^2 = 4*B z^3 + k*z^4*B z) :
    A =ᶠ[𝓝 (0:ℂ)] B :=
  _root_.Paper20.cm_germ_general k A B ha hb h0 h1 hA hB

theorem AuditSig.Paper20.cm_injective_sig : Function.Injective cmPoint :=
  _root_.Paper20.cm_injective

theorem AuditSig.Paper20.cm_interpolation_sig :
    (∑ j, cmResidue j) = 0 ∧
    (∑ j, cmResidue j * cmX (cmPoint (cmRoot j))) = 1 ∧
    (∑ j, cmResidue j * (cmX (cmPoint (cmRoot j)))^2) = -I :=
  _root_.Paper20.cm_interpolation

theorem AuditSig.Paper20.cm_kernel_sig (P : Option (ℂ × ℂ)) :
    (cmCurve P ∧ cmPlus (cmPlus P P) (cmI (cmPlus P P)) = none) ↔
      ∃! a : Fin 8, cmPoint a = P :=
  _root_.Paper20.cm_kernel P

theorem AuditSig.Paper20.cm_lattice_i_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    I*z ∈ L.lattice ↔ z ∈ L.lattice :=
  _root_.Paper20.cm_lattice_i L hs z

theorem AuditSig.Paper20.cm_lift_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (u : ℂ) (hu : cmParam L u = cmPoint 1) (q : GInt) :
    cmParam L (cmEmbed q*u) = cmPoint (idx8 q) :=
  _root_.Paper20.cm_lift L hs h2 h3 u hu q

theorem AuditSig.Paper20.cm_marked_sig :
    ∃ (L : PeriodPair) (u : ℂ), L.ω₂ = I * L.ω₁ ∧ L.g₂ = 4 ∧ L.g₃ = 0 ∧
      cmParam L u = cmPoint 1 :=
  _root_.Paper20.cm_marked

theorem AuditSig.Paper20.cm_neg_sig (a : Fin 8) : cmNeg (cmPoint a) = cmPoint (neg8 a) :=
  _root_.Paper20.cm_neg a

theorem AuditSig.Paper20.cm_on_sig (a : Fin 8) : cmCurve (cmPoint a) :=
  _root_.Paper20.cm_on a

theorem AuditSig.Paper20.cm_param_add_sig (L : PeriodPair) (z : ℂ) (l : L.lattice) :
    cmParam L (z+l) = cmParam L z :=
  _root_.Paper20.cm_param_add L z l

theorem AuditSig.Paper20.cm_param_neg_sig (L : PeriodPair) (z : ℂ) :
    cmParam L (-z) = cmNeg (cmParam L z) :=
  _root_.Paper20.cm_param_neg L z

theorem AuditSig.Paper20.cm_param_some_sig (L : PeriodPair) (z x y : ℂ) :
    cmParam L z = some (x,y) ↔ z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y :=
  _root_.Paper20.cm_param_some L z x y

theorem AuditSig.Paper20.cm_regular_analytic_sig (L : PeriodPair) : AnalyticAt ℂ (cmRegular L) 0 :=
  _root_.Paper20.cm_regular_analytic L

theorem AuditSig.Paper20.cm_regular_eq_sig (L : PeriodPair) (z : ℂ) (hz : z ≠ 0) :
    cmRegular L z = z^2 * ℘[L] z :=
  _root_.Paper20.cm_regular_eq L z hz

theorem AuditSig.Paper20.cm_rep_sig (a : Fin 8) : idx8 (cmRep a) = a :=
  _root_.Paper20.cm_rep a

theorem AuditSig.Paper20.cm_residue_table_sig (j : Fin 3) :
    cmEmbed (facDiv4 j) = 2*cmResidue j/I :=
  _root_.Paper20.cm_residue_table j

theorem AuditSig.Paper20.cm_roots_sig (x : ℂ) :
    x^3-x = 0 ↔ ∃! j : Fin 3, cmPoint (cmRoot j) = some (x,0) :=
  _root_.Paper20.cm_roots x

theorem AuditSig.Paper20.cm_rotate_sig (a : Fin 8) : cmI (cmPoint a) = cmPoint (mul8 4 a) :=
  _root_.Paper20.cm_rotate a

theorem AuditSig.Paper20.cm_rows_sig (f : Fin 3 → Fin 8 → Fin 8 → ℂ) :
    (st11.map fun t => (t.2.2.2:ℂ) * f t.1 t.2.1 t.2.2.1).sum =
    ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      -((cmWeight a:ℂ) * cmWeight b) *
        f j (add8 (cmShift a) (neg8 (cmRoot j))) (add8 (cmRoot j) (cmShift b)) :=
  _root_.Paper20.cm_rows f

theorem AuditSig.Paper20.cm_rows_cancel_sig (f g : Fin 3 → Fin 8 → ℂ) :
    (st11.map fun t => (t.2.2.2:ℂ) * (f t.1 t.2.1 + g t.1 t.2.2.1)).sum = 0 :=
  _root_.Paper20.cm_rows_cancel f g

theorem AuditSig.Paper20.cm_scalar_sig (z : GInt) (a : Fin 8) :
    cmScalar z (cmPoint a) = cmPoint (mul8 (idx8 z) a) :=
  _root_.Paper20.cm_scalar z a

theorem AuditSig.Paper20.cm_square_sig :
    ∃ L : PeriodPair, L.ω₂ = I * L.ω₁ ∧ L.g₂ = 4 ∧ L.g₃ = 0 :=
  _root_.Paper20.cm_square

theorem AuditSig.Paper20.cm_states_sig :
    st11 = (List.finRange 3).flatMap fun j =>
      (List.finRange 3).flatMap fun a =>
        (List.finRange 3).map fun b =>
          (j, add8 (cmShift a) (neg8 (cmRoot j)), add8 (cmRoot j) (cmShift b),
            -(cmWeight a * cmWeight b)) :=
  _root_.Paper20.cm_states

theorem AuditSig.Paper20.cm_states_support_sig :
    st11.length = 27 ∧ (st11.map fun t => (t.1,t.2.1,t.2.2.1)).Nodup ∧
      ∀ t ∈ st11, t.2.2.2 ≠ 0 :=
  _root_.Paper20.cm_states_support

theorem AuditSig.Paper20.cm_step_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (s : SL2Zi.Gen)
    (j : Fin 3) (a b : GInt) :
    cmEmbed (stepVal s j (idx8 a,idx8 b)) =
      8*cmR L u j/I * cmStep L s (cmEmbed a*u) (cmEmbed b*u) :=
  _root_.Paper20.cm_step L u h s j a b

theorem AuditSig.Paper20.cm_symbol_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (w : List SL2Zi.Gen)
    (ha : IsPrimary (SL2Zi.wordMat w).a) (hc : IsPrimary (SL2Zi.wordMat w).c) :
    cmTotal L u SL2Mod8.one w / 128 = (KPlusMat (SL2Zi.wordMat w) : ℂ) :=
  _root_.Paper20.cm_symbol L u h w ha hc

theorem AuditSig.Paper20.cm_three_lifts_sig (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (u : ℂ) (hu : cmParam L u = cmPoint 1) (hi : ℘[L] ((1+I)*u) = 1)
    (hn : (1+I)*u ∉ L.lattice) :
    cmParam L (2*u) = cmPoint 2 ∧ cmParam L ((1+I)*u) = cmPoint 5 ∧
      2*((1+I)*u) ∈ L.lattice :=
  _root_.Paper20.cm_three_lifts L h2 h3 u hu hi hn

theorem AuditSig.Paper20.cm_times_sig (n : ℤ) (a : Fin 8) :
    cmTimes n (cmPoint a) = cmPoint (mul8 (idx8 (n,0)) a) :=
  _root_.Paper20.cm_times n a

theorem AuditSig.Paper20.cm_total_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (g : SL2Mod8) (w : List SL2Zi.Gen) :
    cmTotal L u g w = cmEmbed (W128g g (SL2Zi.wordMat w)) :=
  _root_.Paper20.cm_total L u h g w

theorem AuditSig.Paper20.cm_total_integral_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (g : SL2Mod8) (w : List SL2Zi.Gen) :
    cmTotal L u g w = 32 * (W4g g (SL2Zi.wordMat w) : ℂ) :=
  _root_.Paper20.cm_total_integral L u h g w

theorem AuditSig.Paper20.cm_word_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (w : List SL2Zi.Gen)
    (j : Fin 3) (a b : GInt) :
    cmEmbed (evalScalar w j (idx8 a,idx8 b)) =
      8*cmR L u j/I * cmWord L w (cmEmbed a*u) (cmEmbed b*u) :=
  _root_.Paper20.cm_word L u h w j a b

theorem AuditSig.Paper20.cm_word_independent_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (L' : PeriodPair) (u' : ℂ) (h' : cmMarked L' u') (g : SL2Mod8)
    (w w' : List SL2Zi.Gen) (hw : SL2Zi.wordMat w = SL2Zi.wordMat w') :
    cmTotal L u g w = cmTotal L' u' g w' :=
  _root_.Paper20.cm_word_independent L u h L' u' h' g w w' hw

theorem AuditSig.Paper20.cm_wp_deriv_sig (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z :=
  _root_.Paper20.cm_wp_deriv L z hz

theorem AuditSig.Paper20.cm_wp_double_sig (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (z : ℂ) (hz : z ∉ L.lattice) (hz2 : 2*z ∉ L.lattice) :
    (℘'[L] z)^2 * ℘[L] (2*z) = (℘[L] z ^ 2 + 1)^2 :=
  _root_.Paper20.cm_wp_double L h2 h3 z hz hz2

theorem AuditSig.Paper20.cm_wp_gaussian_sig (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (z : ℂ) (hz : z ∉ L.lattice) (hz2 : (1+I)*z ∉ L.lattice) :
    (2*I) * ℘[L] z * ℘[L] ((1+I)*z) = ℘[L] z ^ 2 - 1 :=
  _root_.Paper20.cm_wp_gaussian L h2 h3 z hz hz2

theorem AuditSig.Paper20.cm_wp_half_sig (L : PeriodPair) (z : ℂ) (hz : 2*z ∈ L.lattice) :
    ℘'[L] z = 0 :=
  _root_.Paper20.cm_wp_half L z hz

theorem AuditSig.Paper20.cm_wp_i_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    ℘[L] (I*z) = -(℘[L] z) :=
  _root_.Paper20.cm_wp_i L hs z

theorem AuditSig.Paper20.cm_wp_lift_sig (L : PeriodPair) (x y : ℂ) (he : y^2 = 4*x^3-L.g₂*x-L.g₃) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y :=
  _root_.Paper20.cm_wp_lift L x y he

theorem AuditSig.Paper20.cm_wp_surjective_sig (L : PeriodPair) (x : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x :=
  _root_.Paper20.cm_wp_surjective L x

theorem AuditSig.Paper20.cm_wp_table_sig (a : Fin 8) :
    cmEmbed (wp4Tab a) = 4*cmX (cmPoint a) :=
  _root_.Paper20.cm_wp_table a

theorem AuditSig.Paper20.cm_wp_tangent_sig (L : PeriodPair) (hg₂ : L.g₂ = 4) (hg₃ : L.g₃ = 0)
    (hd : ∀ z : ℂ, z ∉ L.lattice → 2*z ∉ L.lattice →
      (℘'[L] z)^2 * ℘[L] (2*z) = (℘[L] z ^ 2 + 1)^2)
    (F : ℂ → ℂ) (hodd : ∀ z, F (-z) = -F z)
    (hdF : ∀ z : ℂ, z ∉ L.lattice → HasDerivAt F (-℘[L] z) z)
    (z : ℂ) (hz : z ∉ L.lattice) (hz2 : 2*z ∉ L.lattice) :
    F (2*z) - 2*F z = (3*(℘[L] z)^2-1)/(℘'[L] z) :=
  _root_.Paper20.cm_wp_tangent L hg₂ hg₃ hd F hodd hdF z hz hz2

theorem AuditSig.Paper20.cm_z_table_sig (a : Fin 8) :
    cmEmbed (z2Tab a) = 2*cmZ (cmPoint a) :=
  _root_.Paper20.cm_z_table a

theorem AuditSig.Paper20.cm_zeta_dup_sig (D : Set ℂ) (X Y F : ℂ → ℂ)
    (hopen : IsOpen D) (hcount : Dᶜ.Countable) (hneg : ∀ z ∈ D, -z ∈ D)
    (hX : ∀ z ∈ D, X (-z) = X z) (hY : ∀ z ∈ D, Y (-z) = -Y z)
    (hF : ∀ z, F (-z) = -F z)
    (hX' : ∀ z ∈ D, HasDerivAt X (Y z) z)
    (hY' : ∀ z ∈ D, DifferentiableAt ℂ Y z)
    (hne : ∀ z ∈ D, Y z ≠ 0)
    (he : ∀ z ∈ D, (Y z)^2 = 4*(X z)^3-4*X z)
    (hF' : ∀ z ∈ D, HasDerivAt F (-X z) z)
    (hF2 : ∀ z ∈ D, HasDerivAt F (-X (2*z)) (2*z))
    (hd : ∀ z ∈ D, X (2*z) = ((3*(X z)^2-1)/(Y z))^2-2*X z)
    (z : ℂ) (hz : z ∈ D) : F (2*z)-2*F z = (3*(X z)^2-1)/(Y z) :=
  _root_.Paper20.cm_zeta_dup D X Y F hopen hcount hneg hX hY hF hX' hY' hne he hF' hF2 hd z hz

theorem AuditSig.Paper20.cm_zeta_i_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    cmZeta L (I*z) = -I*cmZeta L z :=
  _root_.Paper20.cm_zeta_i L hs z

theorem AuditSig.Paper20.cm_zeta_value_sig (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (z : ℂ) (a : Fin 8) (ha : cmParam L z = cmPoint a) :
    cmZStar L z = cmZ (cmPoint a) :=
  _root_.Paper20.cm_zeta_value L h2 h3 z a ha

-- Division points and the shifted cocycle on square tori

theorem AuditSig.Paper20.cm_chord_zeta_sig (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hy : y ∉ L.lattice) (hxy : x+y ∉ L.lattice) :
    2*(cmZeta L (x+y) - (cmZeta L x + cmZeta L y))*(℘[L] x - ℘[L] y) =
      ℘'[L] x - ℘'[L] y :=
  _root_.Paper20.cm_chord_zeta L x y hx hy hxy

theorem AuditSig.Paper20.cm_cost_add_sig (L : PeriodPair) (q r x y : ℂ) :
    cmCost L (q+r) x y = cmCost L q x y + cmCost L r x y :=
  _root_.Paper20.cm_cost_add L q r x y

theorem AuditSig.Paper20.cm_cost_even_sig (L : PeriodPair) (q x y : ℂ) :
    cmCost L q (-x) y = cmCost L q x y :=
  _root_.Paper20.cm_cost_even L q x y

theorem AuditSig.Paper20.cm_cost_even_right_sig (L : PeriodPair) (q x y : ℂ) :
    cmCost L q x (-y) = cmCost L q x y :=
  _root_.Paper20.cm_cost_even_right L q x y

theorem AuditSig.Paper20.cm_cost_neg_sig (L : PeriodPair) (q x y : ℂ) :
    cmCost L (-q) x y = -cmCost L q x y :=
  _root_.Paper20.cm_cost_neg L q x y

theorem AuditSig.Paper20.cm_d_disk_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (c : GInt) (hc : IsPrimary c) :
    sSup {v : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      v = ‖cmD L u (cmEmbed M.a) (cmEmbed c) / (4*I*cmEmbed c)‖} = diskMax c :=
  _root_.Paper20.cm_d_disk L u h c hc

theorem AuditSig.Paper20.cm_d_maximum_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (c : GInt) (hc : IsPrimary c) (hN : 5 ≤ gnorm c) :
    IsGreatest {v : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      v = ‖cmD L u (cmEmbed M.a) (cmEmbed c) / (4*I*cmEmbed c)‖} (MVal c : ℝ) :=
  _root_.Paper20.cm_d_maximum L u h c hc hN

theorem AuditSig.Paper20.cm_d_reciprocity_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    cmD L u (cmEmbed M.a) (cmEmbed M.c) / cmEmbed M.c +
    cmD L u (cmEmbed M.c) (cmEmbed M.a) / cmEmbed M.a = 0 :=
  _root_.Paper20.cm_d_reciprocity L u h M ha hc

theorem AuditSig.Paper20.cm_d_regular_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (a c : GInt) (hc : IsPrimary c)
    (hb : ∃ b d : GInt, gsub (gmul a d) (gmul b c) = (1,0))
    (p : ℂ) (hp : p ∈ cmKer L (cmEmbed c)) (hn : p ∉ L.lattice) (k : Fin 3) :
    let regular (z : ℂ) := z ∉ L.lattice ∧ ℘[L] z ≠ ℘[L] u ∧ ℘'[L] z ≠ 0 ∧ cmLog L u z ≠ 0
    regular (p + cmU u k) ∧ regular (cmEmbed a * (p + cmU u k)) :=
  _root_.Paper20.cm_d_regular L u h a c hc hb p hp hn k

theorem AuditSig.Paper20.cm_d_reps_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (s : Finset ℂ) (hs : cmFiber L (cmEmbed M.c) 0 s) :
    let R (z : ℂ) := cmLog L u (cmEmbed M.a*z) / cmLog L u z
    (∑ p ∈ s.filter (fun p => p ∉ L.lattice), (R p - (R (p+u) + R (p-u))/2)) /
      (4*I*cmEmbed M.c) = (KPlusMat M : ℂ) :=
  _root_.Paper20.cm_d_reps L u h M ha hc s hs

theorem AuditSig.Paper20.cm_d_symbol_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    cmD L u (cmEmbed M.a) (cmEmbed M.c) / (4*I*cmEmbed M.c) = (KPlusMat M : ℂ) :=
  _root_.Paper20.cm_d_symbol L u h M ha hc

theorem AuditSig.Paper20.cm_delta_period_sig (L : PeriodPair) (x y : ℂ) (h : x-y ∈ L.lattice) :
    cmDelta L x = cmDelta L y :=
  _root_.Paper20.cm_delta_period L x y h

theorem AuditSig.Paper20.cm_det_sig (M : SL2Zi) :
    cmEmbed M.a * cmEmbed M.d - cmEmbed M.b * cmEmbed M.c = 1 :=
  _root_.Paper20.cm_det M

theorem AuditSig.Paper20.cm_double_cross_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a c x y : ℂ) (ha : cmGood L a) (hc : cmGood L c) :
    (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L a,
      cmZStar L (x/c+p) * cmZStar L (y/a+q)) = a*c*(cmZStar L x * cmZStar L y) :=
  _root_.Paper20.cm_double_cross L hs a c x y ha hc

theorem AuditSig.Paper20.cm_double_prod_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a c x y : ℂ) (ha : cmGood L a) (hc : cmGood L c) :
    (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L a,
      cmZStar L (x/c+p) * cmZStar L (x/c+p+(y/a+q))) = a*c*cmProd L a c x y :=
  _root_.Paper20.cm_double_prod L hs a c x y ha hc

theorem AuditSig.Paper20.cm_double_sum_sig (L : PeriodPair) (a b c d x y : ℂ) (hdet : a*d-b*c=1)
    (ha : cmGood L a) (hc : cmGood L c) (hac : cmGood L (a*c))
    (hb : cmEnd L b) (hd : cmEnd L d)
    (g : ℂ → ℂ) (hg : ∀ t s, t-s ∈ L.lattice → g t = g s) :
    (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L a, g (x/c+p+(y/a+q))) =
      ∑ r ∈ cmKer L (a*c), g ((a*x+c*y)/(a*c)+r) :=
  _root_.Paper20.cm_double_sum L a b c d x y hdet ha hc hac hb hd g hg

theorem AuditSig.Paper20.cm_end_embed_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁) (a : GInt) :
    cmEnd L (cmEmbed a) :=
  _root_.Paper20.cm_end_embed L hs a

theorem AuditSig.Paper20.cm_end_sub_sig (L : PeriodPair) (c x y : ℂ) (hc : cmEnd L c)
    (h : x-y ∈ L.lattice) : c*x-c*y ∈ L.lattice :=
  _root_.Paper20.cm_end_sub L c x y hc h

theorem AuditSig.Paper20.cm_exceptional_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, cmR L u j * cmWeight k * cmWeight l *
      (if cmU u k + cmU u l ∈ L.lattice then ℘[L] (cmT u j - cmU u k) else 0)) = 0 :=
  _root_.Paper20.cm_exceptional L u h

theorem AuditSig.Paper20.cm_f_i_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁) (z : ℂ) :
    cmFStar L (I*z) = -cmFStar L z :=
  _root_.Paper20.cm_f_i L hs z

theorem AuditSig.Paper20.cm_f_period_sig (L : PeriodPair) (x y : ℂ) (h : x-y ∈ L.lattice) :
    cmFStar L x = cmFStar L y :=
  _root_.Paper20.cm_f_period L x y h

theorem AuditSig.Paper20.cm_frob_all_sig (L : PeriodPair)
    (x y : ℂ) (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) (hxy : x+y ∉ L.lattice) :
    (cmZStar L x + cmZStar L y - cmZStar L (x+y))^2 = ℘[L] x + ℘[L] y + ℘[L] (x+y) :=
  _root_.Paper20.cm_frob_all L x y hx hy hxy

theorem AuditSig.Paper20.cm_frob_corrected_sig (L : PeriodPair) (t s : ℂ) :
    cmZStar L t * cmZStar L (t+s) + cmZStar L s * cmZStar L (s+t) =
      cmZStar L t * cmZStar L s +
      (cmFStar L t + cmDelta L t * ℘[L] s) +
      (cmFStar L s + cmDelta L s * ℘[L] t) +
      (cmFStar L (t+s) + cmDelta L (t+s) * ℘[L] t) :=
  _root_.Paper20.cm_frob_corrected L t s

theorem AuditSig.Paper20.cm_frob_zeta_sig (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hy : y ∉ L.lattice) (hxy : x+y ∉ L.lattice) :
    (cmZeta L x + cmZeta L y - cmZeta L (x+y))^2 = ℘[L] x + ℘[L] y + ℘[L] (x+y) :=
  _root_.Paper20.cm_frob_zeta L x y hx hy hxy

theorem AuditSig.Paper20.cm_good_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁) (a : GInt) (hc : cmEmbed a ≠ 0) :
    cmGood L (cmEmbed a) :=
  _root_.Paper20.cm_good L hs a hc

theorem AuditSig.Paper20.cm_index_sig (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (f : M →ₗ[ℤ] M) (h : Function.Injective f) :
    (LinearMap.det f).natAbs = Nat.card (M ⧸ LinearMap.range f) :=
  _root_.Paper20.cm_index M f h

theorem AuditSig.Paper20.cm_ker_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a : GInt) (hc : cmEmbed a ≠ 0) :
    cmFiber L (cmEmbed a) 0 (cmKer L (cmEmbed a)) ∧
      ((cmKer L (cmEmbed a)).card : ℂ) = cmEmbed a * star (cmEmbed a) :=
  _root_.Paper20.cm_ker L hs a hc

theorem AuditSig.Paper20.cm_ker_crt_sig (L : PeriodPair) (a b c d : ℂ) (hdet : a*d-b*c=1)
    (ha : cmGood L a) (hc : cmGood L c) (hac : cmGood L (a*c))
    (hb : cmEnd L b) (hd : cmEnd L d)
    (g : ℂ → ℂ) (hg : ∀ x y, x-y ∈ L.lattice → g x = g y) :
    ∑ p ∈ cmKer L c, ∑ q ∈ cmKer L a, g (p+q) = ∑ r ∈ cmKer L (a*c), g r :=
  _root_.Paper20.cm_ker_crt L a b c d hdet ha hc hac hb hd g hg

theorem AuditSig.Paper20.cm_ker_eq_sig (L : PeriodPair) (c : ℂ) (h : cmGood L c)
    (p q : ℂ) (hp : p ∈ cmKer L c) (hq : q ∈ cmKer L c) (he : p-q ∈ L.lattice) :
    p = q :=
  _root_.Paper20.cm_ker_eq L c h p q hp hq he

theorem AuditSig.Paper20.cm_ker_map_sig (L : PeriodPair) (c : ℂ) (hc : cmGood L c)
    (f : ℂ → ℂ) (hf : ∀ p ∈ cmKer L c, c*f p ∈ L.lattice)
    (hi : ∀ p q, f p-f q ∈ L.lattice → p-q ∈ L.lattice)
    (g : ℂ → ℂ) (hg : ∀ x y, x-y ∈ L.lattice → g x = g y) :
    ∑ p ∈ cmKer L c, g (f p) = ∑ p ∈ cmKer L c, g p :=
  _root_.Paper20.cm_ker_map L c hc f hf hi g hg

theorem AuditSig.Paper20.cm_ker_mem_sig (L : PeriodPair) (c : ℂ) (h : cmGood L c)
    (p : ℂ) (hp : p ∈ cmKer L c) : c*p ∈ L.lattice :=
  _root_.Paper20.cm_ker_mem L c h p hp

theorem AuditSig.Paper20.cm_ker_shift_sig (L : PeriodPair) (c : ℂ) (hc : cmGood L c)
    (x y : ℂ) (hxy : c*(x-y) ∈ L.lattice)
    (f : ℂ → ℂ) (hf : ∀ a b, a-b ∈ L.lattice → f a = f b) :
    ∑ p ∈ cmKer L c, f (x+p) = ∑ p ∈ cmKer L c, f (y+p) :=
  _root_.Paper20.cm_ker_shift L c hc x y hxy f hf

theorem AuditSig.Paper20.cm_kernel_exists_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a : GInt) (hc : cmEmbed a ≠ 0) :
    ∃ s : Finset ℂ, cmFiber L (cmEmbed a) 0 s ∧
      (s.card : ℂ) = cmEmbed a * star (cmEmbed a) :=
  _root_.Paper20.cm_kernel_exists L hs a hc

theorem AuditSig.Paper20.cm_log_ne_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (z : ℂ) (hne : ∀ a : GInt, z - cmEmbed a*u ∉ L.lattice) :
    z ∉ L.lattice ∧ ℘[L] z ≠ ℘[L] u ∧ ℘'[L] z ≠ 0 ∧ cmLog L u z ≠ 0 :=
  _root_.Paper20.cm_log_ne L u h z hne

theorem AuditSig.Paper20.cm_partial_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (z : ℂ) (hne : ∀ a : GInt, z - cmEmbed a*u ∉ L.lattice) :
    (∑ j : Fin 3, cmR L u j * cmZStar L (z - cmEmbed (cmRep (cmRoot j))*u)) =
      (cmLog L u z)⁻¹ ∧
    (∑ k : Fin 3, (cmWeight k : ℂ) * cmZStar L (z + cmEmbed (cmRep (cmShift k))*u)) =
      -2 * cmLog L u z :=
  _root_.Paper20.cm_partial L u h z hne

theorem AuditSig.Paper20.cm_partial_zero_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (k : Fin 3) :
    (∑ j : Fin 3, cmR L u j * cmZStar L
      (cmEmbed (cmRep (cmShift k))*u - cmEmbed (cmRep (cmRoot j))*u)) = 0 :=
  _root_.Paper20.cm_partial_zero L u h k

theorem AuditSig.Paper20.cm_phi_boundary_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a b c d x y : ℂ) (_ha : cmEnd L a) (hb : cmEnd L b) (_hc : cmEnd L c) (hd : cmEnd L d)
    (ga : a ≠ 0 → cmGood L a) (gc : c ≠ 0 → cmGood L c)
    (det : a*d-b*c=1) (hz : a = 0 ∨ c = 0) :
    cmPhi L (-c) (-d) a b x y =
      cmZStar L x * cmZStar L y + cmPhi L a b c d y (-x) :=
  _root_.Paper20.cm_phi_boundary L hs a b c d x y _ha hb _hc hd ga gc det hz

theorem AuditSig.Paper20.cm_phi_cocycle_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (M N : SL2Zi) (x y : ℂ) :
    cmPhiMat L (M*N) x y = cmPhiMat L M x y +
      cmPhiMat L N (cmEmbed M.a*x+cmEmbed M.c*y) (cmEmbed M.b*x+cmEmbed M.d*y) :=
  _root_.Paper20.cm_phi_cocycle L hs M N x y

theorem AuditSig.Paper20.cm_phi_period_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (M : SL2Zi) (x y x' y' : ℂ) (hx : x-x' ∈ L.lattice) (hy : y-y' ∈ L.lattice) :
    cmPhiMat L M x y = cmPhiMat L M x' y' :=
  _root_.Paper20.cm_phi_period L hs M x y x' y' hx hy

theorem AuditSig.Paper20.cm_phi_shear_sig (L : PeriodPair) (a b c d x y q : ℂ) (hq : cmEnd L q)
    (gc : c ≠ 0 → cmGood L c) (det : a*d-b*c=1) :
    cmPhi L (a+q*c) (b+q*d) c d x y = -cmCost L q x y + cmPhi L a b c d x (q*x+y) :=
  _root_.Paper20.cm_phi_shear L a b c d x y q hq gc det

theorem AuditSig.Paper20.cm_phi_swap_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a b c d x y : ℂ) (hdet : a*d-b*c=1)
    (ha : cmGood L a) (hc : cmGood L c) (hac : cmGood L (a*c))
    (hb : cmEnd L b) (hd : cmEnd L d) :
    cmPhi L a b c d x y + cmPhi L c (-d) a (-b) y x = cmZStar L x * cmZStar L y :=
  _root_.Paper20.cm_phi_swap L hs a b c d x y hdet ha hc hac hb hd

theorem AuditSig.Paper20.cm_phi_word_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (w : List SL2Zi.Gen) (x y : ℂ) :
    cmPhiMat L (SL2Zi.wordMat w) x y = cmWord L w x y :=
  _root_.Paper20.cm_phi_word L hs w x y

theorem AuditSig.Paper20.cm_primary_fix_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (a : GInt) (ha : IsPrimary a) (q : GInt) :
    cmEmbed a * (cmEmbed q*u) - cmEmbed q*u ∈ L.lattice :=
  _root_.Paper20.cm_primary_fix L u h a ha q

theorem AuditSig.Paper20.cm_primary_ne_sig (a : GInt) (ha : IsPrimary a) : cmEmbed a ≠ 0 :=
  _root_.Paper20.cm_primary_ne a ha

theorem AuditSig.Paper20.cm_reciprocity_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a b c d x y : ℂ) (hdet : a*d-b*c=1)
    (ha : cmGood L a) (hc : cmGood L c) (hac : cmGood L (a*c))
    (hb : cmEnd L b) (hd : cmEnd L d) :
    cmProd L a c x y + cmProd L c a y x =
      cmZStar L x * cmZStar L y + cmCost L (a/c) x y + cmCost L (c/a) y x +
        cmCost L (1/(a*c)) (a*x+c*y) (b*x+d*y) :=
  _root_.Paper20.cm_reciprocity L hs a b c d x y hdet ha hc hac hb hd

theorem AuditSig.Paper20.cm_start_ne_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (j k : Fin 3) :
    cmU u k - cmT u j ∉ L.lattice :=
  _root_.Paper20.cm_start_ne L u h j k

theorem AuditSig.Paper20.cm_terminal_sig (L : PeriodPair) (a b c d x y t s : ℂ) (hdet : a*d-b*c=1)
    (ha : cmEnd L a) (hb : cmEnd L b) (hd : cmEnd L d)
    (ht : c*t-x ∈ L.lattice) (hu : a*s-y ∈ L.lattice) :
    cmDelta L (t+s) * ℘[L] t = cmDelta L (t+s) * ℘[L] (b*x+d*y) :=
  _root_.Paper20.cm_terminal L a b c d x y t s hdet ha hb hd ht hu

theorem AuditSig.Paper20.cm_trace_delta_sig (L : PeriodPair) (c : ℂ) (hc : cmGood L c) (z : ℂ) :
    ∑ p ∈ cmKer L c, cmDelta L (z+p) = cmDelta L (c*z) :=
  _root_.Paper20.cm_trace_delta L c hc z

theorem AuditSig.Paper20.cm_trace_f_all_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁) (c : ℂ) (hc : cmGood L c) (z : ℂ) :
    (∑ p ∈ cmKer L c, cmFStar L (z+p)) = c / star c * cmFStar L (c*z) :=
  _root_.Paper20.cm_trace_f_all L hs c hc z

theorem AuditSig.Paper20.cm_trace_reps_sig (L : PeriodPair) (c x : ℂ) (s t : Finset ℂ)
    (hs : cmFiber L c x s) (ht : cmFiber L c x t)
    (f : ℂ → ℂ) (hf : ∀ p q, p-q ∈ L.lattice → f p = f q) :
    ∑ p ∈ s, f p = ∑ q ∈ t, f q :=
  _root_.Paper20.cm_trace_reps L c x s t hs ht f hf

theorem AuditSig.Paper20.cm_trace_x_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (c : ℂ) (hc : cmGood L c) (z : ℂ) :
    ∑ p ∈ cmKer L c, ℘[L] (z+p) = c^2*℘[L] (c*z) :=
  _root_.Paper20.cm_trace_x L hs c hc z

theorem AuditSig.Paper20.cm_trace_z_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (c : ℂ) (hc : cmGood L c) (z : ℂ) :
    ∑ p ∈ cmKer L c, cmZStar L (z+p) = c*cmZStar L (c*z) :=
  _root_.Paper20.cm_trace_z L hs c hc z

theorem AuditSig.Paper20.cm_translated_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    cmTranslated L u (cmEmbed M.a) (cmEmbed M.b) (cmEmbed M.c) (cmEmbed M.d) =
      32 * cmD L u (cmEmbed M.a) (cmEmbed M.c) / (I * cmEmbed M.c) :=
  _root_.Paper20.cm_translated L u h M ha hc

theorem AuditSig.Paper20.cm_weighted_sig (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (a c : GInt) (hc : IsPrimary c)
    (hb : ∃ b d : GInt, gsub (gmul a d) (gmul b c) = (1,0)) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, cmR L u j * cmWeight k * cmWeight l *
      ∑ p ∈ cmKer L (cmEmbed c), cmZStar L (p + cmU u k - cmT u j) *
        cmZStar L (cmEmbed a * (p + cmU u k) + cmU u l)) =
      -4 * cmD L u (cmEmbed a) (cmEmbed c) :=
  _root_.Paper20.cm_weighted L u h a c hc hb

theorem AuditSig.Paper20.cm_word_translated_sig (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (u : ℂ) (w : List SL2Zi.Gen) :
    let M := SL2Zi.wordMat w
    cmTotal L u SL2Mod8.one w =
      cmTranslated L u (cmEmbed M.a) (cmEmbed M.b) (cmEmbed M.c) (cmEmbed M.d) :=
  _root_.Paper20.cm_word_translated L hs u w

theorem AuditSig.Paper20.cm_wp_fiber_all_sig (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hy : y ∉ L.lattice) :
    ℘[L] x = ℘[L] y ↔ x-y ∈ L.lattice ∨ x+y ∈ L.lattice :=
  _root_.Paper20.cm_wp_fiber_all L x y hx hy

theorem AuditSig.Paper20.cm_x_dist_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (c : ℂ) (hc : c ≠ 0)
    (hm : cmEnd L c) (s : Finset ℂ) (hf : cmFiber L c 0 s) (hn : (s.card : ℂ) = c * star c) (z : ℂ) :
    (∑ p ∈ s, ℘[L] (z+p)) = c^2 * ℘[L] (c*z) :=
  _root_.Paper20.cm_x_dist L hs c hc hm s hf hn z

theorem AuditSig.Paper20.cm_x_period_sig (L : PeriodPair) (x y : ℂ) (h : x-y ∈ L.lattice) :
    ℘[L] x = ℘[L] y :=
  _root_.Paper20.cm_x_period L x y h

theorem AuditSig.Paper20.cm_z_add_all_sig (L : PeriodPair)
    (x y : ℂ) (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) (hne : ℘[L] x ≠ ℘[L] y) :
    cmZStar L (x+y) = cmZStar L x + cmZStar L y +
      (℘'[L] x - ℘'[L] y)/(2*(℘[L] x - ℘[L] y)) :=
  _root_.Paper20.cm_z_add_all L x y hx hy hne

theorem AuditSig.Paper20.cm_z_dist_sig (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (c : ℂ) (hc : c ≠ 0)
    (hm : cmEnd L c) (s : Finset ℂ) (hf : cmFiber L c 0 s) (hn : (s.card : ℂ) = c * star c) (z : ℂ) :
    (∑ p ∈ s, cmZStar L (z+p)) = c * cmZStar L (c*z) :=
  _root_.Paper20.cm_z_dist L hs c hc hm s hf hn z

theorem AuditSig.Paper20.cm_zeta_regular_sig (L : PeriodPair) :
    HasDerivAt (fun z : ℂ => cmZeta L z - 1/z) 0 0 :=
  _root_.Paper20.cm_zeta_regular L

theorem AuditSig.Paper20.cm_zstar_neg_sig (L : PeriodPair) (x : ℂ) :
    cmZStar L (-x) = -cmZStar L x :=
  _root_.Paper20.cm_zstar_neg L x

theorem AuditSig.Paper20.cm_zstar_period_sig (L : PeriodPair) (x y : ℂ) (h : x-y ∈ L.lattice) :
    cmZStar L x = cmZStar L y :=
  _root_.Paper20.cm_zstar_period L x y h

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
  `Paper20.egcdG._unsafe_rec,
  `Paper20.AngularLine._sizeOf_1,
  `Paper20.AngularLine._sizeOf_inst,
  `Paper20.AngularLine.mk._flat_ctor,
  `Paper20.AngularProfile._sizeOf_1,
  `Paper20.AngularProfile._sizeOf_inst,
  `Paper20.AngularProfile.mk._flat_ctor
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
  `Paper20.splitting_bound_norm5._proof_1_7,
  `Paper20.F4N_base_attained._simp_1_1,
  `Paper20.F4N_base_attained._simp_1_2,
  `Paper20.gridValue._proof_1,
  `Paper20.sharp_exhaustion._proof_1_1,
  `Paper20.sharp_exhaustion._proof_1_2,
  `Paper20.sharp_exhaustion._proof_1_6,
  `Paper20.sharp_exhaustion._simp_1_3,
  `Paper20.sharp_exhaustion._simp_1_4,
  `Paper20.sharp_exhaustion._simp_1_5,
  `Paper20.sharp_filter._proof_1_1,
  `Paper20.sharp_filter._proof_1_2,
  `Paper20.sharp_filter._proof_1_3,
  `Paper20.sharp_filter._proof_1_4,
  `Paper20.sharp_filter._proof_1_5,
  `Paper20.sharp_four_attained._proof_1_1,
  `Paper20.sharp_four_attained._proof_1_2,
  `Paper20.sharp_four_attained._proof_1_3,
  `Paper20.sharp_four_attained._proof_1_4,
  `Paper20.sharp_four_attained._proof_1_5,
  `Paper20.sharp_four_suffices._proof_1_1,
  `Paper20.sharp_four_suffices._proof_1_2,
  `Paper20.sharp_grid._proof_1_1,
  `Paper20.sharp_grid._proof_1_5,
  `Paper20.sharp_grid._proof_1_6,
  `Paper20.sharp_grid._proof_1_7,
  `Paper20.sharp_grid._simp_1_2,
  `Paper20.sharp_grid._simp_1_3,
  `Paper20.sharp_grid._simp_1_4,
  `Paper20.sharp_maximum._proof_1_1,
  `Paper20.sharp_maximum._proof_1_2,
  `Paper20.sharp_maximum._proof_1_3,
  `Paper20.sharp_middle._proof_1_1,
  `Paper20.sharp_record._proof_1_1,
  `Paper20.sharp_record._proof_1_2,
  `Paper20.sharp_record._proof_1_3,
  `Paper20.sharp_record._proof_1_4,
  `Paper20.sharp_record._proof_1_5,
  `Paper20.sharp_record._proof_1_6,
  `Paper20.sharp_regimes._proof_1_1,
  `Paper20.sharp_regimes._proof_1_2,
  `Paper20.sharp_regimes._proof_1_3,
  `Paper20.sharp_regimes._proof_1_4,
  `Paper20.sharp_regimes._proof_1_5,
  `Paper20.sharp_regimes._proof_1_6,
  `Paper20.sharp_regimes._proof_1_7,
  `Paper20.sharp_small._proof_1_1,
  `Paper20.sharp_small._proof_1_2,
  `Paper20.sharp_small._proof_1_3,
  `Paper20.sharp_small._proof_1_4,
  `Paper20.sharp_small._proof_1_5,
  `Paper20.sharp_sporadic_iff._proof_1_1,
  `Paper20.sharp_sporadic_iff._proof_1_2,
  `Paper20.sharp_strict_gap._proof_1_1,
  `Paper20.sharp_strict_gap._proof_1_2,
  `Paper20.sharp_tail._proof_1_1,
  `Paper20.sharp_tail._proof_1_2,
  `Paper20.sharp_tail._proof_1_3,
  `Paper20.sharp_tail._proof_1_4,
  `Paper20.sharp_tail._proof_1_5,
  `Paper20.sharp_witnesses._proof_1_4,
  `Paper20.sharp_witnesses._proof_1_5,
  `Paper20.sharp_witnesses._simp_1_2,
  `Paper20.sharp_witnesses._simp_1_3,
  `Paper20.dir_aligned_attained._simp_1_1,
  `Paper20.dir_attained._proof_1_1,
  `Paper20.dir_base_attained._proof_1_1,
  `Paper20.dir_base_attained._proof_1_2,
  `Paper20.dir_base_attained._proof_1_3,
  `Paper20.dir_base_attained._proof_1_4,
  `Paper20.dir_base_attained._proof_1_5,
  `Paper20.dir_base_attained._proof_1_6,
  `Paper20.dir_base_attained._proof_1_7,
  `Paper20.dir_base_attained._proof_1_8,
  `Paper20.dir_cover._proof_1_1,
  `Paper20.dir_cover._proof_1_10,
  `Paper20.dir_cover._proof_1_11,
  `Paper20.dir_cover._proof_1_12,
  `Paper20.dir_cover._proof_1_2,
  `Paper20.dir_cover._proof_1_3,
  `Paper20.dir_cover._proof_1_4,
  `Paper20.dir_cover._simp_1_14,
  `Paper20.dir_cover._simp_1_6,
  `Paper20.dir_cover._simp_1_7,
  `Paper20.dir_cover._simp_1_9,
  `Paper20.dir_disk_sound._proof_1_1,
  `Paper20.dir_disk_sound._simp_1_2,
  `Paper20.dir_disk_sound._simp_1_3,
  `Paper20.dir_disk_sound._simp_1_4,
  `Paper20.dir_disk_sound._simp_1_5,
  `Paper20.dir_eight._proof_1_1,
  `Paper20.dir_eight._proof_1_2,
  `Paper20.dir_eight._proof_1_3,
  `Paper20.dir_eight._proof_1_4,
  `Paper20.dir_eight._proof_1_5,
  `Paper20.dir_eight._proof_1_6,
  `Paper20.dir_eight._proof_1_7,
  `Paper20.dir_eight._proof_1_8,
  `Paper20.dir_eight._proof_1_9,
  `Paper20.dir_endpoints._proof_1_1,
  `Paper20.dir_endpoints._proof_1_2,
  `Paper20.dir_endpoints._proof_1_3,
  `Paper20.dir_endpoints._proof_1_4,
  `Paper20.dir_exact._proof_1_1,
  `Paper20.dir_exact._proof_1_2,
  `Paper20.dir_filter._proof_1_1,
  `Paper20.dir_filter._proof_1_2,
  `Paper20.dir_filter._proof_1_3,
  `Paper20.dir_filter._proof_1_4,
  `Paper20.dir_filter._proof_1_5,
  `Paper20.dir_filter._proof_1_6,
  `Paper20.dir_five._proof_1_1,
  `Paper20.dir_five._proof_1_3,
  `Paper20.dir_large_strong._proof_1_1,
  `Paper20.dir_limit._simp_1_1,
  `Paper20.dir_limit._simp_1_2,
  `Paper20.dir_limit._simp_1_3,
  `Paper20.dir_lower._proof_1_1,
  `Paper20.dir_lower._proof_1_2,
  `Paper20.dir_lower._proof_1_3,
  `Paper20.dir_lower._proof_1_4,
  `Paper20.dir_lower._proof_1_5,
  `Paper20.dir_multiple_strong._proof_1_1,
  `Paper20.dir_multiple_strong._proof_1_2,
  `Paper20.dir_multiple_strong._proof_1_3,
  `Paper20.dir_multiple_strong._proof_1_4,
  `Paper20.dir_peak_lift._proof_1_1,
  `Paper20.dir_peak_outside._proof_1_1,
  `Paper20.dir_radial._proof_1_1,
  `Paper20.dir_radial_family._proof_1_1,
  `Paper20.dir_radial_family._proof_1_2,
  `Paper20.dir_radial_family._proof_1_4,
  `Paper20.dir_radial_family._proof_1_5,
  `Paper20.dir_radial_family._proof_1_3,
  `Paper20.dir_small._proof_1_1,
  `Paper20.dir_small._proof_1_2,
  `Paper20.dir_small._proof_1_3,
  `Paper20.dir_small._proof_1_4,
  `Paper20.dir_small._proof_1_5,
  `Paper20.scaled_split._proof_1_1,
  `Paper20.scaled_split._proof_1_2,
  `Paper20.scaled_split._proof_1_3,
  `Paper20.axisSlope._proof_1,
  `Paper20.axisSlope._proof_2,
  `Paper20.axisSlope._proof_3,
  `Paper20.axisSlope._proof_4,
  `Paper20.axisSlope._proof_5,
  `Paper20.axisSlope._proof_6,
  `Paper20.axisSlope._proof_7,
  `Paper20.axisSlope._proof_8,
  `Paper20.product_axis_cap._proof_1_1,
  `Paper20.product_axis_cap._proof_1_2,
  `Paper20.product_axis_cap._proof_1_3,
  `Paper20.product_axis_cap._proof_1_4,
  `Paper20.product_axis_cap._proof_1_5,
  `Paper20.product_axis_cap._proof_1_6,
  `Paper20.product_bound._proof_1_1,
  `Paper20.product_cut._simp_1_1,
  `Paper20.product_edge._proof_1_1,
  `Paper20.product_edge._proof_1_2,
  `Paper20.product_edge._proof_1_3,
  `Paper20.product_edge._proof_1_4,
  `Paper20.product_real_cap._proof_1_1,
  `Paper20.product_real_cap._proof_1_2,
  `Paper20.product_witness._proof_1_1,
  `Paper20.angularMask._proof_1,
  `Paper20.angularMass._proof_1,
  `Paper20.angularProfileIndex._proof_1,
  `Paper20.angularSupport_le._simp_1_2,
  `Paper20.angularSupport_le._simp_1_3,
  `Paper20.angularSupport_le._simp_1_4,
  `Paper20.angularVector._proof_1,
  `Paper20.angular_cut._proof_1_1,
  `Paper20.angular_error._proof_1_1,
  `Paper20.angular_error._proof_1_2,
  `Paper20.angular_error._proof_1_3,
  `Paper20.angular_error._proof_1_4,
  `Paper20.angular_error._proof_1_5,
  `Paper20.angular_error._simp_1_6,
  `Paper20.angular_error._simp_1_7,
  `Paper20.angular_five._proof_1_1,
  `Paper20.angular_fold_dot._simp_1_1,
  `Paper20.angular_fold_dot._simp_1_2,
  `Paper20.angular_fold_dot._simp_1_3,
  `Paper20.angular_mask_bit._proof_1_1,
  `Paper20.angular_pair_bound._proof_1_1,
  `Paper20.angular_pair_bound._proof_1_2,
  `Paper20.angular_pair_bound._proof_1_3,
  `Paper20.angular_profile_knots._proof_1_1,
  `Paper20.angular_profile_mass._proof_1_1,
  `Paper20.angular_profile_weight._proof_1_1,
  `Paper20.angular_transfer._proof_1_1,
  `Paper20.complete_five._proof_1_1,
  `Paper20.complete_five._proof_1_2,
  `Paper20.complete_five._proof_1_3,
  `Paper20.diskArea._proof_1,
  `Paper20.diskCDF._proof_1,
  `Paper20.diskLimit._proof_1,
  `Paper20.diskLimit._proof_2,
  `Paper20.diskLimit._proof_3,
  `Paper20.diskLimit._proof_4,
  `Paper20.diskLimit._proof_5,
  `Paper20.diskLimit._proof_6,
  `Paper20.diskMix._proof_1,
  `Paper20.diskMix._proof_2,
  `Paper20.diskMix._proof_3,
  `Paper20.diskMix._proof_4,
  `Paper20.diskPQ._proof_1,
  `Paper20.diskPQ._proof_2,
  `Paper20.diskPQ._proof_3,
  `Paper20.diskPQ._proof_4,
  `Paper20.diskPQ._proof_5,
  `Paper20.diskValue._proof_1,
  `Paper20.disk_base._proof_1_1,
  `Paper20.disk_base._proof_1_2,
  `Paper20.disk_conj_le._proof_1_1,
  `Paper20.disk_direct._proof_1_1,
  `Paper20.disk_direct._proof_1_2,
  `Paper20.disk_direct._proof_1_3,
  `Paper20.disk_fold_count._proof_1_4,
  `Paper20.disk_fold_count._proof_1_5,
  `Paper20.disk_fold_count._simp_1_1,
  `Paper20.disk_fold_count._simp_1_2,
  `Paper20.disk_fold_count._simp_1_3,
  `Paper20.disk_index_inl_iff._simp_1_1,
  `Paper20.disk_model_count._simp_1_2,
  `Paper20.disk_model_count._simp_1_3,
  `Paper20.disk_model_count._simp_1_4,
  `Paper20.disk_model_count._simp_1_5,
  `Paper20.disk_model_count._simp_1_6,
  `Paper20.disk_model_count._simp_1_7,
  `Paper20.disk_model_count._simp_1_8,
  `Paper20.disk_open_frequency._simp_1_1,
  `Paper20.disk_open_frequency._simp_1_2,
  `Paper20.disk_open_frequency._simp_1_3,
  `Paper20.disk_open_frequency._simp_1_4,
  `Paper20.disk_open_frequency._simp_1_5,
  `Paper20.disk_open_frequency._simp_1_6,
  `Paper20.disk_open_frequency._simp_1_7,
  `Paper20.disk_pointwise._proof_1_1,
  `Paper20.disk_pointwise._proof_1_2,
  `Paper20.disk_probability._simp_1_1,
  `Paper20.disk_profile_frequency._simp_1_1,
  `Paper20.disk_profile_frequency._simp_1_2,
  `Paper20.disk_profile_frequency._simp_1_3,
  `Paper20.disk_profile_frequency._simp_1_4,
  `Paper20.disk_profile_frequency._simp_1_5,
  `Paper20.disk_profile_frequency._simp_1_6,
  `Paper20.disk_profile_frequency._simp_1_7,
  `Paper20.disk_signed_frequency._simp_1_1,
  `Paper20.disk_signed_frequency._simp_1_2,
  `Paper20.disk_signed_frequency._simp_1_3,
  `Paper20.disk_signed_frequency._simp_1_4,
  `Paper20.disk_signed_frequency._simp_1_5,
  `Paper20.disk_signed_frequency._simp_1_6,
  `Paper20.disk_signed_frequency._simp_1_7,
  `Paper20.disk_signed_frequency._simp_1_8,
  `Paper20.disk_signed_frequency._simp_1_9,
  `Paper20.disk_small_split._proof_1_1,
  `Paper20.disk_small_split._proof_1_2,
  `Paper20.disk_value_eq._simp_1_1,
  `Paper20.instDecidableEqAngularLine.decEq._proof_1,
  `Paper20.instDecidableEqAngularLine.decEq._proof_2,
  `Paper20.instDecidableEqAngularLine.decEq._proof_3,
  `Paper20.instDecidableEqAngularLine.decEq._proof_4,
  `Paper20.multiple_product_dvd._simp_1_1,
  `Paper20.exact_batch6._proof_1,
  `Paper20.exact_disk_sound._proof_1_2,
  `Paper20.exact_disk_sound._simp_1_1,
  `Paper20.gridLong_eq._proof_1_1,
  `Paper20.gridValue_eq._proof_1_1,
  `Paper20.gridValue_eq_8191._proof_1_1,
  `Paper20.listMax._proof_1,
  `Paper20.list_affine._proof_1_1,
  `Paper20.list_affine._proof_1_2,
  `Paper20.list_affine._proof_1_3,
  `Paper20.list_coarse._proof_1_1,
  `Paper20.list_coarse._proof_1_2,
  `Paper20.list_conj_le._proof_1_3,
  `Paper20.list_conj_le._proof_1_4,
  `Paper20.list_cover._simp_2,
  `Paper20.list_cover._simp_4,
  `Paper20.list_five._proof_1_1,
  `Paper20.list_floor._proof_1_1,
  `Paper20.list_floor._proof_1_2,
  `Paper20.list_floor._proof_1_3,
  `Paper20.list_large._proof_1_1,
  `Paper20.list_lift_iff._proof_1_1,
  `Paper20.list_lift_iff._proof_1_2,
  `Paper20.list_price_bound._proof_1_1,
  `Paper20.list_price_bound._proof_1_10,
  `Paper20.list_price_bound._proof_1_11,
  `Paper20.list_price_bound._proof_1_12,
  `Paper20.list_price_bound._proof_1_13,
  `Paper20.list_price_bound._proof_1_14,
  `Paper20.list_price_bound._proof_1_2,
  `Paper20.list_price_bound._proof_1_3,
  `Paper20.list_price_bound._proof_1_4,
  `Paper20.list_price_bound._proof_1_5,
  `Paper20.list_price_bound._proof_1_6,
  `Paper20.list_price_bound._proof_1_7,
  `Paper20.list_price_bound._proof_1_8,
  `Paper20.list_price_bound._proof_1_9,
  `Paper20.list_reduce._proof_1_1,
  `Paper20.list_reduce._proof_1_2,
  `Paper20.list_reduce._proof_1_3,
  `Paper20.list_reduce._proof_1_4,
  `Paper20.list_representatives._proof_1_1,
  `Paper20.one_attained._proof_1_1,
  `Paper20.one_attained._proof_1_2,
  `Paper20.one_exact._proof_1_1,
  `Paper20.one_exact._proof_1_2,
  `Paper20.one_exact._proof_1_3,
  `Paper20.one_exception_505._proof_1_1,
  `Paper20.one_exception_85._proof_1_1,
  `Paper20.one_finite._proof_1_1,
  `Paper20.one_five._proof_1_1,
  `Paper20.one_five._proof_1_2,
  `Paper20.one_five._proof_1_3,
  `Paper20.one_height._proof_1_1,
  `Paper20.one_height._proof_1_10,
  `Paper20.one_height._proof_1_11,
  `Paper20.one_height._proof_1_2,
  `Paper20.one_height._proof_1_3,
  `Paper20.one_height._proof_1_4,
  `Paper20.one_height._proof_1_5,
  `Paper20.one_height._proof_1_6,
  `Paper20.one_height._proof_1_7,
  `Paper20.one_height._proof_1_8,
  `Paper20.one_height._proof_1_9,
  `Paper20.one_large._proof_1_1,
  `Paper20.one_large._proof_1_10,
  `Paper20.one_large._proof_1_11,
  `Paper20.one_large._proof_1_12,
  `Paper20.one_large._proof_1_13,
  `Paper20.one_large._proof_1_14,
  `Paper20.one_large._proof_1_15,
  `Paper20.one_large._proof_1_2,
  `Paper20.one_large._proof_1_3,
  `Paper20.one_large._proof_1_4,
  `Paper20.one_large._proof_1_5,
  `Paper20.one_large._proof_1_6,
  `Paper20.one_large._proof_1_7,
  `Paper20.one_large._proof_1_8,
  `Paper20.one_large._proof_1_9,
  `Paper20.one_lower._proof_1_1,
  `Paper20.one_lower._proof_1_2,
  `Paper20.one_lower._proof_1_3,
  `Paper20.one_medium._proof_1_1,
  `Paper20.one_medium._proof_1_2,
  `Paper20.one_medium._proof_1_3,
  `Paper20.one_medium._proof_1_4,
  `Paper20.one_medium._proof_1_5,
  `Paper20.one_medium._proof_1_6,
  `Paper20.one_rows._proof_1_1,
  `Paper20.one_rows._proof_1_2,
  `Paper20.one_rows._proof_1_3,
  `Paper20.one_rows._proof_1_4,
  `Paper20.one_rows._proof_1_5,
  `Paper20.one_second_lift._proof_1_2,
  `Paper20.one_second_lift._proof_1_3,
  `Paper20.one_target_limit._proof_1_5,
  `Paper20.one_target_limit._proof_1_6,
  `Paper20.one_target_limit._simp_1_2,
  `Paper20.one_target_limit._simp_1_3,
  `Paper20.one_target_limit._simp_1_4,
  `Paper20.cmCorrection._proof_1,
  `Paper20.cmCorrection._proof_2,
  `Paper20.cmCurve._proof_1,
  `Paper20.cmMarked._proof_1,
  `Paper20.cmMarked._proof_2,
  `Paper20.cmPlus._proof_1,
  `Paper20.cmPlus._proof_2,
  `Paper20.cmR._proof_1,
  `Paper20.cmRoot._proof_1,
  `Paper20.cmStep._proof_1,
  `Paper20.cmTotal._proof_1,
  `Paper20.cmWeight._proof_1,
  `Paper20.cmZ._proof_1,
  `Paper20.cmZ._proof_2,
  `Paper20.cm_add._simp_1_12,
  `Paper20.cm_ann._proof_1_10,
  `Paper20.cm_ann._proof_1_9,
  `Paper20.cm_f_table._simp_1_7,
  `Paper20.cm_injective._simp_1_9,
  `Paper20.cm_interpolation._simp_1_5,
  `Paper20.cm_marked._simp_1_1,
  `Paper20.cm_neg._simp_1_11,
  `Paper20.cm_on._simp_1_11,
  `Paper20.cm_residue_table._simp_1_6,
  `Paper20.cm_rotate._simp_1_11,
  `Paper20.cm_rows._simp_1_1,
  `Paper20.cm_states._proof_1_1,
  `Paper20.cm_states_support._proof_1_1,
  `Paper20.cm_three_lifts._simp_1_1,
  `Paper20.cm_times._proof_1_1,
  `Paper20.cm_wp_table._simp_1_4,
  `Paper20.cm_z_table._simp_1_4,
  `Paper20.cmD._proof_1,
  `Paper20.cmFStar._proof_1,
  `Paper20.cmLog._proof_1,
  `Paper20.cmTranslated._proof_1,
  `Paper20.cm_double_cross._simp_1_1,
  `Paper20.cm_double_cross._simp_1_2,
  `Paper20.cm_double_prod._simp_1_1,
  `Paper20.cm_double_prod._simp_1_2,
  `Paper20.cm_double_sum._simp_1_1,
  `Paper20.cm_double_sum._simp_1_2,
  `Paper20.cm_double_sum._simp_1_3,
  `Paper20.cm_double_sum._simp_1_4,
  `Paper20.cm_double_sum._simp_1_5,
  `Paper20.cm_double_sum._simp_1_6,
  `Paper20.cm_double_sum._simp_1_7,
  `Paper20.cm_ker_shift._simp_1_1,
  `Paper20.cm_partial_zero._simp_1_1,
  `Paper20.cm_primary_ne._simp_1_1,
  `Paper20.cm_trace_f_all._simp_1_1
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
  if expectedTheorems.length != 483 then
    throwError "AUDIT FAILURE: expected 483 explicit theorem statements, got {expectedTheorems.length}"
  if expectedPublicDefs.eraseDups.length != expectedPublicDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedPublicDefs"
  if expectedPublicDefs.length != 160 then
    throwError "AUDIT FAILURE: expected 160 public definitions, got {expectedPublicDefs.length}"
  if expectedCompilerAuxDefs.eraseDups.length != expectedCompilerAuxDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedCompilerAuxDefs"
  if expectedCompilerAuxDefs.length != 56 then
    throwError "AUDIT FAILURE: expected 56 compiler auxiliary definitions, got {expectedCompilerAuxDefs.length}"
  if expectedCompilerAuxThms.eraseDups.length != expectedCompilerAuxThms.length then
    throwError "AUDIT FAILURE: duplicate names in expectedCompilerAuxThms"
  if expectedCompilerAuxThms.length != 145 then
    throwError "AUDIT FAILURE: expected 145 compiler auxiliary theorems, got {expectedCompilerAuxThms.length}"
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
  --   * exact LHS = `dname x₁ … xₖ` (155 direct pins) OR complete 4-field `.a/.b/.c/.d`
  --     projection coverage of `dname x₁ … xₖ` (5 structure-valued pins),
  --   * transitive absence of `dname` from the RHS across audit-local aliases and `Paper20` defs
  --     (all 159 non-recursive defs),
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
  -- Verify exact internal declaration inventories (11 non-private internal defs, 785 internal thms)
  if expectedInternalDefs.eraseDups.length != expectedInternalDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedInternalDefs"
  if expectedInternalDefs.length != 11 then
    throwError "AUDIT FAILURE: expected 11 internal definitions, got {expectedInternalDefs.length}"
  for idn in expectedInternalDefs do
    unless (env.find? idn).any (fun c => c matches .defnInfo _) do
      throwError "AUDIT FAILURE: expected internal def {idn} is missing"
  if expectedInternalThms.eraseDups.length != expectedInternalThms.length then
    throwError "AUDIT FAILURE: duplicate names in expectedInternalThms"
  if expectedInternalThms.length != 785 then
    throwError "AUDIT FAILURE: expected 785 internal theorems, got {expectedInternalThms.length}"
  for itn in expectedInternalThms do
    unless (env.find? itn).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: expected internal theorem {itn} is missing"
  -- Complete bijective inventory & axiom traversal across ALL declarations originating in Paper20 modules:
  --   * EVERY private declaration must have canonical compiler-generated private name
  --     `n == mkPrivateNameCore modName (privateToUserName n)` (rejects fabricated `_root_._private.*`),
  --   * EVERY non-private declaration must match an exact name and declaration kind in the
  --     enumerated inventories (zero prefix heuristics; 1660 exact non-private + 2499 canonical private = 4159).
  let expectedStructProjs : List Name := [
    `Paper20.AngularLine.a,
    `Paper20.AngularLine.b,
    `Paper20.AngularLine.den,
    `Paper20.AngularProfile.first,
    `Paper20.AngularProfile.middle,
    `Paper20.AngularProfile.left,
    `Paper20.AngularProfile.right,
    `Paper20.SL2Mod8.a, `Paper20.SL2Mod8.b, `Paper20.SL2Mod8.c, `Paper20.SL2Mod8.d
  ]
  -- The elliptic-function definitions and their analytic proofs now live
  -- upstream so Paper 03 can import them without a dependency cycle. Keep
  -- auditing every declaration in the shared modules, including private ones.
  let sharedModules : Array Name := #[
    `Paper3.CMZetaSeries, `Paper3.CMCompletion, `Paper3.CMGerm, `Paper3.CMDuplication,
    `Paper3.CMSurjective, `Paper3.CMAdditionAnalytic, `Paper3.CMIndex,
    `Paper3.CMFiber, `Paper3.CMAddition]
  for modName in sharedModules do
    unless env.header.moduleNames.contains modName do
      throwError "AUDIT FAILURE: missing shared proof module {modName}"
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
    if modName.getRoot == `Paper20 || sharedModules.contains modName then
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
          if n != `Paper20.SL2Mod8 && n != `Paper20.AngularLine &&
              n != `Paper20.AngularProfile then
            unexpectedPublicDecls := n :: unexpectedPublicDecls
        | .ctorInfo _ =>
          if n != `Paper20.SL2Mod8.mk && n != `Paper20.AngularLine.mk &&
              n != `Paper20.AngularProfile.mk then
            unexpectedPublicDecls := n :: unexpectedPublicDecls
        | .recInfo _ =>
          if n != `Paper20.SL2Mod8.rec && n != `Paper20.AngularLine.rec &&
              n != `Paper20.AngularProfile.rec then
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
  if privateDecls != 2499 then
    throwError "AUDIT FAILURE: expected 2499 canonical private declarations in Paper20, got {privateDecls}"
  if nonPrivateDecls != 1660 then
    throwError "AUDIT FAILURE: expected 1660 exact non-private declarations in Paper20, got {nonPrivateDecls}"
  if totalThms != 1413 then
    throwError "AUDIT FAILURE: expected 1413 namespace theorems in Paper20, got {totalThms} (totalDecls={totalDecls})"
  if totalDecls != 4159 then
    throwError "AUDIT FAILURE: expected 4159 imported Paper20 declarations, got {totalDecls}"
  IO.println s!"AUDIT INVENTORY OK: {checked}/{expectedTheorems.length} mechanically-linked named theorems, {pinned}/{expectedPublicDefs.length} mechanically-linked pinned public definitions, {expectedCompilerAuxDefs.length}/{expectedCompilerAuxDefs.length} compiler-aux defs, {expectedCompilerAuxThms.length}/{expectedCompilerAuxThms.length} compiler-aux thms ({totalThms} namespace theorems, {totalDecls} imported Paper20 declarations; axioms subset of [propext, Classical.choice, Quot.sound])."
