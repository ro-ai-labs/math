"""ecdlp_barriers: Classical ECDLP Barrier Closures & p-Adic Elliptic-Unit Cross-Trace Suite.

Strictly for synthetic toy curves and mathematical scope audits of secp256k1-class
prime-field elliptic curves (E_7: y^2 = x^3 + 7 and class-number-1 CM curves).
"""
from __future__ import annotations

__version__ = "3.0.1"

from .arithmetic import (
    HEEGNER_LIST,
    canonical_lift_point,
    ec_add_proj_mod_M,
    ec_mul_proj_mod_M,
    eisenstein_mul,
    eisenstein_norm,
    find_e7_curves,
    find_pi_for_e7,
)
from .barriers import (
    verify_algebraic_closure_identities,
    verify_mellin_thermalization,
    verify_secp256k1_invariants,
    verify_two_isogeny_su2_collapse,
)
from .bianchi_knots import (
    BR_A,
    BR_B,
    BR_C,
    BR_M3,
    FIG8_X,
    FIG8_Y,
    WL_P,
    WL_R,
    WL_U,
    WL_V,
    WL_X,
    WL_Y,
    borromean_rings_linking_numbers,
    certify_cusp_boundary_ranks,
    certify_figure_eight_schreier_theorem,
    certify_gaussian_schreier_theorems,
    eval_k_neg4_cocycle,
    eval_k_plus_cocycle,
    eval_w_scz_gaussian_128,
    factor_sl2_zi_with_divisions,
    figure_eight_linking_number,
    whitehead_link_linking_numbers,
)
from .blueprint_closures import (
    verify_all_three_blueprint_objects,
    verify_object_i_closures,
    verify_object_ii_closures,
    verify_object_iii_closures,
)
from .cross_trace import (
    fft_all_mk,
    run_mk_spectrum_census,
    verify_all_heegner_cross_traces,
)
from .reciprocity import (
    eisenstein_divmod_nearest,
    eisenstein_gcd,
    eval_j_neg3_euclidean,
    eval_j_plus_euclidean,
    j2_closed_form_eisenstein,
    run_e7_reciprocity_census,
    solve_eisenstein_rational_ratio_2d,
    verify_modular_rigidity_i3,
)

__all__ = [
    "__version__",
    "HEEGNER_LIST",
    "canonical_lift_point",
    "ec_add_proj_mod_M",
    "ec_mul_proj_mod_M",
    "eisenstein_mul",
    "eisenstein_norm",
    "find_e7_curves",
    "find_pi_for_e7",
    "fft_all_mk",
    "run_mk_spectrum_census",
    "verify_all_heegner_cross_traces",
    "verify_all_three_blueprint_objects",
    "verify_algebraic_closure_identities",
    "verify_mellin_thermalization",
    "verify_object_i_closures",
    "verify_object_ii_closures",
    "verify_object_iii_closures",
    "verify_secp256k1_invariants",
    "verify_two_isogeny_su2_collapse",
    "eisenstein_divmod_nearest",
    "eisenstein_gcd",
    "eval_j_neg3_euclidean",
    "eval_j_plus_euclidean",
    "j2_closed_form_eisenstein",
    "run_e7_reciprocity_census",
    "solve_eisenstein_rational_ratio_2d",
    "verify_modular_rigidity_i3",
    "BR_A",
    "BR_B",
    "BR_C",
    "BR_M3",
    "FIG8_X",
    "FIG8_Y",
    "WL_P",
    "WL_R",
    "WL_U",
    "WL_V",
    "WL_X",
    "WL_Y",
    "borromean_rings_linking_numbers",
    "certify_cusp_boundary_ranks",
    "certify_figure_eight_schreier_theorem",
    "certify_gaussian_schreier_theorems",
    "eval_k_neg4_cocycle",
    "eval_k_plus_cocycle",
    "eval_w_scz_gaussian_128",
    "factor_sl2_zi_with_divisions",
    "figure_eight_linking_number",
    "whitehead_link_linking_numbers",
]
