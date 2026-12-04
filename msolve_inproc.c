/* Fast in-process wrapper around libmsolve + FLINT for finite-field RUR solving.
 * Eliminates subprocess fork/exec, tempfile I/O, and text parsing overhead.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <flint/nmod.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <msolve/msolve/msolve.h>

/* Solve a finite-field polynomial system over F_p and extract all F_p solutions
 * directly from msolve's nmod_poly_t FGLM parametrization.
 *
 * Returns:
 *   >= 0 : number of F_p solutions written into out_sols (each of length nr_vars)
 *   -1   : no solution / inconsistent / positive-dimensional
 *   -2   : error
 */
int solve_ff_inproc(
    uint32_t field_char,
    int32_t nr_vars,
    int32_t nr_gens,
    const int32_t *lens,
    const int32_t *exps,
    const int32_t *cfs,
    int32_t nr_threads,
    int32_t max_sols,
    int64_t *out_sols
) {
    files_gb *files = (files_gb *)calloc(1, sizeof(files_gb));
    files->out_file = "/dev/null";
    data_gens_ff_t *gens = allocate_data_gens();

    unsigned long nterms = 0;
    for (int32_t i = 0; i < nr_gens; ++i) {
        nterms += (unsigned long)lens[i];
    }
    gens->nvars = nr_vars;
    gens->ngens = nr_gens;
    gens->nterms = nterms;
    gens->field_char = field_char;
    gens->change_var_order = -1;
    gens->linear_form_base_coef = 0;
    gens->rand_linear = 0;

    gens->vnames = (char **)malloc((size_t)nr_vars * sizeof(char *));
    for (int32_t i = 0; i < nr_vars; ++i) {
        gens->vnames[i] = (char *)calloc(16, sizeof(char));
        snprintf(gens->vnames[i], 16, "x%d", i);
    }

    gens->lens = (int32_t *)malloc((size_t)nr_gens * sizeof(int32_t));
    memcpy(gens->lens, lens, (size_t)nr_gens * sizeof(int32_t));

    gens->exps = (int32_t *)malloc(nterms * (size_t)nr_vars * sizeof(int32_t));
    memcpy(gens->exps, exps, nterms * (size_t)nr_vars * sizeof(int32_t));

    gens->cfs = (int32_t *)malloc(nterms * sizeof(int32_t));
    memcpy(gens->cfs, cfs, nterms * sizeof(int32_t));

    param_t *param = NULL;
    mpz_param_t mpz_param;
    mpz_param_init(mpz_param);

    long nb_real_roots = 0;
    interval *real_roots = NULL;
    real_point_t *real_pts = NULL;

    int ret = core_msolve(
        2,              /* la_option */
        0,              /* use_signatures */
        nr_threads,     /* nr_threads */
        0,              /* info_level */
        14,             /* initial_hts (2^14 = 16384; smaller than default 2^17 for fast 6x6!) */
        0,              /* max_pairs (ALL) */
        0,              /* elim_block_len */
        0,              /* update_ht / reset_ht */
        0,              /* generate_pbm */
        1,              /* reduce_gb */
        0,              /* print_gb */
        0,              /* truncate_lifting */
        1,              /* get_param */
        2,              /* genericity_handling */
        0,              /* unstable_staircase */
        0,              /* saturate */
        0,              /* colon */
        0,              /* normal_form */
        0,              /* normal_form_matrix */
        0,              /* is_gb */
        0,              /* lift_matrix */
        64,             /* precision */
        files,
        gens,
        &param,
        &mpz_param,
        &nb_real_roots,
        &real_roots,
        &real_pts
    );

    int n_found = -1;
    if (ret != -1 && param != NULL) {
        nmod_t mod;
        nmod_init(&mod, (mp_limb_t)field_char);

        nmod_poly_factor_t roots;
        nmod_poly_factor_init(roots);
        nmod_poly_roots(roots, param->elim, 0);

        n_found = 0;
        /* Check if a generic linear form was used by msolve */
        int has_linform = (gens->rand_linear != 0 && gens->random_linear_form != NULL);

        for (slong r_idx = 0; r_idx < roots->num && n_found < max_sols; ++r_idx) {
            /* Linear factor is X + c0 => root is -c0 mod p */
            mp_limb_t c0 = nmod_poly_get_coeff_ui(roots->p + r_idx, 0);
            mp_limb_t t_val = nmod_neg(c0, mod);

            mp_limb_t den = nmod_poly_evaluate_nmod(param->denom, t_val);
            if (den == 0) continue;
            mp_limb_t inv_den = nmod_inv(den, mod);

            int64_t *dst = out_sols + (size_t)n_found * (size_t)nr_vars;
            if (!has_linform) {
                for (int32_t v = 0; v < nr_vars - 1; ++v) {
                    mp_limb_t val = nmod_poly_evaluate_nmod(param->coords[v], t_val);
                    dst[v] = (int64_t)nmod_mul(nmod_neg(val, mod), inv_den, mod);
                }
                dst[nr_vars - 1] = (int64_t)t_val;
            } else {
                /* Linear form sum_{v=0}^{nr_vars-1} lf[v]*x_v = t_val */
                mp_limb_t acc = 0;
                for (int32_t v = 0; v < nr_vars - 1; ++v) {
                    mp_limb_t val = nmod_poly_evaluate_nmod(param->coords[v], t_val);
                    mp_limb_t xv = nmod_mul(nmod_neg(val, mod), inv_den, mod);
                    dst[v] = (int64_t)xv;
                    mp_limb_t lf_v = (mp_limb_t)((gens->random_linear_form[v] % (int64_t)field_char + field_char) % field_char);
                    acc = nmod_add(acc, nmod_mul(lf_v, xv, mod), mod);
                }
                mp_limb_t lf_last = (mp_limb_t)((gens->random_linear_form[nr_vars - 1] % (int64_t)field_char + field_char) % field_char);
                if (lf_last == 0) continue;
                mp_limb_t rem = nmod_sub(t_val, acc, mod);
                dst[nr_vars - 1] = (int64_t)nmod_mul(rem, nmod_inv(lf_last, mod), mod);
            }
            if (gens->change_var_order >= 0 && gens->change_var_order < nr_vars - 1) {
                int64_t tmp = dst[gens->change_var_order];
                dst[gens->change_var_order] = dst[nr_vars - 1];
                dst[nr_vars - 1] = tmp;
            }
            n_found++;
        }
        nmod_poly_factor_clear(roots);
    }

    if (param != NULL) {
        nmod_poly_clear(param->elim);
        nmod_poly_clear(param->denom);
        if (param->coords != NULL) {
            for (nvars_t i = 0; i < param->nvars - 1; ++i) {
                nmod_poly_clear(param->coords[i]);
            }
            free(param->coords);
        }
        free(param);
    }
    free_data_gens(gens);
    mpz_param_clear(mpz_param);
    free(files);
    free(real_roots);

    return n_found;
}
