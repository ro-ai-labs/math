/* Native C++ Shoup NTL BKZ/LLL Kannan-Embedding HNP solver for P1 calibration (40b & 256b).
 * Strict blinding: solver receives ONLY (n, m, a[], b[], W, beta, prune); never secret k.
 */
#include <NTL/ZZ.h>
#include <NTL/mat_ZZ.h>
#include <NTL/LLL.h>
#include <NTL/RR.h>
#include <sstream>
#include <string>
#include <cstring>
#include <cmath>

using namespace NTL;

static ZZ parse_zz(const char *s) {
    ZZ v;
    std::istringstream iss(s);
    iss >> v;
    return v;
}

static std::string zz_to_str(const ZZ &v) {
    std::ostringstream oss;
    oss << v;
    return oss.str();
}

extern "C" {

/* Solves a_i * k + e_i == b_i (mod n), |e_i| <= W using NTL LLL_RR / BKZ_QP / BKZ_RR.
 * beta == 0 -> LLL_QP (or LLL_RR if use_rr != 0).
 * beta >= 2 -> G_BKZ_QP (or BKZ_RR if use_rr != 0).
 * Writes first candidate k (decimal string) to out_k (or "NONE") and returns shortest nonzero ratio log2(||b_0|| / (n*W)).
 */
double solve_hnp_ntl_c(
    const char *n_str,
    int m,
    const char **a_strs,
    const char **b_strs,
    const char *W_str,
    int beta,
    int prune,
    int use_rr,
    char *out_k,
    int out_k_len
) {
    ZZ n = parse_zz(n_str);
    ZZ W = parse_zz(W_str);
    ZZ n2 = n * n;
    ZZ nW = n * W;

    int dim = m + 2;
    mat_ZZ B;
    B.SetDims(dim, dim);
    for (int i = 0; i < m; ++i) {
        B[i][i] = n2;
        ZZ ai = parse_zz(a_strs[i]);
        ZZ bi = parse_zz(b_strs[i]);
        B[m][i] = n * ai;
        B[m + 1][i] = (-n * bi) % n2;
        if (B[m + 1][i] < 0) B[m + 1][i] += n2;
    }
    B[m][m] = W;
    B[m + 1][m + 1] = nW;

    if (use_rr) {
        RR::SetPrecision(250);
        if (beta <= 2) {
            LLL_RR(B, 0.99);
        } else {
            LLL_RR(B, 0.99);
            BKZ_RR(B, 0.99, beta, prune);
        }
    } else {
        if (beta <= 2) {
            G_LLL_QP(B, 0.99);
        } else {
            G_LLL_QP(B, 0.99);
            G_BKZ_QP(B, 0.99, beta, prune);
        }
    }

    std::string found = "NONE";
    double best_log_ratio = 1e9;
    RR nW_rr = to_RR(nW);
    for (int r = 0; r < dim; ++r) {
        ZZ sq = to_ZZ(0);
        for (int c = 0; c < dim; ++c) sq += B[r][c] * B[r][c];
        if (sq > 0) {
            RR nr = SqrRoot(to_RR(sq));
            double lr = to_double(log(nr / nW_rr) / log(to_RR(2)));
            if (lr < best_log_ratio) best_log_ratio = lr;
        }
        ZZ last = B[r][m + 1];
        if (last == nW || last == -nW) {
            ZZ sgn = (last > 0) ? to_ZZ(1) : to_ZZ(-1);
            ZZ km = sgn * B[r][m];
            if ((km % W) == 0) {
                ZZ kcand = (km / W) % n;
                if (kcand < 0) kcand += n;
                if (found == "NONE") found = zz_to_str(kcand);
            }
        }
    }

    std::strncpy(out_k, found.c_str(), (size_t)out_k_len - 1);
    out_k[out_k_len - 1] = '\0';
    return best_log_ratio;
}

} /* extern "C" */
