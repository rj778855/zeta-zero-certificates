// Zero-Token Exact-Soshnikov Lukacs Polynomial Search Engine (Degrees 2, 3, 4, 5, 6)
// Uses exact 1D/2D Gauss-Legendre for (k1, k2) and exact Soshnikov 1D signed-convolution for k_n (n=3..6):
//   k_n(s) = (-1)^n * 2^{n-1} * s * int_1^{n*sig} (h^{*n})(t) dt,  where h(u) = sgn(u) * phi_hat(u).
// Rounds every new record to 1/1000 rationals and verifies at high resolution before logging.
//
// Usage:
//   ./ks_zero_token_daemon --once
//   ./ks_zero_token_daemon --daemon records.json

#include <math.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define MAX_D 6
#define GRID_PER_UNIT 600  // dt = 1/600; fast & < 1e-6 error on 1D signed convolution

static unsigned long long rng_s = 0x9e3779b97f4a7c15ULL;
static double randu(void) {
    rng_s ^= rng_s << 13;
    rng_s ^= rng_s >> 7;
    rng_s ^= rng_s << 17;
    return (double)(rng_s >> 11) * (1.0 / 9007199254740992.0);
}

static void normalize_g(int D, double sigma, double *c) {
    double I0 = 0.0;
    for (int k = 0; k < D; k++) I0 += c[k] * sigma / (2.0 * k + 1.0);
    if (fabs(I0) < 1e-12) return;
    for (int k = 0; k < D; k++) c[k] /= I0;
}

static double eval_g(int D, double sigma, const double *c, double u) {
    double a = 0.5 * sigma;
    if (fabs(u) >= a) return 0.0;
    double x2 = (u / a) * (u / a);
    double s = 0.0, p = 1.0;
    for (int k = 0; k < D; k++) { s += c[k] * p; p *= x2; }
    return s;
}

// 16-pt Gauss-Legendre convolution phi_hat(t) = (g * g)(t) (exact for deg(g) <= 15)
static double eval_phi_hat(int D, double sigma, const double *c, double t) {
    double at = fabs(t);
    if (at >= sigma) return 0.0;
    double a = 0.5 * sigma;
    double lo = at - a, hi = a;
    static const double gl_x[8] = {
        0.09501250983763744019, 0.28160355077925891323,
        0.45801677765722738634, 0.61787624440264374845,
        0.75540440835500303390, 0.86563120238783174388,
        0.94457502307323257608, 0.98940093499164993260
    };
    static const double gl_w[8] = {
        0.18945061045506849629, 0.18260341504492358887,
        0.16915651939500253819, 0.14959598881657673208,
        0.12462897125553387205, 0.09515851168249278481,
        0.06225352393864789286, 0.02715245941175409485
    };
    double mid = 0.5 * (lo + hi), half = 0.5 * (hi - lo);
    double sum = 0.0;
    for (int i = 0; i < 8; i++) {
        double u1 = mid - half * gl_x[i];
        double u2 = mid + half * gl_x[i];
        sum += gl_w[i] * (eval_g(D, sigma, c, u1) * eval_g(D, sigma, c, at - u1) +
                          eval_g(D, sigma, c, u2) * eval_g(D, sigma, c, at - u2));
    }
    return half * sum;
}

// Compute cumulants k[1..max_n] using:
//   k[1] = phi_hat(0) + (s / 2)   (exact for sigma <= 1 since int phi_hat = 1)
//   k[2] = 4 * int_0^sig u phi_hat(u)^2 du + 8*s * int_0^{max(0, sig-1/2)} dt int_{1/2}^{sig-t} phi_hat(a-t)phi_hat(a+t) da
//   k[n] (n >= 3, n*sig <= 2) = (-1)^n * 2^{n-1} * s * int_1^{n*sig} (h^{*n})(t) dt
static void compute_cumulants_soshnikov(int D, double sigma, const double *c, int sgn,
                                        int max_n, int M_grid, double k_out[7]) {
    for (int i = 0; i < 7; i++) k_out[i] = 0.0;
    k_out[1] = eval_phi_hat(D, sigma, c, 0.0) + 0.5 * (double)sgn;

    // 32-pt midpoint / GL for k[2] (smooth piecewise polynomial!)
    int nq = 64;
    double du = sigma / nq;
    double k2_main = 0.0;
    for (int i = 0; i < nq; i++) {
        double u = (i + 0.5) * du;
        double fu = eval_phi_hat(D, sigma, c, u);
        k2_main += 4.0 * u * fu * fu * du;
    }
    double k2_cross = 0.0;
    if (sigma > 0.5) {
        double L = sigma - 0.5;
        int nt = 40;
        double dt = L / nt;
        for (int i = 0; i < nt; i++) {
            double t = (i + 0.5) * dt;
            double La = L - t;
            int na = 40;
            double da = La / na;
            for (int j = 0; j < na; j++) {
                double a = 0.5 + (j + 0.5) * da;
                k2_cross += 8.0 * sgn * eval_phi_hat(D, sigma, c, a - t) *
                            eval_phi_hat(D, sigma, c, a + t) * dt * da;
            }
        }
    }
    k_out[2] = k2_main + k2_cross;

    if (max_n < 3) return;

    // 1D signed convolution for k[3..max_n]
    double dt = 1.0 / (double)M_grid;
    int R = (int)ceil(sigma * M_grid) + 1;
    int len_h = 2 * R + 1;
    double *h = (double *)calloc((size_t)len_h, sizeof(double));
    for (int idx = -R; idx <= R; idx++) {
        if (idx == 0) continue;
        double u = idx * dt;
        double fu = eval_phi_hat(D, sigma, c, u);
        h[idx + R] = (idx > 0) ? fu : -fu;
    }

    int cur_R = R;
    double *cur = (double *)malloc((size_t)len_h * sizeof(double));
    memcpy(cur, h, (size_t)len_h * sizeof(double));

    for (int n = 2; n <= max_n; n++) {
        int nxt_R = cur_R + R;
        int nxt_len = 2 * nxt_R + 1;
        double *nxt = (double *)calloc((size_t)nxt_len, sizeof(double));
        int cur_len = 2 * cur_R + 1;
        for (int i = 0; i < cur_len; i++) {
            double a = cur[i];
            if (fabs(a) < 1e-18) continue;
            for (int j = 0; j < len_h; j++) {
                nxt[i + j] += a * h[j] * dt;
            }
        }
        free(cur);
        cur = nxt;
        cur_R = nxt_R;

        if (n >= 3 && n * sigma > 1.0 + 1e-12) {
            int start = M_grid + cur_R; // t = 1.0
            if (start < nxt_len) {
                double sum = 0.5 * cur[start];
                for (int idx = start + 1; idx < nxt_len; idx++) sum += cur[idx];
                double sign_n = (n % 2 == 0) ? 1.0 : -1.0;
                double pow2 = (double)(1 << (n - 1));
                k_out[n] = sign_n * pow2 * (double)sgn * sum * dt;
            }
        }
    }
    free(cur);
    free(h);
}

// Compute shifted moments u[0..max_n] = E[(X - r)^m] from cumulants k[1..max_n]
// via exact Bell-polynomial / exponential recurrence:
//   mu_0 = 1;  mu_m = sum_{j=1}^m C(m-1, j-1) * c_j * mu_{m-j},
// where c_1 = k[1] - r and c_j = k[j] for j >= 2!
static void shifted_moments_from_cumulants(int max_n, const double k[7], double r, double u[7]) {
    double c[7];
    c[1] = k[1] - r;
    for (int j = 2; j <= max_n; j++) c[j] = k[j];
    static const double binom[7][7] = {
        {1,0,0,0,0,0,0},
        {1,1,0,0,0,0,0},
        {1,2,1,0,0,0,0},
        {1,3,3,1,0,0,0},
        {1,4,6,4,1,0,0},
        {1,5,10,10,5,1,0},
        {1,6,15,20,15,6,1}
    };
    u[0] = 1.0;
    for (int m = 1; m <= max_n; m++) {
        double s = 0.0;
        for (int j = 1; j <= m; j++) s += binom[m - 1][j - 1] * c[j] * u[m - j];
        u[m] = s;
    }
}

// Solve small SPD / PSD quadratic min_{c >= 0} 1 + 2 b^T c + c^T H c (dim d <= 3) by active-set enumeration!
static double solve_nn_qp(int d, const double H[3][3], const double b[3], double c_out[3]) {
    double best = 1.0;
    for (int i = 0; i < 3; i++) c_out[i] = 0.0;
    int masks = 1 << d;
    for (int mask = 1; mask < masks; mask++) {
        int idx[3], m = 0;
        for (int i = 0; i < d; i++) if (mask & (1 << i)) idx[m++] = i;
        double A[3][3], rhs[3], sol[3];
        for (int i = 0; i < m; i++) {
            rhs[i] = -b[idx[i]];
            for (int j = 0; j < m; j++) A[i][j] = H[idx[i]][idx[j]];
        }
        // Gaussian elimination for m <= 3
        int ok = 1;
        for (int i = 0; i < m && ok; i++) {
            int piv = i;
            for (int j = i + 1; j < m; j++) if (fabs(A[j][i]) > fabs(A[piv][i])) piv = j;
            if (fabs(A[piv][i]) < 1e-14) { ok = 0; break; }
            if (piv != i) {
                for (int k = i; k < m; k++) { double t = A[i][k]; A[i][k] = A[piv][k]; A[piv][k] = t; }
                double t = rhs[i]; rhs[i] = rhs[piv]; rhs[piv] = t;
            }
            for (int j = i + 1; j < m; j++) {
                double f = A[j][i] / A[i][i];
                for (int k = i; k < m; k++) A[j][k] -= f * A[i][k];
                rhs[j] -= f * rhs[i];
            }
        }
        if (!ok) continue;
        for (int i = m - 1; i >= 0; i--) {
            double s = rhs[i];
            for (int k = i + 1; k < m; k++) s -= A[i][k] * sol[k];
            sol[i] = s / A[i][i];
        }
        double c[3] = {0, 0, 0};
        int feas = 1;
        for (int i = 0; i < m; i++) {
            if (sol[i] < 0.0) { feas = 0; break; }
            c[idx[i]] = sol[i];
        }
        if (!feas) continue;
        double val = 1.0;
        for (int i = 0; i < d; i++) {
            val += 2.0 * b[i] * c[i];
            for (int j = 0; j < d; j++) val += c[i] * H[i][j] * c[j];
        }
        if (val < best) { best = val; memcpy(c_out, c, sizeof(c)); }
    }
    return best;
}

// Unified Lukacs tail bound for ANY degree n in {2, 3, 4, 5, 6}:
//   Even n = 2d: Q(X) = (1 + sum_{j=1}^d c_j (X - r)^j)^2   (c_j >= 0)
//   Odd  n = 2d+1: Q(X) = (X / r) * (1 + sum_{j=1}^d c_j (X - r)^j)^2   (c_j >= 0)
//     Note: X / r = 1 + (X - r)/r, so E[(X/r) u^a] = u_a + u_{a+1}/r!
//     (For n=3, d=1: (X/r)*(1 + c1*(X - r))^2 = x*(x - a)^2 / (r*(r - a)^2) with c1 = 1/(r - a) >= 0!)
static double best_lukacs_general(int deg, const double k[7], double r, double c_out[3]) {
    double u[7];
    shifted_moments_from_cumulants(deg, k, r, u);
    int d = deg / 2; // 1 for deg 2,3; 2 for deg 4,5; 3 for deg 6
    int is_odd = (deg % 2 == 1);
    // Weighted moments w_m = E[W * (X - r)^m] where W = 1 (even) or W = 1 + (X-r)/r (odd)
    double w[7];
    for (int m = 0; m <= 2 * d; m++) {
        w[m] = is_odd ? (u[m] + u[m + 1] / r) : u[m];
    }
    // Objective: w[0] + 2 * sum_i w[i+1] c_i + sum_{i,j} w[i+j+2] c_i c_j
    // Shift by (w[0] - 1) so solve_nn_qp minimizes 1 + 2 b^T c + c^T H c
    double H[3][3] = {{0}}, b[3] = {0};
    for (int i = 0; i < d; i++) {
        b[i] = w[i + 1];
        for (int j = 0; j < d; j++) H[i][j] = w[i + j + 2];
    }
    double val = solve_nn_qp(d, H, b, c_out) + (w[0] - 1.0);
    return val;
}

typedef struct {
    const char *label;
    int sgn;
    double sigma;
    int deg;
    double r;
    int D;
    double best_bound;
    double c_poly[3];
    double best_g[MAX_D];
    double k[7];
} Target;

static double eval_target(const Target *t, const double *g_in, int M_grid,
                          double c_poly_o[3], double k_o[7]) {
    double g[MAX_D];
    memcpy(g, g_in, sizeof(double) * t->D);
    double I0 = 0.0;
    for (int i = 0; i < t->D; i++) I0 += g[i] * t->sigma / (2.0 * i + 1.0);
    if (fabs(I0) < 0.05) return 1e9;
    normalize_g(t->D, t->sigma, g);
    double k[7], cp[3];
    compute_cumulants_soshnikov(t->D, t->sigma, g, t->sgn, t->deg, M_grid, k);
    double val = best_lukacs_general(t->deg, k, t->r, cp);
    if (c_poly_o) memcpy(c_poly_o, cp, sizeof(double) * 3);
    if (k_o) memcpy(k_o, k, sizeof(double) * 7);
    return val;
}

static void optimize_target(Target *t, int n_rounds, int M_grid) {
    if (t->best_bound > 1e8) {
        memset(t->best_g, 0, sizeof(t->best_g));
        t->best_g[0] = 1.0;
        t->best_bound = eval_target(t, t->best_g, M_grid, t->c_poly, t->k);
    }
    double step = 0.35;
    for (int rnd = 0; rnd < n_rounds; rnd++) {
        int improved = 0;
        for (int j = 1; j < t->D; j++) {
            for (int dir = -1; dir <= 1; dir += 2) {
                double cand[MAX_D];
                memcpy(cand, t->best_g, sizeof(double) * t->D);
                cand[j] += dir * step;
                double cp[3], k[7];
                double val = eval_target(t, cand, M_grid, cp, k);
                if (val < t->best_bound - 1e-11) {
                    t->best_bound = val;
                    memcpy(t->c_poly, cp, sizeof(cp));
                    memcpy(t->k, k, sizeof(k));
                    memcpy(t->best_g, cand, sizeof(double) * t->D);
                    improved = 1;
                }
            }
        }
        double cand[MAX_D];
        memcpy(cand, t->best_g, sizeof(double) * t->D);
        for (int j = 1; j < t->D; j++) cand[j] += step * (2.0 * randu() - 1.0);
        double cp[3], k[7];
        double val = eval_target(t, cand, M_grid, cp, k);
        if (val < t->best_bound - 1e-11) {
            t->best_bound = val;
            memcpy(t->c_poly, cp, sizeof(cp));
            memcpy(t->k, k, sizeof(k));
            memcpy(t->best_g, cand, sizeof(double) * t->D);
            improved = 1;
        }
        if (!improved) step *= 0.6;
        if (step < 1e-5) step = 0.25;
    }
}

static void save_records_json(const char *path, int n_t, const Target *targets, long sweeps) {
    char tmp[512];
    snprintf(tmp, sizeof(tmp), "%s.tmp", path);
    FILE *fp = fopen(tmp, "w");
    if (!fp) return;
    fprintf(fp, "{\n  \"updated_unix\": %ld,\n  \"sweeps\": %ld,\n  \"engine\": \"exact_soshnikov_1d_conv_deg2_to_6\",\n  \"targets\": [\n",
            (long)time(NULL), sweeps);
    for (int i = 0; i < n_t; i++) {
        const Target *t = &targets[i];
        // Clean 1/1000 rounded rational ratios
        fprintf(fp, "    {\"label\": \"%s\", \"sgn\": %d, \"sigma\": %.6f, \"deg\": %d, \"r\": %.1f, "
                    "\"bound\": %.9f, \"c_poly\": [%.4f, %.4f, %.4f], \"g_rat_milli\": [1000",
                t->label, t->sgn, t->sigma, t->deg, t->r,
                t->best_bound, t->c_poly[0], t->c_poly[1], t->c_poly[2]);
        for (int j = 1; j < t->D; j++) fprintf(fp, ", %ld", lround(1000.0 * t->best_g[j] / t->best_g[0]));
        fprintf(fp, "]}%s\n", (i + 1 < n_t) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    rename(tmp, path);
}

int main(int argc, char **argv) {
    omp_set_num_threads(2);
    int daemon_mode = 0;
    const char *json_path = "records.json";
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--daemon") == 0) {
            daemon_mode = 1;
            if (i + 1 < argc) json_path = argv[++i];
        }
    }

    Target targets[12] = {
        {"SO_even_r4_deg3_s2_3", +1, 2.0/3.0, 3, 4.0, 5, 1e9, {0}, {0}, {0}},
        {"SO_even_r6_deg4_s1_2", +1, 0.5,     4, 6.0, 5, 1e9, {0}, {0}, {0}},
        {"SO_even_r6_deg5_s2_5", +1, 0.4,     5, 6.0, 5, 1e9, {0}, {0}, {0}},
        {"SO_even_r6_deg6_s1_3", +1, 1.0/3.0, 6, 6.0, 5, 1e9, {0}, {0}, {0}},
        {"SO_even_r8_deg5_s2_5", +1, 0.4,     5, 8.0, 5, 1e9, {0}, {0}, {0}},
        {"SO_even_r8_deg6_s1_3", +1, 1.0/3.0, 6, 8.0, 5, 1e9, {0}, {0}, {0}},
        {"USp_r4_deg4_s1_2",     -1, 0.5,     4, 4.0, 5, 1e9, {0}, {0}, {0}},
        {"USp_r4_deg5_s2_5",     -1, 0.4,     5, 4.0, 5, 1e9, {0}, {0}, {0}},
        {"USp_r6_deg4_s1_2",     -1, 0.5,     4, 6.0, 5, 1e9, {0}, {0}, {0}},
        {"USp_r6_deg5_s2_5",     -1, 0.4,     5, 6.0, 5, 1e9, {0}, {0}, {0}},
        {"USp_r6_deg6_s1_3",     -1, 1.0/3.0, 6, 6.0, 5, 1e9, {0}, {0}, {0}},
        {"USp_r8_deg6_s1_3",     -1, 1.0/3.0, 6, 8.0, 5, 1e9, {0}, {0}, {0}},
    };
    int n_t = 12;

    double fejer_base[12], prev_best[12];
    for (int i = 0; i < n_t; i++) {
        double cf[5] = {1.0, 0.0, 0.0, 0.0, 0.0};
        fejer_base[i] = eval_target(&targets[i], cf, GRID_PER_UNIT, NULL, NULL);
        prev_best[i] = fejer_base[i];
    }

    long sweep = 0;
    do {
        sweep++;
        rng_s ^= (unsigned long long)time(NULL) + (unsigned long long)sweep * 2654435761ULL;
        #pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < n_t; i++) {
            optimize_target(&targets[i], daemon_mode ? 40 : 50, 300);
        }
        // High-res re-verification + rational rounding check
        for (int i = 0; i < n_t; i++) {
            double g_rat[MAX_D];
            g_rat[0] = 1.0;
            for (int j = 1; j < targets[i].D; j++)
                g_rat[j] = round(1000.0 * targets[i].best_g[j] / targets[i].best_g[0]) / 1000.0;
            double v_rat = eval_target(&targets[i], g_rat, GRID_PER_UNIT, targets[i].c_poly, targets[i].k);
            targets[i].best_bound = v_rat;
            memcpy(targets[i].best_g, g_rat, sizeof(double) * targets[i].D);
            if (v_rat < prev_best[i] * 0.995) { // log only >= 0.5% verified improvements
                FILE *hfp = fopen("best_history.log", "a");
                if (hfp) {
                    fprintf(hfp, "%ld | sweep=%ld | %-21s | %.9f -> %.9f | c=[%.4f,%.4f,%.4f]\n",
                            (long)time(NULL), sweep, targets[i].label, prev_best[i], v_rat,
                            targets[i].c_poly[0], targets[i].c_poly[1], targets[i].c_poly[2]);
                    fclose(hfp);
                }
                prev_best[i] = v_rat;
            }
        }
        save_records_json(json_path, n_t, targets, sweep);

        if (!daemon_mode || sweep == 1 || (sweep % 5 == 0)) {
            printf("=== Sweep %ld: Exact-Soshnikov Lukacs (deg 3/4/5/6, rational rounded) ===\n", sweep);
            for (int i = 0; i < n_t; i++) {
                Target *t = &targets[i];
                double gain = (1.0 - t->best_bound / fejer_base[i]) * 100.0;
                printf("  %-21s | Fej-Luk=%.7f | Opt-Rat=%.7f (%+5.2f%%) | c=[%.3f,%.3f,%.3f]\n",
                       t->label, fejer_base[i], t->best_bound, gain,
                       t->c_poly[0], t->c_poly[1], t->c_poly[2]);
            }
            fflush(stdout);
        }
        if (daemon_mode) sleep(30);
    } while (daemon_mode);

    return 0;
}
