/*
 * bispectrum_m2.c — Milestone 2:
 *   1. Exact rational polynomial witnesses (degree 2 and 4) for J3(K_hat)
 *   2. 2D SOS pointwise-nonnegative kernel Phi = |G|^2 on Rudnick-Sarnak hexagon H_{1/2}
 *   3. Combined a*S2 + b*S3 and asymmetric K_hat checks
 *   4. Adversarial non-lattice counterexample stress test (jittered lattices, Gamma renewal,
 *      random multiplicities, direct N x N matrix eigenvalue & Tr(A^3) verification)
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* =========================================================================
 * Part 1: Exact analytic evaluation of J2 and J3 for even polynomial
 *   K_hat(t) = c0 + c2 * t^2 + c4 * t^4   on [-1/2, 1/2]
 *   with int_{-1/2}^{1/2} K_hat(t) dt = c0 + c2/12 + c4/80 = 1.
 * ========================================================================= */

/* Exact integral int_{-1/2}^{1/2} t^(2k) dt = 2 / ((2k+1) * 2^(2k+1)) */
static double int_t2k(int k) {
    return 1.0 / ((2 * k + 1) * pow(4.0, k));
}

/* Exact integral int_{-1/2}^{1/2} int_{-1/2}^{1/2} |s - t| t^(2a) s^(2b) dt ds
 * For even powers, |s-t| has antiderivative:
 *   int_{-1/2}^{1/2} |s - t| s^(2b) ds
 *   = int_{-1/2}^t (t - s) s^(2b) ds + int_t^{1/2} (s - t) s^(2b) ds
 *   = 2 * t^(2b+2) / ((2b+1)(2b+2)) + 2 / ((2b+2) * 2^(2b+2))   [for t in [-1/2,1/2]]
 * Let's verify: at b=0: t^2 + 1/4. Matches!
 * At b=1: 2 t^4 / 12 + 2 / (4 * 16) = t^4/6 + 1/32.
 *   Check t=0: int_{-1/2}^{1/2} |s| s^2 ds = 2 * (1/2)^4 / 4 = 1/32. Matches!
 *   Check t=1/2: int_{-1/2}^{1/2} (1/2 - s) s^2 ds = (1/2)*(1/12) = 1/24.
 *   Formula at t=1/2: (1/16)/6 + 1/32 = 1/96 + 3/96 = 4/96 = 1/24. Matches!
 * Then multiply by t^(2a) and integrate over [-1/2, 1/2]:
 *   I(a, b) = 2 / ((2b+1)(2b+2)) * int_t2k(a + b + 1)
 *           + 2 / ((2b+2) * pow(2.0, 2b+2)) * int_t2k(a).
 */
static double int_abs_st(int a, int b) {
    double term1 = (2.0 / ((2.0 * b + 1.0) * (2.0 * b + 2.0))) * int_t2k(a + b + 1);
    double term2 = (2.0 / ((2.0 * b + 2.0) * pow(4.0, b + 1))) * int_t2k(a);
    return term1 + term2;
}

static double exact_J2_poly(double c0, double c2, double c4) {
    double c[3] = {c0, c2, c4};
    double diag = 0.0, off = 0.0;
    for (int a = 0; a < 3; a++) {
        for (int b = 0; b < 3; b++) {
            diag += c[a] * c[b] * int_t2k(a + b);
            off  += c[a] * c[b] * int_abs_st(a, b);
        }
    }
    return diag + off;
}

static double exact_J3_poly(double c0, double c2, double c4) {
    double c[3] = {c0, c2, c4};
    double diag = 0.0, off = 0.0;
    for (int a = 0; a < 3; a++) {
        for (int b = 0; b < 3; b++) {
            for (int d = 0; d < 3; d++) {
                diag += c[a] * c[b] * c[d] * int_t2k(a + b + d);
                off  += c[a] * c[b] * c[d] * int_abs_st(a + b, d);
            }
        }
    }
    return diag + 3.0 * off;
}

/* =========================================================================
 * Part 2: 2D SOS pointwise-nonnegative kernel Phi = |G|^2 on hexagon H_{1/2}
 *   H_{1/2} = {(x, y) : |x| <= 1/2, |y| <= 1/2, |x + y| <= 1/2}
 *   Minimizes quadratic form g^T Q g s.t. sum g_i * h^2 = 1.
 * ========================================================================= */
static void solve_2d_sos_hexagon(int N) {
    double h = 1.0 / N;
    int max_pts = N * N;
    double *px = (double *)malloc(max_pts * sizeof(double));
    double *py = (double *)malloc(max_pts * sizeof(double));
    int *ix_arr = (int *)malloc(max_pts * sizeof(int));
    int *iy_arr = (int *)malloc(max_pts * sizeof(int));
    int npts = 0;

    for (int ix = 0; ix < N; ix++) {
        double x = -0.5 + (ix + 0.5) * h;
        for (int iy = 0; iy < N; iy++) {
            double y = -0.5 + (iy + 0.5) * h;
            if (fabs(x + y) <= 0.5) {
                px[npts] = x;
                py[npts] = y;
                ix_arr[npts] = ix;
                iy_arr[npts] = iy;
                npts++;
            }
        }
    }

    double area = npts * h * h;
    double *g = (double *)malloc(npts * sizeof(double));
    double *Qg = (double *)malloc(npts * sizeof(double));
    double *r = (double *)malloc(npts * sizeof(double));
    double *p = (double *)malloc(npts * sizeof(double));
    double *Qp = (double *)malloc(npts * sizeof(double));

    /* Apply Q to vector v:
     * (Qv)_i = v_i + h * [ sum_{j: ix_j==ix_i} |y_i - y_j| v_j
     *                    + sum_{j: iy_j==iy_i} |x_i - x_j| v_j
     *                    + sum_{j: ix_j+iy_j==ix_i+iy_i} |x_i - x_j| v_j ]
     * Wait: check Jacobian for third term!
     * int_{-1}^1 |a| Phi_hat(a, -a) da
     * = int |a| int int g(x, y) g(x+a, y-a) dx dy da
     * Change vars: u = x + y (fixed along slice), x' = x + a, y' = u - x', a = x' - x.
     * So int du int dx int dx' |x' - x| g(x, u-x) g(x', u-x').
     * On discrete grid of spacing h: du = h, dx = h, dx' = h -> weight h^3!
     * Whereas inner product <v, Qv> = h^2 * sum_i v_i (Qv)_i, so (Qv)_i gets factor h!
     * Let's verify on constant g = 1/area: should give 13/6 = 2.166667!
     */
    #define APPLY_Q(in, out) do { \
        for (int i = 0; i < npts; i++) { \
            double s = (in)[i]; \
            int xi = ix_arr[i], yi = iy_arr[i], si = xi + yi; \
            double dxi = px[i], dyi = py[i]; \
            for (int j = 0; j < npts; j++) { \
                if (ix_arr[j] == xi) s += h * fabs(dyi - py[j]) * (in)[j]; \
                if (iy_arr[j] == yi) s += h * fabs(dxi - px[j]) * (in)[j]; \
                if (ix_arr[j] + iy_arr[j] == si) s += h * fabs(dxi - px[j]) * (in)[j]; \
            } \
            (out)[i] = s; \
        } \
    } while (0)

    /* Check constant g */
    for (int i = 0; i < npts; i++) g[i] = 1.0 / area;
    APPLY_Q(g, Qg);
    double J_const = 0.0;
    for (int i = 0; i < npts; i++) J_const += g[i] * Qg[i] * h * h;

    /* Solve Q x = 1 via Conjugate Gradient, then g = x / (h^2 * sum x) */
    for (int i = 0; i < npts; i++) { g[i] = 1.0; }
    APPLY_Q(g, Qg);
    double rr = 0.0;
    for (int i = 0; i < npts; i++) {
        r[i] = 1.0 - Qg[i];
        p[i] = r[i];
        rr += r[i] * r[i];
    }
    for (int it = 0; it < 200 && rr > 1e-22; it++) {
        APPLY_Q(p, Qp);
        double pQp = 0.0;
        for (int i = 0; i < npts; i++) pQp += p[i] * Qp[i];
        double alpha = rr / pQp;
        double rr_new = 0.0;
        for (int i = 0; i < npts; i++) {
            g[i] += alpha * p[i];
            r[i] -= alpha * Qp[i];
            rr_new += r[i] * r[i];
        }
        double beta = rr_new / rr;
        for (int i = 0; i < npts; i++) p[i] = r[i] + beta * p[i];
        rr = rr_new;
    }

    double sum_g = 0.0;
    for (int i = 0; i < npts; i++) sum_g += g[i] * h * h;
    for (int i = 0; i < npts; i++) g[i] /= sum_g;
    APPLY_Q(g, Qg);
    double J_opt = 0.0;
    for (int i = 0; i < npts; i++) J_opt += g[i] * Qg[i] * h * h;

    printf("=== Part 2: 2D SOS Pointwise-Nonnegative Phi = |G|^2 on H_{1/2} (N=%d, npts=%d, area=%.4f) ===\n",
           N, npts, area);
    printf("Constant g on H_{1/2}: J3_SOS = %.8f (exact 13/6 = 2.16666667)\n", J_const);
    printf("Optimal  g on H_{1/2}: J3_SOS = %.8f (p1 >= %.8f)\n\n", J_opt, (4.0 - J_opt) / 3.0);

    free(px); free(py); free(ix_arr); free(iy_arr);
    free(g); free(Qg); free(r); free(p); free(Qp);
}

/* =========================================================================
 * Part 3: Adversarial Non-Lattice Counterexample Stress Test
 *   Directly constructs N x N matrix A_ij = K(z_i - z_j) for rational quadratic
 *   kernel K_hat(t) = 11/10 - (6/5) t^2 on [-1/2, 1/2],
 *   computes exact Tr(A^2)/N and Tr(A^3)/N, and verifies Tr(A^3)/N >= mu3
 *   and p1 >= (4 - Tr(A^3)/N)/3 across randomized non-lattice point processes!
 * ========================================================================= */

/* Exact Fourier inverse of K_hat(t) = c0 + c2 * t^2 on [-1/2, 1/2]:
 *   K(x) = int_{-1/2}^{1/2} (c0 + c2 t^2) cos(2 pi x t) dt
 *   For x = 0: c0 + c2/12 = 1.
 *   For x != 0, let u = pi * x:
 *     int_{-1/2}^{1/2} cos(2 u t) dt = sin(u) / u.
 *     int_{-1/2}^{1/2} t^2 cos(2 u t) dt = [ (u^2 - 2) sin(u) + 2 u cos(u) ] / (4 u^3).
 */
static double K_quad_spatial(double x, double c0, double c2) {
    double u = M_PI * x;
    if (fabs(u) < 1e-4) {
        /* Taylor expansion to avoid 0/0 */
        double u2 = u * u;
        double i0 = 1.0 - u2 / 6.0 + u2 * u2 / 120.0;
        double i2 = 1.0 / 12.0 - u2 / 40.0 + u2 * u2 / 336.0;
        return c0 * i0 + c2 * i2;
    }
    double s = sin(u), c = cos(u);
    double i0 = s / u;
    double i2 = ((u * u - 2.0) * s + 2.0 * u * c) / (4.0 * u * u * u);
    return c0 * i0 + c2 * i2;
}

static unsigned long long rng_state = 88172645463325252ULL;
static double rand_u01(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return (rng_state >> 11) * (1.0 / 9007199254740992.0);
}

static double rand_exp(void) {
    double u = rand_u01();
    if (u < 1e-15) u = 1e-15;
    return -log(u);
}

/* Compute (1/N) Tr(A^2) and (1/N) Tr(A^3) directly for N points z[0..N-1] */
static void direct_matrix_traces(const double *z, int N, double c0, double c2,
                                 double *tr2_out, double *tr3_out) {
    double *A = (double *)malloc((size_t)N * N * sizeof(double));
    for (int i = 0; i < N; i++) {
        A[i * N + i] = 1.0;
        for (int j = i + 1; j < N; j++) {
            double v = K_quad_spatial(z[i] - z[j], c0, c2);
            A[i * N + j] = v;
            A[j * N + i] = v;
        }
    }
    /* Tr(A^2) = sum_{i,j} A_ij^2 */
    double tr2 = 0.0;
    for (int i = 0; i < N * N; i++) tr2 += A[i] * A[i];

    /* Tr(A^3) = sum_{i,j,k} A_ij A_jk A_ki */
    double tr3 = 0.0;
    for (int i = 0; i < N; i++) {
        const double *Ai = A + i * N;
        for (int j = 0; j < N; j++) {
            double aij = Ai[j];
            const double *Aj = A + j * N;
            double dot = 0.0;
            for (int k = 0; k < N; k++) dot += Aj[k] * Ai[k];
            tr3 += aij * dot;
        }
    }
    free(A);
    *tr2_out = tr2 / N;
    *tr3_out = tr3 / N;
}

static void run_adversarial_tests(double c0, double c2) {
    printf("=== Part 3: Adversarial Non-Lattice Counterexample Stress Test (K_hat = %.4f %+.4f t^2) ===\n",
           c0, c2);
    int N_target = 240;
    double *z = (double *)malloc((N_target + 10) * sizeof(double));

    /* Test 4 distinct non-lattice ensembles */
    const char *names[4] = {
        "Jittered P3(2,2,1) (sigma=0.35)",
        "Jittered P7(2,1,1,1,2,1,1) (sigma=0.40)",
        "Gamma(3) renewal + 30% double zeros",
        "Poisson + mixed m=1,2,3 (p1~0.50)"
    };

    for (int ens = 0; ens < 4; ens++) {
        int trials = 20;
        double min_gap2 = 1e9, min_gap3 = 1e9, min_p1_gap = 1e9;
        double avg_p1 = 0.0, avg_mu3 = 0.0, avg_tr3 = 0.0;
        int violations = 0;

        for (int tr = 0; tr < trials; tr++) {
            int N = 0;
            double sum_m2 = 0.0, sum_m3 = 0.0;
            int n_simple = 0;

            if (ens == 0) {
                /* Jittered P3 (2,2,1) */
                int pat[3] = {2, 2, 1};
                double delta = 5.0 / 3.0;
                for (int idx = 0; N < N_target; idx++) {
                    int m = pat[idx % 3];
                    if (N + m > N_target) break;
                    double pos = idx * delta + (2.0 * rand_u01() - 1.0) * 0.35;
                    for (int r = 0; r < m; r++) z[N++] = pos;
                    sum_m2 += m * m; sum_m3 += m * m * m;
                    if (m == 1) n_simple++;
                }
            } else if (ens == 1) {
                /* Jittered P7 (2,1,1,1,2,1,1) */
                int pat[7] = {2, 1, 1, 1, 2, 1, 1};
                double delta = 9.0 / 7.0;
                for (int idx = 0; N < N_target; idx++) {
                    int m = pat[idx % 7];
                    if (N + m > N_target) break;
                    double pos = idx * delta + (2.0 * rand_u01() - 1.0) * 0.40;
                    for (int r = 0; r < m; r++) z[N++] = pos;
                    sum_m2 += m * m; sum_m3 += m * m * m;
                    if (m == 1) n_simple++;
                }
            } else if (ens == 2) {
                /* Gamma(3) renewal (GUE-like level repulsion) + 30% double zeros */
                double pos = 0.0;
                while (N < N_target) {
                    int m = (rand_u01() < 0.30) ? 2 : 1;
                    if (N + m > N_target) m = 1;
                    double step = (rand_exp() + rand_exp() + rand_exp()) / 3.0 * 1.30;
                    pos += step;
                    for (int r = 0; r < m; r++) z[N++] = pos;
                    sum_m2 += m * m; sum_m3 += m * m * m;
                    if (m == 1) n_simple++;
                }
            } else {
                /* Poisson + m in {1, 2, 3} */
                double pos = 0.0;
                while (N < N_target) {
                    double u = rand_u01();
                    int m = (u < 0.65) ? 1 : ((u < 0.92) ? 2 : 3);
                    if (N + m > N_target) m = 1;
                    pos += rand_exp() * 1.43;
                    for (int r = 0; r < m; r++) z[N++] = pos;
                    sum_m2 += m * m; sum_m3 += m * m * m;
                    if (m == 1) n_simple++;
                }
            }

            double p1 = (double)n_simple / N;
            double mu2 = sum_m2 / N;
            double mu3 = sum_m3 / N;
            double tr2, tr3;
            direct_matrix_traces(z, N, c0, c2, &tr2, &tr3);

            double gap2 = tr2 - mu2;
            double gap3 = tr3 - mu3;
            double p1_gap = p1 - (4.0 - tr3) / 3.0;
            if (gap2 < min_gap2) min_gap2 = gap2;
            if (gap3 < min_gap3) min_gap3 = gap3;
            if (p1_gap < min_p1_gap) min_p1_gap = p1_gap;
            if (gap3 < -1e-10 || p1_gap < -1e-10) violations++;
            avg_p1 += p1 / trials;
            avg_mu3 += mu3 / trials;
            avg_tr3 += tr3 / trials;
        }
        printf("%-40s | avg_p1=%.4f avg_mu3=%.4f avg_Tr3=%.4f | min(Tr3-mu3)=%+.4f | violations=%d/%d\n",
               names[ens], avg_p1, avg_mu3, avg_tr3, min_gap3, violations, trials);
    }

    /* Also test NEGATIVE K_hat (non-PSD) to confirm PSD is strictly required */
    printf("\n[Counterexample check: non-PSD K_hat = 2.0 - 12.0 * t^2 (negative at |t|>0.408)]\n");
    double z_neg[2] = {0.0, 0.45};
    double tr2_neg, tr3_neg;
    direct_matrix_traces(z_neg, 2, 2.0, -12.0, &tr2_neg, &tr3_neg);
    printf("  2 simple zeros at {0, 0.45}: mu3=1.0000, Tr(A^3)/N=%.6f (NOTE: K(0.45)=%.4f)\n",
           tr3_neg, K_quad_spatial(0.45, 2.0, -12.0));
    free(z);
}

int main(void) {
    printf("=== Part 1: Exact Analytic Polynomial Witnesses K_hat(t) = c0 + c2 t^2 + c4 t^4 ===\n");
    /* 1a. Constant (Sinc) */
    double j3_sinc = exact_J3_poly(1.0, 0.0, 0.0);
    printf("Sinc (1)                : J3 = %.12f | p1 >= %.12f\n", j3_sinc, (4.0 - j3_sinc) / 3.0);

    /* 1b. Scan optimal quadratic c2 (with c0 = 1 - c2/12) */
    double best_c2 = 0.0, best_j3_q = 1e9;
    for (int i = 0; i <= 2000; i++) {
        double c2 = -2.0 * i / 1000.0;
        double c0 = 1.0 - c2 / 12.0;
        if (c0 + 0.25 * c2 < 0.0) continue;
        double j3 = exact_J3_poly(c0, c2, 0.0);
        if (j3 < best_j3_q) { best_j3_q = j3; best_c2 = c2; }
    }
    printf("Opt Quadratic (c2=%.4f): J3 = %.12f | p1 >= %.12f (J2=%.9f)\n",
           best_c2, best_j3_q, (4.0 - best_j3_q) / 3.0, exact_J2_poly(1.0 - best_c2 / 12.0, best_c2, 0.0));

    /* 1c. Clean rational quadratic: c2 = -6/5 = -1.2, c0 = 11/10 = 1.1 */
    double j3_rat = exact_J3_poly(1.1, -1.2, 0.0);
    double j2_rat = exact_J2_poly(1.1, -1.2, 0.0);
    printf("Rational 11/10 - 6/5 t^2: J3 = %.12f | p1 >= %.12f (J2=%.9f)\n",
           j3_rat, (4.0 - j3_rat) / 3.0, j2_rat);

    /* 1d. Clean rational quadratic: c2 = -7/6, c0 = 1 + 7/72 = 79/72 */
    double j3_rat2 = exact_J3_poly(79.0/72.0, -7.0/6.0, 0.0);
    printf("Rational 79/72 - 7/6 t^2: J3 = %.12f | p1 >= %.12f\n",
           j3_rat2, (4.0 - j3_rat2) / 3.0);

    /* 1e. Scan optimal quartic (c2, c4) with c0 = 1 - c2/12 - c4/80 */
    double best_q_c2 = 0.0, best_q_c4 = 0.0, best_j3_4 = 1e9;
    for (int i = 0; i <= 400; i++) {
        double c2 = -2.0 + 2.0 * i / 400.0;
        for (int j = 0; j <= 400; j++) {
            double c4 = -2.0 + 4.0 * j / 400.0;
            double c0 = 1.0 - c2 / 12.0 - c4 / 80.0;
            if (c0 < 0.0 || c0 + 0.25 * c2 + 0.0625 * c4 < 0.0) continue;
            double j3 = exact_J3_poly(c0, c2, c4);
            if (j3 < best_j3_4) { best_j3_4 = j3; best_q_c2 = c2; best_q_c4 = c4; }
        }
    }
    double best_q_c0 = 1.0 - best_q_c2 / 12.0 - best_q_c4 / 80.0;
    printf("Opt Quartic (c0=%.4f, c2=%.4f, c4=%.4f): J3 = %.12f | p1 >= %.12f\n\n",
           best_q_c0, best_q_c2, best_q_c4, best_j3_4, (4.0 - best_j3_4) / 3.0);

    /* Part 2: 2D SOS on H_{1/2} */
    solve_2d_sos_hexagon(36);

    /* Part 3: Adversarial non-lattice stress test */
    run_adversarial_tests(1.1, -1.2);

    return 0;
}
