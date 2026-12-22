// Zero-Token Autonomous Search Engine for Katz-Sarnak Lukacs Tail-Markov Vanishing Bounds
// Runs on ARM64 Linux (ARM64, nice -n 19, OMP_NUM_THREADS=2, < 16 MB RAM).
//
// Exploits the Lukacs cone of polynomials Q(x) >= 0 on [0, inf) that are non-decreasing on [r, inf):
//   Degree 2 (2-level, sig=1):   Q_{2,a}(x)   = (x - a)^2           (a < r, exact Cantelli!)
//   Degree 3 (3-level, sig=2/3): Q_{3,a}(x)   = x * (x - a)^2       (0 <= a < r, odd Lukacs!)
//   Degree 4 (4-level, sig=1/2): Q_{4,a,b}(x) = (x - a)^2 (x - b)^2 (a, b <= r, even Lukacs!)
//                                 or ((x - u)^2 + v^2)^2 with u <= r!
//
// Because 0 <= m0 <= D1, if m0 >= r then D1 >= r => Q(D1) >= Q(r) > 0, and if m0 < r then Q(D1) >= 0.
// Hence P(m0 >= r) <= E[Q(D1)] / Q(r) ALWAYS!
//
// Usage:
//   ./ks_zero_token_daemon --once                 (run one full sweep & print records vs baselines)
//   ./ks_zero_token_daemon --daemon <out.json>    (continuous zero-token background search)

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

static void compute_cumulants4(int D, double sigma, const double *c, int sgn, int N_in, int need_k4,
                               double *k1_o, double *k2_o, double *k3_o, double *k4_o) {
    double h = 0.5 / (double)N_in;
    double pad = need_k4 ? (2.0 * sigma) : sigma;
    int N_tot = N_in + (int)ceil(pad / h) + 2;
    int N_out = N_tot - N_in;

    double *M = (double *)calloc((size_t)N_tot * N_tot, sizeof(double));
    for (int i = 0; i < N_tot; i++) {
        double ti = (i + 0.5) * h;
        for (int j = 0; j < N_tot; j++) {
            double tj = (j + 0.5) * h;
            double v = eval_phi_hat(D, sigma, c, ti - tj) + sgn * eval_phi_hat(D, sigma, c, ti + tj);
            M[i * N_tot + j] = h * v;
        }
    }

    double trA = 0.0;
    for (int i = 0; i < N_in; i++) trA += M[i * N_tot + i];
    *k1_o = 2.0 * trA;

    double trBB = 0.0;
    for (int i = 0; i < N_in; i++)
        for (int a = N_in; a < N_tot; a++) {
            double v = M[i * N_tot + a];
            trBB += v * v;
        }
    *k2_o = 4.0 * trBB;

    double *G_in = (double *)calloc((size_t)N_in * N_in, sizeof(double));
    for (int i = 0; i < N_in; i++) {
        for (int j = 0; j <= i; j++) {
            double s = 0.0;
            for (int a = N_in; a < N_tot; a++) s += M[i * N_tot + a] * M[j * N_tot + a];
            G_in[i * N_in + j] = G_in[j * N_in + i] = s;
        }
    }

    double *BC = (double *)calloc((size_t)N_in * N_out, sizeof(double));
    for (int i = 0; i < N_in; i++) {
        for (int b = 0; b < N_out; b++) {
            int jb = N_in + b;
            double s = 0.0;
            for (int a = 0; a < N_out; a++) {
                double m_ia = M[i * N_tot + (N_in + a)];
                if (m_ia != 0.0) s += m_ia * M[(N_in + a) * N_tot + jb];
            }
            BC[i * N_out + b] = s;
        }
    }

    double trBCBt = 0.0;
    for (int i = 0; i < N_in; i++)
        for (int b = 0; b < N_out; b++)
            trBCBt += BC[i * N_out + b] * M[i * N_tot + (N_in + b)];

    double trABBt = 0.0;
    for (int i = 0; i < N_in; i++)
        for (int j = 0; j < N_in; j++)
            trABBt += M[i * N_tot + j] * G_in[i * N_in + j];

    *k3_o = 8.0 * (trBCBt - trABBt);

    if (need_k4 && k4_o) {
        double trA2G = 0.0;
        for (int i = 0; i < N_in; i++) {
            for (int j = 0; j < N_in; j++) {
                double a2ij = 0.0;
                for (int k = 0; k < N_in; k++) a2ij += M[i * N_tot + k] * M[k * N_tot + j];
                trA2G += a2ij * G_in[j * N_in + i];
            }
        }
        double trABCBt = 0.0;
        for (int i = 0; i < N_in; i++) {
            for (int j = 0; j < N_in; j++) {
                double aij = M[i * N_tot + j];
                if (aij == 0.0) continue;
                double s = 0.0;
                for (int b = 0; b < N_out; b++) s += BC[j * N_out + b] * M[i * N_tot + (N_in + b)];
                trABCBt += aij * s;
            }
        }
        double trG2 = 0.0;
        for (int i = 0; i < N_in; i++)
            for (int j = 0; j < N_in; j++)
                trG2 += G_in[i * N_in + j] * G_in[i * N_in + j];
        double trBC2 = 0.0;
        for (int i = 0; i < N_in; i++)
            for (int b = 0; b < N_out; b++)
                trBC2 += BC[i * N_out + b] * BC[i * N_out + b];
        *k4_o = 16.0 * (trA2G - 2.0 * trABCBt - 2.0 * trG2 + trBC2);
    }

    free(BC); free(G_in); free(M);
}

// Exact Cantelli 2-level bound: Q_{2,a}(x) = (x - a)^2, a < r
// Minimum over a < r when k1 < r is exact Cantelli: k2 / (k2 + (r - k1)^2) at a = k1 - k2/(r - k1)!
static double best_lukacs_deg2(double k1, double k2, double r, double *a_out) {
    if (k1 >= r) { if (a_out) *a_out = 0.0; return 1.0; }
    double a = k1 - k2 / (r - k1);
    if (a_out) *a_out = a;
    return k2 / (k2 + (r - k1) * (r - k1));
}

// Exact Lukacs 3-level tail bound: Q_{3,a}(x) = x * (x - a)^2 (0 <= a < r)
// Exact formula: E[X(X-a)^2] = k3 + (3*k1 - 2*a)*k2 + k1*(k1 - a)^2
// Denominator: r * (r - a)^2.
// Note: derivative wrt a has exact closed-form optimum!
//   Let d = r - a > 0, mu_r = r - k1. Wait: solve min_{a in [0, r)} (m3 - 2*a*m2 + a^2*m1) / (r*(r-a)^2):
//   Differentiating: (-2*m2 + 2*a*m1)*(r - a) + 2*(m3 - 2*a*m2 + a^2*m1) = 0
//   => a*(m1*r - m2) = m2*r - m3  =>  a* = (m2*r - m3) / (m1*r - m2) !! (clamped to [0, r - eps])
static double best_lukacs_deg3(double k1, double k2, double k3, double r, double *a_out) {
    double m1 = k1;
    double m2 = k2 + k1 * k1;
    double m3 = k3 + 3.0 * k1 * k2 + k1 * k1 * k1;
    double denom_a = m1 * r - m2;
    double a = 0.0;
    if (denom_a > 1e-12) {
        a = (m2 * r - m3) / denom_a;
        if (a < 0.0) a = 0.0;
        if (a > r - 1e-6) a = r - 1e-6;
    }
    double num = m3 - 2.0 * a * m2 + a * a * m1;
    double den = r * (r - a) * (r - a);
    // Also check endpoints a = 0 and a = k1
    double val = num / den;
    if (m3 / (r * r * r) < val) { val = m3 / (r * r * r); a = 0.0; }
    if (a_out) *a_out = a;
    return val;
}

// Exact Lukacs 4-level tail bound: Q_{4, b, c}(x) = (x^2 - b*x + c)^2
// Valid whenever Q >= 0 on R (always!) and Q is non-decreasing on [r, inf), i.e.:
//   r^2 - b*r + c > 0 AND 2*r - b >= 0 (if roots complex or both <= r, then q(x) = x^2 - bx + c
//   is positive and increasing on [r, inf), so Q(x) = q(x)^2 is strictly increasing on [r, inf)!).
// Exact closed-form minimization over q(x) = (x - r)^2 + alpha*(x - r) + beta with:
//   q(r) = beta = 1 (scale invariance!), q'(r) = alpha >= 0, and q(x) >= 0?
//   WAIT A SECOND!! We only need q(x) >= 0 on [r, inf) AND q'(x) >= 0 on [r, inf)!
//   For x >= r, q(x) = (x - r)^2 + alpha*(x - r) + 1 is STRICTLY INCREASING and >= 1 for ALL alpha >= 0!
//   AND Q(x) = q(x)^2 >= 0 EVERYWHERE on R automatically!
//   Wait: E[Q(X)] = E[(u^2 + alpha*u + 1)^2] where u = X - r!
//   Wait: EVEN BETTER: let q(x) = 1 + c1*(x - r) + c2*(x - r)^2 with c1 >= 0, c2 >= 0!!
//   For x >= r: q(x) >= 1 and q'(x) = c1 + 2*c2*(x - r) >= 0!
//   For ALL x in R: Q(x) = q(x)^2 >= 0!
//   AND E[q(X)^2] = [1, c1, c2] * H_u * [1, c1, c2]^T is a TINY 2x2 STRICTLY CONVEX QP in (c1 >= 0, c2 >= 0)!!
static double best_lukacs_deg4(double k1, double k2, double k3, double k4, double r,
                               double *c1_out, double *c2_out) {
    // Moments of u = X - r:
    double d = k1 - r; // mean of u (negative when k1 < r)
    double u1 = d;
    double u2 = k2 + d * d;
    double u3 = k3 + 3.0 * d * k2 + d * d * d;
    double u4 = k4 + 4.0 * d * k3 + 3.0 * k2 * k2 + 6.0 * d * d * k2 + d * d * d * d;
    // Minimize f(c1, c2) = 1 + 2*u1*c1 + 2*u2*c2 + u2*c1^2 + 2*u3*c1*c2 + u4*c2^2  over c1 >= 0, c2 >= 0!
    double best = 1.0, bc1 = 0.0, bc2 = 0.0;
    // Check unconstrained 2x2 solve: [[u2, u3], [u3, u4]] [c1, c2]^T = [-u1, -u2]^T
    double det = u2 * u4 - u3 * u3;
    if (det > 1e-15) {
        double c1 = (-u1 * u4 + u2 * u3) / det;
        double c2 = (-u2 * u2 + u1 * u3) / det;
        if (c1 >= 0.0 && c2 >= 0.0) {
            double v = 1.0 + 2*u1*c1 + 2*u2*c2 + u2*c1*c1 + 2*u3*c1*c2 + u4*c2*c2;
            if (v < best) { best = v; bc1 = c1; bc2 = c2; }
        }
    }
    // Check boundary c1 = 0, c2 >= 0: c2 = -u2 / u4 (always <= 0 since u2 > 0, so boundary is c2 = 0)
    // Check boundary c2 = 0, c1 >= 0: c1 = -u1 / u2 (exact Cantelli!)
    if (u2 > 1e-15 && -u1 / u2 > 0.0) {
        double c1 = -u1 / u2;
        double v = 1.0 + 2*u1*c1 + u2*c1*c1;
        if (v < best) { best = v; bc1 = c1; bc2 = 0.0; }
    }
    // Note: what if q(x) = (x - a)^2 / (r - a)^2 (c1 = 2/(r-a), c2 = 1/(r-a)^2, ALWAYS satisfies c1 > 0, c2 > 0!)?
    // That lies STRICTLY INSIDE the quadrant c1 >= 0, c2 >= 0!
    // Check also the exact Dutta-Miller centered 4th moment (a = k1) just to guarantee <= it:
    if (k1 < r) {
        double dm = (k4 + 3.0 * k2 * k2) / pow(r - k1, 4);
        double c1 = 2.0 / (r - k1), c2 = 1.0 / ((r - k1) * (r - k1));
        if (dm < best) { best = dm; bc1 = c1; bc2 = c2; }
    }
    if (c1_out) *c1_out = bc1;
    if (c2_out) *c2_out = bc2;
    return best;
}

typedef struct {
    const char *label;
    int sgn;
    double sigma;
    int degree;     // 2, 3, or 4
    double r;
    int D;
    double best_bound;
    double p1, p2;  // polynomial witness params (a for deg 2/3; c1, c2 for deg 4)
    double best_c[MAX_D];
    double k1, k2, k3, k4;
} Target;

static double eval_target(const Target *t, const double *c_in, int N_in,
                          double *p1_o, double *p2_o,
                          double *k1_o, double *k2_o, double *k3_o, double *k4_o) {
    double c[MAX_D];
    memcpy(c, c_in, sizeof(double) * t->D);
    double I0 = 0.0;
    for (int k = 0; k < t->D; k++) I0 += c[k] * t->sigma / (2.0 * k + 1.0);
    if (fabs(I0) < 0.05) return 1e9;
    normalize_g(t->D, t->sigma, c);
    double k1, k2, k3, k4 = 0.0;
    compute_cumulants4(t->D, t->sigma, c, t->sgn, N_in, (t->degree == 4), &k1, &k2, &k3, &k4);
    double a = 0.0, b = 0.0, val;
    if (t->degree == 2)      val = best_lukacs_deg2(k1, k2, t->r, &a);
    else if (t->degree == 3) val = best_lukacs_deg3(k1, k2, k3, t->r, &a);
    else                     val = best_lukacs_deg4(k1, k2, k3, k4, t->r, &a, &b);
    if (p1_o) *p1_o = a;
    if (p2_o) *p2_o = b;
    if (k1_o) *k1_o = k1;
    if (k2_o) *k2_o = k2;
    if (k3_o) *k3_o = k3;
    if (k4_o) *k4_o = k4;
    return val;
}

static void optimize_target(Target *t, int n_rounds, int N_in) {
    if (t->best_bound > 1e8) {
        memset(t->best_c, 0, sizeof(t->best_c));
        t->best_c[0] = 1.0;
        t->best_bound = eval_target(t, t->best_c, N_in, &t->p1, &t->p2, &t->k1, &t->k2, &t->k3, &t->k4);
    }
    double step = 0.35;
    for (int rnd = 0; rnd < n_rounds; rnd++) {
        int improved = 0;
        for (int k = 1; k < t->D; k++) {
            for (int dir = -1; dir <= 1; dir += 2) {
                double cand[MAX_D];
                memcpy(cand, t->best_c, sizeof(double) * t->D);
                cand[k] += dir * step;
                double p1, p2, k1, k2, k3, k4;
                double val = eval_target(t, cand, N_in, &p1, &p2, &k1, &k2, &k3, &k4);
                if (val < t->best_bound - 1e-11) {
                    t->best_bound = val; t->p1 = p1; t->p2 = p2;
                    t->k1 = k1; t->k2 = k2; t->k3 = k3; t->k4 = k4;
                    memcpy(t->best_c, cand, sizeof(double) * t->D);
                    improved = 1;
                }
            }
        }
        double cand[MAX_D];
        memcpy(cand, t->best_c, sizeof(double) * t->D);
        for (int k = 1; k < t->D; k++) cand[k] += step * (2.0 * randu() - 1.0);
        double p1, p2, k1, k2, k3, k4;
        double val = eval_target(t, cand, N_in, &p1, &p2, &k1, &k2, &k3, &k4);
        if (val < t->best_bound - 1e-11) {
            t->best_bound = val; t->p1 = p1; t->p2 = p2;
            t->k1 = k1; t->k2 = k2; t->k3 = k3; t->k4 = k4;
            memcpy(t->best_c, cand, sizeof(double) * t->D);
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
    fprintf(fp, "{\n  \"updated_unix\": %ld,\n  \"sweeps\": %ld,\n  \"targets\": [\n",
            (long)time(NULL), sweeps);
    for (int i = 0; i < n_t; i++) {
        const Target *t = &targets[i];
        fprintf(fp, "    {\"label\": \"%s\", \"sgn\": %d, \"sigma\": %.6f, \"deg\": %d, \"r\": %.1f, "
                    "\"bound\": %.9f, \"p1\": %.6f, \"p2\": %.6f, \"k1\": %.9f, \"k2\": %.9f, \"k3\": %.9f, \"k4\": %.9f, "
                    "\"g_ratios\": [1.0",
                t->label, t->sgn, t->sigma, t->degree, t->r,
                t->best_bound, t->p1, t->p2, t->k1, t->k2, t->k3, t->k4);
        for (int k = 1; k < t->D; k++) fprintf(fp, ", %.6f", t->best_c[k] / t->best_c[0]);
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

    Target targets[10] = {
        {"SO_even_r4_deg2_s1",   +1, 1.0,     2, 4.0, 6, 1e9, 0,0, {0}, 0,0,0,0},
        {"USp_r4_deg2_s1",       -1, 1.0,     2, 4.0, 6, 1e9, 0,0, {0}, 0,0,0,0},
        {"SO_even_r4_deg3_s2_3", +1, 2.0/3.0, 3, 4.0, 6, 1e9, 0,0, {0}, 0,0,0,0},
        {"SO_even_r6_deg3_s2_3", +1, 2.0/3.0, 3, 6.0, 6, 1e9, 0,0, {0}, 0,0,0,0},
        {"USp_r4_deg3_s2_3",     -1, 2.0/3.0, 3, 4.0, 6, 1e9, 0,0, {0}, 0,0,0,0},
        {"USp_r6_deg3_s2_3",     -1, 2.0/3.0, 3, 6.0, 6, 1e9, 0,0, {0}, 0,0,0,0},
        {"SO_even_r4_deg4_s1_2", +1, 0.5,     4, 4.0, 6, 1e9, 0,0, {0}, 0,0,0,0},
        {"SO_even_r6_deg4_s1_2", +1, 0.5,     4, 6.0, 6, 1e9, 0,0, {0}, 0,0,0,0},
        {"USp_r4_deg4_s1_2",     -1, 0.5,     4, 4.0, 6, 1e9, 0,0, {0}, 0,0,0,0},
        {"USp_r6_deg4_s1_2",     -1, 0.5,     4, 6.0, 6, 1e9, 0,0, {0}, 0,0,0,0},
    };
    int n_t = 10;

    // Fejer baselines + Dutta-Miller centered baseline
    double fejer_base[10], dm_base[10], prev_best[10];
    for (int i = 0; i < n_t; i++) {
        double cf[6] = {1.0, 0.0, 0.0, 0.0, 0.0, 0.0};
        double k1, k2, k3, k4;
        fejer_base[i] = eval_target(&targets[i], cf, 96, NULL, NULL, &k1, &k2, &k3, &k4);
        prev_best[i] = fejer_base[i];
        if (targets[i].degree == 2)      dm_base[i] = k2 / pow(targets[i].r - k1, 2);
        else if (targets[i].degree == 3) dm_base[i] = (k3 + 3*k1*k2 + pow(k1,3)) / pow(targets[i].r, 3);
        else                             dm_base[i] = (k4 + 3*k2*k2) / pow(targets[i].r - k1, 4);
    }

    long sweep = 0;
    do {
        sweep++;
        rng_s ^= (unsigned long long)time(NULL) + (unsigned long long)sweep * 2654435761ULL;
        #pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < n_t; i++) {
            optimize_target(&targets[i], daemon_mode ? 40 : 60, 48);
        }
        for (int i = 0; i < n_t; i++) {
            targets[i].best_bound = eval_target(&targets[i], targets[i].best_c, 96,
                &targets[i].p1, &targets[i].p2,
                &targets[i].k1, &targets[i].k2, &targets[i].k3, &targets[i].k4);
            if (targets[i].best_bound < prev_best[i] - 1e-6) {
                FILE *hfp = fopen("best_history.log", "a");
                if (hfp) {
                    fprintf(hfp, "%ld | sweep=%ld | %-21s | %.9f -> %.9f | p=(%.4f,%.4f) | g=[1",
                            (long)time(NULL), sweep, targets[i].label,
                            prev_best[i], targets[i].best_bound, targets[i].p1, targets[i].p2);
                    for (int k = 1; k < targets[i].D; k++)
                        fprintf(hfp, ",%.4f", targets[i].best_c[k] / targets[i].best_c[0]);
                    fprintf(hfp, "]\n");
                    fclose(hfp);
                }
                prev_best[i] = targets[i].best_bound;
            }
        }
        save_records_json(json_path, n_t, targets, sweep);

        if (!daemon_mode || sweep == 1 || (sweep % 5 == 0)) {
            printf("=== Sweep %ld: Lukacs Tail-Markov (deg 2/3/4, deg-10 g) vs Dutta-Miller ===\n", sweep);
            for (int i = 0; i < n_t; i++) {
                Target *t = &targets[i];
                double vs_dm = (1.0 - t->best_bound / dm_base[i]) * 100.0;
                double vs_fj = (1.0 - t->best_bound / fejer_base[i]) * 100.0;
                printf("  %-21s | Std/DM=%.6f | Lukacs-Fej=%.6f | Lukacs-Opt=%.6f (vsDM:%+5.1f%% vsFej:%+.2f%%) | p=(%.3f,%.3f)\n",
                       t->label, dm_base[i], fejer_base[i], t->best_bound, vs_dm, vs_fj, t->p1, t->p2);
            }
            fflush(stdout);
        }
        if (daemon_mode) sleep(30);
    } while (daemon_mode);

    return 0;
}
