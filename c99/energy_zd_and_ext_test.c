// Zeta Zero Certificates: Quantitative Off-Line Energy Inequality (Theorem 3) + Zero-Density Coupling
// + Extended-Support (L > 1) Audit (C99 on ARM64 Linux)

#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define C_MT 1.327499296320588
#define LAM_C2 0.887620396600000
#define SOUND_C3 0.890833567893137
#define MAX_G 512

typedef struct {
    int G;
    double t[MAX_G];
    double wq[MAX_G];
} FourierGrid;

typedef struct {
    double x, y;
    int m, is_pair;
} Comp;

static void build_gl(int n, double a, double b, double *x, double *w) {
    int m = (n + 1) / 2;
    double xm = 0.5 * (b + a), xl = 0.5 * (b - a);
    for (int i = 0; i < m; i++) {
        double z = cos(M_PI * (i + 0.75) / (n + 0.5));
        double pp = 0.0;
        for (int it = 0; it < 30; it++) {
            double p1 = 1.0, p2 = 0.0;
            for (int j = 1; j <= n; j++) {
                double p3 = p2; p2 = p1;
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j;
            }
            pp = n * (z * p1 - p2) / (z * z - 1.0);
            double dz = p1 / pp;
            z -= dz;
            if (fabs(dz) < 1e-15) break;
        }
        x[i] = xm - xl * z;
        x[n - 1 - i] = xm + xl * z;
        double wi = 2.0 * xl / ((1.0 - z * z) * pp * pp);
        w[i] = wi;
        w[n - 1 - i] = wi;
    }
}

static double Q_mt(double t) {
    double at = fabs(t);
    if (at >= 1.0) return 0.0;
    double L = 1.0 - at;
    double a = 1.41421356237309504880;
    double norm = a * sin(1.0 / a);
    return 0.5 * (L * cos(a * at) + sin(a * L) / a) / (norm * norm);
}

static double Q_fejer(double t) {
    double at = fabs(t);
    return (at >= 1.0) ? 0.0 : (1.0 - at);
}

// ||h_y||^2 = int_{-1/2}^{1/2} f(u) sinh^2(2 pi y u) du
static double h_norm_sq(int is_mt, double y) {
    double u[64], w[64];
    build_gl(64, -0.5, 0.5, u, w);
    double a = 1.41421356237309504880;
    double norm = a * sin(1.0 / a);
    double s = 0.0;
    for (int i = 0; i < 64; i++) {
        double fu = is_mt ? (cos(a * u[i]) / norm) : 1.0;
        double sh = sinh(2.0 * M_PI * y * u[i]);
        s += w[i] * fu * sh * sh;
    }
    return s;
}

static double eval_S2(int is_mt, int G, int nc, const Comp *comps) {
    double t[MAX_G], w[MAX_G], wq[MAX_G];
    build_gl(G, 0.0, 1.0, t, w);
    for (int g = 0; g < G; g++) wq[g] = 2.0 * w[g] * (is_mt ? Q_mt(t[g]) : Q_fejer(t[g]));
    double s2 = 0.0;
    for (int g = 0; g < G; g++) {
        double pr = 0.0, pi = 0.0;
        for (int k = 0; k < nc; k++) {
            double bw = comps[k].is_pair ? (2.0 * comps[k].m) : (double)comps[k].m;
            double amp = comps[k].is_pair ? (bw * cosh(2.0 * M_PI * comps[k].y * t[g])) : bw;
            double ang = 2.0 * M_PI * comps[k].x * t[g];
            pr += amp * cos(ang);
            pi -= amp * sin(ang);
        }
        s2 += wq[g] * (pr * pr + pi * pi);
    }
    return s2;
}

// Test 1: Verify Theorem 3 (3X + S2 + 4*(2-sqrt(2)) * E >= 4N) on the worst-case L=3 and L=7 cells
static void test_theorem3_adversarial(void) {
    printf("=== TEST 1: Theorem 3 Quantitative Off-Line Energy Bound on Adversarial Cells ===\n");
    double gamma_thm3 = 4.0 * (2.0 - sqrt(2.0)); // 2.34314575050762
    printf("  Theoretical penalty constant: 4*(2 - sqrt(2)) = %.10f\n", gamma_thm3);

    // 1a. L=3 asymptotic limit (N=10, X=2, p=1 simple pair at y3)
    double y3 = (3.0 / (2.0 * M_PI)) * log(1.0 + sqrt(2.0));
    for (int is_mt = 0; is_mt <= 1; is_mt++) {
        double Q0 = is_mt ? Q_mt(0.0) : 1.0;
        double h2 = h_norm_sq(is_mt, y3); // E_per_cell = h2 (since p=1 simple pair)
        double S2_lim = (100.0 / 3.0) * Q0;
        double F_raw = 3.0 * 2.0 + S2_lim - 4.0 * 10.0;
        double F_thm3 = F_raw + gamma_thm3 * h2;
        double ratio_needed = (-F_raw) / h2;
        printf("  [L=3 asymp | %-5s] y3=%.5f ||h||^2=%.6f | F_raw=%+.6f | F_thm3=%+.6f | needed_coeff=%.6f\n",
               is_mt ? "MT" : "Fejer", y3, h2, F_raw, F_thm3, ratio_needed);
    }

    // 1b. L=7 asymptotic limit (N=24, X=4, p=2 simple pairs at y7=0.49453554)
    double y7 = 0.49453554;
    for (int is_mt = 0; is_mt <= 1; is_mt++) {
        double Q0 = is_mt ? Q_mt(0.0) : 1.0;
        double h2 = h_norm_sq(is_mt, y7);
        double E_cell = 2.0 * h2; // p=2 simple pairs
        double S2_lim = (576.0 / 7.0) * Q0;
        double F_raw = 3.0 * 4.0 + S2_lim - 4.0 * 24.0;
        double F_thm3 = F_raw + gamma_thm3 * E_cell;
        double ratio_needed = (-F_raw) / E_cell;
        printf("  [L=7 asymp | %-5s] y7=%.5f E_cell=%.6f  | F_raw=%+.6f | F_thm3=%+.6f | needed_coeff=%.6f\n",
               is_mt ? "MT" : "Fejer", y7, E_cell, F_raw, F_thm3, ratio_needed);
    }

    // 1c. Finite K=12 L=3 check with fast Fourier quadrature
    double a3 = (3.0 / (2.0 * M_PI)) * acos(-sqrt(2.0) / 4.0);
    Comp z3[64];
    int nc3 = 0, K3 = 12;
    for (int k = 0; k < K3; k++) {
        double s = 3.0 * k;
        z3[nc3++] = (Comp){ s,      y3,    1, 1 };
        z3[nc3++] = (Comp){ s + a3, 0.005, 2, 1 };
        z3[nc3++] = (Comp){ s - a3, 0.005, 2, 1 };
    }
    double s2_fin = eval_S2(1, 256, nc3, z3);
    double E_fin = K3 * h_norm_sq(1, y3);
    double F_raw_fin = 3.0 * (2 * K3) + s2_fin - 4.0 * (10 * K3);
    printf("  [L=3 K=12  | MT   ] F_raw=%+.6f | F_thm3=%+.6f (margin > 0)\n\n",
           F_raw_fin, F_raw_fin + gamma_thm3 * E_fin);
}

// Test 2: Zero-Density Energy Coupling Feasibility
// If N_rescaled(y, T) <= C_zd * exp(-2*pi*c0*y) * N(T) for y > 0,
// and support is [-alpha/2, alpha/2] (alpha < c0), compute:
//   E_alpha / N(T) = int_0^inf ||h_alpha(y)||^2 * 2*pi*c0*C_zd*exp(-2*pi*c0*y) dy
//                  = C_zd * int_0^inf (d/dy ||h_alpha(y)||^2) * exp(-2*pi*c0*y) dy
// For Fejer on [-alpha/2, alpha/2]: ||h_alpha(y)||^2 = 0.5*(sinh(2*pi*alpha*y)/(2*pi*alpha*y) - 1)
// Exact Laplace transform: int_0^inf (sinh(a y)/(a y) - 1) * (b e^{-b y}) dy
//   = (b/(2a)) * ln((b+a)/(b-a)) - 1  (for b > a, i.e., c0 > alpha!).
static void test_zero_density_coupling(void) {
    printf("=== TEST 2: Zero-Density + Theorem 3 Coupling (Fejer/MT Support Scaling alpha < c0) ===\n");
    double gamma_thm3 = 4.0 * (2.0 - sqrt(2.0));
    double Q0_mt = Q_mt(0.0);
    double Ia_mt = C_MT - Q0_mt;

    double c0_list[4] = {0.25, 0.99, 1.3333333, 2.0};
    const char *c0_names[4] = {"Selberg (c0=0.25)", "Jutila (c0=0.99)", "Ingham-slope (4/3)", "Density Hyp (c0=2)"};

    for (int i = 0; i < 4; i++) {
        double c0 = c0_list[i];
        double alpha = (c0 > 1.0) ? 1.0 : (0.95 * c0);
        // Exact unit-constant (C_zd = 1) energy per zero:
        // E_unit = 0.5 * ((c0 / (2 * alpha)) * log((c0 + alpha) / (c0 - alpha)) - 1.0)
        double r = alpha / c0;
        double E_unit = 0.5 * (log((1.0 + r) / (1.0 - r)) / (2.0 * r) - 1.0);
        // Scaled J(Q_alpha) for MT on [-alpha, alpha]:
        double J_alpha = Q0_mt / alpha + alpha * Ia_mt;
        double base_prop = 1.0 - (J_alpha - 1.0) / 3.0;
        double max_Czd_to_beat_lam = (base_prop - LAM_C2) / ((gamma_thm3 / 3.0) * E_unit);
        printf("  %-18s | alpha=%.3f | J(alpha)=%.6f | base_c3=%.6f | E_unit=%.5f | max C_zd to beat Lam=%.5f\n",
               c0_names[i], alpha, J_alpha, base_prop, E_unit, max_Czd_to_beat_lam);
    }
    printf("  (Note: explicit C_zd in Selberg/Jutila is >= 1.0; beating Lamzouri requires C_zd < max_Czd above.)\n\n");
}

// Test 3: Extended-Support Kernel Q(t) on [-L, L] (L > 1) — Cheer-Goldston / Montgomery-Dyson Check
// Under Montgomery's Pair Correlation Conjecture (or unconditional bounds for L > 1):
// J_1(Q) = Q(0) + 2 int_0^1 t Q(t) dt + 2 int_1^L Q(t) dt  (if F(alpha) ~ 1 for alpha >= 1)
// Check whether Q = g * g on [-L, L] with Q(t) <= 0 on [1, L] can beat C_MT = 1.327499!
static void test_extended_support(void) {
    printf("=== TEST 3: Extended-Support (L > 1) Self-Convolution Q = g * g Sign-Change Check ===\n");
    // For any g supported on [-L/2, L/2] with int g = 1, Q = g * g has:
    //   J_uncond(Q) = Q(0) + 2 int_0^1 t Q(t) dt  (valid ONLY if Q(t) <= 0 for all t in [1, L]!)
    //   Wait: if Q(t) <= 0 for t in [1, L], then 2 int_0^1 Q(t) dt = 1 - 2 int_1^L Q(t) dt >= 1!
    //   Let's check the exact minimum of Q(0) + 2 int_0^1 t Q(t) dt + 2 int_1^L Q_+(t) dt
    //   versus Montgomery's PCC functional J_PCC(Q) = Q(0) + 2 int_0^1 t Q(t) dt + 2 int_1^L Q(t) dt!
    double Ls[4] = {1.0, 1.25, 1.5, 2.0};
    for (int li = 0; li < 4; li++) {
        double L = Ls[li];
        // Discretize g on [-L/2, L/2] with N=48 GL nodes and solve exact unconstrained PCC min:
        // J_PCC(g*g) = ||g||_2^2 + int int min(|u-v|, 1) g(u) g(v) du dv
        const int N = 48;
        double u[48], w[48], H[48 * 48], ones[48];
        build_gl(N, -0.5 * L, 0.5 * L, u, w);
        for (int i = 0; i < N; i++) {
            ones[i] = sqrt(w[i]);
            for (int j = 0; j < N; j++) {
                double d = fabs(u[i] - u[j]);
                double kern = (d < 1.0) ? d : 1.0;
                H[i * N + j] = ((i == j) ? 1.0 : 0.0) + sqrt(w[i] * w[j]) * kern;
            }
        }
        // Cholesky solve H x = ones
        double Lm[48 * 48] = {0}, y[48], x[48];
        int ok = 1;
        for (int i = 0; i < N && ok; i++) {
            for (int j = 0; j <= i; j++) {
                double s = H[i * N + j];
                for (int k = 0; k < j; k++) s -= Lm[i * N + k] * Lm[j * N + k];
                if (i == j) { if (s <= 0.0) { ok = 0; break; } Lm[i * N + j] = sqrt(s); }
                else Lm[i * N + j] = s / Lm[j * N + j];
            }
        }
        double denom = 0.0;
        if (ok) {
            for (int i = 0; i < N; i++) {
                double s = ones[i];
                for (int k = 0; k < i; k++) s -= Lm[i * N + k] * y[k];
                y[i] = s / Lm[i * N + i];
            }
            for (int i = N - 1; i >= 0; i--) {
                double s = y[i];
                for (int k = i + 1; k < N; k++) s -= Lm[k * N + i] * x[k];
                x[i] = s / Lm[i * N + i];
                denom += ones[i] * x[i];
            }
        }
        double J_pcc = ok ? (1.0 / denom) : -1.0;
        printf("  L = %.2f | J_PCC_min = %.9f (2 - J_PCC = %.6f, gain vs MT = %+.6f)\n",
               L, J_pcc, 2.0 - J_pcc, C_MT - J_pcc);
    }
}

int main(void) {
    test_theorem3_adversarial();
    test_zero_density_coupling();
    test_extended_support();
    return 0;
}
