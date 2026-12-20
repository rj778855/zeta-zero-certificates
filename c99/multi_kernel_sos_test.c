// Multi-Kernel Audit: Multi-Kernel Sum-of-Squares Feasibility & Adversarial Audit (C99 + OpenMP)
// Offloaded to ARM64 Linux (ARM64).
// Tests:
//   Exp A: Exact spectrum of H = I + T on L^2([-1/2, 1/2]) & multi-channel SOS Q = sum_j f_j * ~f_j
//   Exp B: Bochner-PSD 1.31757 gap audit (coarse vs dense frequency grids + Q(1)=0)
//   Exp C: Multi-kernel adversarial counterexample check via fast_fourier_eval (3-periodic & L=7 cells)

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define C_MT 1.327499296320588
#define MAX_G 512

typedef struct {
    int G;
    double t[MAX_G];
    double wq[MAX_G];
} FourierGrid;

typedef struct {
    double x;
    double y;
    int m;
    int is_pair;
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

static double Q_kernel(int kid, double t) {
    double at = fabs(t);
    if (at >= 1.0) return 0.0;
    double L = 1.0 - at;
    if (kid == 1) {
        return L; // Fejer
    } else if (kid == 0) {
        double a = 1.41421356237309504880;
        double norm = a * sin(1.0 / a);
        return 0.5 * (L * cos(a * at) + sin(a * L) / a) / (norm * norm);
    } else {
        return L * (1.0 + 0.5 * cos(2.0 * M_PI * at)) + (3.0 / (4.0 * M_PI)) * sin(2.0 * M_PI * at);
    }
}

static void init_fourier_grid(FourierGrid *fg, int G, int n_k, const int *kids, const double *weights) {
    fg->G = G;
    double w_gl[MAX_G];
    build_gl(G, 0.0, 1.0, fg->t, w_gl);
    for (int g = 0; g < G; g++) {
        double q = 0.0;
        for (int c = 0; c < n_k; c++) q += weights[c] * Q_kernel(kids[c], fg->t[g]);
        fg->wq[g] = 2.0 * w_gl[g] * q;
    }
}

static double eval_S2_fast(const FourierGrid *fg, int nc, const Comp *comps) {
    int G = fg->G;
    double phi_r[MAX_G], phi_i[MAX_G];
    for (int g = 0; g < G; g++) { phi_r[g] = 0.0; phi_i[g] = 0.0; }
    for (int k = 0; k < nc; k++) {
        double x = comps[k].x, y = comps[k].y;
        double base_w = comps[k].is_pair ? (2.0 * comps[k].m) : (double)comps[k].m;
        double twopi_x = 2.0 * M_PI * x;
        double twopi_y = 2.0 * M_PI * y;
        for (int g = 0; g < G; g++) {
            double t = fg->t[g];
            double amp = comps[k].is_pair ? (base_w * cosh(twopi_y * t)) : base_w;
            double ang = twopi_x * t;
            phi_r[g] += amp * cos(ang);
            phi_i[g] -= amp * sin(ang);
        }
    }
    double s2 = 0.0;
    for (int g = 0; g < G; g++) {
        s2 += fg->wq[g] * (phi_r[g] * phi_r[g] + phi_i[g] * phi_i[g]);
    }
    return s2;
}

// Symmetric Jacobi eigensolver for small dense matrices (n <= 128)
static void jacobi_eigen(int n, double *A, double *eigvals) {
    for (int sweep = 0; sweep < 80; sweep++) {
        double max_off = 0.0;
        for (int p = 0; p < n; p++) {
            for (int q = p + 1; q < n; q++) {
                double apq = A[p * n + q];
                if (fabs(apq) > max_off) max_off = fabs(apq);
                if (fabs(apq) < 1e-15) continue;
                double app = A[p * n + p], aqq = A[q * n + q];
                double tau = (aqq - app) / (2.0 * apq);
                double t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau * tau)))
                                        : (-1.0 / (-tau + sqrt(1.0 + tau * tau)));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                A[p * n + p] = app - t * apq;
                A[q * n + q] = aqq + t * apq;
                A[p * n + q] = 0.0;
                A[q * n + p] = 0.0;
                for (int r = 0; r < n; r++) {
                    if (r == p || r == q) continue;
                    double arp = A[r * n + p], arq = A[r * n + q];
                    A[r * n + p] = A[p * n + r] = c * arp - s * arq;
                    A[r * n + q] = A[q * n + r] = s * arp + c * arq;
                }
            }
        }
        if (max_off < 1e-14) break;
    }
    for (int i = 0; i < n; i++) eigvals[i] = A[i * n + i];
    // sort ascending
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (eigvals[j] < eigvals[i]) {
                double tmp = eigvals[i]; eigvals[i] = eigvals[j]; eigvals[j] = tmp;
            }
        }
    }
}

// Cholesky solve for SPD matrix H x = b
static int cholesky_solve(int n, const double *H, const double *b, double *x) {
    double *L = (double *)calloc((size_t)n * n, sizeof(double));
    for (int i = 0; i < n; i++) {
        for (int j = 0; j <= i; j++) {
            double s = H[i * n + j];
            for (int k = 0; k < j; k++) s -= L[i * n + k] * L[j * n + k];
            if (i == j) {
                if (s <= 0.0) { free(L); return -1; }
                L[i * n + j] = sqrt(s);
            } else {
                L[i * n + j] = s / L[j * n + j];
            }
        }
    }
    double *y = (double *)malloc((size_t)n * sizeof(double));
    for (int i = 0; i < n; i++) {
        double s = b[i];
        for (int k = 0; k < i; k++) s -= L[i * n + k] * y[k];
        y[i] = s / L[i * n + i];
    }
    for (int i = n - 1; i >= 0; i--) {
        double s = y[i];
        for (int k = i + 1; k < n; k++) s -= L[k * n + i] * x[k];
        x[i] = s / L[i * n + i];
    }
    free(y); free(L);
    return 0;
}

static unsigned long long rng_state = 88172645463325252ULL;
static double rand_uniform(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return (double)(rng_state >> 11) * (1.0 / 9007199254740992.0);
}

// ================= EXPERIMENT A: Spectral & Multi-Channel SOS Test =================
static void run_exp_A(void) {
    printf("=== EXPERIMENT A: Multi-Channel SOS Q = sum_j f_j * ~f_j on L^2([-1/2, 1/2]) ===\n");
    const int N = 64;
    double u[64], w[64];
    build_gl(N, -0.5, 0.5, u, w);

    // Symmetrized quadrature operator H_ij = delta_ij + sqrt(w_i w_j) |u_i - u_j|
    // Note: for v_i = sqrt(w_i) f(u_i), v^T H v = ||f||_2^2 + int int |u-v| f(u) f(v) du dv = J(f * ~f).
    double H[64 * 64], H_copy[64 * 64], eig[64];
    double ones[64], sol[64];
    for (int i = 0; i < N; i++) {
        ones[i] = sqrt(w[i]);
        for (int j = 0; j < N; j++) {
            double val = ((i == j) ? 1.0 : 0.0) + sqrt(w[i] * w[j]) * fabs(u[i] - u[j]);
            H[i * N + j] = val;
            H_copy[i * N + j] = val;
        }
    }
    jacobi_eigen(N, H_copy, eig);
    int chol_ok = cholesky_solve(N, H, ones, sol);
    double denom = 0.0;
    for (int i = 0; i < N; i++) denom += ones[i] * sol[i];
    double c_exact = 1.0 / denom;

    printf("  Operator H = I + T (N=%d GL): Cholesky=%s\n", N, chol_ok == 0 ? "SPD (strictly > 0)" : "FAIL");
    printf("  Eigenvalues: lambda_min = %.12f, lambda_2 = %.12f, lambda_max = %.12f\n",
           eig[0], eig[1], eig[N - 1]);
    printf("  Poincare lower bound on zero-mean subspace: 1 - 2/pi^2 = %.12f\n", 1.0 - 2.0 / (M_PI * M_PI));
    printf("  Exact single-channel min J = 1 / <1, H^-1 1> = %.15f (|err vs C_MT| = %.3e)\n",
           c_exact, fabs(c_exact - C_MT));

    // Multi-channel randomized SOS test (R = 1, 2, 4, 8 channels, general non-even f_j)
    int Rs[4] = {1, 2, 4, 8};
    for (int ri = 0; ri < 4; ri++) {
        int R = Rs[ri];
        double best_J = 1e9;
        for (int trial = 0; trial < 5000; trial++) {
            double sum_J = 0.0, sum_I0_sq = 0.0;
            for (int ch = 0; ch < R; ch++) {
                double v[64];
                double I0 = 0.0;
                // Mix of random perturbation around optimal MT mode + pure zero-mean / odd modes
                double alpha = (ch == 0) ? 1.0 : (0.5 * (rand_uniform() - 0.5));
                double beta  = 0.2 * (rand_uniform() - 0.5);
                for (int i = 0; i < N; i++) {
                    double noise = (rand_uniform() - 0.5) * 0.3;
                    v[i] = alpha * sol[i] + beta * sqrt(w[i]) * sin(2.0 * M_PI * u[i]) + noise * sqrt(w[i]);
                    I0 += ones[i] * v[i];
                }
                if (ch == R - 1 && R > 1 && (trial % 2 == 0)) {
                    // Force last channel to be strictly zero-mean (I0 = 0)
                    for (int i = 0; i < N; i++) v[i] -= I0 * ones[i];
                    I0 = 0.0;
                }
                double Jch = 0.0;
                for (int i = 0; i < N; i++) {
                    double hv = 0.0;
                    for (int j = 0; j < N; j++) hv += H[i * N + j] * v[j];
                    Jch += v[i] * hv;
                }
                sum_J += Jch;
                sum_I0_sq += I0 * I0;
            }
            if (sum_I0_sq > 1e-12) {
                double Jtot = sum_J / sum_I0_sq;
                if (Jtot < best_J) best_J = Jtot;
            }
        }
        printf("  Multi-channel R=%d (5000 trials, non-even + zero-mean): min J = %.12f (J - C_MT = %+.3e)\n",
               R, best_J, best_J - C_MT);
    }
    printf("\n");
}

// ================= EXPERIMENT B: Bochner-PSD 1.31757 Gap Audit =================
static void legendre_all(int deg, double x, double *P) {
    P[0] = 1.0;
    if (deg >= 1) P[1] = x;
    for (int k = 2; k <= deg; k++) {
        P[k] = ((2.0 * k - 1.0) * x * P[k - 1] - (k - 1.0) * P[k - 2]) / (double)k;
    }
}

static void audit_bochner_grid(const char *label, int M, double xi_max, int n_xi, int enforce_q1_zero) {
    const int nq = 64;
    double aq[64], wq[64];
    build_gl(nq, 0.0, 1.0, aq, wq);

    // Precompute Legendre basis P_k(2*aq - 1)
    double Pq[64 * 16];
    for (int j = 0; j < nq; j++) {
        double tmp[16];
        legendre_all(M - 1, 2.0 * aq[j] - 1.0, tmp);
        for (int k = 0; k < M; k++) Pq[j * M + k] = tmp[k];
    }

    // Objective grad: J(Q) = Q(0) + 2 int_0^1 alpha Q(alpha) d alpha
    // c[0] = 0.5 fixes Q_hat(0) = 1.
    double obj[16];
    for (int k = 0; k < M; k++) {
        double p0 = (k % 2 == 0) ? 1.0 : -1.0;
        double ia = (k == 0) ? 1.0 : ((k == 1) ? (1.0 / 3.0) : 0.0);
        obj[k] = p0 + ia;
    }

    // Precompute Fourier matrix F[r, k] = 2 int_0^1 cos(2 pi xi_r alpha) P_k(2 alpha - 1) d alpha
    double *F = (double *)malloc((size_t)n_xi * M * sizeof(double));
    for (int r = 0; r < n_xi; r++) {
        double xi = 0.05 + (xi_max - 0.05) * (double)r / (double)(n_xi - 1);
        for (int k = 0; k < M; k++) {
            double s = 0.0;
            for (int j = 0; j < nq; j++) s += wq[j] * cos(2.0 * M_PI * xi * aq[j]) * Pq[j * M + k];
            F[r * M + k] = 2.0 * s;
        }
    }

    // Start from Fejer: Q(alpha) = 1 - alpha = 0.5 * P_0 - 0.5 * P_1
    double c[16] = {0};
    c[0] = 0.5; c[1] = -0.5;

    // Augmented quadratic penalty on negative Q_hat(xi) and Q(1)
    double rho = 100.0;
    for (int outer = 0; outer < 6; outer++) {
        double lr = 1e-3 / (1.0 + 0.05 * rho);
        for (int it = 0; it < 4000; it++) {
            double g[16];
            for (int k = 0; k < M; k++) g[k] = obj[k];
            for (int r = 0; r < n_xi; r++) {
                double qh = 0.0;
                for (int k = 0; k < M; k++) qh += F[r * M + k] * c[k];
                if (qh < 0.0) {
                    for (int k = 1; k < M; k++) g[k] += 2.0 * rho * qh * F[r * M + k];
                }
            }
            // Q(1) = sum_k c_k (since P_k(1) = 1)
            double q1 = 0.0;
            for (int k = 0; k < M; k++) q1 += c[k];
            if (enforce_q1_zero) {
                for (int k = 1; k < M; k++) g[k] += 2.0 * rho * q1;
            } else if (q1 < 0.0) {
                for (int k = 1; k < M; k++) g[k] += 2.0 * rho * q1;
            }
            for (int k = 1; k < M; k++) c[k] -= lr * g[k];
        }
        rho *= 4.0;
    }

    double J = 0.0, Q0 = 0.0, Q1 = 0.0;
    for (int k = 0; k < M; k++) {
        J += obj[k] * c[k];
        Q0 += ((k % 2 == 0) ? 1.0 : -1.0) * c[k];
        Q1 += c[k];
    }

    // Independent dense audit of Q_hat(xi) on xi in [0.01, 500] (10,000 points)
    double min_qh_in = 1e9, min_qh_all = 1e9, worst_xi = 0.0;
    #pragma omp parallel for reduction(min:min_qh_in, min_qh_all)
    for (int r = 0; r < 10000; r++) {
        double xi = 0.01 + 499.99 * (double)r / 9999.0;
        double qh = 0.0;
        for (int j = 0; j < nq; j++) {
            double qa = 0.0;
            for (int k = 0; k < M; k++) qa += c[k] * Pq[j * M + k];
            qh += 2.0 * wq[j] * cos(2.0 * M_PI * xi * aq[j]) * qa;
        }
        if (xi <= xi_max && qh < min_qh_in) min_qh_in = qh;
        if (qh < min_qh_all) min_qh_all = qh;
    }
    // Find worst_xi sequentially for reporting
    double best_neg = 1e9;
    for (int r = 0; r < 10000; r++) {
        double xi = 0.01 + 499.99 * (double)r / 9999.0;
        double qh = 0.0;
        for (int j = 0; j < nq; j++) {
            double qa = 0.0;
            for (int k = 0; k < M; k++) qa += c[k] * Pq[j * M + k];
            qh += 2.0 * wq[j] * cos(2.0 * M_PI * xi * aq[j]) * qa;
        }
        if (qh < best_neg) { best_neg = qh; worst_xi = xi; }
    }

    printf("  [%s]\n", label);
    printf("    J = %.9f (vs C_MT=%.9f, diff=%+.6f) | Q(0) = %.6f | Q(1) = %+.6f\n",
           J, C_MT, J - C_MT, Q0, Q1);
    printf("    min Q_hat(in-grid <=%.0f) = %+.3e | min Q_hat(audit <=500) = %+.3e (at xi=%.2f)\n",
           xi_max, min_qh_in, min_qh_all, worst_xi);
    free(F);
}

static void run_exp_B(void) {
    printf("=== EXPERIMENT B: Bochner-PSD 1.31757 Gap Audit ===\n");
    audit_bochner_grid("Coarse grid xi<=20, Q(1)>=0 (repro)", 10, 20.0, 200, 0);
    audit_bochner_grid("Medium grid xi<=80, Q(1)>=0        ", 10, 80.0, 800, 0);
    audit_bochner_grid("Strict grid xi<=250, Q(1)=0        ", 10, 250.0, 2000, 1);
    printf("\n");
}

// ================= EXPERIMENT C: Adversarial Counterexample Check =================
static void run_exp_C(void) {
    printf("=== EXPERIMENT C: Multi-Kernel Adversarial Counterexample Check (fast_fourier_eval) ===\n");
    // Build finite 3-periodic cell (K=12, N=120, X=24) and L=7 cell (K=8, N=192, X=32)
    double y3 = (3.0 / (2.0 * M_PI)) * log(1.0 + sqrt(2.0));
    double a3 = (3.0 / (2.0 * M_PI)) * acos(-sqrt(2.0) / 4.0);
    double eps = 0.005;

    Comp z3[128];
    int nc3 = 0, K3 = 12;
    for (int k = 0; k < K3; k++) {
        double s = 3.0 * k;
        z3[nc3++] = (Comp){ s,      y3,  1, 1 };
        z3[nc3++] = (Comp){ s + a3, eps, 2, 1 };
        z3[nc3++] = (Comp){ s - a3, eps, 2, 1 };
    }
    int N3 = 10 * K3, X3 = 2 * K3;

    Comp z7[128];
    int nc7 = 0, K7 = 8;
    for (int k = 0; k < K7; k++) {
        double s = 7.0 * k;
        z7[nc7++] = (Comp){ s,              eps,        2, 1 };
        z7[nc7++] = (Comp){ s + 2.94358425, 0.22646537, 2, 1 };
        z7[nc7++] = (Comp){ s - 2.94358425, 0.22646537, 2, 1 };
        z7[nc7++] = (Comp){ s + 1.13070759, 0.17971551, 2, 1 };
        z7[nc7++] = (Comp){ s - 1.13070759, 0.17971551, 2, 1 };
        z7[nc7++] = (Comp){ s + 2.03359488, 0.49453554, 1, 1 };
        z7[nc7++] = (Comp){ s - 2.03359488, 0.49453554, 1, 1 };
    }
    int N7 = 24 * K7, X7 = 4 * K7;

    const char *names[5] = {
        "Single MT (w=[1,0,0])",
        "Single Fejer (w=[0,1,0])",
        "Mix 50% MT + 50% Fejer",
        "Mix 80% MT + 15% Fejer + 5% Hann",
        "Mix 50% MT + 50% Hann"
    };
    double weights[5][3] = {
        {1.0, 0.0, 0.0},
        {0.0, 1.0, 0.0},
        {0.5, 0.5, 0.0},
        {0.8, 0.15, 0.05},
        {0.5, 0.0, 0.5}
    };
    int kids[3] = {0, 1, 2};

    // Precompute J(Q_j) by 64-pt GL
    double tgl[64], wgl[64];
    build_gl(64, 0.0, 1.0, tgl, wgl);
    double J_base[3], Q0_base[3];
    for (int k = 0; k < 3; k++) {
        Q0_base[k] = Q_kernel(k, 0.0);
        double ia = 0.0;
        for (int g = 0; g < 64; g++) ia += 2.0 * wgl[g] * tgl[g] * Q_kernel(k, tgl[g]);
        J_base[k] = Q0_base[k] + ia;
    }

    for (int c = 0; c < 5; c++) {
        double Q0 = 0.0, J = 0.0;
        for (int k = 0; k < 3; k++) { Q0 += weights[c][k] * Q0_base[k]; J += weights[c][k] * J_base[k]; }
        FourierGrid fg3, fg7;
        init_fourier_grid(&fg3, 256, 3, kids, weights[c]);
        init_fourier_grid(&fg7, 320, 3, kids, weights[c]);
        double s2_3 = eval_S2_fast(&fg3, nc3, z3);
        double s2_7 = eval_S2_fast(&fg7, nc7, z7);
        double ceff3 = (s2_3 - N3) / (double)(N3 - X3);
        double ceff7 = (s2_7 - N7) / (double)(N7 - X7);
        double thm1  = (50.0 * Q0 - 15.0) / 12.0;
        double thm2  = (144.0 * Q0 - 42.0) / 35.0;
        printf("  %-34s | J=%.6f | Q0=%.5f | L3=%.5f (thm1=%.5f) | L7=%.5f (thm2=%.5f)\n",
               names[c], J, Q0, ceff3, thm1, ceff7, thm2);
    }
}

int main(void) {
    run_exp_A();
    run_exp_B();
    run_exp_C();
    return 0;
}
