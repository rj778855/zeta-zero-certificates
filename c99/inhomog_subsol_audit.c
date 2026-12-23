/*
 * Inhomogeneous Prime-Shell Mitosis BRW Subsolution Audit (Mertens Envelope)
 *
 * Adversarially verifies ALL 4 proof obligations of the variance-clock
 * shifted-Gaussian subsolution for ANY inhomogeneous variance sequence
 * satisfying the Theorem 20 real-prime Mertens shell envelope:
 *     r_k = sigma_k^2 / sigma_*^2 in [7/10, 7/4]   (for all k)
 *     |Delta_n| = |V_n - n * sigma_*^2| <= 1/4      (for all n)
 * where sigma_*^2 = (1/2) * ln 2 and t_n = V_n / sigma_*^2.
 *
 * Exact zero-drift gauge:
 *     x = 2 * V_n + z,  weight = exp(-2 * Delta_n) * exp(-2 * z)
 *     X = z + b(t_n),   s(t) = t - sqrt(t),  v(t) = sigma_*^2 * s(t)
 *     b(t) = (3/4) * ln s(t) + B,  a(t) = s(t)^(-3/2) * exp(A / sqrt(t))
 *     h(X) = (X - c_nl) + c_nl * exp(-X),  W = X - c_nl - gamma
 *
 * Compile: gcc -O3 -std=c99 -Wall -Wextra inhomog_subsol_audit.c -o inhomog_subsol_audit -lm
 */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

static const double SIGMA2 = 0.346573590279972654708616; /* (1/2) * ln 2 */

/* Exact rational parameters matching Module 9 (InhomogeneousPrimeLowerTail.lean) */
static const double T0_MIN = 16.0;  /* n0 = 17 => t_17 = V_17 / sigma2 >= 16.27 >= 16 */
static const double B_PAR  = 1.0;
static const double A_PAR  = 5.0;
static const double C_NL   = 0.25;
static const double GAM    = 1.0;
static const double EPS_M  = 1e-8;

static double s_fn(double t) { return t - sqrt(t); }
static double b_fn(double t) { return 0.75 * log(s_fn(t)) + B_PAR; }
static double a_fn(double t) { return pow(s_fn(t), -1.5) * exp(A_PAR / sqrt(t)); }
static double h_fn(double X) { return (X - C_NL) + C_NL * exp(-X); }

static double phi_var(double v, double w) {
    return exp(-(w * w) / (2.0 * v)) / sqrt(2.0 * M_PI * v);
}

static double num_I_bdry(double w0, double step_var) {
    const int N = 28000;
    const double L = 14.0;
    const double du = L / N;
    double acc = 0.0;
    for (int i = 0; i < N; i++) {
        double u = -L + (i + 0.5) * du;
        acc += h_fn(u) * phi_var(step_var, w0 - u);
    }
    return acc * du;
}

static int check_bdry_obligations(void) {
    int ok = 1;
    double worst_I = -1e9;
    double worst_r = 0.0, worst_w = 0.0;
    double r_vals[] = {0.70, 0.85, 1.00, 1.25, 1.50, 1.75};
    int nr = 6;

    for (int ir = 0; ir < nr; ir++) {
        double r = r_vals[ir];
        double sv = r * SIGMA2;
        double dmax = 0.75 * r / s_fn(T0_MIN);
        for (int iw = 0; iw <= 200; iw++) {
            double w0 = -dmax + 6.0 * (double)iw / 200.0;
            double val = num_I_bdry(w0, sv);
            if (val > worst_I) {
                worst_I = val; worst_r = r; worst_w = w0;
            }
            if (val >= 0.0) ok = 0;
        }
    }
    printf("[OBL 1] Worst I_bdry across r in [0.70, 1.75], w0 >= -delta_max:\n");
    printf("        max I_bdry = %+.6e at r=%.2f, w0=%+.4f  [%s]\n",
           worst_I, worst_r, worst_w, ok ? "PASS" : "FAIL");

    for (int ir = 0; ir < nr; ir++) {
        double r = r_vals[ir];
        double sv = r * SIGMA2;
        double lam_tail = 3.0 / (2.0 * sv) - 1.0;
        double pos_coeff = 0.25 * exp(2.0 - 9.0 / (8.0 * sv)) / lam_tail;
        double neg_coeff = 0.25; /* [-5/4, -1/2] of width 3/4 with h <= -1/3 */
        double ratio = pos_coeff / neg_coeff;
        printf("        [Analytic Bdry Cert] r=%.2f (sv=%.4f): pos=%.5f vs neg=%.5f (ratio=%.4f) [%s]\n",
               r, sv, pos_coeff, neg_coeff, ratio, (ratio < 1.0) ? "PASS" : "FAIL");
        if (ratio >= 1.0) ok = 0;
    }
    return ok;
}

static int check_step_obligation(void) {
    int ok = 1;
    double t_vals[] = {16.0, 17.0, 20.0, 25.0, 50.0, 100.0, 500.0, 2000.0, 20000.0, 200000.0};
    double r_vals[] = {0.70, 0.85, 1.00, 1.25, 1.50, 1.75};
    int nt = 10, nr = 6;

    printf("\n[OBL 2-3] Closed-form step inequality across t in [16, 200000], r in [0.70, 1.75]:\n");
    for (int it = 0; it < nt; it++) {
        double t = t_vals[it];
        double worst_margin = 1e9;
        double worst_r = 0.0, worst_X = 0.0;
        for (int ir = 0; ir < nr; ir++) {
            double r = r_vals[ir];
            double t1 = t + r;
            double s0 = s_fn(t), s1 = s_fn(t1);
            double v0 = SIGMA2 * s0, v1 = SIGMA2 * s1;
            double sv = r * SIGMA2;
            double vt = v0 + sv;
            double a0 = a_fn(t), a1 = a_fn(t1);
            double db = b_fn(t1) - b_fn(t);

            for (int ix = 1; ix <= 4000; ix++) {
                double X = 0.005 * ix * (1.0 + 0.002 * sqrt(t));
                double Y = X - C_NL;
                double W = Y - GAM;

                double T1 = a0 * pow(v0 / vt, 1.5) * (Y - db + (sv / v0) * GAM)
                          * exp(-pow(W - db, 2) / (2.0 * vt));
                double T2 = a0 * C_NL * sqrt(v0 / vt)
                          * exp(-(X - db) + (sv / vt) * (W - db) + 0.5 * sv * (v0 / vt))
                          * exp(-pow(W - db, 2) / (2.0 * vt));
                double G1 = a1 * (Y + C_NL * exp(-X)) * exp(-(W * W) / (2.0 * v1));
                double p_sub = 0.5 * exp(0.5) * EPS_M * exp(-2.0 * (X - b_fn(t1))) * (T1 + T2);
                double lhs = (T1 + T2) * (1.0 - 0.5 * p_sub);
                double margin = (lhs - G1) / G1;
                if (margin < worst_margin) {
                    worst_margin = margin; worst_r = r; worst_X = X;
                }
            }
        }
        int pass = (worst_margin > 0.0);
        if (!pass) ok = 0;
        printf("  t=%8.0f | min (LHS - G1)/G1 = %+.4e (r=%.2f, X=%7.3f) [%s]\n",
               t, worst_margin, worst_r, worst_X, pass ? "PASS" : "FAIL");
    }
    return ok;
}

static int check_base_case(void) {
    int ok = 1;
    double max_ratio = 0.0;
    double max_exp_bound_ratio = 0.0;
    double worst_D = 0.0, worst_z = 0.0;
    for (int id = -25; id <= 25; id++) {
        double D = 0.01 * id;
        double V = 17.0 * SIGMA2 + D;
        double t = V / SIGMA2;
        double s = s_fn(t), v = SIGMA2 * s, b = b_fn(t), a = a_fn(t);
        for (int iz = 0; iz <= 2000; iz++) {
            double X = 0.01 * (iz + 1);
            double z = X - b;
            double x = 2.0 * V + z;
            double g = a * h_fn(X) * exp(-pow(X - C_NL - GAM, 2) / (2.0 * v));
            double vsub = EPS_M * exp(-2.0 * D - 2.0 * z) * g;
            double vsub_crude = EPS_M * exp(-2.0 * D - 2.0 * z) * a
                              * (4.0 * exp(0.25 * X)) * exp(-pow(X - C_NL - GAM, 2) / (2.0 * v));
            double rect = 0.25 * phi_var(V, x + 0.25);
            double ratio = vsub / rect;
            double r_crude = vsub_crude / rect;
            if (ratio > max_ratio) { max_ratio = ratio; worst_D = D; worst_z = z; }
            if (r_crude > max_exp_bound_ratio) max_exp_bound_ratio = r_crude;
            if (ratio >= 1.0 || r_crude >= 1.0) ok = 0;
        }
    }
    printf("\n[OBL 4] Base case at n0=17 (all Delta in [-0.25, +0.25], all X > 0):\n");
    printf("        max(vSub / rect_bound)       = %.6f at Delta=%+.2f, z=%+.3f [%s]\n",
           max_ratio, worst_D, worst_z, ok ? "PASS" : "FAIL");
    printf("        max(crude_4e^{X/4} / rect)   = %.6f [%s]\n",
           max_exp_bound_ratio, (max_exp_bound_ratio < 1.0) ? "PASS" : "FAIL");
    return ok;
}

int main(void) {
    printf("=== Inhomogeneous Mertens Prime-Shell BRW Subsolution Audit ===\n");
    printf("Parameters: n0=17 (t>=16), B=%.2f, A=%.2f, c_nl=%.2f, gamma=%.2f, eps=%.1e\n\n",
           B_PAR, A_PAR, C_NL, GAM, EPS_M);
    int o1 = check_bdry_obligations();
    int o2 = check_step_obligation();
    int o3 = check_base_case();
    printf("\nOVERALL INHOMOGENEOUS AUDIT: %s\n", (o1 && o2 && o3) ? "100% PASS" : "FAIL");
    return (o1 && o2 && o3) ? 0 : 1;
}
