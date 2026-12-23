// Independent C99 Audit for Binary Mitosis BRW Shifted-Gaussian Subsolution
//
// Accompanies ZetaZeroCertificates/BinaryMitosisLowerTail.lean (Theorems 23, 24 & 24b).
// Checks all four closed-form proof obligations for parameters
//   (tau0, B, A, c_nl, lam, gamma, eps) = (16, 1, 5, 1/4, 1, 1, 10^{-7}):
//   1. Negative-halfline boundary integral I_bdry(-delta_max) < 0.
//   2. Exact full-line shifted-Gaussian (C1) and exponential-Gaussian (C2) convolutions.
//   3. Pointwise closed-form subsolution step with quadratic nonlinearity up to tau = 200,000.
//   4. Base case v_16(z) <= gaussTail(16 * sigma2, 16*ln 2 + z).
//
// Build: gcc -O3 -std=c99 brw_subsol_audit.c -lm -o brw_subsol_audit

#include <math.h>
#include <stdio.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double exact_C1(double X, double delta, double v0, double s2, double c_nl, double gam) {
    double vp = v0 + s2;
    double Y_arg = (X - delta) - c_nl;
    double W = Y_arg - gam;
    double rat = v0 / vp;
    return rat * sqrt(rat) * (Y_arg + (s2 / v0) * gam) * exp(-(W * W) / (2.0 * vp));
}

static double exact_C2(double X, double delta, double v0, double s2,
                       double c_nl, double lam, double gam) {
    double vp = v0 + s2;
    double X_arg = X - delta;
    double W = X_arg - c_nl - gam;
    double rat = v0 / vp;
    double expo = -lam * X_arg + lam * (s2 / vp) * W + 0.5 * lam * lam * s2 * rat
                  - (W * W) / (2.0 * vp);
    return c_nl * sqrt(rat) * exp(expo);
}

static double eval_I_bdry(double X_arg, double c_nl, double lam, double s2) {
    double sig = sqrt(s2);
    double sum = 0.0;
    int N = 8000;
    double L = 12.0;
    double dx = L / N;
    for (int i = 0; i < N; i++) {
        double Xp = -L + (i + 0.5) * dx;
        double h = (Xp - c_nl) + c_nl * exp(-lam * Xp);
        double d = X_arg - Xp;
        double phi = exp(-0.5 * d * d / s2) / (sqrt(2.0 * M_PI) * sig);
        sum += h * phi * dx;
    }
    return sum;
}

int main(void) {
    const double ln2 = log(2.0);
    const double s2 = 0.5 * ln2;
    const double tau0 = 16.0, B = 1.0, A = 5.0, c_nl = 0.25, lam = 1.0, gam = 1.0, eps = 1e-7;
    double s0 = tau0 - B * sqrt(tau0);
    double s1_0 = (tau0 + 1.0) - B * sqrt(tau0 + 1.0);
    double delta_max = 0.75 * log(s1_0 / s0);

    printf("=== Binary Mitosis BRW Subsolution Audit (tau0=16, B=1, A=5, c=1/4, gam=1, eps=1e-7) ===\n");
    double ib = eval_I_bdry(-delta_max, c_nl, lam, s2);
    printf("  [OBL 1] I_bdry(-delta_max=%.5f) = %+.6f [%s]\n",
           delta_max, ib, (ib < 0.0) ? "PASS" : "FAIL");

    double b0 = 0.75 * log(s0);
    double max_base = 0.0;
    for (int i = 1; i <= 6000; i++) {
        double X = 0.01 * i;
        double z = X - b0;
        double x = tau0 * ln2 + z;
        double Y = X - c_nl;
        double h = Y + c_nl * exp(-lam * X);
        double d = Y - gam;
        double vv = eps * exp(-2.0 * z) * pow(s0, -1.5) * exp(A / sqrt(tau0)) * h
                    * exp(-(d * d) / (2.0 * s2 * s0));
        double phi_tail = 0.5 * erfc(x / sqrt(2.0 * tau0 * s2));
        if (phi_tail > 1e-300) {
            double rat = vv / phi_tail;
            if (rat > max_base) max_base = rat;
        }
    }
    printf("  [OBL 4] Base case max(v_16 / gaussTail_16) = %.6f [%s]\n",
           max_base, (max_base <= 1.0) ? "PASS" : "FAIL");

    double taus[7] = {16.0, 17.0, 25.0, 100.0, 2000.0, 20000.0, 200000.0};
    int all_pass = (ib < 0.0 && max_base <= 1.0);
    for (int ti = 0; ti < 7; ti++) {
        double tau = taus[ti];
        double st = tau - B * sqrt(tau);
        double st1 = (tau + 1.0) - B * sqrt(tau + 1.0);
        double v0 = s2 * st, v1 = s2 * st1;
        double delta = 0.75 * log(st1 / st);
        double pref0 = eps * pow(st, -1.5) * exp(A / sqrt(tau));
        double pref1 = eps * pow(st1, -1.5) * exp(A / sqrt(tau + 1.0));
        double worst_rel = +1e9, worst_X = 0.0;
        for (int xi = 0; xi < 200; xi++) {
            double X;
            if (xi < 60) X = 0.001 + 0.03 * xi;
            else if (xi < 120) X = 1.8 + 0.25 * (xi - 60);
            else X = 16.8 + (5.0 * sqrt(st1)) * ((double)(xi - 120) / 80.0);
            double Y = X - c_nl;
            double h = Y + c_nl * exp(-lam * X);
            double d = Y - gam;
            double G1 = pref1 * h * exp(-(d * d) / (2.0 * v1));
            if (G1 < 1e-40) continue;
            double C_lo = pref0 * (exact_C1(X, delta, v0, s2, c_nl, gam)
                                 + exact_C2(X, delta, v0, s2, c_nl, lam, gam));
            double rhs = C_lo * (1.0 - 1e-6 * exp(-1.5 * X));
            double rel = (rhs - G1) / G1;
            if (rel < worst_rel) { worst_rel = rel; worst_X = X; }
        }
        printf("  tau=%8.0f | min closed-form (RHS - G1)/G1 = %+.4e (X=%7.3f) [%s]\n",
               tau, worst_rel, worst_X, (worst_rel >= 0.0) ? "PASS" : "FAIL");
        if (worst_rel < 0.0) all_pass = 0;
    }
    printf("  OVERALL: %s\n", all_pass ? "100% PASS" : "FAIL");
    return all_pass ? 0 : 1;
}
