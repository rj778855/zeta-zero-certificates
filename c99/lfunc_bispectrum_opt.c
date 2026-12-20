// Zeta Zero Certificates: 3-Level Katz-Sarnak Cumulants & High-Order Central Vanishing Bounds
// for Symplectic (USp) and Orthogonal (SO_even, SO_odd) L-Function Families (C99 + OpenMP on ARM64 Linux)
//
// Exact determinantal projection representation on L^2([0, inf)):
//   K_G = 1_{[0, 1/2]}(t) in cosine-Fourier space (SO_even, sgn = +1)
//                         or sine-Fourier space   (USp & SO_odd non-central, sgn = -1).
//   For even phi(x) = |g_hat(x)|^2 >= 0 with phi(0) = int phi_hat = 1 and supp(phi_hat) in [-sigma, sigma]:
//     (M_phi f)^_G(t) = int_0^inf (phi_hat(t - s) + sgn * phi_hat(t + s)) f^_G(s) ds
//   Cumulants of D_1(L; phi) = 2 * sum_{gamma_j > 0} phi(gamma_j) (plus 1 for SO_odd):
//     kappa_1 = 2 * Tr(K_G M_phi) = phi_hat(0) + (sgn / 2) * int_{-1}^1 phi_hat(t) dt
//     kappa_2 = 4 * Tr(K_G M_phi (I - K_G) M_phi)
//     kappa_3 = 8 * (Tr(K_G M_phi^3) - 3 Tr(K_G M_phi K_G M_phi^2) + 2 Tr((K_G M_phi)^3))

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

// Evaluate phi_hat = g * g on [-sigma, sigma] where g is even polynomial on [-sigma/2, sigma/2]
// g(u) = sum_{k=0}^{D-1} c_k * (2u/sigma)^{2k}, normalized so int_{-sigma/2}^{sigma/2} g(u) du = 1.
static void normalize_g(int D, double sigma, double *c) {
    // int_{-sigma/2}^{sigma/2} (2u/sigma)^{2k} du = sigma / (2k + 1)
    double I0 = 0.0;
    for (int k = 0; k < D; k++) I0 += c[k] * sigma / (2.0 * k + 1.0);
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

// Compute phi_hat(t) = (g * g)(t) = int_{-a}^{a} g(u) g(t - u) du on [-sigma, sigma]
// Overlap interval for u: [max(-a, t-a), min(a, t+a)]
static double eval_phi_hat(int D, double sigma, const double *c, double t) {
    double at = fabs(t);
    if (at >= sigma) return 0.0;
    double a = 0.5 * sigma;
    double lo = at - a, hi = a; // exact overlap for t >= 0
    // 16-point Gauss-Legendre on [lo, hi] (exact for deg <= 31 polynomials!)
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

// Compute exact cumulants (kappa_1, kappa_2, kappa_3) via midpoint discretization of M_phi on [0, L_max]
// Note: K_G projects onto [0, 1/2], and M_phi maps [0, 1/2] into [0, 1/2 + sigma],
// and M_phi^2 maps [0, 1/2] into [0, 1/2 + 2*sigma]. So L_max = 0.5 + 2*sigma is 100% EXACT (no truncation)!
static void compute_cumulants(int D, double sigma, const double *c, int sgn, int N_in,
                              double *k1_out, double *k2_out, double *k3_out) {
    // Grid spacing h = 0.5 / N_in so [0, 1/2] has exactly N_in cells!
    double h = 0.5 / (double)N_in;
    int N_tot = N_in + (int)ceil(sigma / h) + 2; // enough for M_phi([0, 1/2])!
    // Wait: for Tr(K M^3) = Tr((K M) M (M K)), intermediate indices only go up to 0.5 + sigma!
    // Let's verify: (K M^3 K)_ij = sum_{a, b} M_{ia} M_{ab} M_{bj}. Since i <= 0.5 and M_{ia} = 0 for |i-a| >= sigma,
    // a <= 0.5 + sigma and b <= 0.5 + sigma! So N_tot = N_in + ceil(sigma/h) + 2 is 100% EXACT!

    double *M = (double *)calloc((size_t)N_tot * N_tot, sizeof(double));
    for (int i = 0; i < N_tot; i++) {
        double ti = (i + 0.5) * h;
        for (int j = 0; j < N_tot; j++) {
            double tj = (j + 0.5) * h;
            double v = eval_phi_hat(D, sigma, c, ti - tj) + sgn * eval_phi_hat(D, sigma, c, ti + tj);
            M[i * N_tot + j] = h * v;
        }
    }

    // k1 = 2 * Tr(K M)
    double tr_KM = 0.0;
    for (int i = 0; i < N_in; i++) tr_KM += M[i * N_tot + i];
    *k1_out = 2.0 * tr_KM;

    // k2 = 4 * Tr(K M (I - K) M) = 4 * sum_{i < N_in} sum_{a >= N_in} M_{ia}^2
    double tr_k2 = 0.0;
    for (int i = 0; i < N_in; i++) {
        for (int a = N_in; a < N_tot; a++) {
            double mia = M[i * N_tot + a];
            tr_k2 += mia * mia;
        }
    }
    *k2_out = 4.0 * tr_k2;

    // k3 = 8 * (Tr(K M^3) - 3 Tr(K M K M^2) + 2 Tr((K M)^3))
    // Simplify algebraically using P = K, Q = I - K:
    //   Tr(P M^3) = Tr(P M (P + Q) M (P + Q) M P)
    //             = Tr((PMP)^3) + 2 Tr(PMP * PMQ * QMP) + Tr(PMQ * QMQ * QMP)
    //   Tr(P M P M^2) = Tr((PMP)^3) + Tr(PMP * PMQ * QMP)
    // Therefore:
    //   Tr(P M^3) - 3 Tr(P M P M^2) + 2 Tr((P M P)^3)
    //   = Tr(PMQ * QMQ * QMP) - Tr(PMP * PMQ * QMP) !!
    // WHOA!! Look how clean AND numerically cancellation-free that identity is!
    // Let B_{ab} = sum_{i < N_in} M_{ia} M_{ib} for a, b >= N_in (size N_out x N_out)
    // Let C_{ij} = sum_{a >= N_in} M_{ia} M_{ja} for i, j < N_in (size N_in x N_in)
    // Then:
    //   Term 1: Tr(PMQ * QMQ * QMP) = sum_{a, b >= N_in} B_{ab} * M_{ab}
    //   Term 2: Tr(PMP * PMQ * QMP) = sum_{i, j < N_in} C_{ij} * M_{ij}
    double term1 = 0.0;
    for (int a = N_in; a < N_tot; a++) {
        for (int b = N_in; b < N_tot; b++) {
            double mab = M[a * N_tot + b];
            if (fabs(mab) < 1e-18) continue;
            double bab = 0.0;
            for (int i = 0; i < N_in; i++) bab += M[i * N_tot + a] * M[i * N_tot + b];
            term1 += bab * mab;
        }
    }
    double term2 = 0.0;
    for (int i = 0; i < N_in; i++) {
        for (int j = 0; j < N_in; j++) {
            double mij = M[i * N_tot + j];
            if (fabs(mij) < 1e-18) continue;
            double cij = 0.0;
            for (int a = N_in; a < N_tot; a++) cij += M[i * N_tot + a] * M[j * N_tot + a];
            term2 += cij * mij;
        }
    }
    *k3_out = 8.0 * (term1 - term2);
    free(M);
}

// Compute 3rd raw moment E[X^3] = k1^3 + 3*k1*k2 + k3, and 2nd raw moment E[X^2] = k1^2 + k2
// For USp and SO_odd (shifted by -1), X = D_1 (or D_1 - 1), which has sgn = -1.
// For SO_even, X = D_1, which has sgn = +1.
static double eval_moment3(int D, double sigma, const double *c, int sgn, int N_in,
                           double *m1_out, double *m2_out, double *k3_out) {
    double k1, k2, k3;
    compute_cumulants(D, sigma, c, sgn, N_in, &k1, &k2, &k3);
    if (m1_out) *m1_out = k1;
    if (m2_out) *m2_out = k1 * k1 + k2;
    if (k3_out) *k3_out = k3;
    return k1 * k1 * k1 + 3.0 * k1 * k2 + k3;
}

int main(void) {
    printf("=== STEP 1: Sanity Check — Hughes-Miller Gaussian Theorem (sigma <= 1/3 => k3 == 0) ===\n");
    double c_fejer[1] = {1.0};
    double sigs[4] = {0.30, 1.0/3.0, 0.50, 2.0/3.0};
    for (int s = 0; s < 4; s++) {
        double sig = sigs[s];
        double c[1] = {1.0};
        normalize_g(1, sig, c);
        double k1p, k2p, k3p, k1m, k2m, k3m;
        compute_cumulants(1, sig, c, +1, 80, &k1p, &k2p, &k3p);
        compute_cumulants(1, sig, c, -1, 80, &k1m, &k2m, &k3m);
        printf("  Fejer sigma=%.4f | SO+: k1=%.6f k2=%.6f k3=%+.6e | USp/SO-: k1=%.6f k2=%.6f k3=%+.6e\n",
               sig, k1p, k2p, k3p, k1m, k2m, k3m);
    }

    printf("\n=== STEP 2: 1-Level (sigma=2) vs 2-Level (sigma=1) vs 3-Level (sigma=1/2, 2/3) ===\n");
    printf("Optimizing even polynomial g(u) = c0 + c1*(2u/sig)^2 + c2*(2u/sig)^4 (phi_hat = g*g >= 0):\n");

    // Compare Fejer vs Optimized deg-4 g for:
    //   (a) USp / SO_odd (sgn = -1): bounds on P(m0 >= 2) [USp], P(m0 >= 3) [SO_odd], P(m0 >= 4) [USp]
    //   (b) SO_even      (sgn = +1): bounds on P(m0 >= 2), P(m0 >= 4)
    int sgns[2] = {-1, +1};
    const char *gnames[2] = {"USp / SO_odd(m0-1)", "SO_even"};

    for (int gi = 0; gi < 2; gi++) {
        int sgn = sgns[gi];
        printf("\n--- Family: %s (sgn = %+d) ---\n", gnames[gi], sgn);

        // 1-level at sigma = 2 (optimal ILS/Fejer reference):
        // For Fejer at sigma=2: phi_hat(t) = (1 - |t|/2)/2? Wait: phi(0)=1 => int_{-2}^2 phi_hat = 1 => phi_hat(t) = 0.5*(1 - |t|/2).
        // For sgn=-1: k1 = 0.5 - 0.5 * (2 * int_0^1 0.5*(1 - t/2) dt) = 0.5 - 0.5 * 0.75 = 0.125? Let's compute exact with N=80!
        double c1[1] = {1.0}; normalize_g(1, 2.0, c1);
        double k1_s2, k2_s2, k3_s2;
        compute_cumulants(1, 2.0, c1, sgn, 80, &k1_s2, &k2_s2, &k3_s2);
        // Optimize deg-3 g for 1-level at sigma = 2:
        double best_k1_s2 = k1_s2;
        for (int i1 = -30; i1 <= 30; i1++) {
            for (int i2 = -20; i2 <= 20; i2++) {
                double cc[3] = {1.0, 0.1 * i1, 0.1 * i2};
                double I0 = cc[0]*2.0 + cc[1]*2.0/3.0 + cc[2]*2.0/5.0;
                if (fabs(I0) < 0.05) continue;
                normalize_g(3, 2.0, cc);
                double p0 = eval_phi_hat(3, 2.0, cc, 0.0);
                // int_{-1}^1 phi_hat(t) dt via 32-pt midpoint
                double i11 = 0.0;
                for (int j = 0; j < 64; j++) i11 += (1.0/64.0) * 2.0 * eval_phi_hat(3, 2.0, cc, (j + 0.5)/64.0);
                double val = p0 + 0.5 * sgn * i11;
                if (val < best_k1_s2) best_k1_s2 = val;
            }
        }
        printf("  1-level (sigma=2.0, opt): E[X]   = %.6f  => P(X>=2)<=%.5f, P(X>=4)<=%.5f\n",
               best_k1_s2, best_k1_s2 / 2.0, best_k1_s2 / 4.0);

        // 2-level at sigma = 1.0: optimize E[X^2] = k1^2 + k2
        double best_m2 = 1e9, best_c2[3] = {1, 0, 0};
        for (int i1 = -15; i1 <= 15; i1++) {
            for (int i2 = -10; i2 <= 10; i2++) {
                double cc[3] = {1.0, 0.1 * i1, 0.1 * i2};
                double I0 = cc[0] + cc[1]/3.0 + cc[2]/5.0;
                if (fabs(I0) < 0.1) continue;
                normalize_g(3, 1.0, cc);
                double k1, k2, k3;
                compute_cumulants(3, 1.0, cc, sgn, 40, &k1, &k2, &k3);
                double m2 = k1 * k1 + k2;
                if (m2 < best_m2) { best_m2 = m2; memcpy(best_c2, cc, sizeof(cc)); }
            }
        }
        // Refine best_m2 at N=80
        double m1_2, m2_2, k3_2;
        eval_moment3(3, 1.0, best_c2, sgn, 80, &m1_2, &m2_2, &k3_2);
        printf("  2-level (sigma=1.0, opt): E[X^2] = %.6f  => P(X>=2)<=%.5f, P(X>=4)<=%.5f\n",
               m2_2, m2_2 / 4.0, m2_2 / 16.0);

        // 3-level at sigma = 1/2 (Hughes-Miller 2007) AND sigma = 2/3 (full 2/n):
        double sig3s[2] = {0.5, 2.0 / 3.0};
        for (int si = 0; si < 2; si++) {
            double sig = sig3s[si];
            double best_m3 = 1e9, best_c3[3] = {1, 0, 0};
            for (int i1 = -15; i1 <= 15; i1++) {
                for (int i2 = -10; i2 <= 10; i2++) {
                    double cc[3] = {1.0, 0.1 * i1, 0.1 * i2};
                    double I0 = (cc[0] + cc[1]/3.0 + cc[2]/5.0) * sig;
                    if (fabs(I0) < 0.05) continue;
                    normalize_g(3, sig, cc);
                    double m3 = eval_moment3(3, sig, cc, sgn, 40, NULL, NULL, NULL);
                    if (m3 < best_m3) { best_m3 = m3; memcpy(best_c3, cc, sizeof(cc)); }
                }
            }
            double m1_3, m2_3, k3_3;
            double m3_3 = eval_moment3(3, sig, best_c3, sgn, 80, &m1_3, &m2_3, &k3_3);
            double fejer_c[1] = {1.0}; normalize_g(1, sig, fejer_c);
            double m3_fej = eval_moment3(1, sig, fejer_c, sgn, 80, NULL, NULL, NULL);
            printf("  3-level (sigma=%.4f, Fej): E[X^3] = %.6f => P(X>=2)<=%.5f, P(X>=4)<=%.5f\n",
                   sig, m3_fej, m3_fej / 8.0, m3_fej / 64.0);
            printf("  3-level (sigma=%.4f, opt): E[X^3] = %.6f (k1=%.4f, k2=%.4f, k3=%+.5f) => P(X>=2)<=%.5f, P(X>=4)<=%.5f\n",
                   sig, m3_3, m1_3, m2_3 - m1_3*m1_3, k3_3, m3_3 / 8.0, m3_3 / 64.0);
            printf("    opt g coeffs (unnorm ratio c1/c0, c2/c0): (%.4f, %.4f)\n",
                   best_c3[1]/best_c3[0], best_c3[2]/best_c3[0]);
        }
    }
    return 0;
}
