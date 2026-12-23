// Verify t-INDEPENDENT elementary boundary condition AND sharpest clean rational parameters
// for Lean 4 formalization of:
//   P(M_n > n*ln 2 - (3/4)*ln n + y) <= C * (1 + y) * e^{-2y}  for ALL n >= 1, y >= 0
//
// Super-clean definition (ZERO root-finding needed!):
//   t = n + n0,  s(t) = t + B*sqrt(t),  v(t) = sigma^2 * s(t),  b(t) = (3/4)*ln(s(t))
//   x = z + b(t) + y0
//   Phi_n(z) = C * s(t)^{-3/2} * exp(-A/sqrt(t)) * x * exp(-x^2 / (2*v(t)))
//   w_n(z)   = 1                        if x <= x_c   (fixed constant x_c!)
//            = min(1, exp(-2*z)*Phi_n)  if x > x_c
//
// Check ALL 4 t-independent elementary Lean 4 obligations:
//   (O1) Base case (n = 0): b(n0) + y0 <= x_c  =>  w_0(z) = 1 for all z <= 0  =>  u_0 <= w_0!
//   (O2) Smooth convolution (for ALL t >= n0, ALL Y > delta):
//        L_elem(t) = 1.5*ln(v(t+1)/(v(t)+s2)) - A*(1/sqrt(t) - 1/sqrt(t+1))
//                    + sup_{Y>0} [ -delta/Y - (Y-delta)^2/(2*(v(t)+s2)) + Y^2/(2*v(t+1)) ] <= 0
//   (O3) Uniform positive cap at x_c: phi_sc(x_c, n0) >= cap_sc(x_c, y0), so w_n(z) is continuous
//        and equals 1 on (-inf, x_c] with phi_sc(x, t) >= phi_sc(x, n0) >= cap_sc(x, y0) on [x_lo_fix, x_c]!
//        Specifically, check that on [a_pos, x_c], phi_sc(x, n0) >= cap_sc(x, y0) (t-independent!).
//   (O4) Uniform t-INDEPENDENT boundary deficit integral at Y_min = x_c - delta(n0):
//        On (-inf, 0]:   D_upper(x) = cap_sc(x, y0) + C * (-x)   [since exp(-A/sqrt(t)) <= 1, exp(-x^2/2v) <= 1]
//        On [0, a_pos]:  D_upper(x) = cap_sc(x, y0)              [since Phi_n >= 0]
//        On [a_pos, x_c]: D_lower(x) = phi_sc(x, n0) - cap_sc(x, y0) >= 0  [since Phi_n(x,t) increases with t!]
//        Because ALL negative mass lies in (-inf, a_pos] and positive mass lies in [a_pos, x_c],
//        sign-monotonicity at x = a_pos implies: if
//          I_unif = int_{a_pos}^{x_c} D_lower(x) * phi_tilde(Y_min - x) dx
//                 - int_{-inf}^{0} (cap_sc(x, y0) + C*(-x)) * phi_tilde(Y_min - x) dx
//                 - int_{0}^{a_pos} cap_sc(x, y0) * phi_tilde(Y_min - x) dx  >= 0,
//        then (F_n * phi_tilde)(Y - delta_t) <= (Phi_n * phi_tilde)(Y - delta_t)
//        FOR EVERY t >= n0 AND EVERY Y >= x_c!!
//        NO DEPENDENCE ON t OR Y AT ALL!!

#include <math.h>
#include <stdio.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double sigma2, sigma;
static double s_fn(double t, double B) { return t + B * sqrt(t); }
static double v_fn(double t, double B) { return sigma2 * s_fn(t, B); }
static double b_fn(double t, double B) { return 0.75 * log(s_fn(t, B)); }

static double sup_cubic(double t, double B) {
    double vp = v_fn(t, B) + sigma2, v1 = v_fn(t + 1.0, B);
    double delta = b_fn(t + 1.0, B) - b_fn(t, B);
    double a = 0.5 / vp, b = 0.5 / v1;
    double lo = 1e-6, hi = 100.0 * sqrt(t) + 100.0;
    for (int it = 0; it < 80; it++) {
        double m = 0.5 * (lo + hi);
        if (delta / (m * m) - 2.0 * (a - b) * m + 2.0 * a * delta > 0.0) lo = m; else hi = m;
    }
    double Y = 0.5 * (lo + hi);
    return -delta / Y - (a - b) * Y * Y + 2.0 * a * delta * Y - a * delta * delta;
}

static double L_elem(double t, double A, double B) {
    double vp = v_fn(t, B) + sigma2, v1 = v_fn(t + 1.0, B);
    return 1.5 * log(v1 / vp) - A * (1.0 / sqrt(t) - 1.0 / sqrt(t + 1.0)) + sup_cubic(t, B);
}

static double phi_sc(double x, double t, double C, double A, double B) {
    return C * exp(-A / sqrt(t)) * x * exp(-(x * x) / (2.0 * v_fn(t, B)));
}
static double cap_sc(double x, double y0) { return exp(2.0 * (x - y0)); }

// Check t-independent boundary integral I_unif
static double check_I_unif(double n0, double C, double y0, double A, double B, double xc, double *apos_out) {
    // Check base case O1: b(n0) + y0 <= xc
    if (b_fn(n0, B) + y0 > xc) return -1e9;
    // Check O3: phi_sc(xc, n0) >= cap_sc(xc, y0)
    if (phi_sc(xc, n0, C, A, B) < cap_sc(xc, y0)) return -1e9;
    // Find a_pos = smallest x in (0, xc) where phi_sc(x, n0) >= cap_sc(x, y0)
    double lo = 0.0, hi = xc;
    for (int it = 0; it < 60; it++) {
        double m = 0.5 * (lo + hi);
        if (phi_sc(m, n0, C, A, B) >= cap_sc(m, y0)) hi = m; else lo = m;
    }
    double apos = hi;
    *apos_out = apos;
    double delta0 = b_fn(n0 + 1.0, B) - b_fn(n0, B);
    double Ymin = xc - delta0;
    double inv_rt2pi_s = 1.0 / (sqrt(2.0 * M_PI) * sigma);

    double dx = 0.001;
    // Positive integral on [apos, xc]
    double pos = 0.0;
    int np = (int)((xc - apos) / dx);
    for (int i = 0; i < np; i++) {
        double x = apos + (i + 0.5) * dx;
        double d = phi_sc(x, n0, C, A, B) - cap_sc(x, y0);
        if (d < 0.0) d = 0.0;
        double u = (Ymin - x) / sigma;
        pos += d * inv_rt2pi_s * exp(-0.5 * u * u) * dx;
    }
    // Negative upper bound on [-10, 0] and [0, apos]
    double neg = 0.0;
    int nn1 = (int)(10.0 / dx);
    for (int i = 0; i < nn1; i++) {
        double x = -10.0 + (i + 0.5) * dx;
        double u = (Ymin - x) / sigma;
        neg += (cap_sc(x, y0) + C * (-x)) * inv_rt2pi_s * exp(-0.5 * u * u) * dx;
    }
    int nn2 = (int)(apos / dx) + 1;
    double dx2 = apos / nn2;
    for (int i = 0; i < nn2; i++) {
        double x = (i + 0.5) * dx2;
        double u = (Ymin - x) / sigma;
        neg += cap_sc(x, y0) * inv_rt2pi_s * exp(-0.5 * u * u) * dx2;
    }
    return pos - neg;
}

int main(void) {
    sigma2 = 0.5 * log(2.0);
    sigma = sqrt(sigma2);

    printf("=== Searching Clean Rational Certificates with t-INDEPENDENT Single-Integral Proof ===\n");
    double n0_list[] = {4.0, 5.0, 6.0, 9.0};
    double A_list[]  = {3.0, 3.2, 3.25, 3.5};
    double B_list[]  = {1.5, 1.75, 1.8, 2.0};
    double y0_list[] = {0.5, 0.75, 1.0};

    double best_C = 1e9;
    for (int ni = 0; ni < 4; ni++) {
        double n0 = n0_list[ni];
        for (int bi = 0; bi < 4; bi++) {
            double B = B_list[bi];
            for (int ai = 0; ai < 4; ai++) {
                double A = A_list[ai];
                double maxL = -1e9;
                for (int k = 0; k < 250; k++) {
                    double t = (k < 80) ? (n0 + k) : (n0 + 80.0 * pow(1.08, k - 80));
                    double L = L_elem(t, A, B);
                    if (L > maxL) maxL = L;
                }
                if (maxL > 0.0) continue;

                for (int yi = 0; yi < 3; yi++) {
                    double y0 = y0_list[yi];
                    double xc = ceil((b_fn(n0, B) + y0) * 20.0) / 20.0; // clean 0.05 multiple >= b(n0)+y0
                    for (double C = 80.0; C <= 160.0; C += 1.0) {
                        double apos = 0;
                        double Iu = check_I_unif(n0, C, y0, A, B, xc, &apos);
                        if (Iu > 0.0) {
                            if (C < best_C || (C == 100.0 && y0 == 0.5)) {
                                if (C < best_C) best_C = C;
                                printf("  [CLEAN CERT!] C=%5.0f | n0=%2.0f A=%4.2f B=%4.2f y0=%4.2f xc=%4.2f | apos=%.4f | I_unif=%+.4f | maxL=%+.2e\n",
                                       C, n0, A, B, y0, xc, apos, Iu, maxL);
                            }
                            break;
                        }
                    }
                }
            }
        }
    }

    // Also check ultra-clean integer candidate: n0 = 4, A = 7/2 or 16/5, B = 3/2 or 2, y0 = 1/2, xc = 2, C = 100 or 120!
    printf("\n=== Checking Ultra-Clean Integer/Half-Integer Candidates ===\n");
    struct { double C, n0, A, B, y0, xc; } cands[] = {
        {100.0, 4.0, 3.25, 1.5, 0.5, 2.0},
        {100.0, 4.0, 3.0,  2.0, 0.5, 2.1},
        {120.0, 4.0, 3.5,  2.0, 0.5, 2.1},
        {128.0, 4.0, 3.5,  2.0, 0.5, 2.1},
        {100.0, 5.0, 3.25, 1.5, 0.5, 2.1},
        {100.0, 6.0, 3.25, 1.5, 0.5, 2.2},
        {100.0, 9.0, 3.25, 1.5, 0.5, 2.5}
    };
    for (int i = 0; i < 7; i++) {
        double maxL = -1e9;
        for (int k = 0; k < 250; k++) {
            double t = (k < 80) ? (cands[i].n0 + k) : (cands[i].n0 + 80.0 * pow(1.08, k - 80));
            double L = L_elem(t, cands[i].A, cands[i].B);
            if (L > maxL) maxL = L;
        }
        double apos = 0;
        double Iu = check_I_unif(cands[i].n0, cands[i].C, cands[i].y0, cands[i].A, cands[i].B, cands[i].xc, &apos);
        printf("  C=%3.0f n0=%1.0f A=%4.2f B=%3.1f y0=%3.1f xc=%3.1f | b(n0)+y0=%.4f | maxL=%+.2e | apos=%.4f | I_unif=%+.4f [%s]\n",
               cands[i].C, cands[i].n0, cands[i].A, cands[i].B, cands[i].y0, cands[i].xc,
               b_fn(cands[i].n0, cands[i].B) + cands[i].y0, maxL, apos, Iu,
               (maxL <= 0.0 && Iu > 0.0) ? "PASS!" : "FAIL");
    }
    return 0;
}
