/*
 * steinhaus_mod10_audit.c
 *
 * Independent standalone C99 numerical audit for Module 10
 * (ZetaZeroCertificates/SteinhausPrimeMitosis.lean):
 *   - [CERT A] Lemma A: (E'/z)' >= 0 and Padé inequality for u <= 2 and u >= 2
 *   - [CERT B] Lemma B: half-angle Padé inequality and (E(0)+E(z))/2 <= GaussRHS
 *   - [CERT C] Continuous cap domination on [1/20, 9/2] for tau >= 16
 *   - [CERT D] Smooth Gaussian step for tau >= 16, r in (0, 3/4]
 *   - Direct spectral-accuracy quadrature of Theorem 27:
 *       primeConv p (tilted gaussDeriv v c) x <= convVar (1/(2p)) (tilted gaussDeriv v c) x
 *     for primes p in {2, 3, 5, 7, 11, 53, 997}.
 *
 * Build:
 *   gcc -O3 -std=c99 -Wall -Wextra c99/steinhaus_mod10_audit.c -o steinhaus_mod10_audit -lm
 */

#include <math.h>
#include <stdio.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

static double sigma2_val(void) { return 0.5 * log(2.0); }

static double sP(double tau) { return tau + 3.0 * sqrt(tau); }

static double ampP(double tau) {
    double s = sP(tau);
    return pow(s, -1.5) * exp(-6.0 / sqrt(tau));
}

static double gauss_deriv(double v, double y) {
    return y * exp(-(y * y) / (2.0 * v));
}

static double tilted_gd(double v, double c, double w) {
    double y = w + c;
    return exp(-2.0 * w) * gauss_deriv(v, y);
}

static double even_prime_deriv_over_z(double a, double x, double lam, double z) {
    double u = lam * z;
    double sh = sinh(u), ch = cosh(u);
    /* E(z) = exp(-a z^2) * (x cosh(lam z) - z sinh(lam z)) */
    double Ep = exp(-a * z * z)
              * ((lam * x - 1.0 + 2.0 * a * z * z) * sh
                 - (lam + 2.0 * a * x) * z * ch);
    return Ep / z;
}

static int audit_cert_A(void) {
    double min_pade = 1e300;
    for (int iu = 0; iu <= 400; ++iu) {
        double u = 2.0 * iu / 400.0;
        double gap = u * (15.0 + u * u) * cosh(u) - (15.0 + 6.0 * u * u) * sinh(u);
        if (gap < min_pade) min_pade = gap;
    }

    double min_u_le2 = 1e300;
    double min_u_ge2_rel = 1e300;
    const double a_max = 1.0 / 19.0;

    for (int ia = 1; ia <= 50; ++ia) {
        double a = a_max * ia / 50.0;
        for (int ix = 0; ix <= 200; ++ix) {
            double x = 4.5 + 0.1 * ix;
            double lam = 2.0 + 2.0 * a * x;
            for (int iz = 1; iz <= 150; ++iz) {
                double z = (1.0 / sqrt(2.0)) * iz / 150.0;
                double u = lam * z;
                double h = 1e-6 * z;
                double fp = even_prime_deriv_over_z(a, x, lam, z + h);
                double fm = even_prime_deriv_over_z(a, x, lam, z - h);
                double deriv = (fp - fm) / (2.0 * h);
                if (u <= 2.0) {
                    if (deriv < min_u_le2) min_u_le2 = deriv;
                } else {
                    double scale = exp(-a * z * z) * cosh(u) * lam * lam * x / (z * z);
                    double rel = deriv / scale;
                    if (rel < min_u_ge2_rel) min_u_ge2_rel = rel;
                }
            }
        }
    }

    int pass = (min_pade >= -1e-12 && min_u_le2 > 0.0 && min_u_ge2_rel > 0.0);
    printf("[CERT A] min Padé gap: %+.3e | min (E'/z)' (u<=2): %+.6f | min rel (u>=2): %+.6f -> %s\n",
           min_pade, min_u_le2, min_u_ge2_rel, pass ? "PASS" : "FAIL");
    return pass;
}

static int audit_cert_B(void) {
    double min_pade = 1e300;
    for (int it = 0; it <= 400; ++it) {
        double t = 4.0 * it / 400.0;
        double gap = t * (60.0 + t * t) * (1.0 + cosh(t)) - (120.0 + 12.0 * t * t) * sinh(t);
        if (gap < min_pade) min_pade = gap;
    }

    double max_ratio = 0.0;
    const double a_max = 1.0 / 19.0;
    for (int ia = 1; ia <= 60; ++ia) {
        double a = a_max * ia / 60.0;
        double v = 1.0 / (2.0 * a);
        for (int ix = 0; ix <= 200; ++ix) {
            double x = 4.5 + 0.1 * ix;
            double lam = 2.0 + 2.0 * a * x;
            for (int iz = 1; iz <= 100; ++iz) {
                double z = (1.0 / sqrt(2.0)) * iz / 100.0;
                double Ez = exp(-a * z * z) * (x * cosh(lam * z) - z * sinh(lam * z));
                double lhs = 0.5 * (x + Ez);
                double vs = 0.5 * z * z;
                double rhs = pow(v / (v + vs), 1.5)
                           * (x - 2.0 * vs)
                           * exp(2.0 * vs
                                 - ((x - 2.0 * vs) * (x - 2.0 * vs)) / (2.0 * (v + vs))
                                 + (x * x) / (2.0 * v));
                double ratio = lhs / rhs;
                if (ratio > max_ratio) max_ratio = ratio;
            }
        }
    }

    int pass = (min_pade >= -1e-12 && max_ratio <= 1.0 + 1e-12);
    printf("[CERT B] min half-angle Padé gap: %+.3e | max (E0+Ez)/(2*RHS): %.9f (<= 1) -> %s\n",
           min_pade, max_ratio, pass ? "PASS" : "FAIL");
    return pass;
}

static int audit_cert_C(void) {
    /* Cap domination on x in [1/20, 9/2] for tau >= 16, |Delta| <= 1/4, kappa <= 4 */
    double min_ratio = 1e300;
    const double s2 = sigma2_val();
    for (int it = 0; it <= 400; ++it) {
        double tau = 16.0 * pow(1.03, it);
        double v = sP(tau) * s2;
        for (int ix = 0; ix <= 200; ++ix) {
            double x = 0.05 + (4.5 - 0.05) * ix / 200.0;
            /* Worst-case Delta = +1/4 -> exp(-2 Delta) = exp(-1/2), kappa <= 4,
             * x = z + bP(tau) + 1/2 => exp(-2 z) * sP(tau)^{-3/2} = exp(1 - 2 x). */
            double smooth_over_cap = (80000.0 * exp(-0.5) * exp(1.0 - 2.0 * x)
                                      * exp(-6.0 / sqrt(tau)) * x * exp(-(x * x) / (2.0 * v)))
                                     / 4.0;
            if (smooth_over_cap < min_ratio) min_ratio = smooth_over_cap;
        }
    }

    int pass = (min_ratio > 1.0);
    printf("[CERT C] min cap domination ratio on [1/20, 9/2]: %.6f (> 1) -> %s\n",
           min_ratio, pass ? "PASS" : "FAIL");
    return pass;
}

static int audit_cert_D(void) {
    /* Smooth Gaussian step for tau >= 16, r in (0, 3/4] */
    const double s2 = sigma2_val();
    double min_margin = 1e300;
    for (int it = 0; it <= 300; ++it) {
        double tau = 16.0 * pow(1.03, it);
        for (int ir = 1; ir <= 150; ++ir) {
            double r = 0.75 * ir / 150.0;
            double v0 = sP(tau) * s2;
            double v1 = sP(tau + r) * s2;
            double vs = r * s2;
            double lhs = ampP(tau) * pow(v0 / (v0 + vs), 1.5);
            double rhs = ampP(tau + r);
            if (v0 + vs > v1 + 1e-12) {
                fprintf(stderr, "CERT D variance growth failed at tau=%.3f r=%.3f\n", tau, r);
                return 0;
            }
            double rel = (rhs - lhs) / rhs;
            if (rel < min_margin) min_margin = rel;
        }
    }

    int pass = (min_margin > 0.0);
    printf("[CERT D] min smooth step relative margin (tau>=16, r<=3/4): %+.6f -> %s\n",
           min_margin, pass ? "PASS" : "FAIL");
    return pass;
}

static int audit_theorem27_quadrature(void) {
    const int primes[] = {2, 3, 5, 7, 11, 53, 997};
    const int nprimes = (int)(sizeof(primes) / sizeof(primes[0]));
    const double v_grid[] = {9.5, 12.0, 20.0, 50.0, 200.0};
    const int nv = (int)(sizeof(v_grid) / sizeof(v_grid[0]));
    const int M = 256;

    double max_ratio = 0.0;
    int worst_p = 0;
    double worst_v = 0.0, worst_y = 0.0;

    for (int ip = 0; ip < nprimes; ++ip) {
        int p = primes[ip];
        double r = 1.0 / sqrt((double)p);
        double vp = 0.5 / (double)p;
        for (int iv = 0; iv < nv; ++iv) {
            double v = v_grid[iv];
            for (int iy = 0; iy <= 150; ++iy) {
                double y = 4.5 + 0.5 * iy;
                double c = 0.3;
                double x = y - c;
                double sum = 0.0;
                for (int k = 0; k < M; ++k) {
                    double th = 2.0 * M_PI * (k + 0.5) / M;
                    sum += tilted_gd(v, c, x - r * cos(th));
                }
                double lhs = sum / M;
                double rhs = exp(2.0 * vp - 2.0 * x)
                           * pow(v / (v + vp), 1.5)
                           * (y - 2.0 * vp)
                           * exp(-((y - 2.0 * vp) * (y - 2.0 * vp)) / (2.0 * (v + vp)));
                double ratio = lhs / rhs;
                if (ratio > max_ratio) {
                    max_ratio = ratio;
                    worst_p = p;
                    worst_v = v;
                    worst_y = y;
                }
            }
        }
    }

    int pass = (max_ratio <= 1.0 + 1e-11);
    printf("[THM 27] max primeConv/convVar ratio across p in {2..997}: %.9f "
           "(at p=%d, v=%.1f, x+c=%.1f) -> %s\n",
           max_ratio, worst_p, worst_v, worst_y, pass ? "PASS" : "FAIL");
    return pass;
}

int main(void) {
    printf("=== Module 10 Non-Gaussian Steinhaus Prime-Cosine Audit ===\n");
    int ok = 1;
    ok &= audit_cert_A();
    ok &= audit_cert_B();
    ok &= audit_cert_C();
    ok &= audit_cert_D();
    ok &= audit_theorem27_quadrature();
    printf("OVERALL: %s\n", ok ? "100% PASS" : "FAILED");
    return ok ? 0 : 1;
}
