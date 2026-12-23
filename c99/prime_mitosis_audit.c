// Independent C99 Numerical Audit for Inhomogeneous Prime-Shell Mitosis BRW
//
// Audits three properties accompanying ZetaZeroCertificates/InhomogeneousPrimeMitosis.lean:
//   1. Inhomogeneous Gaussian boundary deficit I_unif(rho) > 0 across rho in [0.65, 1.75]
//      (covering all real dyadic prime shells P_k = (e^{2^{k-1}}, e^{2^k}]).
//   2. True non-Gaussian Steinhaus prime-cosine shells k = 1, 2, 3 (primes up to e^8)
//      under exact zero-mean exponential tilt c_k = tmean_k: checks (F_{k-1} * tilde_nu_k) <= Phi_k.
//   3. Single-prime quadratic-tilt comparison E[exp(lam*Z_p - a*Z_p^2)] / E[exp(lam*G_p - a*G_p^2)]
//      for Z_p = cos(theta)/sqrt(p) vs Gaussian G_p ~ N(0, 1/(2p)).
//
// Build: gcc -O3 -std=c99 prime_mitosis_audit.c -lm -o prime_mitosis_audit

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double bessel_I0(double x) {
    double s = 1.0, t = 1.0, q = 0.25 * x * x;
    for (int m = 1; m <= 25; m++) { t *= q / (m * m); s += t; if (t < 1e-16 * s) break; }
    return s;
}
static double bessel_I1(double x) {
    double s = 0.5 * x, t = 0.5 * x, q = 0.25 * x * x;
    for (int m = 1; m <= 25; m++) { t *= q / (m * (m + 1)); s += t; if (t < 1e-16 * s) break; }
    return s;
}

#define DX 0.005
#define HGRID 1600
#define NGRID (2 * HGRID + 1)

static void convolve_prime(double *dist, int p) {
    double r = 1.0 / sqrt((double)p);
    static double tmp[NGRID];
    memset(tmp, 0, sizeof(tmp));
    int n_ang = 128;
    double wt = 1.0 / (double)n_ang;
    int kmax = (int)ceil(r / DX) + 2;
    double ker[512];
    int off = kmax;
    memset(ker, 0, (2 * kmax + 1) * sizeof(double));
    for (int a = 0; a < n_ang; a++) {
        double th = (a + 0.5) * M_PI / n_ang;
        double z = r * cos(th);
        double pos = z / DX;
        int k0 = (int)floor(pos);
        double frac = pos - k0;
        ker[k0 + off] += wt * (1.0 - frac);
        ker[k0 + 1 + off] += wt * frac;
    }
    for (int i = 0; i < NGRID; i++) {
        double di = dist[i];
        if (di < 1e-30) continue;
        for (int k = -kmax; k <= kmax; k++) {
            double kv = ker[k + off];
            if (kv == 0.0) continue;
            int j = i + k;
            if (j >= 0 && j < NGRID) tmp[j] += di * kv;
        }
    }
    memcpy(dist, tmp, sizeof(tmp));
}

static double eval_w_tau(double tau, double z, double C, double A, double B, double y0, double xc, double s2) {
    double s = tau + B * sqrt(tau);
    double v = s2 * s;
    double b = 0.75 * log(s);
    double x = z + b + y0;
    if (x <= xc) return 1.0;
    double phi = C * pow(s, -1.5) * exp(-A / sqrt(tau)) * x * exp(-(x * x) / (2.0 * v));
    double w = exp(-2.0 * z) * phi;
    return (w > 1.0) ? 1.0 : w;
}

static double check_I_unif_rho(double rho, double C, double A, double B, double y0, double xc, double s2) {
    double s_step = sqrt(rho * s2);
    double s0 = 4.0 + B * 2.0;
    double s1 = (4.0 + rho) + B * sqrt(4.0 + rho);
    double delta0 = 0.75 * log(s1 / s0);
    double Ymin = xc - delta0;
    double apos = 0.05;
    double inv_norm = 1.0 / (sqrt(2.0 * M_PI) * s_step);
    double dx = 0.002;
    double pos = 0.0, neg = 0.0;
    int np = (int)((xc - apos) / dx);
    for (int i = 0; i < np; i++) {
        double x = apos + (i + 0.5) * dx;
        double ph = C * exp(-A / 2.0) * x * exp(-(x * x) / (2.0 * s2 * s0));
        double cp = exp(2.0 * (x - y0));
        if (ph > cp) {
            double u = (Ymin - x) / s_step;
            pos += (ph - cp) * inv_norm * exp(-0.5 * u * u) * dx;
        }
    }
    int nn1 = (int)(12.0 / dx);
    for (int i = 0; i < nn1; i++) {
        double x = -12.0 + (i + 0.5) * dx;
        double u = (Ymin - x) / s_step;
        neg += (exp(2.0 * (x - y0)) + C * (-x)) * inv_norm * exp(-0.5 * u * u) * dx;
    }
    int nn2 = 50;
    double dx2 = apos / nn2;
    for (int i = 0; i < nn2; i++) {
        double x = (i + 0.5) * dx2;
        double u = (Ymin - x) / s_step;
        neg += exp(2.0 * (x - y0)) * inv_norm * exp(-0.5 * u * u) * dx2;
    }
    return pos - neg;
}

int main(void) {
    double ln2 = log(2.0), s2 = 0.5 * ln2;
    double C = 200.0, A = 3.75, B = 2.50, y0 = 0.5, xc = 2.20;

    printf("=== CHECK 1: Inhomogeneous Gaussian Boundary Deficit I_unif(rho) for rho in [0.65, 1.75] ===\n");
    for (double rho = 0.65; rho <= 1.80; rho += 0.15) {
        double Iu = check_I_unif_rho(rho, C, A, B, y0, xc, s2);
        printf("  rho=%.2f | I_unif = %+.4f [%s]\n", rho, Iu, (Iu > 0.0) ? "PASS" : "FAIL");
    }

    printf("\n=== CHECK 2: True Non-Gaussian Prime-Cosine Shells k = 1, 2, 3 (Zero-Mean Tilted Shift) ===\n");
    int is_c[3005] = {0};
    for (int i = 2; i * i <= 3000; i++) if (!is_c[i]) for (int j = i * i; j <= 3000; j += i) is_c[j] = 1;
    double bounds[4] = {1.5, exp(2.0), exp(4.0), exp(8.0)};
    int primes_k[4][500], cnt_k[4] = {0};
    for (int p = 2; p <= 3000; p++) {
        if (is_c[p]) continue;
        int k = 1; while (k <= 3 && (double)p > bounds[k]) k++;
        if (k <= 3) primes_k[k][cnt_k[k]++] = p;
    }

    double tau = 4.0;
    for (int k = 1; k <= 3; k++) {
        static double dist[NGRID];
        memset(dist, 0, sizeof(dist));
        dist[HGRID] = 1.0;
        double var_k = 0, logmgf_k = 0, tmean_k = 0, tvar_k = 0;
        for (int i = 0; i < cnt_k[k]; i++) {
            int p = primes_k[k][i];
            convolve_prime(dist, p);
            double x = 2.0 / sqrt((double)p);
            double i0 = bessel_I0(x), i1 = bessel_I1(x), r = i1 / i0;
            var_k += 0.5 / p;
            logmgf_k += log(i0);
            tmean_k += (1.0 / sqrt((double)p)) * r;
            tvar_k += (1.0 / p) * (1.0 - r / x - r * r);
        }
        double dtau = tvar_k / s2;
        double tau1 = tau + dtau;
        double Lambda_k = 2.0 * exp(logmgf_k - 2.0 * tmean_k);

        static double tdist[NGRID];
        double tsum = 0.0;
        for (int i = 0; i < NGRID; i++) {
            double u = (i - HGRID) * DX;
            tdist[i] = dist[i] * exp(2.0 * u);
            tsum += tdist[i];
        }
        for (int i = 0; i < NGRID; i++) tdist[i] /= tsum;

        double s_nxt = tau1 + B * sqrt(tau1);
        double v_nxt = s2 * s_nxt, b_nxt = 0.75 * log(s_nxt);
        double worst_rel = -1e9, worst_x = 0.0;
        for (int xi = 0; xi <= 300; xi++) {
            double x = xc + 0.001 + 0.1 * xi;
            double z = x - b_nxt - y0;
            double phi_nxt = C * pow(s_nxt, -1.5) * exp(-A / sqrt(tau1)) * x * exp(-(x * x) / (2.0 * v_nxt));
            if (phi_nxt < 1e-30) continue;
            double convF = 0.0;
            for (int i = 0; i < NGRID; i++) {
                if (tdist[i] < 1e-30) continue;
                double s_val = (i - HGRID) * DX - tmean_k;
                double zp = z - s_val;
                double wv = eval_w_tau(tau, zp, C, A, B, y0, xc, s2);
                convF += tdist[i] * exp(2.0 * zp) * wv;
            }
            double rel = (convF - phi_nxt) / phi_nxt;
            if (rel > worst_rel) { worst_rel = rel; worst_x = x; }
        }
        printf("  Shell k=%d (tau=%.3f -> %.3f, trho=%.4f, Lambda=%.4f): max rel = %+.4e (at x=%.2f) [%s]\n",
               k, tau, tau1, dtau, Lambda_k, worst_rel, worst_x, (worst_rel <= 0.0) ? "STRICT PASS" : "FAIL");
        tau = tau1;
    }

    printf("\n=== CHECK 3: Single-Prime Quadratic-Tilt Comparison E[exp(lam*Z_p - a*Z_p^2)] vs Gaussian ===\n");
    int test_ps[4] = {2, 3, 7, 53};
    for (int pi = 0; pi < 4; pi++) {
        int p = test_ps[pi];
        double r = 1.0 / sqrt((double)p), vp = 0.5 / p;
        double max_ratio = 0.0, worst_lam = 0, worst_a = 0;
        for (double a = 0.0; a <= 0.20; a += 0.02) {
            for (double lam = 0.0; lam <= 10.0; lam += 0.5) {
                double ez = 0.0;
                int M = 256;
                for (int m = 0; m < M; m++) {
                    double z = r * cos((m + 0.5) * M_PI / M);
                    ez += exp(lam * z - a * z * z) / M;
                }
                double eg = pow(1.0 + 2.0 * a * vp, -0.5) * exp(0.5 * lam * lam * vp / (1.0 + 2.0 * a * vp));
                double rat = ez / eg;
                if (rat > max_ratio) { max_ratio = rat; worst_lam = lam; worst_a = a; }
            }
        }
        printf("  p=%2d | max ratio = %.8f (at lam=%.1f, a=%.2f)\n", p, max_ratio, worst_lam, worst_a);
    }
    return 0;
}
