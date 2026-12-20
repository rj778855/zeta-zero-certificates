/*
 * bispectrum_m1.c — Milestone 1: 3-Point Bispectrum Evaluator & Lattice Kill Check
 * Bispectrum 3-Level Correlation Evaluator
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static void normalize_khat(double *kh, int M) {
    double sum = 0.0;
    double h = 1.0 / M;
    for (int i = 0; i < M; i++) {
        if (kh[i] < 0.0) kh[i] = 0.0;
        sum += kh[i] * h;
    }
    if (sum > 0.0) {
        for (int i = 0; i < M; i++) kh[i] /= sum;
    }
}

/* J2(K_hat) = int K_hat(t)^2 dt + int int |s-t| K_hat(s) K_hat(t) ds dt */
static double eval_J2(const double *kh, int M) {
    double h = 1.0 / M;
    double diag = 0.0, off = 0.0;
    for (int i = 0; i < M; i++) {
        diag += kh[i] * kh[i] * h;
        double ti = -0.5 + (i + 0.5) * h;
        for (int j = 0; j < M; j++) {
            double tj = -0.5 + (j + 0.5) * h;
            off += fabs(ti - tj) * kh[i] * kh[j] * h * h;
        }
    }
    return diag + off;
}

/* J3(K_hat) = int K_hat(t)^3 dt + 3 * int int |s-t| K_hat(t)^2 K_hat(s) dt ds */
static double eval_J3(const double *kh, int M) {
    double h = 1.0 / M;
    double diag = 0.0, off = 0.0;
    for (int i = 0; i < M; i++) {
        diag += kh[i] * kh[i] * kh[i] * h;
        double ti = -0.5 + (i + 0.5) * h;
        double k2 = kh[i] * kh[i];
        for (int j = 0; j < M; j++) {
            double tj = -0.5 + (j + 0.5) * h;
            off += fabs(ti - tj) * k2 * kh[j] * h * h;
        }
    }
    return diag + 3.0 * off;
}

static void grad_J2(const double *kh, double *g, int M) {
    double h = 1.0 / M;
    for (int i = 0; i < M; i++) {
        double ti = -0.5 + (i + 0.5) * h;
        double term = 0.0;
        for (int j = 0; j < M; j++) {
            double tj = -0.5 + (j + 0.5) * h;
            term += fabs(ti - tj) * kh[j] * h;
        }
        g[i] = 2.0 * kh[i] + 2.0 * term;
    }
}

static void grad_J3(const double *kh, double *g, int M) {
    double h = 1.0 / M;
    for (int i = 0; i < M; i++) {
        double ti = -0.5 + (i + 0.5) * h;
        double term1 = 3.0 * kh[i] * kh[i];
        double term2 = 0.0, term3 = 0.0;
        for (int j = 0; j < M; j++) {
            double tj = -0.5 + (j + 0.5) * h;
            double d = fabs(ti - tj) * h;
            term2 += d * kh[j];
            term3 += d * kh[j] * kh[j];
        }
        g[i] = term1 + 6.0 * kh[i] * term2 + 3.0 * term3;
    }
}

static void project_simplex(double *x, int M) {
    double h = 1.0 / M;
    double lo = -1e6, hi = 1e6;
    for (int iter = 0; iter < 80; iter++) {
        double mid = 0.5 * (lo + hi);
        double s = 0.0;
        for (int i = 0; i < M; i++) {
            double v = x[i] - mid;
            if (v > 0.0) s += v * h;
        }
        if (s > 1.0) lo = mid; else hi = mid;
    }
    double lam = 0.5 * (lo + hi);
    for (int i = 0; i < M; i++) {
        x[i] -= lam;
        if (x[i] < 0.0) x[i] = 0.0;
    }
    normalize_khat(x, M);
}

static double optimize_J(double *kh, int M, int mode) {
    double *g = (double *)malloc(M * sizeof(double));
    double *cand = (double *)malloc(M * sizeof(double));
    double cur = (mode == 2) ? eval_J2(kh, M) : eval_J3(kh, M);
    double step = 0.2;
    for (int it = 0; it < 600; it++) {
        if (mode == 2) grad_J2(kh, g, M); else grad_J3(kh, g, M);
        int accepted = 0;
        for (int ls = 0; ls < 30; ls++) {
            for (int i = 0; i < M; i++) cand[i] = kh[i] - step * g[i];
            project_simplex(cand, M);
            for (int i = 0; i < M / 2; i++) {
                double avg = 0.5 * (cand[i] + cand[M - 1 - i]);
                cand[i] = cand[M - 1 - i] = avg;
            }
            double val = (mode == 2) ? eval_J2(cand, M) : eval_J3(cand, M);
            if (val < cur - 1e-15) {
                memcpy(kh, cand, M * sizeof(double));
                cur = val;
                step *= 1.15;
                accepted = 1;
                break;
            }
            step *= 0.5;
        }
        if (!accepted) break;
    }
    free(g);
    free(cand);
    return cur;
}

static double interp_khat(const double *kh, int M, double t) {
    if (t <= -0.5 || t >= 0.5) return 0.0;
    double u = (t + 0.5) * M - 0.5;
    int idx = (int)floor(u);
    double frac = u - idx;
    if (idx < 0) return kh[0];
    if (idx >= M - 1) return kh[M - 1];
    return (1.0 - frac) * kh[idx] + frac * kh[idx + 1];
}

static double eval_fhat(const double *kh, int M, double a) {
    if (fabs(a) >= 1.0) return 0.0;
    int Nq = 400;
    double lo = fmax(-0.5, -0.5 - a);
    double hi = fmin(0.5, 0.5 - a);
    if (hi <= lo) return 0.0;
    double dt = (hi - lo) / Nq;
    double s = 0.0;
    for (int i = 0; i < Nq; i++) {
        double t = lo + (i + 0.5) * dt;
        s += interp_khat(kh, M, t) * interp_khat(kh, M, t + a);
    }
    return s * dt;
}

static double eval_Phihat(const double *kh, int M, double a1, double a2) {
    double a3 = -(a1 + a2);
    double maxa = fmax(fabs(a1), fmax(fabs(a2), fabs(a3)));
    if (maxa >= 1.0) return 0.0;
    double lo = fmax(-0.5, fmax(-0.5 - a1, -0.5 - a1 - a2));
    double hi = fmin(0.5, fmin(0.5 - a1, 0.5 - a1 - a2));
    if (hi <= lo) return 0.0;
    int Nq = 400;
    double dt = (hi - lo) / Nq;
    double s = 0.0;
    for (int i = 0; i < Nq; i++) {
        double t = lo + (i + 0.5) * dt;
        s += interp_khat(kh, M, t) * interp_khat(kh, M, t + a1) * interp_khat(kh, M, t + a1 + a2);
    }
    return s * dt;
}

/* Independent spatial verification of J3 for Cosine kernel K(x) = cos(pi*x)/(1 - 4x^2) */
static double K_cos_spatial(double x) {
    double d = 1.0 - 4.0 * x * x;
    if (fabs(d) < 1e-9) return 0.25 * M_PI;
    return cos(M_PI * x) / d;
}
static double S_sinc(double x) {
    if (fabs(x) < 1e-12) return 1.0;
    return sin(M_PI * x) / (M_PI * x);
}

static double verify_J3_cos_spatial(void) {
    /* Phi(0,0) = 1.0 */
    double term1 = 1.0;
    /* 3 * int K(0) K(u)^2 (1 - S(u)^2) du */
    double R = 25.0;
    int N1 = 4000;
    double du = 2.0 * R / N1;
    double term2 = 0.0;
    for (int i = 0; i < N1; i++) {
        double u = -R + (i + 0.5) * du;
        double ku = K_cos_spatial(u);
        double su = S_sinc(u);
        term2 += 3.0 * ku * ku * (1.0 - su * su) * du;
    }
    /* int int K(u-v) K(v) K(u) R3(u, v, 0) du dv */
    double R2 = 12.0;
    int N2 = 300;
    double h2 = 2.0 * R2 / N2;
    double term3 = 0.0;
    for (int i = 0; i < N2; i++) {
        double u = -R2 + (i + 0.5) * h2;
        double ku = K_cos_spatial(u);
        double su = S_sinc(u);
        for (int j = 0; j < N2; j++) {
            double v = -R2 + (j + 0.5) * h2;
            double kv = K_cos_spatial(v);
            double kuv = K_cos_spatial(u - v);
            double sv = S_sinc(v);
            double suv = S_sinc(u - v);
            double R3 = 1.0 - su*su - sv*sv - suv*suv + 2.0*su*sv*suv;
            term3 += ku * kv * kuv * R3 * h2 * h2;
        }
    }
    return term1 + term2 + term3;
}

typedef struct {
    const char *name;
    int P;
    int m[16];
} Lattice;

static void eval_lattice(const Lattice *lat, const double *kh, int M) {
    int L = 0;
    double sum_m2 = 0.0, sum_m3 = 0.0;
    int n_simple = 0;
    for (int k = 0; k < lat->P; k++) {
        L += lat->m[k];
        sum_m2 += (double)lat->m[k] * lat->m[k];
        sum_m3 += (double)lat->m[k] * lat->m[k] * lat->m[k];
        if (lat->m[k] == 1) n_simple++;
    }
    double p1 = (double)n_simple / L;
    double mu2 = sum_m2 / L;
    double mu3 = sum_m3 / L;

    double Cre[64], Cim[64];
    int qmax = L;
    for (int q = -qmax; q <= qmax; q++) {
        double re = 0.0, im = 0.0;
        for (int k = 0; k < lat->P; k++) {
            double ang = 2.0 * M_PI * q * k / lat->P;
            re += lat->m[k] * cos(ang);
            im += lat->m[k] * sin(ang);
        }
        Cre[q + qmax] = re;
        Cim[q + qmax] = im;
    }

    /* FIXED: S2(lattice) = (1/L^2) sum_{|q| < L} |C(q)|^2 f_hat(q / L) */
    double S2 = 0.0;
    for (int q = -L + 1; q <= L - 1; q++) {
        double re = Cre[q + qmax], im = Cim[q + qmax];
        double mod2 = re * re + im * im;
        S2 += (mod2 / ((double)L * L)) * eval_fhat(kh, M, (double)q / L);
    }

    /* S3(lattice) = (1/L^3) sum_{q1+q2+q3=0, max|qi|<L} C(q1) C(q2) C(q3) Phi_hat(q1/L, q2/L) */
    double S3_total = 0.0, S3_axis = 0.0, S3_offaxis = 0.0, S3_offaxis_abs = 0.0;
    for (int q1 = -L + 1; q1 <= L - 1; q1++) {
        for (int q2 = -L + 1; q2 <= L - 1; q2++) {
            int q3 = -(q1 + q2);
            if (abs(q3) >= L) continue;
            double a1 = (double)q1 / L, a2 = (double)q2 / L;
            double phi = eval_Phihat(kh, M, a1, a2);
            if (phi == 0.0) continue;
            double r1 = Cre[q1 + qmax], i1 = Cim[q1 + qmax];
            double r2 = Cre[q2 + qmax], i2 = Cim[q2 + qmax];
            double r3 = Cre[q3 + qmax], i3 = Cim[q3 + qmax];
            double r12 = r1 * r2 - i1 * i2;
            double i12 = r1 * i2 + i1 * r2;
            double prod_re = r12 * r3 - i12 * i3;
            double contrib = (prod_re / ((double)L * L * L)) * phi;
            S3_total += contrib;
            if (q1 == 0 || q2 == 0 || q3 == 0) {
                S3_axis += contrib;
            } else {
                S3_offaxis += contrib;
                double mod = sqrt((r1*r1+i1*i1)*(r2*r2+i2*i2)*(r3*r3+i3*i3));
                S3_offaxis_abs += (mod / ((double)L * L * L)) * phi;
            }
        }
    }

    printf("%-20s | P=%d L=%d | p1=%.4f | mu2=%.4f S2=%.6f | mu3=%.4f S3=%.6f (axis=%.6f, off=%+.6f, |off|=%.6f)\n",
           lat->name, lat->P, L, p1, mu2, S2, mu3, S3_total, S3_axis, S3_offaxis, S3_offaxis_abs);
}

/* Direct spatial sum check for Cosine kernel on a lattice */
static void verify_lattice_spatial_cos(const Lattice *lat) {
    int L = 0;
    for (int k = 0; k < lat->P; k++) L += lat->m[k];
    double delta = (double)L / lat->P;
    int R = 40; /* periods */
    double S2 = 0.0, S3 = 0.0;
    for (int j0 = 0; j0 < lat->P; j0++) {
        double x0 = j0 * delta;
        for (int r1 = -R; r1 <= R; r1++) {
            for (int j1 = 0; j1 < lat->P; j1++) {
                double x1 = (r1 * lat->P + j1) * delta;
                double k01 = K_cos_spatial(x0 - x1);
                S2 += lat->m[j0] * lat->m[j1] * k01 * k01;
                if (fabs(k01) < 1e-7) continue;
                for (int r2 = -R; r2 <= R; r2++) {
                    for (int j2 = 0; j2 < lat->P; j2++) {
                        double x2 = (r2 * lat->P + j2) * delta;
                        S3 += lat->m[j0] * lat->m[j1] * lat->m[j2] *
                              k01 * K_cos_spatial(x1 - x2) * K_cos_spatial(x2 - x0);
                    }
                }
            }
        }
    }
    printf("  [Direct spatial check %s, Cosine]: S2=%.6f, S3=%.6f\n", lat->name, S2 / L, S3 / L);
}

int main(void) {
    /* 1. Independent spatial verification of J3 for Cosine kernel */
    int M = 800;
    double *kh_cos = (double *)malloc(M * sizeof(double));
    for (int i = 0; i < M; i++) {
        double t = -0.5 + (i + 0.5) / M;
        kh_cos[i] = 0.5 * M_PI * cos(M_PI * t);
    }
    normalize_khat(kh_cos, M);
    double j3_cos_fourier = eval_J3(kh_cos, M);
    double j3_cos_spatial = verify_J3_cos_spatial();
    printf("=== Independent Spatial Verification (Cosine Kernel) ===\n");
    printf("J3 (Fourier formula) = %.8f\n", j3_cos_fourier);
    printf("J3 (Direct 2D R3)    = %.8f  (diff = %.2e)\n\n", j3_cos_spatial, fabs(j3_cos_fourier - j3_cos_spatial));

    /* 2. Grid convergence of Opt-J2 and Opt-J3 */
    printf("=== Grid Convergence of Opt-J2 and Opt-J3 ===\n");
    int Ms[] = {200, 400, 800};
    double *kh_opt3_final = NULL;
    for (int mi = 0; mi < 3; mi++) {
        int Mg = Ms[mi];
        double *k2 = (double *)malloc(Mg * sizeof(double));
        double *k3 = (double *)malloc(Mg * sizeof(double));
        for (int i = 0; i < Mg; i++) { k2[i] = 1.0; k3[i] = 1.0; }
        double j2 = optimize_J(k2, Mg, 2);
        double j3 = optimize_J(k3, Mg, 3);
        printf("M=%4d | Opt-J2=%.9f (p1>=%.9f) | Opt-J3=%.9f (p1>=%.9f, gain=+%.6f)\n",
               Mg, j2, 2.0 - j2, j3, (4.0 - j3) / 3.0, (4.0 - j3) / 3.0 - (2.0 - j2));
        free(k2);
        if (mi == 2) kh_opt3_final = k3; else free(k3);
    }

    /* 3. Lattice check (Fourier vs Direct Spatial for Cosine, and Fourier for Opt-J3) */
    Lattice lats[] = {
        {"Z (simple)",         1, {1}},
        {"2Z (all double)",    1, {2}},
        {"P2 (2,1)",           2, {2, 1}},
        {"P3 (2,2,1) [L2]",    3, {2, 2, 1}},
        {"P3 (2,1,1)",         3, {2, 1, 1}},
        {"P7 (2,2,1,1,1,1,1)", 7, {2, 2, 1, 1, 1, 1, 1}},
        {"P7 (2,1,1,1,2,1,1)", 7, {2, 1, 1, 1, 2, 1, 1}},
    };
    int nlats = sizeof(lats) / sizeof(lats[0]);

    printf("\n=== Lattice Verification (Cosine Kernel: Fourier vs Direct Spatial) ===\n");
    eval_lattice(&lats[3], kh_cos, M);
    verify_lattice_spatial_cos(&lats[3]);
    eval_lattice(&lats[5], kh_cos, M);
    verify_lattice_spatial_cos(&lats[5]);

    printf("\n=== Lattice Kill Check (Opt-J3 Kernel; GUE: J2=%.6f, J3=%.6f, off=0) ===\n",
           eval_J2(kh_opt3_final, M), eval_J3(kh_opt3_final, M));
    for (int i = 0; i < nlats; i++) eval_lattice(&lats[i], kh_opt3_final, M);

    free(kh_cos);
    free(kh_opt3_final);
    return 0;
}
