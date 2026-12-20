// O(N * G) Fast Fourier-Quadrature Engine (C99)
// Computes S2(Z) = int_{-1}^{1} Q(t) |Phi(t)|^2 dt = 2 * int_{0}^{1} Q(t) |Phi(t)|^2 dt
// and analytic gradients dS2/dx_k, dS2/dy_k in O(N * G) time instead of O(N^2).
// Supports single kernels (MT, Fejer, Hann) AND arbitrary multi-kernel sums Q(t) = sum_j w_j Q_j(t).
//
// Build (x86_64): gcc -O3 -ffp-contract=off -o fast_fourier_eval fast_fourier_eval.c -lm
// Build (ARM64 ARM64 Linux): gcc -O3 -mcpu=native -ffp-contract=off -fopenmp -o fast_fourier_eval fast_fourier_eval.c -lm

#include <complex.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define MAX_G 512

typedef struct {
    int G;
    double t[MAX_G];   // nodes in (0, 1)
    double wq[MAX_G];  // 2.0 * w_GL * Q(t)
} FourierGrid;

// Gauss-Legendre nodes/weights on [a, b] via Newton iteration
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
        // Montgomery-Taylor: f0(u) = cos(sqrt2 u) / (sqrt2 sin(1/sqrt2))
        double a = 1.41421356237309504880;
        double norm = a * sin(1.0 / a);
        return 0.5 * (L * cos(a * at) + sin(a * L) / a) / (norm * norm);
    } else {
        // Hann: f2(u) = 1 + cos(2 pi u)
        return L * (1.0 + 0.5 * cos(2.0 * M_PI * at)) + (3.0 / (4.0 * M_PI)) * sin(2.0 * M_PI * at);
    }
}

// Initialize grid for a multi-kernel weighted combination Q(t) = sum_{c=0}^{n_k-1} weights[c] * Q(kids[c], t)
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

typedef struct {
    double x;
    double y;   // 0 for real, >0 for conjugate pair
    int m;      // multiplicity
    int is_pair;
} Comp;

// O(N * G) evaluation of S2 and exact gradients dS2/dx_i, dS2/dy_i
static double eval_S2_fast(const FourierGrid *fg, int nc, const Comp *comps, double *gx, double *gy) {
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

    if (gx && gy) {
        for (int k = 0; k < nc; k++) {
            double x = comps[k].x, y = comps[k].y;
            double base_w = comps[k].is_pair ? (2.0 * comps[k].m) : (double)comps[k].m;
            double twopi_x = 2.0 * M_PI * x;
            double twopi_y = 2.0 * M_PI * y;
            double dx = 0.0, dy = 0.0;
            for (int g = 0; g < G; g++) {
                double t = fg->t[g];
                double w = 2.0 * fg->wq[g];
                double ang = twopi_x * t;
                double ca = cos(ang), sa = sin(ang);
                double amp = comps[k].is_pair ? (base_w * cosh(twopi_y * t)) : base_w;
                // dPhi/dx = amp * (-2*pi*t) * (sin(ang) + i*cos(ang))
                double dpr_dx = -amp * (2.0 * M_PI * t) * sa;
                double dpi_dx = -amp * (2.0 * M_PI * t) * ca;
                dx += w * (phi_r[g] * dpr_dx + phi_i[g] * dpi_dx);
                if (comps[k].is_pair) {
                    double damp_dy = base_w * (2.0 * M_PI * t) * sinh(twopi_y * t);
                    double dpr_dy = damp_dy * ca;
                    double dpi_dy = -damp_dy * sa;
                    dy += w * (phi_r[g] * dpr_dy + phi_i[g] * dpi_dy);
                }
            }
            gx[k] = dx;
            gy[k] = dy;
        }
    }
    return s2;
}

// Reference O(N^2) MT kernel evaluation for accuracy/speed benchmark
static double complex K_mt(double complex xi) {
    static const double A = 1.41421356237309504880;
    static double norm = 0.0;
    if (norm == 0.0) norm = A * sin(1.0 / A);
    double complex b = 2.0 * M_PI * xi;
    double complex am = A - b, ap = A + b;
    double complex v1 = (cabs(am) < 1e-6) ? 0.5 * (1.0 - am * am / 24.0) : csin(0.5 * am) / am;
    double complex v2 = (cabs(ap) < 1e-6) ? 0.5 * (1.0 - ap * ap / 24.0) : csin(0.5 * ap) / ap;
    return (v1 + v2) / norm;
}

static double eval_S2_n2(int nc, const Comp *comps) {
    double complex z[512];
    int m[512], ne = 0;
    for (int k = 0; k < nc; k++) {
        if (!comps[k].is_pair) {
            z[ne] = comps[k].x; m[ne] = comps[k].m; ne++;
        } else {
            z[ne] = comps[k].x + I * comps[k].y; m[ne] = comps[k].m; ne++;
            z[ne] = comps[k].x - I * comps[k].y; m[ne] = comps[k].m; ne++;
        }
    }
    double s2 = 0.0;
    for (int i = 0; i < ne; i++) {
        s2 += (double)(m[i] * m[i]);
        for (int j = i + 1; j < ne; j++) {
            double complex kv = K_mt(z[i] - z[j]);
            s2 += 2.0 * (double)(m[i] * m[j]) * creal(kv * kv);
        }
    }
    return s2;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

int main(void) {
    // Build a realistic N=212 multi-hole cluster: 48 double pairs + 10 simple pairs
    Comp comps[64];
    int nc = 0;
    for (int i = 0; i < 48; i++) {
        comps[nc++] = (Comp){ -24.0 + 1.02 * i, 0.015, 2, 1 };
    }
    for (int i = 0; i < 10; i++) {
        comps[nc++] = (Comp){ -18.0 + 4.0 * i, 0.42, 1, 1 };
    }

    // Adaptive G: need G > pi * max_x_span + 24 for machine-precision GL quadrature
    double xmin = comps[0].x, xmax = comps[0].x;
    for (int i = 1; i < nc; i++) {
        if (comps[i].x < xmin) xmin = comps[i].x;
        if (comps[i].x > xmax) xmax = comps[i].x;
    }
    int G_auto = (int)(3.4 * (xmax - xmin)) + 32;
    if (G_auto < 64) G_auto = 64;
    if (G_auto > MAX_G) G_auto = MAX_G;

    int kids[1] = {0};
    double wts[1] = {1.0};
    FourierGrid fg;
    init_fourier_grid(&fg, G_auto, 1, kids, wts);

    double gx[64], gy[64];
    double s2_ref = eval_S2_n2(nc, comps);
    double s2_fast = eval_S2_fast(&fg, nc, comps, gx, gy);

    // Finite-difference gradient check on comp 50 (simple pair)
    double eps = 1e-6;
    comps[50].x += eps; double fp = eval_S2_fast(&fg, nc, comps, NULL, NULL);
    comps[50].x -= 2 * eps; double fm = eval_S2_fast(&fg, nc, comps, NULL, NULL);
    comps[50].x += eps;
    double fd_x = (fp - fm) / (2 * eps);

    comps[50].y += eps; fp = eval_S2_fast(&fg, nc, comps, NULL, NULL);
    comps[50].y -= 2 * eps; fm = eval_S2_fast(&fg, nc, comps, NULL, NULL);
    comps[50].y += eps;
    double fd_y = (fp - fm) / (2 * eps);

    int reps_n2 = 50, reps_fast = 2000;
    double t0 = now_sec(), acc = 0.0;
    for (int r = 0; r < reps_n2; r++) acc += eval_S2_n2(nc, comps);
    double t_n2 = (now_sec() - t0) / reps_n2;

    t0 = now_sec();
    for (int r = 0; r < reps_fast; r++) acc += eval_S2_fast(&fg, nc, comps, gx, gy);
    double t_fast = (now_sec() - t0) / reps_fast;

    printf("N=212 (58 comps, 116 elements) | Adaptive G=%d Gauss-Legendre\n", G_auto);
    printf("  S2_ref (O(N^2))  = %.12f\n", s2_ref);
    printf("  S2_fast (O(N*G)) = %.12f  |err| = %.3e\n", s2_fast, fabs(s2_fast - s2_ref));
    printf("  grad check x: |gx - fd| = %.3e   y: |gy - fd| = %.3e\n", fabs(gx[50] - fd_x), fabs(gy[50] - fd_y));
    printf("  O(N^2)  eval only : %8.2f us/call\n", t_n2 * 1e6);
    printf("  O(N*G)  eval+grad : %8.2f us/call   Speedup = %.2fx\n", t_fast * 1e6, t_n2 / t_fast);
    return (acc == -123456.0) ? 1 : 0;
}
