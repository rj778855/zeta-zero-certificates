/*
 * mollifier_m1.c — High-precision C99 evaluator for Conrey (1989) 1-piece
 * Levinson-method mollifier functional c(P, Q, R, theta).
 *
 * Functional:
 *   c(P, Q, R, theta) = 1 + (1/theta) * int_0^1 int_0^1 e^{2Ry} *
 *       (P'(u)*Q(y) + theta*P(u)*(Q'(y) + R*Q(y)))^2 du dy
 *
 * Boundary conditions:
 *   P(0) = 0, P(1) = 1
 *   Q(0) = 1, Q(x) + Q(1-x) = 1  (implies Q(1) = 0)
 *   For simple zeros (kappa*): Q(x) = 1 - x (degree 1).
 *
 * Bound:
 *   kappa >= 1 - (1/R) * log(c(P, Q, R, theta))
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

#define MAX_DEG 32
#define GL_N 64

typedef struct {
    int deg;
    double c[MAX_DEG + 1]; /* c[k] * x^k */
} Poly;

static double gl_x[GL_N];
static double gl_w[GL_N];

/* Compute N-point Gauss-Legendre nodes and weights on [0, 1] */
static void init_gl(int n, double *x, double *w) {
    int m = (n + 1) / 2;
    const double pi = 3.14159265358979323846264338327950288;
    for (int i = 0; i < m; i++) {
        double z = cos(pi * (i + 0.75) / (n + 0.5));
        double pp = 0.0;
        for (int iter = 0; iter < 50; iter++) {
            double p1 = 1.0, p2 = 0.0;
            for (int j = 1; j <= n; j++) {
                double p3 = p2;
                p2 = p1;
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j;
            }
            pp = n * (z * p1 - p2) / (z * z - 1.0);
            double dz = p1 / pp;
            z -= dz;
            if (fabs(dz) < 1e-16) break;
        }
        x[i] = 0.5 * (1.0 - z);
        x[n - 1 - i] = 0.5 * (1.0 + z);
        double wi = 1.0 / ((1.0 - z * z) * pp * pp);
        w[i] = wi;
        w[n - 1 - i] = wi;
    }
}

static double poly_eval(const Poly *p, double x) {
    double s = 0.0;
    for (int i = p->deg; i >= 0; i--) s = s * x + p->c[i];
    return s;
}

static double poly_deriv(const Poly *p, double x) {
    double s = 0.0;
    for (int i = p->deg; i >= 1; i--) s = s * x + i * p->c[i];
    return s;
}

/* Direct 2D Gauss-Legendre evaluation of c(P, Q, R, theta) */
static double eval_c_2d(const Poly *P, const Poly *Q, double R, double theta) {
    double sum = 0.0;
    for (int iy = 0; iy < GL_N; iy++) {
        double y = gl_x[iy];
        double wy = gl_w[iy];
        double ey = exp(2.0 * R * y);
        double qy = poly_eval(Q, y);
        double dqy = poly_deriv(Q, y);
        double gy = dqy + R * qy;
        double inner = 0.0;
        for (int iu = 0; iu < GL_N; iu++) {
            double u = gl_x[iu];
            double wu = gl_w[iu];
            double pu = poly_eval(P, u);
            double dpu = poly_deriv(P, u);
            double val = dpu * qy + theta * pu * gy;
            inner += wu * val * val;
        }
        sum += wy * ey * inner;
    }
    return 1.0 + sum / theta;
}

/* Exact separated 1D evaluation using boundary conditions P(0)=0, P(1)=1, Q(0)=1, Q(1)=0 */
static double eval_c_1d(const Poly *P, const Poly *Q, double R, double theta) {
    double I_pp = 0.0, I_dpdp = 0.0;
    for (int iu = 0; iu < GL_N; iu++) {
        double u = gl_x[iu], wu = gl_w[iu];
        double pu = poly_eval(P, u);
        double dpu = poly_deriv(P, u);
        I_pp += wu * pu * pu;
        I_dpdp += wu * dpu * dpu;
    }
    double J00 = 0.0, J11 = 0.0;
    for (int iy = 0; iy < GL_N; iy++) {
        double y = gl_x[iy], wy = gl_w[iy];
        double ey = exp(2.0 * R * y);
        double qy = poly_eval(Q, y);
        double gy = poly_deriv(Q, y) + R * qy;
        J00 += wy * ey * qy * qy;
        J11 += wy * ey * gy * gy;
    }
    return 0.5 + (I_dpdp * J00) / theta + theta * I_pp * J11;
}

/* Optimal P(u) = sinh(lambda*u)/sinh(lambda) for given Q, R, theta */
static double eval_c_opt_P(const Poly *Q, double R, double theta, double *out_lambda) {
    double J00 = 0.0, J11 = 0.0;
    for (int iy = 0; iy < GL_N; iy++) {
        double y = gl_x[iy], wy = gl_w[iy];
        double ey = exp(2.0 * R * y);
        double qy = poly_eval(Q, y);
        double gy = poly_deriv(Q, y) + R * qy;
        J00 += wy * ey * qy * qy;
        J11 += wy * ey * gy * gy;
    }
    double lam = theta * sqrt(J11 / J00);
    if (out_lambda) *out_lambda = lam;
    return 0.5 + sqrt(J00 * J11) / tanh(lam);
}

/* Build Q(y) = 0.5 + 0.5 * sum_{k=0}^{m-1} a_k * (1 - 2y)^{2k+1}, with sum a_k = 1 */
static Poly build_Q_sym(int m, const double *a) {
    Poly Q;
    memset(&Q, 0, sizeof(Q));
    Q.deg = 2 * m - 1;
    Q.c[0] = 0.5;
    for (int k = 0; k < m; k++) {
        int d = 2 * k + 1;
        /* Expand (1 - 2y)^d using binomial coefficients */
        double binom = 1.0;
        double powm2 = 1.0;
        for (int j = 0; j <= d; j++) {
            Q.c[j] += 0.5 * a[k] * binom * powm2;
            binom = binom * (d - j) / (j + 1);
            powm2 *= -2.0;
        }
    }
    return Q;
}

/* Simple 1D golden-section search for optimal R given Q and optimal P */
static double optimize_R_for_Q(const Poly *Q, double theta, double *best_R, double *best_c) {
    double lo = 0.5, hi = 2.5;
    const double gr = 0.6180339887498949;
    double x1 = hi - gr * (hi - lo);
    double x2 = lo + gr * (hi - lo);
    double f1 = 1.0 - log(eval_c_opt_P(Q, x1, theta, NULL)) / x1;
    double f2 = 1.0 - log(eval_c_opt_P(Q, x2, theta, NULL)) / x2;
    for (int it = 0; it < 80; it++) {
        if (f1 < f2) {
            lo = x1; x1 = x2; f1 = f2;
            x2 = lo + gr * (hi - lo);
            f2 = 1.0 - log(eval_c_opt_P(Q, x2, theta, NULL)) / x2;
        } else {
            hi = x2; x2 = x1; f2 = f1;
            x1 = hi - gr * (hi - lo);
            f1 = 1.0 - log(eval_c_opt_P(Q, x1, theta, NULL)) / x1;
        }
    }
    *best_R = 0.5 * (lo + hi);
    *best_c = eval_c_opt_P(Q, *best_R, theta, NULL);
    return 1.0 - log(*best_c) / (*best_R);
}

/* Coordinate search over Q symmetry coefficients (a_0, ..., a_{m-1}) with sum a_k = 1 */
static void optimize_Q_and_R(double theta, int m, double *best_kappa, double *best_R, double *best_c, double *best_a) {
    double a[MAX_DEG];
    memset(a, 0, sizeof(a));
    a[0] = 1.0;

    Poly Q = build_Q_sym(m, a);
    double R, c;
    double kap = optimize_R_for_Q(&Q, theta, &R, &c);

    double step = 0.2;
    for (int round = 0; round < 60; round++) {
        int improved = 0;
        for (int k = 1; k < m; k++) {
            for (int dir = -1; dir <= 1; dir += 2) {
                double a_try[MAX_DEG];
                memcpy(a_try, a, sizeof(a));
                a_try[k] += dir * step;
                a_try[0] -= dir * step;
                Poly Qt = build_Q_sym(m, a_try);
                double Rt, ct;
                double kt = optimize_R_for_Q(&Qt, theta, &Rt, &ct);
                if (kt > kap + 1e-14) {
                    kap = kt; R = Rt; c = ct;
                    memcpy(a, a_try, sizeof(a));
                    improved = 1;
                }
            }
        }
        if (!improved) step *= 0.5;
        if (step < 1e-12) break;
    }

    *best_kappa = kap;
    *best_R = R;
    *best_c = c;
    memcpy(best_a, a, m * sizeof(double));
}

int main(void) {
    init_gl(GL_N, gl_x, gl_w);

    printf("=== Milestone 1: Conrey (1989) 1-Piece Mollifier Baseline Reproduction ===\n\n");

    /* 1. Sanity check: 2D vs 1D agreement on P(u) = u, Q(y) = 1 - y */
    Poly P_lin = { .deg = 1, .c = {0.0, 1.0} };
    Poly Q_lin = { .deg = 1, .c = {1.0, -1.0} };
    double c2d = eval_c_2d(&P_lin, &Q_lin, 1.3, 0.5);
    double c1d = eval_c_1d(&P_lin, &Q_lin, 1.3, 0.5);
    printf("[Cross-check] P(u)=u, Q(y)=1-y, R=1.3, theta=1/2:\n");
    printf("  c_2D = %.15f\n", c2d);
    printf("  c_1D = %.15f\n", c1d);
    printf("  |c_2D - c_1D| = %.3e\n", fabs(c2d - c1d));
    printf("  kappa = %.12f\n\n", 1.0 - log(c2d) / 1.3);

    /* 2. Levinson (1974): theta = 1/2, Q(y) = 1 - y, optimal P */
    double R_lev, c_lev;
    double k_lev = optimize_R_for_Q(&Q_lin, 0.5, &R_lev, &c_lev);
    printf("[Levinson 1974] theta = 1/2, Q(y) = 1-y (simple zeros, optimal P):\n");
    printf("  R* = %.10f, c* = %.12f, kappa* = %.12f (target > 0.3474)\n\n", R_lev, c_lev, k_lev);

    /* 3. Conrey (1989) Simple Zeros: theta = 4/7, Q(y) = 1 - y, optimal P */
    double theta = 4.0 / 7.0;
    double R_c89s, c_c89s;
    double k_c89s = optimize_R_for_Q(&Q_lin, theta, &R_c89s, &c_c89s);
    printf("[Conrey 1989 Simple] theta = 4/7, Q(y) = 1-y (optimal P):\n");
    printf("  R* = %.10f, c* = %.12f, kappa* = %.12f (target > 0.401)\n\n", R_c89s, c_c89s, k_c89s);

    /* 4. Conrey (1989) Critical-Line Zeros: theta = 4/7, higher-degree odd-sym Q, optimal P */
    for (int m = 2; m <= 5; m++) {
        double kap, R, c, a[MAX_DEG];
        optimize_Q_and_R(theta, m, &kap, &R, &c, a);
        printf("[Conrey 1989 Critical] theta = 4/7, deg(Q) = %d (m=%d terms), optimal P:\n", 2*m - 1, m);
        printf("  R* = %.10f, c* = %.12f, kappa = %.12f (target > 0.4077)\n", R, c, kap);
        printf("  a = [");
        for (int k = 0; k < m; k++) printf("%s%.10f", k ? ", " : "", a[k]);
        printf("]\n");
    }

    return 0;
}
