/*
 * mollifier_opt.c — Exact Variational / Quadratic-Solve Optimizer for Conrey (1989)
 * 1-Piece Mollifier Functional at theta = 4/7 (and theta = 1/2).
 *
 * Uses alternating exact SPD linear solves for P and Q (Cholesky / Gaussian elimination
 * with partial pivoting) inside a 1D golden-section search over R.
 *
 * Modes:
 *   1. Strict symmetry: Q(0)=1, Q(x)+Q(1-x)=1 (a0 = 0.5 fixed, implies Q(1)=0).
 *   2. Conrey generalized symmetry: Q(0)=1, Q(x)+Q(1-x)=2*a0 > 0 (a0 free).
 *   3. Simple zeros (kappa*): linear Q(x) = a0 + (1-a0)*(1-2x) (both strict a0=0.5 and free a0).
 *   4. Finite-degree polynomial P(u) vs exact optimal P*(u) = sinh(lam*u)/sinh(lam).
 *   5. Quadrature convergence check: GL_N = 32, 64, 128, 256.
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

#define MAX_DIM 32
#define MAX_GL 256

static double gl_x[MAX_GL];
static double gl_w[MAX_GL];
static int gl_n = 64;

static void init_gl(int n) {
    gl_n = n;
    int m = (n + 1) / 2;
    const double pi = 3.14159265358979323846264338327950288;
    for (int i = 0; i < m; i++) {
        double z = cos(pi * (i + 0.75) / (n + 0.5));
        double pp = 0.0;
        for (int iter = 0; iter < 60; iter++) {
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
        gl_x[i] = 0.5 * (1.0 - z);
        gl_x[n - 1 - i] = 0.5 * (1.0 + z);
        double wi = 1.0 / ((1.0 - z * z) * pp * pp);
        gl_w[i] = wi;
        gl_w[n - 1 - i] = wi;
    }
}

/* Solve n x n linear system A x = b using Gaussian elimination with partial pivoting */
static int solve_linear(int n, double A[MAX_DIM][MAX_DIM], double b[MAX_DIM], double x[MAX_DIM]) {
    double M[MAX_DIM][MAX_DIM + 1];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) M[i][j] = A[i][j];
        M[i][n] = b[i];
    }
    for (int col = 0; col < n; col++) {
        int piv = col;
        double maxv = fabs(M[col][col]);
        for (int row = col + 1; row < n; row++) {
            if (fabs(M[row][col]) > maxv) {
                maxv = fabs(M[row][col]);
                piv = row;
            }
        }
        if (maxv < 1e-15) return -1;
        if (piv != col) {
            for (int j = col; j <= n; j++) {
                double tmp = M[col][j];
                M[col][j] = M[piv][j];
                M[piv][j] = tmp;
            }
        }
        double diag = M[col][col];
        for (int row = col + 1; row < n; row++) {
            double f = M[row][col] / diag;
            for (int j = col; j <= n; j++) M[row][j] -= f * M[col][j];
        }
    }
    for (int i = n - 1; i >= 0; i--) {
        double s = M[i][n];
        for (int j = i + 1; j < n; j++) s -= M[i][j] * x[j];
        x[i] = s / M[i][i];
    }
    return 0;
}

/*
 * Basis for Q(y):
 *   If free_a0 == 0 (strict Q(x)+Q(1-x)=1):
 *     Q(y) = 0.5 + 0.5*(1-2y) + sum_{k=1}^{m-1} c_k * ( (1-2y)^{2k+1} - (1-2y) )
 *     Wait: automatically Q(0) = 1, Q(1) = 0, Q(y)+Q(1-y) = 1 for all c_k!
 *     Dimension of free variables: m - 1 (for k = 1 .. m-1).
 *   If free_a0 == 1 (Conrey generalized Q(0)=1, Q(x)+Q(1-x)=2*a0):
 *     Q(y) = (1-2y) + sum_{k=0}^{m-1} d_k * phi_k(y)
 *     where:
 *       phi_0(y) = 1 - (1-2y) = 2y          (corresponds to a0 = d_0)
 *       phi_k(y) = (1-2y)^{2k+1} - (1-2y)   (for k = 1 .. m-1)
 *     Automatically Q(0) = 1 and Q(y)+Q(1-y) = 2*d_0!
 *     Dimension of free variables: m.
 */
static void eval_Q_basis(int free_a0, int m, double y, double *q0, double *dq0,
                         double *phi, double *dphi) {
    double u = 1.0 - 2.0 * y;
    if (!free_a0) {
        *q0 = 0.5 + 0.5 * u; /* = 1 - y */
        *dq0 = -1.0;
        for (int k = 1; k < m; k++) {
            int p = 2 * k + 1;
            phi[k - 1] = pow(u, p) - u;
            dphi[k - 1] = -2.0 * (p * pow(u, p - 1) - 1.0);
        }
    } else {
        *q0 = u; /* 1 - 2y */
        *dq0 = -2.0;
        phi[0] = 1.0 - u; /* 2y */
        dphi[0] = 2.0;
        for (int k = 1; k < m; k++) {
            int p = 2 * k + 1;
            phi[k] = pow(u, p) - u;
            dphi[k] = -2.0 * (p * pow(u, p - 1) - 1.0);
        }
    }
}

/* Given alpha = I_{P'P'}/theta and beta = theta*I_{PP}, solve exact quadratic minimum for Q */
static void solve_optimal_Q(int free_a0, int m, double R, double alpha, double beta,
                            double *vars, double *out_J00, double *out_J11, double *out_q1) {
    int n = free_a0 ? m : (m - 1);
    double A[MAX_DIM][MAX_DIM], rhs[MAX_DIM];
    memset(A, 0, sizeof(A));
    memset(rhs, 0, sizeof(rhs));

    if (n > 0) {
        for (int iy = 0; iy < gl_n; iy++) {
            double y = gl_x[iy], wy = gl_w[iy];
            double ey = exp(2.0 * R * y);
            double q0, dq0, phi[MAX_DIM], dphi[MAX_DIM];
            eval_Q_basis(free_a0, m, y, &q0, &dq0, phi, dphi);
            double g0 = dq0 + R * q0;
            double gphi[MAX_DIM];
            for (int i = 0; i < n; i++) gphi[i] = dphi[i] + R * phi[i];

            for (int i = 0; i < n; i++) {
                rhs[i] -= wy * ey * (alpha * q0 * phi[i] + beta * g0 * gphi[i]);
                for (int j = 0; j < n; j++) {
                    A[i][j] += wy * ey * (alpha * phi[i] * phi[j] + beta * gphi[i] * gphi[j]);
                }
            }
        }
        /* Boundary term: 0.5 * exp(2R) * Q(1)^2 */
        /* At y = 1: u = -1 */
        if (free_a0) {
            /* q0(1) = -1, phi_0(1) = 2, phi_k(1) = 0 for k >= 1 */
            double e2R = exp(2.0 * R);
            /* 0.5 * e2R * (-1 + 2*d_0)^2 -> grad wrt d_0 is 0.5*e2R*2*(-1+2*d_0)*2 = 2*e2R*(2*d_0 - 1) */
            /* Wait: in our A*x = rhs, grad of 0.5*x^T A x - rhs^T x = 0 -> A_{00} += 2*e2R*2? Let's be exact! */
            /* 0.5 * e2R * (q0(1) + phi_0(1)*d0)^2 -> Hessian_{00} += e2R * phi_0(1)^2, rhs_0 -= e2R * q0(1) * phi_0(1) */
            /* Note: integral term above had A_{ij} = int (alpha*phi_i*phi_j + ...), which is 1/2 of Hessian of (alpha*J00 + beta*J11) */
            /* So for 0.5 * e2R * (q0(1) + sum phi_i(1) x_i)^2, 1/2 of Hessian is 0.5 * e2R * phi_i(1)*phi_j(1), and -1/2 of linear is -0.5 * e2R * q0(1)*phi_i(1) */
            A[0][0] += 0.5 * e2R * 4.0;
            rhs[0] -= 0.5 * e2R * (-1.0) * 2.0;
        }
        solve_linear(n, A, rhs, vars);
    }

    /* Evaluate J00, J11, Q(1) */
    double J00 = 0.0, J11 = 0.0;
    for (int iy = 0; iy < gl_n; iy++) {
        double y = gl_x[iy], wy = gl_w[iy];
        double ey = exp(2.0 * R * y);
        double q0, dq0, phi[MAX_DIM], dphi[MAX_DIM];
        eval_Q_basis(free_a0, m, y, &q0, &dq0, phi, dphi);
        double qy = q0, dqy = dq0;
        for (int i = 0; i < n; i++) {
            qy += vars[i] * phi[i];
            dqy += vars[i] * dphi[i];
        }
        double gy = dqy + R * qy;
        J00 += wy * ey * qy * qy;
        J11 += wy * ey * gy * gy;
    }
    *out_J00 = J00;
    *out_J11 = J11;
    *out_q1 = free_a0 ? (-1.0 + 2.0 * vars[0]) : 0.0;
}

/*
 * Solve exact optimal finite-degree polynomial P(u) of degree d_P with P(0)=0, P(1)=1:
 *   P(u) = u + sum_{k=2}^{d_P} p_k * (u^k - u)
 * Minimizes (J00/theta) * int P'^2 du + (theta*J11) * int P^2 du.
 */
static void solve_optimal_P_poly(int d_P, double J00, double J11, double theta,
                                 double *p_vars, double *out_Ipp, double *out_Idpdp) {
    int n = d_P - 1; /* k = 2 .. d_P */
    double c1 = J00 / theta;
    double c2 = theta * J11;
    double A[MAX_DIM][MAX_DIM], rhs[MAX_DIM];
    memset(A, 0, sizeof(A));
    memset(rhs, 0, sizeof(rhs));

    if (n > 0) {
        for (int iu = 0; iu < gl_n; iu++) {
            double u = gl_x[iu], wu = gl_w[iu];
            double p0 = u, dp0 = 1.0;
            double psi[MAX_DIM], dpsi[MAX_DIM];
            for (int i = 0; i < n; i++) {
                int k = i + 2;
                psi[i] = pow(u, k) - u;
                dpsi[i] = k * pow(u, k - 1) - 1.0;
            }
            for (int i = 0; i < n; i++) {
                rhs[i] -= wu * (c1 * dp0 * dpsi[i] + c2 * p0 * psi[i]);
                for (int j = 0; j < n; j++) {
                    A[i][j] += wu * (c1 * dpsi[i] * dpsi[j] + c2 * psi[i] * psi[j]);
                }
            }
        }
        solve_linear(n, A, rhs, p_vars);
    }

    double Ipp = 0.0, Idpdp = 0.0;
    for (int iu = 0; iu < gl_n; iu++) {
        double u = gl_x[iu], wu = gl_w[iu];
        double pu = u, dpu = 1.0;
        for (int i = 0; i < n; i++) {
            int k = i + 2;
            pu += p_vars[i] * (pow(u, k) - u);
            dpu += p_vars[i] * (k * pow(u, k - 1) - 1.0);
        }
        Ipp += wu * pu * pu;
        Idpdp += wu * dpu * dpu;
    }
    *out_Ipp = Ipp;
    *out_Idpdp = Idpdp;
}

/* Alternating exact minimization of c(P, Q, R, theta) for fixed R */
/* If d_P == 0, uses exact analytic optimal P*(u) = sinh(lam*u)/sinh(lam) */
static double min_c_at_R(int free_a0, int m_Q, int d_P, double R, double theta,
                         double *q_vars, double *p_vars) {
    /* Initialize with P(u) = u: I_pp = 1/3, I_dpdp = 1 */
    double Ipp = 1.0 / 3.0, Idpdp = 1.0;
    double J00 = 1.0, J11 = 1.0, q1 = 0.0;
    double c_prev = 1e100, c_cur = 1e99;

    for (int iter = 0; iter < 60; iter++) {
        solve_optimal_Q(free_a0, m_Q, R, Idpdp / theta, theta * Ipp, q_vars, &J00, &J11, &q1);
        if (d_P == 0) {
            double lam = theta * sqrt(J11 / J00);
            /* For P*(u) = sinh(lam*u)/sinh(lam): */
            /* int_0^1 P^2 = (sinh(2*lam)/(4*lam) - 1/2) / sinh^2(lam) */
            /* int_0^1 P'^2 = lam^2 * (sinh(2*lam)/(4*lam) + 1/2) / sinh^2(lam) */
            double sh = sinh(lam);
            double sh2 = sinh(2.0 * lam);
            Ipp = (sh2 / (4.0 * lam) - 0.5) / (sh * sh);
            Idpdp = lam * lam * (sh2 / (4.0 * lam) + 0.5) / (sh * sh);
            c_cur = 0.5 * (1.0 + exp(2.0 * R) * q1 * q1) + sqrt(J00 * J11) / tanh(lam);
        } else {
            solve_optimal_P_poly(d_P, J00, J11, theta, p_vars, &Ipp, &Idpdp);
            c_cur = 0.5 * (1.0 + exp(2.0 * R) * q1 * q1) + (Idpdp * J00) / theta + theta * Ipp * J11;
        }
        if (fabs(c_prev - c_cur) < 1e-15) break;
        c_prev = c_cur;
    }
    return c_cur;
}

/* Optimize R by golden-section search */
static double optimize_all(int free_a0, int m_Q, int d_P, double theta,
                           double *best_R, double *best_c, double *q_vars, double *p_vars) {
    double lo = 0.7, hi = 2.0;
    const double gr = 0.6180339887498949;
    double x1 = hi - gr * (hi - lo);
    double x2 = lo + gr * (hi - lo);
    double f1 = 1.0 - log(min_c_at_R(free_a0, m_Q, d_P, x1, theta, q_vars, p_vars)) / x1;
    double f2 = 1.0 - log(min_c_at_R(free_a0, m_Q, d_P, x2, theta, q_vars, p_vars)) / x2;
    for (int it = 0; it < 90; it++) {
        if (f1 < f2) {
            lo = x1; x1 = x2; f1 = f2;
            x2 = lo + gr * (hi - lo);
            f2 = 1.0 - log(min_c_at_R(free_a0, m_Q, d_P, x2, theta, q_vars, p_vars)) / x2;
        } else {
            hi = x2; x2 = x1; f2 = f1;
            x1 = hi - gr * (hi - lo);
            f1 = 1.0 - log(min_c_at_R(free_a0, m_Q, d_P, x1, theta, q_vars, p_vars)) / x1;
        }
    }
    *best_R = 0.5 * (lo + hi);
    *best_c = min_c_at_R(free_a0, m_Q, d_P, *best_R, theta, q_vars, p_vars);
    return 1.0 - log(*best_c) / (*best_R);
}

static void print_Q_coeffs(int free_a0, int m_Q, const double *q_vars) {
    double a0, b[MAX_DIM];
    if (!free_a0) {
        a0 = 0.5;
        double sum_other = 0.0;
        for (int k = 1; k < m_Q; k++) {
            b[k] = q_vars[k - 1];
            sum_other += b[k];
        }
        b[0] = 0.5 - sum_other;
    } else {
        a0 = q_vars[0];
        double sum_other = 0.0;
        for (int k = 1; k < m_Q; k++) {
            b[k] = q_vars[k];
            sum_other += b[k];
        }
        b[0] = 1.0 - a0 - sum_other;
    }
    printf("    Q(x) = %.10f", a0);
    for (int k = 0; k < m_Q; k++) {
        printf(" %+.10f*(1-2x)^%d", b[k], 2 * k + 1);
    }
    printf("\n");
}

static void print_P_coeffs(int d_P, const double *p_vars) {
    double c1 = 1.0;
    for (int i = 0; i < d_P - 1; i++) c1 -= p_vars[i];
    printf("    P(u) = %.10f*u", c1);
    for (int i = 0; i < d_P - 1; i++) {
        printf(" %+.10f*u^%d", p_vars[i], i + 2);
    }
    printf("\n");
}

int main(void) {
    init_gl(64);
    double theta = 4.0 / 7.0;
    double R, c, q_vars[MAX_DIM], p_vars[MAX_DIM];

    printf("=== Milestone 2: Exact Variational Optimization at theta = 4/7 ===\n\n");

    printf("--- 1. Simple Critical-Line Zeros (kappa*, deg(Q) = 1) ---\n");
    double ks_strict = optimize_all(0, 1, 0, theta, &R, &c, q_vars, p_vars);
    printf("  Strict Q(x)=1-x, opt P*:         R=%.10f, c=%.12f, kappa*=%.12f\n", R, c, ks_strict);
    double ks_free = optimize_all(1, 1, 0, theta, &R, &c, q_vars, p_vars);
    printf("  Conrey Q(x)=a0+b0(1-2x), opt P*: R=%.10f, c=%.12f, kappa*=%.12f\n", R, c, ks_free);
    print_Q_coeffs(1, 1, q_vars);
    for (int dP = 3; dP <= 7; dP += 2) {
        double ksp = optimize_all(1, 1, dP, theta, &R, &c, q_vars, p_vars);
        printf("  Conrey linear Q, deg(P)=%d:      R=%.10f, c=%.12f, kappa*=%.12f\n", dP, R, c, ksp);
        if (dP == 5) {
            print_Q_coeffs(1, 1, q_vars);
            print_P_coeffs(dP, p_vars);
        }
    }

    printf("\n--- 2. Critical-Line Zeros (kappa, Strict Q(x)+Q(1-x)=1, opt P*) ---\n");
    for (int m = 2; m <= 6; m++) {
        double k = optimize_all(0, m, 0, theta, &R, &c, q_vars, p_vars);
        printf("  deg(Q)=%2d (m=%d): R=%.10f, c=%.12f, kappa=%.12f\n", 2*m-1, m, R, c, k);
        if (m == 3 || m == 4) print_Q_coeffs(0, m, q_vars);
    }

    printf("\n--- 3. Critical-Line Zeros (kappa, Conrey Q(x)+Q(1-x)=2*a0, opt P*) ---\n");
    for (int m = 2; m <= 7; m++) {
        double k = optimize_all(1, m, 0, theta, &R, &c, q_vars, p_vars);
        printf("  deg(Q)=%2d (m=%d): R=%.10f, c=%.12f, kappa=%.12f\n", 2*m-1, m, R, c, k);
        if (m == 3 || m == 4) print_Q_coeffs(1, m, q_vars);
    }

    printf("\n--- 4. Finite-Degree Polynomial (P, Q) Candidates at theta = 4/7 ---\n");
    for (int free_a0 = 0; free_a0 <= 1; free_a0++) {
        printf("  Mode: %s\n", free_a0 ? "Conrey Q(x)+Q(1-x)=2*a0" : "Strict Q(x)+Q(1-x)=1");
        int configs[3][2] = { {3, 3}, {3, 5}, {4, 5} }; /* {m_Q, d_P} */
        for (int idx = 0; idx < 3; idx++) {
            int mQ = configs[idx][0], dP = configs[idx][1];
            double k = optimize_all(free_a0, mQ, dP, theta, &R, &c, q_vars, p_vars);
            printf("    deg(Q)=%d, deg(P)=%d: R=%.10f, c=%.12f, kappa=%.12f\n",
                   2*mQ-1, dP, R, c, k);
            print_Q_coeffs(free_a0, mQ, q_vars);
            print_P_coeffs(dP, p_vars);
        }
    }

    printf("\n--- 5. Quadrature Convergence Check (free_a0=1, m_Q=4, d_P=5) ---\n");
    int ns[4] = {32, 64, 128, 256};
    for (int i = 0; i < 4; i++) {
        init_gl(ns[i]);
        double k = optimize_all(1, 4, 5, theta, &R, &c, q_vars, p_vars);
        printf("  GL_N=%3d: R=%.12f, c=%.15f, kappa=%.15f\n", ns[i], R, c, k);
    }

    return 0;
}
