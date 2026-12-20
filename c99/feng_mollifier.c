/*
 * feng_mollifier.c — Exact Cauchy-Contour Multi-Piece Feng (2012) / PRZZ (2019)
 * Mollifier Evaluator & Optimizer at theta = 4/7.
 *
 * Evaluates c(P_1, ..., P_K, Q, R, theta) for pieces k in {0, 2, 3, ...} where:
 *   k = 0: Conrey piece mu(n) P_1(log(y/n)/log y), P_1(0)=0, P_1(1)=1
 *   k >= 2: Feng piece (mu * Lambda_k)(n) / (k! * log^k y) * P_k(log(y/n)/log y), P_k(0)=0
 *
 * Uses exact 4D Cauchy contour integration on circles:
 *   |z_1| = r1, |z_2| = r2 (r1 > r2 > theta*R + rho), |a + R| = rho, |b + R| = rho.
 *
 * Alternating exact quadratic solves:
 *   - Given Q, R: build Gram matrix G for all (P_1, ..., P_K) and solve SPD system.
 *   - Given P, R: build kernel S(a, b) and solve exact quadratic system for Q.
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <string.h>
#include <omp.h>

#define MAX_DIM 48
#define MAX_PIECES 4
#define MAX_K 4
#define MAX_NZ 64
#define MAX_NA 32

typedef struct {
    int n_pieces;
    int ks[MAX_PIECES];      /* e.g. {0, 2, 3} */
    int degs[MAX_PIECES];    /* polynomial degree for each piece */
    int dim;                 /* total number of basis monomials */
    int piece_of[MAX_DIM];
    int deg_of[MAX_DIM];
} Basis;

static void init_basis(Basis *B, int n_pieces, const int *ks, const int *degs) {
    B->n_pieces = n_pieces;
    B->dim = 0;
    for (int p = 0; p < n_pieces; p++) {
        B->ks[p] = ks[p];
        B->degs[p] = degs[p];
        for (int m = 1; m <= degs[p]; m++) {
            B->piece_of[B->dim] = p;
            B->deg_of[B->dim] = m;
            B->dim++;
        }
    }
}

/* Solve n x n linear system A x = b (Gaussian elimination with partial pivoting) */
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

/* Check positive definiteness via Cholesky decomposition; returns 1 if SPD, 0 otherwise */
static int is_spd(int n, double A[MAX_DIM][MAX_DIM], double *min_diag_L) {
    double L[MAX_DIM][MAX_DIM];
    memset(L, 0, sizeof(L));
    double md = 1e100;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j <= i; j++) {
            double s = A[i][j];
            for (int k = 0; k < j; k++) s -= L[i][k] * L[j][k];
            if (i == j) {
                if (s <= 0.0) {
                    if (min_diag_L) *min_diag_L = s;
                    return 0;
                }
                L[i][j] = sqrt(s);
                if (L[i][j] < md) md = L[i][j];
            } else {
                L[i][j] = s / L[j][j];
            }
        }
    }
    if (min_diag_L) *min_diag_L = md;
    return 1;
}

/* Convert Q(t) = a0 + sum_{j=0}^{mQ-1} b[j]*(1-2t)^{2j+1} to monomials q[0..2*mQ-1] */
static void Q_sym_to_mono(double a0, int mQ, const double *b, double *q, int *degQ) {
    int D = 2 * mQ - 1;
    *degQ = D;
    for (int i = 0; i <= D; i++) q[i] = 0.0;
    q[0] = a0;
    for (int j = 0; j < mQ; j++) {
        int d = 2 * j + 1;
        double binom = 1.0, p = 1.0;
        for (int r = 0; r <= d; r++) {
            q[r] += b[j] * binom * p;
            binom = binom * (d - r) / (r + 1);
            p *= -2.0;
        }
    }
}

/* Taylor coefficients of u^2 / (u + a) = u - a + a^2/u - a^3/u^2 + ... */
static inline void taylor_A(double complex u, int maxk, double complex out[MAX_K + 1]) {
    out[0] = u;
    if (maxk >= 1) out[1] = -1.0;
    double complex inv = 1.0 / u;
    double sign = 1.0;
    for (int k = 2; k <= maxk; k++) {
        out[k] = sign * inv;
        inv /= u;
        sign = -sign;
    }
}

/* Build Gram matrix G[dim][dim] for P basis given monomial Q[0..degQ], R, theta */
static void build_gram_P(const Basis *B, int degQ, const double *q_mono,
                         double R, double theta, int Nz, int Na,
                         double G_out[MAX_DIM][MAX_DIM], double *sym_err_out) {
    const double pi = 3.14159265358979323846;
    const double r1 = 4.0, r2 = 2.0, rho = 0.25;

    double complex z1s[MAX_NZ], z2s[MAX_NZ], das[MAX_NA], Qwt[MAX_NA];
    for (int k = 0; k < Nz; k++) {
        double ang = 2.0 * pi * k / Nz;
        z1s[k] = r1 * (cos(ang) + I * sin(ang));
        z2s[k] = r2 * (cos(ang) + I * sin(ang));
    }
    for (int k = 0; k < Na; k++) {
        double ang = 2.0 * pi * k / Na;
        das[k] = rho * (cos(ang) + I * sin(ang));
        double complex s = 0.0;
        double fact = 1.0;
        double complex inv = 1.0 / das[k];
        double sign = 1.0;
        for (int d = 0; d <= degQ; d++) {
            if (d > 0) fact *= d;
            s += q_mono[d] * sign * fact * inv;
            inv /= das[k];
            sign = -sign;
        }
        Qwt[k] = s * (das[k] / (double)Na);
    }

    int max_m = 0, maxk = 0;
    for (int p = 0; p < B->n_pieces; p++) {
        if (B->degs[p] > max_m) max_m = B->degs[p];
        if (B->ks[p] > maxk) maxk = B->ks[p];
    }

    double complex P1_tab[MAX_NZ][MAX_DIM], P2_tab[MAX_NZ][MAX_DIM];
    for (int i = 0; i < Nz; i++) {
        double complex ez1 = cexp(z1s[i]) * (z1s[i] / (double)Nz);
        double complex ez2 = cexp(z2s[i]) * (z2s[i] / (double)Nz);
        double fact = 1.0;
        double complex inv1 = 1.0 / z1s[i], inv2 = 1.0 / z2s[i];
        for (int m = 1; m <= max_m; m++) {
            fact *= m;
            inv1 /= z1s[i];
            inv2 /= z2s[i];
            P1_tab[i][m] = ez1 * fact * inv1;
            P2_tab[i][m] = ez2 * fact * inv2;
        }
    }

    /* Precompute K sparse entries for each (iz1, iz2) */
    int dim = B->dim;
    double complex G_tot[MAX_DIM][MAX_DIM];
    memset(G_tot, 0, sizeof(G_tot));

    /* Parallelize over ia (at most 2 threads) */
    #pragma omp parallel num_threads(2)
    {
        double complex G_loc[MAX_DIM][MAX_DIM];
        memset(G_loc, 0, sizeof(G_loc));

        #pragma omp for schedule(static)
        for (int ia = 0; ia < Na; ia++) {
            double complex a = -R + das[ia];
            double complex as_ = theta * a;
            double complex Qa = Qwt[ia];

            for (int ib = 0; ib < Na; ib++) {
                double complex b = -R + das[ib];
                double complex bs_ = theta * b;
                double complex w_ab = Qa * Qwt[ib] / (theta * (a + b));
                double complex e_ab = cexp(-(a + b));

                double complex A1s[MAX_NZ][MAX_K + 1], B1s[MAX_NZ][MAX_K + 1];
                double complex A2s[MAX_NZ][MAX_K + 1], B2s[MAX_NZ][MAX_K + 1];
                for (int i = 0; i < Nz; i++) {
                    taylor_A(bs_ + z1s[i], maxk, A1s[i]);
                    taylor_A(z1s[i] - as_, maxk, B1s[i]);
                    taylor_A(as_ + z2s[i], maxk, A2s[i]);
                    taylor_A(z2s[i] - bs_, maxk, B2s[i]);
                }

                /* Accumulate W_piece[p1][p2][iz1][iz2] -> directly into G_loc */
                for (int iz1 = 0; iz1 < Nz; iz1++) {
                    for (int iz2 = 0; iz2 < Nz; iz2++) {
                        double complex s = z1s[iz1] + z2s[iz2];
                        double complex invs = 1.0 / s;
                        double complex invs2 = invs * invs;
                        double complex invs3 = invs2 * invs;
                        double complex invs5 = invs3 * invs2;

                        double complex Gab[MAX_K + 1][MAX_K + 1];
                        for (int i = 0; i <= maxk; i++) {
                            for (int j = 0; j <= maxk; j++) {
                                Gab[i][j] = A1s[iz1][i] * A2s[iz2][j] - e_ab * B1s[iz1][i] * B2s[iz2][j];
                            }
                        }

                        double complex M_p[MAX_PIECES][MAX_PIECES];
                        for (int p1 = 0; p1 < B->n_pieces; p1++) {
                            int k1 = B->ks[p1];
                            for (int p2 = 0; p2 < B->n_pieces; p2++) {
                                int k2 = B->ks[p2];
                                double complex val = invs * Gab[k1][k2];
                                if (k1 >= 1) val += invs2 * Gab[k1 - 1][k2];
                                if (k2 >= 1) val += invs2 * Gab[k1][k2 - 1];
                                if (k1 >= 1 && k2 >= 1) val += 2.0 * invs3 * Gab[k1 - 1][k2 - 1];
                                if (k1 >= 2 && k2 >= 2) val += invs5 * Gab[k1 - 2][k2 - 2];
                                if (k1 >= 3 && k2 >= 2) val += -invs5 * invs * Gab[k1 - 3][k2 - 2];
                                if (k1 >= 2 && k2 >= 3) val += -invs5 * invs * Gab[k1 - 2][k2 - 3];
                                if (k1 >= 3 && k2 >= 3) val += 2.0 * invs5 * invs2 * Gab[k1 - 3][k2 - 3];
                                M_p[p1][p2] = val * w_ab;
                            }
                        }

                        for (int bi = 0; bi < dim; bi++) {
                            int p1 = B->piece_of[bi];
                            double complex p1v = P1_tab[iz1][B->deg_of[bi]];
                            for (int bj = 0; bj < dim; bj++) {
                                int p2 = B->piece_of[bj];
                                G_loc[bi][bj] += p1v * P2_tab[iz2][B->deg_of[bj]] * M_p[p1][p2];
                            }
                        }
                    }
                }
            }
        }

        #pragma omp critical
        {
            for (int i = 0; i < dim; i++)
                for (int j = 0; j < dim; j++)
                    G_tot[i][j] += G_loc[i][j];
        }
    }

    double sym_err = 0.0;
    for (int i = 0; i < dim; i++) {
        for (int j = 0; j < dim; j++) {
            G_out[i][j] = creal(G_tot[i][j]);
        }
    }
    for (int i = 0; i < dim; i++) {
        for (int j = i + 1; j < dim; j++) {
            double d = fabs(G_out[i][j] - G_out[j][i]);
            if (d > sym_err) sym_err = d;
            double avg = 0.5 * (G_out[i][j] + G_out[j][i]);
            G_out[i][j] = G_out[j][i] = avg;
        }
    }
    if (sym_err_out) *sym_err_out = sym_err;
}

/* Minimize p^T G p subject to sum_{m in piece 0} p_m = 1 */
static double solve_opt_P(const Basis *B, double G[MAX_DIM][MAX_DIM], double *p_out) {
    int dim = B->dim;
    double e1[MAX_DIM], sol[MAX_DIM];
    for (int i = 0; i < dim; i++) e1[i] = (B->piece_of[i] == 0) ? 1.0 : 0.0;
    if (solve_linear(dim, G, e1, sol) != 0) return 1e100;
    double denom = 0.0;
    for (int i = 0; i < dim; i++) denom += e1[i] * sol[i];
    for (int i = 0; i < dim; i++) p_out[i] = sol[i] / denom;
    return 1.0 / denom;
}

int main(void) {
    double theta = 4.0 / 7.0;
    double R = 1.30;
    /* Conrey Q from Milestone 2: a0=0.49267, b=[0.62271, -0.17278, 0.07358, -0.01618] */
    double a0 = 0.4926703379;
    double bQ[4] = { 0.6227115255, -0.1727777053, 0.0735801854, -0.0161843436 };
    double q_mono[16];
    int degQ;
    Q_sym_to_mono(a0, 4, bQ, q_mono, &degQ);

    printf("=== Milestone 3 Diagnostic: Multi-Piece Feng Mollifier at theta = 4/7, R = %.2f ===\n\n", R);

    struct { const char *name; int np; int ks[4]; int degs[4]; } cases[5] = {
        { "1-piece (k=0), dP=5",         1, {0},       {5} },
        { "2-piece (k=0,2), dP=5,3",     2, {0, 2},    {5, 3} },
        { "2-piece (k=0,2), dP=5,5",     2, {0, 2},    {5, 5} },
        { "3-piece (k=0,2,3), dP=5,4,3", 3, {0, 2, 3}, {5, 4, 3} },
        { "3-piece (k=0,2,3), dP=5,5,5", 3, {0, 2, 3}, {5, 5, 5} },
    };

    for (int ci = 0; ci < 5; ci++) {
        Basis B;
        init_basis(&B, cases[ci].np, cases[ci].ks, cases[ci].degs);
        double G[MAX_DIM][MAX_DIM], p[MAX_DIM], sym_err = 0.0, min_L = 0.0;
        build_gram_P(&B, degQ, q_mono, R, theta, 28, 20, G, &sym_err);
        int spd = is_spd(B.dim, G, &min_L);
        double c = solve_opt_P(&B, G, p);
        double kap = 1.0 - log(c) / R;
        printf("%-30s: SPD=%d (minL=%.3e), sym_err=%.2e, c=%.10f, kappa=%.10f\n",
               cases[ci].name, spd, min_L, sym_err, c, kap);
    }

    return 0;
}
