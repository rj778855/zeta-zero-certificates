/*
 * feng_opt.c — Joint Variational Optimizer for Multi-Piece Feng (2012) / PRZZ (2019)
 * Mollifier at theta = 4/7 (and theta = 1/2) on ARM64 Linux (OMP_NUM_THREADS=2).
 *
 * Pieces:
 *   k = 0: Conrey piece mu(n) P_1(log(y/n)/log y), P_1(0)=0, P_1(1)=1
 *   k = 2: Feng 2nd piece (mu * Lambda_2)(n)/(2! log^2 y) P_2(log(y/n)/log y), P_2(0)=0
 *   k = 3: Feng 3rd piece (mu * Lambda_3)(n)/(3! log^3 y) P_3(log(y/n)/log y), P_3(0)=0
 *
 * Uses exact 4D Cauchy contour integration with alternating exact SPD quadratic solves
 * for (P_1, ..., P_K) and Q, inside a 1D golden-section search over R.
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <string.h>
#include <omp.h>

#define MAX_DIM 32
#define MAX_PIECES 4
#define MAX_K 4
#define MAX_NZ 64
#define MAX_NA 48

typedef struct {
    int n_pieces;
    int ks[MAX_PIECES];
    int degs[MAX_PIECES];
    int dim;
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

/* Evaluate Q_wt(da) for monomial polynomial q[0..degQ] */
static double complex eval_Q_wt(int degQ, const double *q_mono, double complex da, int Na) {
    double complex s = 0.0;
    double fact = 1.0;
    double complex inv = 1.0 / da;
    double sign = 1.0;
    for (int d = 0; d <= degQ; d++) {
        if (d > 0) fact *= d;
        s += q_mono[d] * sign * fact * inv;
        inv /= da;
        sign = -sign;
    }
    return s * (da / (double)Na);
}

/* Build Gram matrix G[dim][dim] for P basis given Q, R, theta */
static void build_gram_P(const Basis *B, int degQ, const double *q_mono,
                         double R, double theta, int Nz, int Na,
                         double G_out[MAX_DIM][MAX_DIM], double *sym_err_out) {
    const double pi = 3.14159265358979323846;
    const double r1 = 5.2, r2 = 2.8, rho = 1.05;

    double complex z1s[MAX_NZ], z2s[MAX_NZ], das[MAX_NA], Qwt[MAX_NA];
    for (int k = 0; k < Nz; k++) {
        double ang = 2.0 * pi * k / Nz;
        z1s[k] = r1 * (cos(ang) + I * sin(ang));
        z2s[k] = r2 * (cos(ang) + I * sin(ang));
    }
    for (int k = 0; k < Na; k++) {
        double ang = 2.0 * pi * k / Na;
        das[k] = rho * (cos(ang) + I * sin(ang));
        Qwt[k] = eval_Q_wt(degQ, q_mono, das[k], Na);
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

    int dim = B->dim;
    double complex G_tot[MAX_DIM][MAX_DIM];
    memset(G_tot, 0, sizeof(G_tot));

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

                for (int iz1 = 0; iz1 < Nz; iz1++) {
                    for (int iz2 = 0; iz2 < Nz; iz2++) {
                        double complex s = z1s[iz1] + z2s[iz2];
                        double complex invs = 1.0 / s;
                        double complex invs2 = invs * invs;
                        double complex invs3 = invs2 * invs;
                        double complex invs5 = invs3 * invs2;

                        double complex Gab[MAX_K + 1][MAX_K + 1];
                        for (int i = 0; i <= maxk; i++)
                            for (int j = 0; j <= maxk; j++)
                                Gab[i][j] = A1s[iz1][i] * A2s[iz2][j] - e_ab * B1s[iz1][i] * B2s[iz2][j];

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
    for (int i = 0; i < dim; i++)
        for (int j = 0; j < dim; j++)
            G_out[i][j] = creal(G_tot[i][j]);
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

/* Given fixed P coefficients p_vec[0..dim-1], optimize Q(t) = a0 + sum b_j (1-2t)^{2j+1} */
/* Basis for Q: psi_0 = 1 (coeff a0), psi_{j+1} = (1-2t)^{2j+1} (coeff b_j), sum = 1 */
static double solve_opt_Q(const Basis *B, const double *p_vec, int free_a0, int mQ,
                          double R, double theta, int Nz, int Na,
                          double *a0_out, double *b_out) {
    const double pi = 3.14159265358979323846;
    const double r1 = 5.2, r2 = 2.8, rho = 1.05;

    double complex z1s[MAX_NZ], z2s[MAX_NZ], das[MAX_NA];
    for (int k = 0; k < Nz; k++) {
        double ang = 2.0 * pi * k / Nz;
        z1s[k] = r1 * (cos(ang) + I * sin(ang));
        z2s[k] = r2 * (cos(ang) + I * sin(ang));
    }
    for (int k = 0; k < Na; k++) {
        double ang = 2.0 * pi * k / Na;
        das[k] = rho * (cos(ang) + I * sin(ang));
    }

    int maxk = 0;
    for (int p = 0; p < B->n_pieces; p++)
        if (B->ks[p] > maxk) maxk = B->ks[p];

    /* Precompute P_piece(z1) and P_piece(z2) for each piece */
    double complex P1_val[MAX_NZ][MAX_PIECES], P2_val[MAX_NZ][MAX_PIECES];
    memset(P1_val, 0, sizeof(P1_val));
    memset(P2_val, 0, sizeof(P2_val));
    for (int i = 0; i < Nz; i++) {
        double complex ez1 = cexp(z1s[i]) * (z1s[i] / (double)Nz);
        double complex ez2 = cexp(z2s[i]) * (z2s[i] / (double)Nz);
        for (int bi = 0; bi < B->dim; bi++) {
            int p = B->piece_of[bi];
            int m = B->deg_of[bi];
            double fact = 1.0;
            for (int f = 2; f <= m; f++) fact *= f;
            P1_val[i][p] += p_vec[bi] * ez1 * fact / cpow(z1s[i], m + 1);
            P2_val[i][p] += p_vec[bi] * ez2 * fact / cpow(z2s[i], m + 1);
        }
    }

    /* Compute S[ia][ib] = sum_{iz1, iz2} sum_{p1, p2} P1[p1]*P2[p2]*M[p1][p2] / (theta*(a+b)) */
    double complex S_ab[MAX_NA][MAX_NA];

    #pragma omp parallel for num_threads(2) schedule(static)
    for (int ia = 0; ia < Na; ia++) {
        double complex a = -R + das[ia];
        double complex as_ = theta * a;
        for (int ib = 0; ib < Na; ib++) {
            double complex b = -R + das[ib];
            double complex bs_ = theta * b;
            double complex e_ab = cexp(-(a + b));
            double complex A1s[MAX_NZ][MAX_K + 1], B1s[MAX_NZ][MAX_K + 1];
            double complex A2s[MAX_NZ][MAX_K + 1], B2s[MAX_NZ][MAX_K + 1];
            for (int i = 0; i < Nz; i++) {
                taylor_A(bs_ + z1s[i], maxk, A1s[i]);
                taylor_A(z1s[i] - as_, maxk, B1s[i]);
                taylor_A(as_ + z2s[i], maxk, A2s[i]);
                taylor_A(z2s[i] - bs_, maxk, B2s[i]);
            }
            double complex sum = 0.0;
            for (int iz1 = 0; iz1 < Nz; iz1++) {
                for (int iz2 = 0; iz2 < Nz; iz2++) {
                    double complex s = z1s[iz1] + z2s[iz2];
                    double complex invs = 1.0 / s;
                    double complex invs2 = invs * invs;
                    double complex invs3 = invs2 * invs;
                    double complex invs5 = invs3 * invs2;
                    double complex Gab[MAX_K + 1][MAX_K + 1];
                    for (int i = 0; i <= maxk; i++)
                        for (int j = 0; j <= maxk; j++)
                            Gab[i][j] = A1s[iz1][i] * A2s[iz2][j] - e_ab * B1s[iz1][i] * B2s[iz2][j];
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
                            sum += P1_val[iz1][p1] * P2_val[iz2][p2] * val;
                        }
                    }
                }
            }
            S_ab[ia][ib] = sum / (theta * (a + b));
        }
    }

    /* Build Q basis weights on circle:
     * basis 0: 1 (constant)
     * basis j+1 (j=0..mQ-1): (1 - 2t)^{2j+1}
     */
    int nQ = mQ + 1;
    double complex Qbas[MAX_DIM][MAX_NA];
    for (int qid = 0; qid < nQ; qid++) {
        double qm[16];
        memset(qm, 0, sizeof(qm));
        int dQ = 0;
        if (qid == 0) {
            qm[0] = 1.0;
            dQ = 0;
        } else {
            int j = qid - 1;
            dQ = 2 * j + 1;
            double binom = 1.0, pw = 1.0;
            for (int r = 0; r <= dQ; r++) {
                qm[r] = binom * pw;
                binom = binom * (dQ - r) / (r + 1);
                pw *= -2.0;
            }
        }
        for (int ia = 0; ia < Na; ia++)
            Qbas[qid][ia] = eval_Q_wt(dQ, qm, das[ia], Na);
    }

    /* Form H[nQ][nQ] */
    double H[MAX_DIM][MAX_DIM];
    for (int i = 0; i < nQ; i++) {
        for (int j = 0; j < nQ; j++) {
            double complex s = 0.0;
            for (int ia = 0; ia < Na; ia++)
                for (int ib = 0; ib < Na; ib++)
                    s += Qbas[i][ia] * Qbas[j][ib] * S_ab[ia][ib];
            H[i][j] = creal(s);
        }
    }
    for (int i = 0; i < nQ; i++)
        for (int j = i + 1; j < nQ; j++)
            H[i][j] = H[j][i] = 0.5 * (H[i][j] + H[j][i]);

    double qvec[MAX_DIM];
    if (free_a0) {
        /* Minimize q^T H q subject to sum q_i = 1 */
        double ones[MAX_DIM], sol[MAX_DIM];
        for (int i = 0; i < nQ; i++) ones[i] = 1.0;
        solve_linear(nQ, H, ones, sol);
        double den = 0.0;
        for (int i = 0; i < nQ; i++) den += sol[i];
        for (int i = 0; i < nQ; i++) qvec[i] = sol[i] / den;
    } else {
        /* Fix qvec[0] = 0.5, minimize over qvec[1..nQ-1] with sum_{j>=1} qvec[j] = 0.5 */
        qvec[0] = 0.5;
        if (mQ == 1) {
            qvec[1] = 0.5;
        } else {
            /* Write qvec[1] = 0.5 - sum_{j=2}^{nQ-1} qvec[j]; free vars are qvec[2..nQ-1] */
            int nf = mQ - 1;
            double A[MAX_DIM][MAX_DIM], rhs[MAX_DIM], x[MAX_DIM];
            /* Base vector q0 = [0.5, 0.5, 0, ...] */
            /* Basis vectors v_r (r=0..nf-1): -1 at idx 1, +1 at idx r+2 */
            for (int r = 0; r < nf; r++) {
                int ir = r + 2;
                rhs[r] = -(0.5 * (H[ir][0] - H[1][0]) + 0.5 * (H[ir][1] - H[1][1]));
                for (int c = 0; c < nf; c++) {
                    int ic = c + 2;
                    A[r][c] = H[ir][ic] - H[ir][1] - H[1][ic] + H[1][1];
                }
            }
            solve_linear(nf, A, rhs, x);
            double s = 0.0;
            for (int r = 0; r < nf; r++) {
                qvec[r + 2] = x[r];
                s += x[r];
            }
            qvec[1] = 0.5 - s;
        }
    }

    *a0_out = qvec[0];
    for (int j = 0; j < mQ; j++) b_out[j] = qvec[j + 1];

    double c_val = 0.0;
    for (int i = 0; i < nQ; i++)
        for (int j = 0; j < nQ; j++)
            c_val += qvec[i] * H[i][j] * qvec[j];
    return c_val;
}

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

/* Jointly optimize (P, Q) at fixed R */
static double optimize_PQ_at_R(const Basis *B, int free_a0, int mQ, double R, double theta,
                               int Nz, int Na, double *p_out, double *a0_out, double *b_out) {
    /* Initialize Q = 0.5 + 0.5*(1-2t) */
    double a0 = 0.5, b[16];
    memset(b, 0, sizeof(b));
    b[0] = 0.5;
    double q_mono[16];
    int degQ;
    double c_prev = 1e100, c_cur = 1e99;

    for (int it = 0; it < 12; it++) {
        Q_sym_to_mono(a0, mQ, b, q_mono, &degQ);
        double G[MAX_DIM][MAX_DIM];
        build_gram_P(B, degQ, q_mono, R, theta, Nz, Na, G, NULL);
        c_cur = solve_opt_P(B, G, p_out);
        if (mQ > 1 || free_a0) {
            c_cur = solve_opt_Q(B, p_out, free_a0, mQ, R, theta, Nz, Na, &a0, b);
        }
        if (fabs(c_prev - c_cur) < 1e-10) break;
        c_prev = c_cur;
    }
    *a0_out = a0;
    for (int j = 0; j < mQ; j++) b_out[j] = b[j];
    return c_cur;
}

static double optimize_PQR(const Basis *B, int free_a0, int mQ, double theta,
                           double R_lo, double R_hi, int Nz, int Na,
                           double *best_R, double *best_c, double *best_p,
                           double *best_a0, double *best_b) {
    const double gr = 0.6180339887498949;
    double lo = R_lo, hi = R_hi;
    double x1 = hi - gr * (hi - lo);
    double x2 = lo + gr * (hi - lo);
    double p_tmp[MAX_DIM], a0_tmp, b_tmp[16];
    double f1 = 1.0 - log(optimize_PQ_at_R(B, free_a0, mQ, x1, theta, Nz, Na, p_tmp, &a0_tmp, b_tmp)) / x1;
    double f2 = 1.0 - log(optimize_PQ_at_R(B, free_a0, mQ, x2, theta, Nz, Na, p_tmp, &a0_tmp, b_tmp)) / x2;
    for (int it = 0; it < 22; it++) {
        if (f1 < f2) {
            lo = x1; x1 = x2; f1 = f2;
            x2 = lo + gr * (hi - lo);
            f2 = 1.0 - log(optimize_PQ_at_R(B, free_a0, mQ, x2, theta, Nz, Na, p_tmp, &a0_tmp, b_tmp)) / x2;
        } else {
            hi = x2; x2 = x1; f2 = f1;
            x1 = hi - gr * (hi - lo);
            f1 = 1.0 - log(optimize_PQ_at_R(B, free_a0, mQ, x1, theta, Nz, Na, p_tmp, &a0_tmp, b_tmp)) / x1;
        }
    }
    *best_R = 0.5 * (lo + hi);
    *best_c = optimize_PQ_at_R(B, free_a0, mQ, *best_R, theta, Nz, Na, best_p, best_a0, best_b);
    return 1.0 - log(*best_c) / (*best_R);
}

static void print_solution(const Basis *B, int mQ, double R, double c, double kap,
                           const double *p, double a0, const double *b) {
    printf("  R* = %.8f, c* = %.10f, bound = %.10f\n", R, c, kap);
    printf("  Q(t) = %.8f", a0);
    for (int j = 0; j < mQ; j++) printf(" %+.8f*(1-2t)^%d", b[j], 2*j+1);
    printf("\n");
    for (int pi = 0; pi < B->n_pieces; pi++) {
        printf("  P_%d(u) [k=%d] =", pi + 1, B->ks[pi]);
        for (int bi = 0; bi < B->dim; bi++) {
            if (B->piece_of[bi] == pi) printf(" %+.8f*u^%d", p[bi], B->deg_of[bi]);
        }
        printf("\n");
    }
}

int main(void) {
    double theta = 4.0 / 7.0;
    double R, c, p[MAX_DIM], a0, b[16];

    printf("=== Milestone 3: Joint Multi-Piece Feng Mollifier Optimization (theta = 4/7) ===\n\n");

    /* 1. Simple critical-line zeros (kappa*, linear Q, free a0) */
    printf("--- 1. Simple Critical-Line Zeros (kappa*, linear Q, theta = 4/7) ---\n");
    {
        Basis B2; int ks2[2] = {0, 2}, d2[2] = {4, 3};
        init_basis(&B2, 2, ks2, d2);
        double ks = optimize_PQR(&B2, 1, 1, theta, 1.05, 1.30, 40, 26, &R, &c, p, &a0, b);
        printf("[2-piece k=(0,2), dP=(4,3), linear Q]:\n");
        print_solution(&B2, 1, R, c, ks, p, a0, b);

        Basis B3; int ks3[3] = {0, 2, 3}, d3[3] = {4, 3, 3};
        init_basis(&B3, 3, ks3, d3);
        double ks3v = optimize_PQR(&B3, 1, 1, theta, 1.05, 1.30, 40, 26, &R, &c, p, &a0, b);
        printf("[3-piece k=(0,2,3), dP=(4,3,3), linear Q]:\n");
        print_solution(&B3, 1, R, c, ks3v, p, a0, b);
    }

    /* 2. Critical-line zeros (kappa, strict Q(x)+Q(1-x)=1, deg(Q)=5) */
    printf("\n--- 2. Critical-Line Zeros (kappa, Strict Q(x)+Q(1-x)=1, deg(Q)=5, theta = 4/7) ---\n");
    {
        Basis B2; int ks2[2] = {0, 2}, d2[2] = {4, 3};
        init_basis(&B2, 2, ks2, d2);
        double k2 = optimize_PQR(&B2, 0, 3, theta, 1.20, 1.45, 40, 26, &R, &c, p, &a0, b);
        printf("[2-piece k=(0,2), dP=(4,3), strict deg(Q)=5]:\n");
        print_solution(&B2, 3, R, c, k2, p, a0, b);

        Basis B3; int ks3[3] = {0, 2, 3}, d3[3] = {4, 3, 3};
        init_basis(&B3, 3, ks3, d3);
        double k3 = optimize_PQR(&B3, 0, 3, theta, 1.20, 1.45, 40, 26, &R, &c, p, &a0, b);
        printf("[3-piece k=(0,2,3), dP=(4,3,3), strict deg(Q)=5]:\n");
        print_solution(&B3, 3, R, c, k3, p, a0, b);
    }

    /* 3. Critical-line zeros (kappa, Conrey Q(x)+Q(1-x)=2*a0>0, deg(Q)=5) */
    printf("\n--- 3. Critical-Line Zeros (kappa, Conrey Q(x)+Q(1-x)=2*a0>0, deg(Q)=5, theta = 4/7) ---\n");
    {
        Basis B2; int ks2[2] = {0, 2}, d2[2] = {4, 3};
        init_basis(&B2, 2, ks2, d2);
        double k2 = optimize_PQR(&B2, 1, 3, theta, 1.15, 1.45, 40, 26, &R, &c, p, &a0, b);
        printf("[2-piece k=(0,2), dP=(4,3), Conrey deg(Q)=5]:\n");
        print_solution(&B2, 3, R, c, k2, p, a0, b);

        Basis B3; int ks3[3] = {0, 2, 3}, d3[3] = {4, 3, 3};
        init_basis(&B3, 3, ks3, d3);
        double k3 = optimize_PQR(&B3, 1, 3, theta, 1.15, 1.45, 40, 26, &R, &c, p, &a0, b);
        printf("[3-piece k=(0,2,3), dP=(4,3,3), Conrey deg(Q)=5]:\n");
        print_solution(&B3, 3, R, c, k3, p, a0, b);
    }

    /* 4. Check theta = 1/2 (classical Feng length) for 2-piece */
    printf("\n--- 4. Classical Length Check (theta = 1/2, 2-piece k=(0,2), Conrey deg(Q)=5) ---\n");
    {
        Basis B2; int ks2[2] = {0, 2}, d2[2] = {4, 3};
        init_basis(&B2, 2, ks2, d2);
        double k2 = optimize_PQR(&B2, 1, 3, 0.5, 1.20, 1.50, 40, 26, &R, &c, p, &a0, b);
        print_solution(&B2, 3, R, c, k2, p, a0, b);
    }

    return 0;
}
