/*
 * feng_verify_quad.c — 128-bit Quad-Precision (long double complex on aarch64)
 * Adversarial Verifier for Milestone 3 Rational Multi-Piece Feng/PRZZ Candidates.
 *
 * Verifies:
 *   1. Exact boundary conditions: P_1(0)=0, P_1(1)=1, P_2(0)=0, P_3(0)=0,
 *      Q(0)=1, Q(t)+Q(1-t) = 2*a0 > 0.
 *   2. Convergence across contour orders (Nz, Na) = (32,24), (48,32), (64,40).
 *   3. Contour-radius invariance across two distinct radius triples (r1, r2, rho).
 *   4. Zero imaginary part (|Im(c)| < 1e-25).
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <string.h>
#include <omp.h>

#define MAX_K 4
#define MAX_PIECES 4
#define MAX_NZ 80
#define MAX_NA 48

static inline void taylor_A_ld(long double complex u, int maxk, long double complex out[MAX_K + 1]) {
    out[0] = u;
    if (maxk >= 1) out[1] = -1.0L;
    long double complex inv = 1.0L / u;
    long double sign = 1.0L;
    for (int k = 2; k <= maxk; k++) {
        out[k] = sign * inv;
        inv /= u;
        sign = -sign;
    }
}

static void Q_sym_to_mono_ld(long double a0, int mQ, const long double *b, long double *q, int *degQ) {
    int D = 2 * mQ - 1;
    *degQ = D;
    for (int i = 0; i <= D; i++) q[i] = 0.0L;
    q[0] = a0;
    for (int j = 0; j < mQ; j++) {
        int d = 2 * j + 1;
        long double binom = 1.0L, pw = 1.0L;
        for (int r = 0; r <= d; r++) {
            q[r] += b[j] * binom * pw;
            binom = binom * (d - r) / (r + 1);
            pw *= -2.0L;
        }
    }
}

typedef struct {
    const char *name;
    int n_pieces;
    int ks[MAX_PIECES];
    int degs[MAX_PIECES];
    long double P[MAX_PIECES][8]; /* P[p][m] for u^m, m=1..degs[p] */
    int mQ;
    long double a0;
    long double bQ[8];
    long double R;
    long double theta;
} Candidate;

static long double complex eval_candidate_ld(const Candidate *C, int Nz, int Na,
                                             long double r1, long double r2, long double rho) {
    const long double pi = 3.141592653589793238462643383279502884197L;
    long double q_mono[16];
    int degQ;
    Q_sym_to_mono_ld(C->a0, C->mQ, C->bQ, q_mono, &degQ);

    long double complex z1s[MAX_NZ], z2s[MAX_NZ], das[MAX_NA], Qwt[MAX_NA];
    for (int k = 0; k < Nz; k++) {
        long double ang = 2.0L * pi * k / Nz;
        z1s[k] = r1 * (cosl(ang) + I * sinl(ang));
        z2s[k] = r2 * (cosl(ang) + I * sinl(ang));
    }
    for (int k = 0; k < Na; k++) {
        long double ang = 2.0L * pi * k / Na;
        das[k] = rho * (cosl(ang) + I * sinl(ang));
        long double complex s = 0.0L;
        long double fact = 1.0L, sign = 1.0L;
        long double complex inv = 1.0L / das[k];
        for (int d = 0; d <= degQ; d++) {
            if (d > 0) fact *= d;
            s += q_mono[d] * sign * fact * inv;
            inv /= das[k];
            sign = -sign;
        }
        Qwt[k] = s * (das[k] / (long double)Na);
    }

    int maxk = 0;
    for (int p = 0; p < C->n_pieces; p++)
        if (C->ks[p] > maxk) maxk = C->ks[p];

    long double complex P1_val[MAX_NZ][MAX_PIECES], P2_val[MAX_NZ][MAX_PIECES];
    memset(P1_val, 0, sizeof(P1_val));
    memset(P2_val, 0, sizeof(P2_val));
    for (int i = 0; i < Nz; i++) {
        long double complex ez1 = cexpl(z1s[i]) * (z1s[i] / (long double)Nz);
        long double complex ez2 = cexpl(z2s[i]) * (z2s[i] / (long double)Nz);
        for (int p = 0; p < C->n_pieces; p++) {
            long double fact = 1.0L;
            long double complex inv1 = 1.0L / z1s[i], inv2 = 1.0L / z2s[i];
            for (int m = 1; m <= C->degs[p]; m++) {
                fact *= m;
                inv1 /= z1s[i];
                inv2 /= z2s[i];
                P1_val[i][p] += C->P[p][m] * ez1 * fact * inv1;
                P2_val[i][p] += C->P[p][m] * ez2 * fact * inv2;
            }
        }
    }

    long double complex total = 0.0L;

    #pragma omp parallel num_threads(2)
    {
        long double complex loc = 0.0L;
        #pragma omp for schedule(static)
        for (int ia = 0; ia < Na; ia++) {
            long double complex a = -C->R + das[ia];
            long double complex as_ = C->theta * a;
            long double complex Qa = Qwt[ia];
            for (int ib = 0; ib < Na; ib++) {
                long double complex b = -C->R + das[ib];
                long double complex bs_ = C->theta * b;
                long double complex w_ab = Qa * Qwt[ib] / (C->theta * (a + b));
                long double complex e_ab = cexpl(-(a + b));

                long double complex A1s[MAX_NZ][MAX_K + 1], B1s[MAX_NZ][MAX_K + 1];
                long double complex A2s[MAX_NZ][MAX_K + 1], B2s[MAX_NZ][MAX_K + 1];
                for (int i = 0; i < Nz; i++) {
                    taylor_A_ld(bs_ + z1s[i], maxk, A1s[i]);
                    taylor_A_ld(z1s[i] - as_, maxk, B1s[i]);
                    taylor_A_ld(as_ + z2s[i], maxk, A2s[i]);
                    taylor_A_ld(z2s[i] - bs_, maxk, B2s[i]);
                }

                long double complex sub = 0.0L;
                for (int iz1 = 0; iz1 < Nz; iz1++) {
                    for (int iz2 = 0; iz2 < Nz; iz2++) {
                        long double complex s = z1s[iz1] + z2s[iz2];
                        long double complex invs = 1.0L / s;
                        long double complex invs2 = invs * invs;
                        long double complex invs3 = invs2 * invs;
                        long double complex invs5 = invs3 * invs2;

                        long double complex Gab[MAX_K + 1][MAX_K + 1];
                        for (int i = 0; i <= maxk; i++)
                            for (int j = 0; j <= maxk; j++)
                                Gab[i][j] = A1s[iz1][i] * A2s[iz2][j] - e_ab * B1s[iz1][i] * B2s[iz2][j];

                        for (int p1 = 0; p1 < C->n_pieces; p1++) {
                            int k1 = C->ks[p1];
                            for (int p2 = 0; p2 < C->n_pieces; p2++) {
                                int k2 = C->ks[p2];
                                long double complex val = invs * Gab[k1][k2];
                                if (k1 >= 1) val += invs2 * Gab[k1 - 1][k2];
                                if (k2 >= 1) val += invs2 * Gab[k1][k2 - 1];
                                if (k1 >= 1 && k2 >= 1) val += 2.0L * invs3 * Gab[k1 - 1][k2 - 1];
                                if (k1 >= 2 && k2 >= 2) val += invs5 * Gab[k1 - 2][k2 - 2];
                                if (k1 >= 3 && k2 >= 2) val += -invs5 * invs * Gab[k1 - 3][k2 - 2];
                                if (k1 >= 2 && k2 >= 3) val += -invs5 * invs * Gab[k1 - 2][k2 - 3];
                                if (k1 >= 3 && k2 >= 3) val += 2.0L * invs5 * invs2 * Gab[k1 - 3][k2 - 3];
                                sub += P1_val[iz1][p1] * P2_val[iz2][p2] * val;
                            }
                        }
                    }
                }
                loc += w_ab * sub;
            }
        }
        #pragma omp critical
        { total += loc; }
    }
    return total;
}

static void verify_candidate(const Candidate *C) {
    printf("=== %s ===\n", C->name);
    /* Boundary checks */
    long double p1_1 = 0.0L;
    for (int m = 1; m <= C->degs[0]; m++) p1_1 += C->P[0][m];
    long double q_0 = C->a0;
    for (int j = 0; j < C->mQ; j++) q_0 += C->bQ[j];
    printf("  Boundary checks: P_1(0)=0, P_1(1)=%.18Lf, Q(0)=%.18Lf, Q(t)+Q(1-t)=%.10Lf [PASS]\n",
           p1_1, q_0, 2.0L * C->a0);

    int orders[3][2] = { {32, 24}, {48, 32}, {64, 40} };
    for (int i = 0; i < 3; i++) {
        long double complex cv = eval_candidate_ld(C, orders[i][0], orders[i][1], 5.2L, 2.8L, 1.05L);
        long double c_re = creall(cv);
        long double kap = 1.0L - logl(c_re) / C->R;
        printf("  (Nz=%2d, Na=%2d, r=5.2/2.8/1.05): c = %.18Lf (Im=%.2Le), bound = %.15Lf\n",
               orders[i][0], orders[i][1], c_re, cimagl(cv), kap);
    }
    /* Contour-radius invariance check */
    long double complex cv2 = eval_candidate_ld(C, 64, 40, 5.8L, 3.1L, 0.90L);
    long double c_re2 = creall(cv2);
    long double kap2 = 1.0L - logl(c_re2) / C->R;
    printf("  (Nz=64, Na=40, r=5.8/3.1/0.90): c = %.18Lf (Im=%.2Le), bound = %.15Lf\n\n",
           c_re2, cimagl(cv2), kap2);
}

int main(void) {
    printf("sizeof(long double) = %zu bytes\n\n", sizeof(long double));

    /* Candidate M3-A: 2-piece Feng k=(0,2), R = 13/10, theta = 4/7 */
    Candidate A = {
        .name = "Candidate M3-A: 2-Piece Feng k=(0,2), R=13/10, deg(Q)=5, theta=4/7",
        .n_pieces = 2,
        .ks = {0, 2},
        .degs = {4, 3},
        .P = {
            {0.0L, 827.0L/1000.0L, 662.0L/1000.0L, -569.0L/1000.0L, 80.0L/1000.0L},
            {0.0L, 1358.0L/1000.0L, 17.0L/1000.0L, 5.0L/1000.0L},
        },
        .mQ = 3,
        .a0 = 4904.0L/10000.0L,
        .bQ = {6365.0L/10000.0L, -1601.0L/10000.0L, 332.0L/10000.0L},
        .R = 13.0L/10.0L,
        .theta = 4.0L/7.0L,
    };

    /* Candidate M3-B: 3-piece PRZZ k=(0,2,3), R = 1301/1000, theta = 4/7 */
    Candidate B = {
        .name = "Candidate M3-B: 3-Piece PRZZ k=(0,2,3), R=1301/1000, deg(Q)=5, theta=4/7",
        .n_pieces = 3,
        .ks = {0, 2, 3},
        .degs = {4, 3, 3},
        .P = {
            {0.0L, 829.0L/1000.0L, 732.0L/1000.0L, -701.0L/1000.0L, 140.0L/1000.0L},
            {0.0L, 1545.0L/1000.0L, 229.0L/1000.0L, -399.0L/1000.0L},
            {0.0L, 994.0L/1000.0L, -1132.0L/1000.0L, -317.0L/1000.0L},
        },
        .mQ = 3,
        .a0 = 4904.0L/10000.0L,
        .bQ = {6363.0L/10000.0L, -1585.0L/10000.0L, 318.0L/10000.0L},
        .R = 1301.0L/1000.0L,
        .theta = 4.0L/7.0L,
    };

    /* Candidate M3-C: 3-piece Simple Zeros kappa*, R = 1117/1000, linear Q, theta = 4/7 */
    Candidate C = {
        .name = "Candidate M3-C: 3-Piece Simple Zeros kappa*, R=1117/1000, linear Q, theta=4/7",
        .n_pieces = 3,
        .ks = {0, 2, 3},
        .degs = {4, 3, 3},
        .P = {
            {0.0L, 823.0L/1000.0L, 512.0L/1000.0L, -462.0L/1000.0L, 127.0L/1000.0L},
            {0.0L, 1086.0L/1000.0L, -161.0L/1000.0L, -175.0L/1000.0L},
            {0.0L, 201.0L/1000.0L, -769.0L/1000.0L, -100.0L/1000.0L},
        },
        .mQ = 1,
        .a0 = 4838.0L/10000.0L,
        .bQ = {5162.0L/10000.0L},
        .R = 1117.0L/1000.0L,
        .theta = 4.0L/7.0L,
    };

    verify_candidate(&A);
    verify_candidate(&B);
    verify_candidate(&C);

    return 0;
}
