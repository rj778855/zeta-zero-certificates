/*
 * Real Riemann Zeta Maxima vs. Acoustic 1/f Pink-Noise Prime Octave Filter Bank
 *
 * Compares exact log|zeta(1/2 + it)| (evaluated via the Riemann-Siegel formula)
 * against the deterministic 1/f pink-noise prime cosine wave
 *     S_P(t) = sum_{p <= P} cos(t * ln p) / sqrt(p)
 * and its prime-square harmonic correction
 *     S2_P(t) = S_P(t) + (1/2) * sum_{p^2 <= P} cos(2 * t * ln p) / p
 * across heights T in {10^5, 10^6, 10^7, 10^8}.
 *
 * Measures:
 *   1. Riemann-Siegel self-check (exact zeros + Hardy-Littlewood second moment).
 *   2. Window-by-window correlation r between local maxima of log|zeta(1/2+it)|
 *      and local maxima of the prime pink-noise wave S_P(t) across 1,000 unit windows.
 *   3. Fyodorov-Hiary-Keating (FHK) crest-factor scaling across T = 10^5..10^8:
 *      empirical median / q90 / q99 of max_{t in [t0,t0+1]} log|zeta(1/2+it)|
 *      compared with the Bramson shift (ln ln T - (3/4) ln ln ln T) vs.
 *      the independent Gaussian shift (ln ln T - (1/4) ln ln ln T).
 *   4. Acoustic dyadic octave filter-bank cross-correlation with log|zeta(1/2+it)|.
 *
 * Compile: gcc -O3 -std=c99 -Wall -Wextra -fopenmp zeta_riemann_siegel_pink_noise.c -o zeta_rs_pink -lm
 */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

static double rs_C0(double p) {
    /* Symmetric around p = 1/2: C0(p) = C0(1-p). */
    double q = (p <= 0.5) ? p : (1.0 - p);
    double u = q - 0.25;
    if (fabs(u) < 1e-4) {
        return 0.5 - u + (M_PI * M_PI * 0.25) * u * u;
    }
    return cos(2.0 * M_PI * (q * q - q - 0.0625)) / cos(2.0 * M_PI * q);
}

static double rs_C1(double p) {
    /* C1(p) = -(1 / (96 * pi^2)) * C0'''(p), 4-point central difference. */
    const double h = 1e-3;
    double d3 = (rs_C0(p + 2.0 * h) - 2.0 * rs_C0(p + h)
               + 2.0 * rs_C0(p - h) - rs_C0(p - 2.0 * h)) / (2.0 * h * h * h);
    return -d3 / (96.0 * M_PI * M_PI);
}

static double rs_theta(double t) {
    double inv_t = 1.0 / t;
    double inv_t2 = inv_t * inv_t;
    return 0.5 * t * log(t / (2.0 * M_PI)) - 0.5 * t - M_PI * 0.125
         + inv_t * (1.0 / 48.0 + inv_t2 * (7.0 / 5760.0 + inv_t2 * (31.0 / 80640.0)));
}

/* Precomputed tables for n = 1..N_max for fast Riemann-Siegel evaluation */
typedef struct {
    int N_max;
    double *inv_sqrt_n;
    double *log_n;
} RSTable;

static RSTable make_rs_table(int N_max) {
    RSTable tab;
    tab.N_max = N_max;
    tab.inv_sqrt_n = (double *)malloc((size_t)(N_max + 1) * sizeof(double));
    tab.log_n = (double *)malloc((size_t)(N_max + 1) * sizeof(double));
    tab.inv_sqrt_n[0] = 0.0;
    tab.log_n[0] = 0.0;
    for (int n = 1; n <= N_max; n++) {
        tab.inv_sqrt_n[n] = 1.0 / sqrt((double)n);
        tab.log_n[n] = log((double)n);
    }
    return tab;
}

static void free_rs_table(RSTable *tab) {
    free(tab->inv_sqrt_n);
    free(tab->log_n);
}

static double riemann_siegel_Z(double t, const RSTable *tab) {
    double a = sqrt(t / (2.0 * M_PI));
    int N = (int)floor(a);
    double p = a - (double)N;
    double th = rs_theta(t);
    double sum = 0.0;
    for (int n = 1; n <= N; n++) {
        sum += tab->inv_sqrt_n[n] * cos(th - t * tab->log_n[n]);
    }
    double sign = ((N - 1) & 1) ? -1.0 : 1.0;
    double R = sign * (1.0 / sqrt(a)) * (rs_C0(p) + rs_C1(p) / a);
    return 2.0 * sum + R;
}

/* Sieve primes up to limit */
static int sieve_primes(int limit, int **primes_out) {
    unsigned char *is_comp = (unsigned char *)calloc((size_t)(limit + 1), 1);
    for (int i = 2; (long long)i * i <= limit; i++) {
        if (!is_comp[i]) {
            for (int j = i * i; j <= limit; j += i) is_comp[j] = 1;
        }
    }
    int count = 0;
    for (int i = 2; i <= limit; i++) if (!is_comp[i]) count++;
    int *primes = (int *)malloc((size_t)count * sizeof(int));
    int idx = 0;
    for (int i = 2; i <= limit; i++) if (!is_comp[i]) primes[idx++] = i;
    free(is_comp);
    *primes_out = primes;
    return count;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a;
    double y = *(const double *)b;
    return (x > y) - (x < y);
}

static double pearson_r(const double *x, const double *y, int n) {
    double mx = 0.0, my = 0.0;
    for (int i = 0; i < n; i++) { mx += x[i]; my += y[i]; }
    mx /= n; my /= n;
    double sxx = 0.0, syy = 0.0, sxy = 0.0;
    for (int i = 0; i < n; i++) {
        double dx = x[i] - mx, dy = y[i] - my;
        sxx += dx * dx; syy += dy * dy; sxy += dx * dy;
    }
    return (sxx > 0.0 && syy > 0.0) ? sxy / sqrt(sxx * syy) : 0.0;
}

int main(void) {
    printf("=== Real Riemann Zeta Maxima vs. Acoustic 1/f Pink-Noise Prime Octaves ===\n");
    printf("OpenMP max threads: %d\n\n", omp_get_max_threads());

    /* 1. Riemann-Siegel self-check on exact zeros */
    RSTable tab = make_rs_table(4500);
    double z1 = riemann_siegel_Z(14.13472514173469379, &tab);
    double z100 = riemann_siegel_Z(236.5242296658162058, &tab);
    double z_mid = riemann_siegel_Z(1000.0, &tab);
    printf("[Self-Check] Z(t_1=14.134725)  = %+.6e (expect ~0)\n", z1);
    printf("[Self-Check] Z(t_100=236.5242) = %+.6e (expect ~0)\n", z100);
    printf("[Self-Check] Z(1000.0)         = %+.6f\n\n", z_mid);

    /* Sieve primes up to 20000 (ln p <= 9.903, covers sqrt(T) for T = 10^8) */
    int *primes = NULL;
    int n_primes = sieve_primes(20000, &primes);
    double *log_p = (double *)malloc((size_t)n_primes * sizeof(double));
    double *inv_sqrt_p = (double *)malloc((size_t)n_primes * sizeof(double));
    double *inv_p = (double *)malloc((size_t)n_primes * sizeof(double));
    for (int i = 0; i < n_primes; i++) {
        log_p[i] = log((double)primes[i]);
        inv_sqrt_p[i] = 1.0 / sqrt((double)primes[i]);
        inv_p[i] = 1.0 / (double)primes[i];
    }
    printf("Sieved %d primes up to %d (max ln p = %.4f).\n\n",
           n_primes, primes[n_primes - 1], log_p[n_primes - 1]);

    /* 2. Multi-height FHK & Pink-Noise Window-Maxima Experiment */
    const double heights[4] = {1e5, 1e6, 1e7, 1e8};
    const int n_win = 1000;
    const int n_grid = 128; /* step 1/128 = 0.0078125; resolves all peaks up to T = 10^8 */
    const double euler_gamma = 0.57721566490153286;

    printf("--- Multi-Height Unit-Window Maxima (N_win=%d, grid=%d/window) ---\n", n_win, n_grid);
    printf("%8s | %7s | %7s | %7s | %7s | %7s | %8s | %8s | %7s | %7s\n",
           "T", "L2_emp", "L2_HL", "med_Z", "q90_Z", "q99_Z",
           "FHK_3/4", "Ind_1/4", "r(Z,S1)", "r(Z,S2)");
    printf("-----------------------------------------------------------------------------------------------------\n");

    double *max_logZ = (double *)malloc((size_t)n_win * sizeof(double));
    double *max_S1   = (double *)malloc((size_t)n_win * sizeof(double));
    double *max_S2   = (double *)malloc((size_t)n_win * sizeof(double));
    double *sorted_Z = (double *)malloc((size_t)n_win * sizeof(double));

    for (int h = 0; h < 4; h++) {
        double T0 = heights[h];
        double P_cut = sqrt(T0); /* Natural Dirichlet cutoff sqrt(T) */
        int n_p_cut = 0;
        while (n_p_cut < n_primes && primes[n_p_cut] <= P_cut) n_p_cut++;
        int n_p2_cut = 0;
        while (n_p2_cut < n_primes && (double)primes[n_p2_cut] * primes[n_p2_cut] <= P_cut) n_p2_cut++;

        /* Space windows across [T0, T0 + 2500] with stride 2.5 to decorrelate adjacent windows */
        double sum_Z2 = 0.0;

        #pragma omp parallel for reduction(+:sum_Z2) schedule(static)
        for (int w = 0; w < n_win; w++) {
            double t_start = T0 + 2.5 * (double)w;
            double mZ = -1e30, mS1 = -1e30, mS2 = -1e30;
            for (int g = 0; g < n_grid; g++) {
                double t = t_start + ((double)g + 0.5) / (double)n_grid;
                double Z = riemann_siegel_Z(t, &tab);
                double absZ = fabs(Z);
                sum_Z2 += Z * Z;
                double lZ = (absZ > 1e-12) ? log(absZ) : -27.63;
                if (lZ > mZ) mZ = lZ;

                double s1 = 0.0;
                for (int i = 0; i < n_p_cut; i++) {
                    s1 += inv_sqrt_p[i] * cos(t * log_p[i]);
                }
                double s2 = s1;
                for (int i = 0; i < n_p2_cut; i++) {
                    s2 += 0.5 * inv_p[i] * cos(2.0 * t * log_p[i]);
                }
                if (s1 > mS1) mS1 = s1;
                if (s2 > mS2) mS2 = s2;
            }
            max_logZ[w] = mZ;
            max_S1[w]   = mS1;
            max_S2[w]   = mS2;
        }

        double L2_emp = sum_Z2 / ((double)n_win * (double)n_grid);
        double L2_HL  = log(T0 / (2.0 * M_PI)) + 2.0 * euler_gamma - 1.0;

        memcpy(sorted_Z, max_logZ, (size_t)n_win * sizeof(double));
        qsort(sorted_Z, (size_t)n_win, sizeof(double), cmp_double);
        double med_Z = sorted_Z[n_win / 2];
        double q90_Z = sorted_Z[(int)(0.90 * n_win)];
        double q99_Z = sorted_Z[(int)(0.99 * n_win)];

        double lnT = log(T0);
        double lnlnT = log(lnT);
        double lnlnlnT = log(lnlnT);
        double fhk_34 = lnlnT - 0.75 * lnlnlnT;
        double ind_14 = lnlnT - 0.25 * lnlnlnT;

        double r1 = pearson_r(max_logZ, max_S1, n_win);
        double r2 = pearson_r(max_logZ, max_S2, n_win);

        printf("%8.0e | %7.3f | %7.3f | %7.4f | %7.4f | %7.4f | %8.4f | %8.4f | %7.4f | %7.4f\n",
               T0, L2_emp, L2_HL, med_Z, q90_Z, q99_Z, fhk_34, ind_14, r1, r2);
    }

    /* 3. Acoustic Octave Filter-Bank Decomposition of log|zeta(1/2+it)| at T = 10^8 */
    printf("\n--- Acoustic Dyadic Octave Filter-Bank Correlation with log|zeta(1/2+it)| at T = 10^8 ---\n");
    const double T_oct = 1e8;
    const int n_pts_oct = 40000;
    const double dt_oct = 0.025; /* spans [10^8, 10^8 + 1000] */
    double *logZ_arr = (double *)malloc((size_t)n_pts_oct * sizeof(double));

    #pragma omp parallel for schedule(static)
    for (int i = 0; i < n_pts_oct; i++) {
        double t = T_oct + (double)i * dt_oct;
        double absZ = fabs(riemann_siegel_Z(t, &tab));
        logZ_arr[i] = (absZ > 1e-12) ? log(absZ) : -27.63;
    }

    /* Mean and variance of log|zeta(1/2+it)| */
    double mZ = 0.0, vZ = 0.0;
    for (int i = 0; i < n_pts_oct; i++) mZ += logZ_arr[i];
    mZ /= n_pts_oct;
    for (int i = 0; i < n_pts_oct; i++) {
        double d = logZ_arr[i] - mZ;
        vZ += d * d;
    }
    vZ /= n_pts_oct;
    printf("Pointwise log|zeta(1/2+it)| at T=10^8 (%d samples): mean = %+.4f, var = %.4f (Selberg (1/2)ln ln T = %.4f)\n",
           n_pts_oct, mZ, vZ, 0.5 * log(log(T_oct)));

    const double oct_lo[5] = {0.5, 1.0, 2.0, 4.0, 6.0};
    const double oct_hi[5] = {1.0, 2.0, 4.0, 8.0, 9.9};
    printf("%14s | %6s | %9s | %9s | %10s | %10s\n",
           "Octave ln p", "Primes", "Var(O_k)", "Cov(Z,O)", "Beta=C/V", "Corr(Z,O)");
    printf("----------------------------------------------------------------------------\n");

    double *oct_arr = (double *)malloc((size_t)n_pts_oct * sizeof(double));
    for (int b = 0; b < 5; b++) {
        double lo = oct_lo[b], hi = oct_hi[b];
        int p_lo = 0, p_hi = 0;
        while (p_lo < n_primes && log_p[p_lo] < lo) p_lo++;
        p_hi = p_lo;
        while (p_hi < n_primes && log_p[p_hi] < hi) p_hi++;
        int cnt = p_hi - p_lo;

        #pragma omp parallel for schedule(static)
        for (int i = 0; i < n_pts_oct; i++) {
            double t = T_oct + (double)i * dt_oct;
            double s = 0.0;
            for (int k = p_lo; k < p_hi; k++) {
                s += inv_sqrt_p[k] * cos(t * log_p[k]);
            }
            oct_arr[i] = s;
        }

        double mO = 0.0, vO = 0.0, cov = 0.0;
        for (int i = 0; i < n_pts_oct; i++) mO += oct_arr[i];
        mO /= n_pts_oct;
        for (int i = 0; i < n_pts_oct; i++) {
            double dO = oct_arr[i] - mO;
            double dZ = logZ_arr[i] - mZ;
            vO += dO * dO;
            cov += dZ * dO;
        }
        vO /= n_pts_oct;
        cov /= n_pts_oct;
        double beta = (vO > 0.0) ? cov / vO : 0.0;
        double corr = (vO > 0.0 && vZ > 0.0) ? cov / sqrt(vO * vZ) : 0.0;
        printf("[%4.1f, %4.1f)  | %6d | %9.5f | %9.5f | %10.4f | %10.4f\n",
               lo, hi, cnt, vO, cov, beta, corr);
    }

    /* Check cumulative variance explained by primes up to sqrt(T) */
    int n_p_T = 0;
    while (n_p_T < n_primes && primes[n_p_T] <= 10000) n_p_T++;
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < n_pts_oct; i++) {
        double t = T_oct + (double)i * dt_oct;
        double s = 0.0;
        for (int k = 0; k < n_p_T; k++) s += inv_sqrt_p[k] * cos(t * log_p[k]);
        oct_arr[i] = s;
    }
    double r_pt = pearson_r(logZ_arr, oct_arr, n_pts_oct);
    printf("Pointwise correlation r(log|zeta|, S_{p<=10000}) at T=10^8: %.4f (R^2 = %.4f)\n",
           r_pt, r_pt * r_pt);

    free(oct_arr);
    free(logZ_arr);
    free(max_logZ);
    free(max_S1);
    free(max_S2);
    free(sorted_Z);
    free(log_p);
    free(inv_sqrt_p);
    free(inv_p);
    free(primes);
    free_rs_table(&tab);
    return 0;
}
