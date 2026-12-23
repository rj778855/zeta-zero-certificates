// Prime 1/f Pink-Noise Acoustic Waveform & Octave-Band Crest-Factor Audit
//
// Synthesizes the deterministic prime cosine wave:
//   S_K(t) = sum_{p <= e^{2^K}} cos(t * ln(p)) / sqrt(p)
// decomposes it into doubling frequency octaves (omega_p = ln(p) in [lo, 2*lo)),
// verifies equal energy per octave -> (1/2) * ln(2) (exact 1/f pink-noise spectrum),
// verifies halving autocorrelation width per octave (acoustic binary mitosis),
// and compares empirical length-1 window maxima against the Bramson -(3/4)*ln(K)
// and independent -(1/4)*ln(K) curves.
//
// Build: gcc -O3 -fopenmp -std=c99 prime_pink_noise_acoustic.c -lm -o prime_pink_noise_acoustic

#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int *sieve_primes(int limit, int *out_cnt) {
    uint8_t *comp = (uint8_t *)calloc((size_t)(limit + 1), 1);
    for (int i = 2; (long long)i * i <= limit; i++) {
        if (!comp[i]) {
            for (int j = i * i; j <= limit; j += i) comp[j] = 1;
        }
    }
    int cnt = 0;
    for (int i = 2; i <= limit; i++) if (!comp[i]) cnt++;
    int *primes = (int *)malloc((size_t)cnt * sizeof(int));
    int idx = 0;
    for (int i = 2; i <= limit; i++) if (!comp[i]) primes[idx++] = i;
    free(comp);
    *out_cnt = cnt;
    return primes;
}

int main(void) {
    const double ln2 = log(2.0);
    const double s2 = 0.5 * ln2;

    int n_primes = 0;
    int limit = 200000;
    int *primes = sieve_primes(limit, &n_primes);

    printf("=== 1. EXACT 1/f PINK-NOISE OCTAVE SPECTRUM OF PRIME FREQUENCIES omega_p = ln(p) ===\n");
    printf("Theoretical pink-noise energy per doubling octave: (1/2)*ln(2) = %.6f\n\n", s2);

    double oct_lo[5] = {0.5, 1.0, 2.0, 4.0, 6.0};
    for (int b = 0; b < 5; b++) {
        double lo = oct_lo[b], hi = 2.0 * lo;
        int cnt = 0;
        double energy = 0.0;
        for (int i = 0; i < n_primes; i++) {
            double w = log((double)primes[i]);
            if (w >= lo && w < hi) {
                cnt++;
                energy += 0.5 / (double)primes[i];
            }
        }
        printf("  Octave omega in [%4.1f, %4.1f): %6d primes | power = %.6f | ratio = %.4f\n",
               lo, hi, cnt, energy, energy / s2);
    }

    printf("\n=== 2. DETERMINISTIC PRIME PINK-NOISE CREST FACTOR (MAX OVER LENGTH-1 WINDOWS) ===\n");
    double max_lnp[4] = {2.0, 4.0, 8.0, 11.0};
    double eff_K[4]   = {1.0, 2.0, 3.0, 3.4594316};
    int n_win = 1200;

    double *lnp = (double *)malloc((size_t)n_primes * sizeof(double));
    double *amp = (double *)malloc((size_t)n_primes * sizeof(double));
    for (int i = 0; i < n_primes; i++) {
        lnp[i] = log((double)primes[i]);
        amp[i] = 1.0 / sqrt((double)primes[i]);
    }

    for (int stage = 0; stage < 4; stage++) {
        double Wmax = max_lnp[stage];
        int p_end = 0;
        double V_tot = 0.0;
        while (p_end < n_primes && lnp[p_end] <= Wmax) {
            V_tot += 0.5 / (double)primes[p_end];
            p_end++;
        }
        int n_samp = (int)ceil(16.0 * Wmax / (2.0 * M_PI));
        if (n_samp < 32) n_samp = 32;
        double dt = 1.0 / (double)n_samp;

        double *maxima = (double *)malloc((size_t)n_win * sizeof(double));
        double rms_sum = 0.0;

        #pragma omp parallel for reduction(+:rms_sum) schedule(static)
        for (int w = 0; w < n_win; w++) {
            double T0 = 5000.0 + 13.173 * (double)w;
            double best = -1e9;
            double sq_sum = 0.0;
            for (int s = 0; s < n_samp; s++) {
                double t = T0 + (s + 0.5) * dt;
                double val = 0.0;
                for (int i = 0; i < p_end; i++) {
                    val += amp[i] * cos(t * lnp[i]);
                }
                if (val > best) best = val;
                sq_sum += val * val;
            }
            maxima[w] = best;
            rms_sum += sq_sum / (double)n_samp;
        }

        for (int i = 0; i < n_win; i++) {
            for (int j = i + 1; j < n_win; j++) {
                if (maxima[j] < maxima[i]) {
                    double tmp = maxima[i]; maxima[i] = maxima[j]; maxima[j] = tmp;
                }
            }
        }
        double mean_max = 0.0;
        for (int i = 0; i < n_win; i++) mean_max += maxima[i];
        mean_max /= n_win;
        double med_max = maxima[n_win / 2];
        double q90 = maxima[(int)(0.90 * n_win)];
        double q99 = maxima[(int)(0.99 * n_win)];
        double emp_var = rms_sum / n_win;

        double K = eff_K[stage];
        double bramson_mertens = 0.5 * K * ln2 + V_tot - 0.75 * log(K > 1.0 ? K : 1.0);
        double indep_mertens   = 0.5 * K * ln2 + V_tot - 0.25 * log(K > 1.0 ? K : 1.0);

        printf("  ln(p)<=%4.1f (K=%.2f, %4d primes) | empVar=%.4f (V=%.4f) | "
               "medMax=%.4f mean=%.4f q90=%.4f q99=%.4f | Bram=%.4f Indep=%.4f\n",
               Wmax, K, p_end, emp_var, V_tot, med_max, mean_max, q90, q99,
               bramson_mertens, indep_mertens);
        free(maxima);
    }

    printf("\n=== 3. OCTAVE-BAND AUTOCORRELATION HALF-WIDTH (BINARY SPLIT VERIFICATION) ===\n");
    double band_lo[4] = {1.0, 2.0, 4.0, 8.0};
    double prev_dt = 0.0;
    for (int b = 0; b < 4; b++) {
        double lo = band_lo[b], hi = 2.0 * lo;
        double v0 = 0.0;
        for (int i = 0; i < n_primes; i++) {
            if (lnp[i] >= lo && lnp[i] < hi) v0 += 0.5 / (double)primes[i];
        }
        double dt_lo = 0.0, dt_hi = 2.0;
        for (int it = 0; it < 40; it++) {
            double mid = 0.5 * (dt_lo + dt_hi);
            double r = 0.0;
            for (int i = 0; i < n_primes; i++) {
                if (lnp[i] >= lo && lnp[i] < hi) r += (0.5 / (double)primes[i]) * cos(mid * lnp[i]);
            }
            if (r / v0 > 0.5) dt_lo = mid; else dt_hi = mid;
        }
        double dt_half = 0.5 * (dt_lo + dt_hi);
        printf("  Octave [%4.1f, %4.1f): dt_half = %.5f rad", lo, hi, dt_half);
        if (b > 0) printf("  (ratio = %.4f)", dt_half / prev_dt);
        printf("\n");
        prev_dt = dt_half;
    }

    free(primes); free(lnp); free(amp);
    return 0;
}
