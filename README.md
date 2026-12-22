# Zeta Zero Certificates: Lean 4 Certificates & Numerical Audits for Riemann Zeta Critical-Line Bounds

Machine-verified Lean 4 proofs (zero `sorry`, standard Mathlib axioms `[propext, Classical.choice, Quot.sound]`) and independent C99 / exact-rational audits for pair correlation, 3-point bispectrum traces, and Levinson–Conrey–PRZZ mollifiers.

---

## Summary of Machine-Verified Results (Lean 4.34 + Mathlib)

All Lean 4 theorems build cleanly inside `ZetaZerosV2` with zero warnings and zero `sorry` placeholders.

### Module 1: `lean/ObstructionCertificates.lean`
1. **Theorem 1 (Exact 3-Periodic Obstruction):** For every even $f \in L^2([-1/2, 1/2])$ with $\int f = 1$, a 3-periodic harmonic-annihilating zero cell achieves
   $$c_{\mathrm{opt}}(f) \le \frac{50\|f\|_2^2 - 15}{12}.$$
   In particular, for Fejér ($Q(0) = 1$), $c_{\mathrm{opt}} \le 35/12$; for Montgomery–Taylor, $\|f_0\|_2^2 < 51/50$ (`mtNormSq_lt_threshold`), so $c_{\mathrm{opt}}(f_0) < 3$, refuting $3X + S_2 \ge 4N$ (`theorem1_mt_refutes_c3`).
2. **Theorem 2 (Period-$L$ Sharpness & $L = 7$ Bound):** Proves the exact AM–GM asymptotic ceiling $c_{\mathrm{lim}}(Q_0) = 2Q_0 - \tfrac{1}{2} + \sqrt{2Q_0(2Q_0 - 1)}$ (`cInfty_ge_cLim`), the $L = 7$ ($p=2, q=5$) bound $(144 Q_0 - 42)/35$ (`theorem2_L7_formula`), Fejér sharpness $102/35$ within $10^{-4}$ of Lamzouri's $\frac{3}{2} + \sqrt{2}$ (`theorem2_L7_fejer_sharp`), and the perturbed spectral residual bound (`theorem2_L7_perturbed_bound`).
3. **Lemma 2 (Narrow-Strip Threshold):** If the mean off-line energy of simple pairs satisfies $\frac{1}{|Z_1|}\sum \|h_p\|^2 \le 1 - \frac{1}{\sqrt{2}}$, then $3X + S_2 \ge 4N$ holds unconditionally (`lemma2_narrow_strip_implies_c3`).
4. **Theorem 3 (Unconditional Quantitative Off-Line Energy Inequality):** With no threshold assumption on off-line energy,
   $$3 X(Z) + S_2(Z) + 4(2 - \sqrt{2}) \sum_{p \in Z_1} \|h_p\|^2 \ge 4 N(Z)$$
   (`theorem3_quantitative_energy_bound`).
5. **Theorem 4 (Multi-Channel Sum-of-Squares Floor):** Multi-channel sum-of-squares kernels $Q = \sum_j f_j * \tilde{f}_j$ normalized by $\sum_j (\int f_j)^2 = 1$ cannot beat the single-channel Montgomery–Taylor constant $C_{\mathrm{MT}} = 1.327499\dots$ (`theorem4_multi_channel_sos_floor`).

### Module 2: `lean/BispectrumAndMollifierCertificates.lean`
6. **Theorem 5 (3-Point Bispectrum PSD Trace Certificate — under RH & Rudnick–Sarnak):**
   - Proves the spectral Jensen pinching inequality $\sum_r (v_r^* A v_r)^3 \le \operatorname{Tr}(A^3)$ for $A \ge 0$ (`tr3_spectral_pinching`) and the simple-zero bound $4N - 3N_1 \le \sum m_r^3$ (`simple_count_from_cube_sum`).
   - Certifies the 2-term rational quadratic witness $\widehat{K}(t) = \frac{11}{10} - \frac{6}{5}t^2$ on $[-1/2, 1/2]$, giving exact Rudnick–Sarnak expectation $J_3 = \frac{1724}{875}$ and simple-zero proportion
     $$p_1 \ge \frac{592}{875} = 67.6571\% > 67.2501\% \quad (+0.4071\% \text{ over Montgomery–Taylor})$$
     (`theorem5_bispectrum_592_875`).
7. **Theorems 6 & 7 (Exact Rational Conrey 1989 Mollifier Certificates at $\theta = 4/7$ — Unconditional modulo main asymptotic):**
   - **Theorem 6 (Simple critical-line zeros):** Linear $Q$, degree-5 odd $P$, $R = 283/250$ certifies $\kappa^* > 0.40219$ (`theorem6_conrey_simple_zeros_cert`, beating Conrey 1989's `0.4013`).
   - **Theorem 7 (Critical-line zeros):** Degree-5 $P, Q$, $R = 1291/1000$ certifies $\kappa > 0.40895$ (`theorem7_conrey_critical_zeros_cert`, beating Conrey 1989's `0.4088`).

### Module 3: `lean/KatzSarnakMonotoneCubic.lean` (New High-Rank Central Vanishing Bounds)
8. **Theorem 8 (Monotone-Cubic Markov Inequality):** Introduces the shifted monotone cubic $P_a(x) = (x - a)^3 + a^3$ ($P_a(0) = 0$, $P_a'(x) = 3(x - a)^2 \ge 0$ on $\mathbb{R}$) and proves the exact cumulant bound
   $$\mathbb{P}_{\mathcal{F}}(m_0 \ge r) \le \frac{\kappa_3 + 3(\kappa_1 - a)\kappa_2 + (\kappa_1 - a)^3 + a^3}{(r - a)^3 + a^3}$$
   for any finite probability family with $0 \le m_0(L) \le D_1(L; \phi)$ (`monotone_cubic_markov_bound`).
9. **Theorems 9, 10 & 11 (Katz–Sarnak 3-Level Central Vanishing Bounds for $SO_{\mathrm{even}}$, $USp$, $SO_{\mathrm{odd}}$):**
   Using the exact rational Fejér cumulants at $\sigma = 2/3$ ($\kappa_2 = 65/192$ or $21/64$, $\kappa_3 = \mp 73/1280$) and Hughes–Miller (2007) $\sigma = 1/2$ ($\kappa_2 = 1/3$, $\kappa_3 = \mp 1/180$), certifies 35%–68% reductions over standard 1-level, 2-level, and unshifted $X^3$ bounds:
   - **$SO_{\mathrm{even}}$ ($\sigma = 2/3$):** $\mathbb{P}(m_0 \ge 4) < 0.10185$ (`< 10.19%` vs `15.58%` $X^3$, `16.66%` 2-level) and $\mathbb{P}(m_0 \ge 6) < 0.02333$ (`< 2.34%` vs `4.62%` $X^3$).
   - **$USp$ / $SO_{\mathrm{odd}}$ ($\sigma = 2/3$):** $\mathbb{P}_{USp}(m_0 \ge 4) = \mathbb{P}_{SO^-}(m_0 \ge 5) < 0.01837$ (`< 1.84%` vs `2.87%` 1-level) and $\mathbb{P}_{USp}(m_0 \ge 6) < 0.00464$ (`< 0.47%` vs `0.95%` $X^3$).
   - **Hughes–Miller (2007) $\sigma = 1/2$:** $\mathbb{P}_{SO^+}(m_0 \ge 4) < 0.2095$ (beats 1-level $\sigma = 2$ `0.2162`) and $\mathbb{P}_{USp}(m_0 \ge 4) < 0.04578$.

### Module 4: `lean/LukacsTailMarkovCertificates.lean` (Exact Fejér Cumulant Integrals & Lukács Tail-Markov Records)
10. **Exact End-to-End `intervalIntegral` Proofs of Fejér Cumulants:**
    - `fejer_half_k2_integral`: proves $4 \int_0^{1/2} u (2(1-2u))^2 du = 1/3$.
    - `fejer_two_thirds_k2_cross_integral`: proves the reflection cross-term equals $1/192$, giving exact $\kappa_2(SO_{\mathrm{even}}) = 65/192$ and $\kappa_2(USp/SO_{\mathrm{odd}}) = 21/64$.
    - `fejer_half_k3_integral`: proves the exact 3D Hughes–Miller integral equals $-s/180$.
11. **Theorems 12 & 13 (Degree-3 Lukács Tail-Markov $Q_{3,a}(x) = x(x - a)^2$, $0 \le a < r$):**
    - Cuts `71%–86%` off unshifted $X^3$ and beats even 4-level centered moments on $SO_{\mathrm{even}}$ ($r = 4$):
      - $SO_{\mathrm{even}}$ ($\sigma = 2/3$): $\mathbb{P}(m_0 \ge 4) < \mathbf{0.03873}$ (`< 3.88%`) and $\mathbb{P}(m_0 \ge 6) < \mathbf{0.00628}$ (`< 0.63%`).
      - $USp$ / $SO_{\mathrm{odd}}$ ($\sigma = 2/3$): $\mathbb{P}_{USp}(m_0 \ge 4) = \mathbb{P}_{SO^-}(m_0 \ge 5) < \mathbf{0.00936}$ (`< 0.94%`) and $\mathbb{P}_{USp}(m_0 \ge 6) < \mathbf{0.00210}$ (`< 0.21%`).
12. **Theorems 14 & 15 (Degree-4 Lukács Tail-Markov $Q_{4,c_1,c_2}(x) = (1 + c_1(x-r) + c_2(x-r)^2)^2$, $c_1, c_2 \ge 0$):**
    - Strictly beats centered 4th-moment bounds $(X - \mu)^4 / (r - \mu)^4$ (Dutta–Miller 2022) by `31%–39%` across all three families at $\sigma = 1/2$ ($\kappa_4 = \pm 4/105$):
      - $SO_{\mathrm{even}}$: $\mathbb{P}(m_0 \ge 4) < \mathbf{0.0450}$ (vs `7.34%`) and $\mathbb{P}(m_0 \ge 6) < \mathbf{0.00171}$ (vs `0.248%`).
      - $USp$ / $SO_{\mathrm{odd}}$: $\mathbb{P}_{USp}(m_0 \ge 4) < \mathbf{0.00484}$ (vs `0.756%`) and $\mathbb{P}_{USp}(m_0 \ge 6) < \mathbf{0.00049}$ (vs `0.072%`).

### Multi-Piece Feng / PRZZ 128-Bit Quad-Precision Verification (`c99/feng_verify_quad.c`)
- **2-piece Feng ($k = 0, 2$, $\theta = 4/7$):** $\kappa = 0.4172487$ (`M3-A`, beats Feng 2012's `0.4128` and `5/12 = 0.416667`).
- **3-piece PRZZ ($k = 0, 2, 3$, $\theta = 4/7$):** $\kappa = 0.4172931$ (`M3-B`, reproduces PRZZ 2019 `0.417293` to 6 digits) and simple zeros $\kappa^* = 0.4075128$ (`M3-C`, reproduces PRZZ `0.407511`).
- Verified in 128-bit IEEE quad precision (`long double complex`) across 3 contour resolutions and 2 contour radius triples (all 18 digits invariant, $|\operatorname{Im}(c)| < 3 \times 10^{-28}$). Rational coefficients are in `notes/m3_rational_candidates.txt`.

---

## Repository Layout

- `lean/` — Self-contained Lean 4.34 + Mathlib certificate modules (drop into `ZetaZeros/` of `ZetaZerosV2` and run `lake build`).
- `c99/` — Independent C99 + OpenMP evaluators, variational optimizers, and adversarial counterexample checks:
  - `fast_fourier_eval.c`: $O(N \cdot G)$ Gauss–Legendre Fourier evaluator and exact gradients.
  - `multi_kernel_sos_test.c`: Spectrum of $H = I + T$, multi-channel SOS audit, and Bochner-PSD high-frequency lobe audit.
  - `energy_zd_and_ext_test.c`: Theorem 3 adversarial check, Selberg/Jutila zero-density coupling audit, and extended-support ($L > 1$) PCC check.
  - `bispectrum_m1.c`, `bispectrum_m2.c`: 3-point Rudnick–Sarnak bispectrum evaluator, lattice-kill check, and non-lattice adversarial check (`0/80` violations).
  - `mollifier_m1.c`, `mollifier_opt.c`: Levinson–Conrey 1-piece mollifier evaluator and alternating variational optimizer.
- `scripts/exact_cert_check.py` — Exact `fractions.Fraction` symbolic evaluator for $c(P, Q, R, 4/7) = A_0 + B_0 e^{2R}$ (agrees with 2D GL64 quadrature to $4.4 \times 10^{-16}$).
- `notes/proof_mt_star.md` — Detailed mathematical writeup of Theorems 1–2 and Lemmas 1–2.

---

## Reproducing the Audits

### Exact Rational Mollifier Verification (Python 3, stdlib only)
```bash
python3 scripts/exact_cert_check.py
```

### C99 Numerical & Adversarial Audits
```bash
gcc -O3 -ffp-contract=off -fopenmp -o multi_kernel_sos_test c99/multi_kernel_sos_test.c -lm && ./multi_kernel_sos_test
gcc -O3 -ffp-contract=off -o energy_zd_and_ext_test c99/energy_zd_and_ext_test.c -lm && ./energy_zd_and_ext_test
gcc -O3 -ffp-contract=off -fopenmp -o bispectrum_m2 c99/bispectrum_m2.c -lm && ./bispectrum_m2
```

### Lean 4 Verification
Copy `lean/*.lean` into `ZetaZeros/` inside a `ZetaZerosV2` (Lean 4.34.0-rc2 + Mathlib) checkout and run:
```bash
lake build ZetaZeros.ObstructionCertificates ZetaZeros.BispectrumAndMollifierCertificates
```
