# Zeta Zero Certificates

[![Lean 4 & Rational Certificate CI](https://github.com/rj778855/zeta-zero-certificates/actions/workflows/ci.yml/badge.svg)](https://github.com/rj778855/zeta-zero-certificates/actions/workflows/ci.yml)

Standalone **Lean 4.34 + Mathlib** formal certificates (`36` main theorems + `14` certified Katz–Sarnak table bounds + `9` exact `intervalIntegral` cumulant proofs across `13` modules / `14` Lean files, `77` audited declarations in `AxiomCheck.lean`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`) and independent C99 / exact-rational verifiers for:

1. **Lukács Tail-Markov High-Rank Vanishing Bounds for Katz–Sarnak $L$-Function Families (Degrees 3, 4, 6 & 8)** — Lean 4 checks the algebraic and cumulant deduction from the stated moment inputs at safe established supports (`n = 4, σ = 1/2`, `n = 6, σ = 1/3`, `n = 8, σ = 1/4`), improving upon Bołdyriew et al. (2023), Cohen et al. (2026), and Dutta–Miller (2024).
2. **Complete Two-Sided Binary Mitosis, Inhomogeneous Prime-Shell & Exact Non-Gaussian Steinhaus BRW Bramson Theorems** — Lean 4 formalizations pinning the exact Bramson $-\frac{3}{4}\ln n$ logarithmic shift from **both above and below** for all $n \ge 1$ in the homogeneous binary mitosis model (Theorems 19, 23–24b), **any** inhomogeneous variance sequence in the real-prime Mertens shell envelope (Theorems 20, 25–26b), **and** the exact **non-Gaussian Steinhaus prime-cosine** binary mitosis BRW removing the Gaussian shell approximation altogether on **both sides** (Theorems 27–33).
3. **Exact Obstructions & Off-Line Energy Inequalities for Montgomery–Taylor / Lamzouri 2-Point Pair Correlation**.
4. **3-Point Bispectrum PSD Trace ($\operatorname{Tr}(A^3)$) Simple-Zero Certificate (under RH / Rudnick–Sarnak)**.
5. **Quadrature-Free Exact Rational Conrey (1989) & 128-Bit Quad-Precision Feng / PRZZ Mollifier Certificates**.

---

## Headline Literature Comparison (Katz–Sarnak Central Vanishing under GRH)

Using optimal nonnegative **Lukács tail polynomials**—$Q_{3,a}(x) = x(x - a)^2$ for degree $n = 3$, $Q_{4,c_1,c_2}(x) = (1 + c_1(x - r) + c_2(x - r)^2)^2$ for degree $n = 4$, and $Q_{6,c_1,c_2,c_3}(x) = (1 + c_1(x - r) + c_2(x - r)^2 + c_3(x - r)^3)^2$ ($c_i \ge 0$) for degree $n = 6$—with the standard Fejér test function strictly improves upon single centered even moments $(X - \mu)^{2k} / (r - \mu)^{2k}$ (Hughes–Miller 2007, Dutta–Miller 2024) and 2-level test-function optimization (Bołdyriew et al. 2023):

| Family & Event | Best Prior Bound (GRH) | Lean 4 Certified Bound (safe support) | Moments / Support | Lean 4 Theorem |
| :--- | :--- | :---: | :--- | :--- |
| **$SO_{\mathrm{even}}$: $\limsup \mathbb{P}(m_0 \ge 4)$** | `0.04731` (Bołdyriew et al.) | **`< 0.04491`** | $n = 4$, $\sigma < 1/2$ | `bound_SOeven_r4` |
| **$SO_{\mathrm{even}}$: $\limsup \mathbb{P}(m_0 \ge 6)$** | `0.0023465` (Dutta–Miller, recomputed) | **`< 0.001100`** (2.1x) | $n = 6$, $\sigma < 1/3$ | `bound_SOeven_r6` |
| **$SO_{\mathrm{even}}$: $\limsup \mathbb{P}(m_0 \ge 8)$** | `5.7963e-5` (Dutta–Miller, recomputed) | **`< 1.666e-5`** (3.5x) | $n = 8$, $\sigma < 1/4$ | `bound_SOeven_r8` |
| **$SO_{\mathrm{even}}$: $\limsup \mathbb{P}(m_0 \ge 10)$** | `1.1438e-6` (Dutta–Miller) | **`< 3.950e-7`** (2.9x) | $n = 8$, $\sigma < 1/4$ | `bound_SOeven_r10` |
| **$SO_{\mathrm{odd}}$: $\limsup \mathbb{P}(m_0 \ge 5)$** | `0.0075581` (Cohen et al. App. D) | **`< 0.004744`** (1.6x) | $n = 4$, $\sigma < 1/2$ | `bound_SOodd_r5` |
| **$SO_{\mathrm{odd}}$: $\limsup \mathbb{P}(m_0 \ge 7)$** | `2.9279e-4` (Dutta–Miller) | **`< 1.226e-4`** (2.4x) | $n = 6$, $\sigma < 1/3$ | `bound_SOodd_r7` |
| **$SO_{\mathrm{odd}}$: $\limsup \mathbb{P}(m_0 \ge 9)$** | `7.656e-6` (Dutta–Miller) | **`< 1.971e-6`** (3.9x) | $n = 8$, $\sigma < 1/4$ | `bound_SOodd_r9` |
| **$USp$ (quadratic Dirichlet): $\mathbb{P}(m_0 \ge 4, 6, 8, 10)$** | — (no published table) | **`< 0.004744`, `1.226e-4`, `1.971e-6`, `9.680e-8`** | $n = 4, 6, 8, 8$ | `bound_USp_r*` |

*(Note: Lean 4 also verifies the conditional degree-$3$ bound `lukacs_deg3_katz_sarnak_records` `< 0.03873` at $\sigma \to (2/3)^-$, which is not claimed unconditionally under Cohen et al. 2026 because Theorem 1.2 requires an integer parameter $a$, restricting odd $n = 3$ to support $1/2$.)*

---

## Binary Mitosis, Inhomogeneous Prime-Shell & Exact Non-Gaussian Steinhaus BRW (Theorems 19–33)

1. **Complete Two-Sided Binary Mitosis Bramson Front (`BinaryMitosisBramson.lean` + `BinaryMitosisLowerTail.lean`, Theorems 19, 23, 24 & Corollary 24b):**
   For the exact binary mitosis Gaussian BRW upper-tail recursion ($\sigma_*^2 = \frac{1}{2}\ln 2$, the exact octave-band $1/f$ pink-noise binary-tree model of $\log|\zeta(1/2 + it)|$),
   $$u_0(x) = \mathbf{1}_{x < 0}, \qquad u_{n+1}(x) = 1 - \big(1 - (u_n * \phi_{\sigma_*})(x)\big)^2,$$
   `binary_mitosis_bramson_two_sided_front` proves from first principles (zero external analytic hypotheses, zero numerical axioms, zero finite-step precomputation):
   - **Upper tail (Theorem 19):** $\forall n \ge 1,\; \forall y \ge 0,\quad u_n(n\ln 2 - \frac{3}{4}\ln n + y) \le 200\,(1 + y)\,e^{-2y}$.
   - **Uniform front lower bound (Theorem 24):** $\forall n \ge 1,\; \forall y \le 0,\quad u_n(n\ln 2 - \frac{3}{4}\ln n + y) \ge \frac{1}{200{,}000{,}000}$.
   - **Matching diffusive right-tail lower bound (Theorem 23):** $\forall n \ge 16,\; \forall y \ge 1,\quad u_n(n\ln 2 - \frac{3}{4}\ln n + y) \ge \frac{1}{20{,}000{,}000}\,y\,e^{-2y}\,\exp\!\left(-\frac{y^2}{2\sigma_*^2(n - \sqrt{n})}\right)$.

2. **Complete Two-Sided Inhomogeneous Prime-Shell Mitosis BRW & Sub-Gaussian Euler Product (`InhomogeneousPrimeMitosis.lean` + `InhomogeneousPrimeLowerTail.lean`, Theorems 20–22 & 25–26b):**
   - **Theorem 20 & Corollary 20b (`inhomogeneous_prime_shell_bramson_upper_tail`, `inhomogeneous_prime_shell_bramson_standard_frame`):** For **any** inhomogeneous Gaussian step-variance sequence $\sigma^2 : \mathbb{N} \to \mathbb{R}$ inside the real-prime Mertens shell envelope $\frac{7}{10}\sigma_*^2 \le \sigma^2(k) \le \frac{7}{4}\sigma_*^2$ ($\forall k$) and $|\sum_{j < n}(\sigma^2(j) - \sigma_*^2)| \le \frac{1}{4}$ ($\forall n$), with cumulative variance $V_n = \sum_{j < n}\sigma^2(j)$ (capturing the Meissel–Mertens shift $+M/2$):
     $$\forall n \ge 1,\; \forall y \ge 0,\qquad u_n\!\left(\frac{n}{2}\ln 2 + V_n - \frac{3}{4}\ln n + y\right) \le 600\,(1 + y)\,e^{-2y},$$
     and $u_n(n\ln 2 - \frac{3}{4}\ln n + y) \le 1000\,(1 + y)\,e^{-2y}$.
   - **Theorems 25, 26 & Corollary 26b (`inhomogeneous_prime_shell_bramson_two_sided_front`):** Matching non-asymptotic lower tail and uniform front lower bound for **any** variance sequence in the same real-prime Mertens envelope, proved via the exact zero-drift variance-clock gauge ($x = 2V_n + z$) and shifted-Gaussian subsolution:
     - **Uniform front lower bound (Theorem 26):** $\forall n \ge 1,\; \forall y \le 0,\quad u_n\!\left(\frac{n}{2}\ln 2 + V_n - \frac{3}{4}\ln n + y\right) \ge \frac{1}{1{,}000{,}000{,}000}$.
     - **Matching diffusive right-tail lower bound (Theorem 25):** $\forall n \ge 17,\; \forall y \ge 1,\quad u_n\!\left(\frac{n}{2}\ln 2 + V_n - \frac{3}{4}\ln n + y\right) \ge \frac{1}{100{,}000{,}000}\,y\,e^{-2y}\,\exp\!\left(-\frac{y^2}{2(V_n - \sqrt{\sigma_*^2 V_n})}\right)$.
   - **Theorem 21a & 21b (`prime_cosine_bessel_subgaussian`, `prime_shell_mgf_le_gaussian`):** Elementary first-principles calculus proof (zero Bessel axioms) that $\frac{1}{2\pi}\int_0^{2\pi} e^{x\cos\theta}\,d\theta \le e^{x^2/4}$ for all $x \in \mathbb{R}$, hence every finite Steinhaus prime shell $X_P = \sum_{p \in P} \frac{\cos\theta_p}{\sqrt{p}}$ has Laplace transform dominated by $\exp\!\left(\frac{\beta^2}{4}\sum_{p\in P}\frac{1}{p}\right)$.
   - **Theorem 22 (`real_prime_shells_1_2_verify_envelope`):** Exact verification that the first two real dyadic prime shells $\mathcal{P}_1 = \{2, 3, 5, 7\}$ ($\sigma_1^2 = 247/420$) and $\mathcal{P}_2 = \{11, 13, \dots, 53\}$ satisfy the Mertens variance and deviation envelope.

3. **Complete Two-Sided Exact Non-Gaussian Steinhaus Prime-Cosine Mitosis BRW (`SteinhausPrimeMitosis.lean`, `SteinhausPrimeLowerTail.lean`, `SteinhausPrimeLowerTailFull.lean`, Theorems 27–33):**
   Removes the Gaussian shell approximation from **both sides** of the recursion by iterating exact 1D prime-cosine convolutions $(\mathcal{C}_p u)(x) = \frac{1}{2\pi}\int_0^{2\pi} u(x - \cos\theta/\sqrt{p})\,d\theta$ across arbitrary finite prime shells $P_k$:
   - **Upper Tail (Theorems 27–29):** Exact pointwise domination $\mathcal{C}_p[w_{v,c}](x) \le (w_{v,c} * \phi_{1/(2p)})(x)$ for every $p \ge 2$, $v \ge \frac{19}{2}$, and $x + c \ge \frac{9}{2}$ on the tilted Gaussian-derivative kernel, yielding $u_n^{\mathrm{prime}}(\frac{n}{2}\ln 2 + V_n^{\mathrm{prime}} - \frac{3}{4}\ln n + y) \le 80{,}000\,(1 + y)\,e^{-2y}$ for all $n \ge 1, y \ge 0$ (and $140{,}000$ in the standard frame), certified on $P_1 = [2,3,5,7]$ and $P_2 = [11,\dots,53]$.
   - **Lower Tail & Complete Two-Sided Front (Theorems 30–33):** Self-contained Bessel/Riccati ODE engine and single-prime Steinhaus lower comparison (`steinhaus_single_prime_subsol_ge`, Theorem 30) folded via exact Jensen-squared shell induction and a zero-measure-theory quadratic-parabola tilting base case (`SteinhausPrimeLowerTailFull.lean`):
     - **Diffusive lower tail (Theorem 31, `steinhaus_prime_shell_bramson_lower_tail_diffusive`):** For all $n \ge 145$ and $1 \le y \le \sqrt{V_n^{\mathrm{prime}} - \sqrt{\sigma_*^2 V_n^{\mathrm{prime}}}}$, $u_n^{\mathrm{prime}}(\frac{n}{2}\ln 2 + V_n^{\mathrm{prime}} - \frac{3}{4}\ln n + y) \ge (\varepsilon_S/200)\,y\,e^{-2y}\exp(-y^2/(2(V_n^{\mathrm{prime}} - \sqrt{\sigma_*^2 V_n^{\mathrm{prime}}})))$.
     - **Uniform front lower bound (Theorem 32, `steinhaus_prime_shell_bramson_front_lower_bound`):** For all $n \ge 1$ and $y \le 0$, $u_n^{\mathrm{prime}}(\frac{n}{2}\ln 2 + V_n^{\mathrm{prime}} - \frac{3}{4}\ln n + y) \ge c_{0S} > 0$.
     - **Complete two-sided front & real-shell quartic check (Corollary 32b & Theorem 33):** Combines Theorems 28, 31, and 32 for all $n \ge 1$ under the Mertens + quartic envelope $\sum_{j<n}\sum_{p\in P_j} p^{-2} \le \frac{1}{2}$, explicitly verified for $P_1, P_2$.
   - **Independent C99 Audits & Calibrated Riemann–Siegel / Euler / CUE Benchmarks:** Numerically verify all algebraic certificates, the $1/f$ pink-noise octave spectrum up to $T = 10^8$, and $130{,}000$ unit windows of $\log|\zeta(1/2+it)|$ up to $T = 10^{14}$ paired against matched Steinhaus random Euler products and Haar $\mathrm{CUE}(N)$ (`Zeta - Euler = +0.312 ± 0.005` constant across 4 orders of magnitude; $q_{99}$ matches to `0.003` at $T = 10^{14}$). *(Note: Lean 4 certifies complete two-sided Bramson fronts for both Gaussian and exact non-Gaussian Steinhaus prime-cosine binary mitosis BRWs; overlapping-band Harper coupling and deterministic $\log|\zeta(1/2 + it)|$ remain open.)*

---

## Scope & Exact Analytic Assumptions Table

Each Lean 4 module formally certifies the algebraic inequalities, spectral pinching bounds, rational arithmetic bounds, integral identities, and supersolution inductions, taking the cited analytic asymptotic theorems as external hypotheses where noted:

| Lean 4 Module | Formally Certified in Lean 4 | Cited Analytic Input / Family Hypothesis |
| :--- | :--- | :--- |
| `ZetaZeroCertificates/OverlappingBandCovariance.lean` | Bridge 2 covariance comparison (Theorems 34–36): exact single-prime Steinhaus two-point covariance (`cos((t_1 - t_2) ln p)/(2p)`), exact cross-prime orthogonality, geometric low-frequency tree-vs-wave defect bound (`≤ (1/6) h^2 4^m σ_max^2`), and exact integration-by-parts high-frequency `1/f` pink-noise decay (`≤ 1/(ha)` per octave, `≤ 2/(h 2^m)` summed over all octaves). | **None (100% self-contained in Lean 4 + Mathlib).** Establishes the $O(1)$ uniform covariance envelope between Harper's continuous Steinhaus Euler product and the dyadic binary tree. |
| `ZetaZeroCertificates/Paper1Tables.lean` | Generic product-of-squares tail bound (`tail_bound`: `P(m0 ≥ r) ≤ E[X^e ∏(X−a_i)^2] / (r^e ∏(r−a_i)^2)` for `a_i ≤ r`) and 14 certified table rows `bound_SOeven_r{2,4,6,8,10}`, `bound_SOodd_r{3,5,7,9}`, `bound_USp_r{2,4,6,8,10}`; exact rational moments, roots and test functions generated by `scripts/paper1_tables/`. | The raw moments `M_k` of each row are hypotheses: Katz–Sarnak moments of `D_1` under GRH at support `2/n` (even `n`) / `2/(n+1)` (odd `n`) for prime-level cusp forms split by sign, natural averages (Cohen et al., Thm 1.2), and `2/n` for quadratic Dirichlet `χ_{8d}` (Gao; ERGR). `SO(odd)` rows use `X − 1`. |
| `ZetaZeroCertificates/SteinhausPrimeLowerTailFull.lean` | Complete non-Gaussian Steinhaus lower tail & two-sided front (Theorems 31, 32, Corollary 32b & Theorem 33): cutoff subsolution `vSubS` (shifted Module 10 `Gcut`), exact Jensen-squared shell fold, zero-measure-theory quadratic-parabola tilting base case (`lam = 20` at `n = 145`, `lam = 100000` for `1 ≤ n ≤ 144`), diffusive bulk lower tail, uniform front lower bound, and `P_1, P_2` quartic check. | **None (100% self-contained in Lean 4 + Mathlib).** Completes the two-sided non-Gaussian Steinhaus prime-cosine Bramson front for all `n ≥ 1`. |
| `ZetaZeroCertificates/SteinhausPrimeLowerTail.lean` | Self-contained Bessel/Riccati ODE engine (`besselI0`, `besselI1`, `besselRatio`) and Theorem 30 (`steinhaus_single_prime_subsol_ge`): exact single-prime Steinhaus prime-cosine lower comparison on the tilted shifted-Gaussian subsolution kernel (`p ≥ 2`, `v ≥ 40`, `(59/60)/p ≤ x + c ≤ 2v + 1`) with quartic factor `exp(-5/p^2)`. | **None (100% self-contained in Lean 4 + Mathlib).** Core single-prime comparison imported by `SteinhausPrimeLowerTailFull.lean`. |
| `ZetaZeroCertificates/SteinhausPrimeMitosis.lean` | Self-contained end-to-end proofs of Theorems 27, 28, Corollary 28b & Theorem 29: iterated 1D non-Gaussian Steinhaus prime-cosine shell recursion, hyperbolic Padé `[3/2]` & half-angle inequalities, 3-point convexity in $\cos^2\theta$, shifted-Taylor polynomial certificates, exact pointwise single-prime domination on the tilted Gaussian-derivative kernel (`p ≥ 2`, `v ≥ 19/2`, `x + c ≥ 9/2`), linearly-growing intermediate cap supersolution (`τ_0 = 16`, `κ ≤ 4`), full non-Gaussian $-\frac{3}{4}\ln n$ Bramson upper tail (`C = 80000` / `140000`), and real-prime envelope check for `P_1, P_2`. | **None (100% self-contained in Lean 4 + Mathlib).** Removes the Gaussian step approximation from the upper-tail binary mitosis recursion entirely; matching non-Gaussian lower tail and deterministic $\log|\zeta(1/2 + it)|$ remain open. |
| `ZetaZeroCertificates/InhomogeneousPrimeLowerTail.lean` | Self-contained end-to-end proofs of Theorems 25, 26 & Corollary 26b: variable-variance Gaussian semigroup lower bound via Fubini, exact zero-drift variance-clock shifted-Gaussian subsolution (`r ∈ [7/10, 7/4]`, `|Δ_n| ≤ 1/4`), uniform convex boundary integral (`≤ 0`, ratio `25/119 < 1/4`), global `+4%` nonlinear absorption, width-`1/4` rectangle base case at `n = 17`, and complete two-sided inhomogeneous Mertens Bramson front pinning. | **None (100% self-contained in Lean 4 + Mathlib).** Directly extends `InhomogeneousPrimeMitosis.uInhomog` to prove both the matching diffusive lower tail and uniform front lower bound for all $n \ge 1$. |
| `ZetaZeroCertificates/BinaryMitosisLowerTail.lean` | Self-contained end-to-end proofs of Theorems 23, 24 & Corollary 24b: antitonicity and Gaussian-semigroup lower bound via Fubini, exact shifted-Gaussian & exponential-Gaussian convolutions, uniform negative-halfline boundary integral (`≤ 0` via sign-change at `t = -2`), global nonlinear absorption, width-`1/4` rectangle base case at `n = 16`, and complete two-sided Bramson front pinning. | **None (100% self-contained in Lean 4 + Mathlib).** Directly extends `BinaryMitosisBramson.uSeq` to prove both the matching diffusive lower tail and uniform front lower bound for all $n \ge 1$. |
| `ZetaZeroCertificates/InhomogeneousPrimeMitosis.lean` | Self-contained end-to-end proofs of Theorems 20, 20b, 21a, 21b & 22: variable-variance tilted-frame identity, degree-10 polynomial inhomogeneous cubic discriminant, universal variable-step boundary deficit, elementary double-MVT prime-cosine sub-Gaussianity, arbitrary finite prime-shell MGF domination, and exact envelope check for real prime shells $\mathcal{P}_1, \mathcal{P}_2$. | **None (100% self-contained in Lean 4 + Mathlib).** Certifies inhomogeneous prime-shell Gaussian BRWs and exact Steinhaus prime-shell sub-Gaussian MGF bounds; non-Gaussian prime-cosine convolution for $k = 1..3$ is audited numerically in `c99/prime_mitosis_audit.c`. |
| `ZetaZeroCertificates/BinaryMitosisBramson.lean` | Self-contained end-to-end proof of Theorem 19 (`binary_mitosis_bramson_upper_tail`): tilted-frame identity, closed-form Gaussian derivative convolution, zero-calculus cubic smooth step, time-independent boundary deficit via concavity, and monotone induction for all $n \ge 1, y \ge 0$. | **None (100% self-contained in Lean 4 + Mathlib).** Applies to the binary mitosis Gaussian BRW model ($\sigma^2 = \frac{1}{2}\ln 2$) of $\log|\zeta(1/2 + it)|$. |
| `ZetaZeroCertificates/LukacsDeg6Certificates.lean` | Exact `intervalIntegral` proofs of Fejér $\sigma = 1/3$ cumulants ($\kappa_2 = 1/3$, $\kappa_4 = \pm 1/5040$, $\kappa_5 = \mp 11/2700$, $\kappa_6 = \pm 81481/4989600$); degree-6 tail-Markov (`lukacs_deg6_tail_bound`); exact degree-6 cumulant bridge (`lukacs_deg6_cumulant_bridge`); Theorems 16–18 (`< 0.00110`, `< 0.000030`, `< 0.000123`, `< 0.000008`). | Under GRH, open support $(-2/n, 2/n)$ at $n = 6$ ($\sigma \to (1/3)^-$) holds for: **(i) $USp$:** quadratic Dirichlet $L$-functions $\chi_{8d}$ with natural weights (Gao 2014; Entin–Roditty-Gershon–Rudnick 2013); **(ii) $SO_{\mathrm{even}} / SO_{\mathrm{odd}}$:** prime-level even-weight cuspidal newforms split by sign with **natural averages** (Cohen et al., arXiv:2208.02625, *ANT* 2026). |
| `ZetaZeroCertificates/LukacsTailMarkovCertificates.lean` | Exact `intervalIntegral` proofs of Fejér $\kappa_2 \in \{1/3, 65/192, 21/64\}$, $\kappa_3 \in \{\mp 1/180, \mp 73/1280\}$, $\kappa_4 = \pm 4/105$; exact shifted-moment $\leftrightarrow$ cumulant bridge (`lukacs_deg4_cumulant_bridge`); Theorems 12–15 (`Q_3`, `Q_4` bounds). | Same GRH support $(-2/n, 2/n)$ for even $n = 4$ ($\sigma \to (1/2)^-$); for odd $n = 3$, Cohen et al. (2026) establishes support $1/2$ (support $2/3$ is conditional). |
| `ZetaZeroCertificates/KatzSarnakMonotoneCubic.lean` | Monotone-cubic Markov bound (`monotone_cubic_markov_bound`, Theorem 8) and concrete Fejér bounds at $\sigma = 2/3$ and $\sigma = 1/2$ (Theorems 9–11). | Same GRH support $(-2/n, 2/n)$ above, plus Hughes–Miller (2007) support $(-1/(n-1), 1/(n-1))$ for $\sigma = 1/2$ at $n = 3$. |
| `ZetaZeroCertificates/ObstructionCertificates.lean` | Period-3 (`(50 Q(0) - 15)/12`) and $L = 7$ (`(144 Q_0 - 42)/35`) harmonic-annihilation obstructions refuting $3X + S_2 \ge 4N$ for Montgomery–Taylor (`mtNormSq_lt_threshold`, Theorems 1–2); Lemma 2 narrow-strip bound; Theorem 3 unconditional energy inequality $3X + S_2 + 4(2-\sqrt{2})\sum \|h_p\|^2 \ge 4N$; Theorem 4 multi-channel SOS floor. | Dirichlet–Fejér asymptotic spectral collapse for periodic zero lattices; Hilbert-space projection trace inequality on $L^2([-1/2, 1/2])$ (Montgomery–Taylor 1975; Lamzouri 2026). |
| `ZetaZeroCertificates/BispectrumAndMollifierCertificates.lean` | Spectral Jensen pinching `Tr(A^3) >= sum (v_r^* A v_r)^3`, simple-zero cube-sum bound, and 2-term rational witness $\widehat{K}(t) = \frac{11}{10} - \frac{6}{5}t^2 \implies J_3 = \frac{1724}{875}, p_1 \ge \frac{592}{875} = 67.6571\%$ (Theorem 5); exact rational Conrey (1989) certificates $\kappa^* > 0.40219$ and $\kappa > 0.40895$ via Taylor bounds on $e^{2R}$ (Theorems 6–7). | Theorem 5: RH + Rudnick–Sarnak 3-level correlation on $|\alpha_1| + |\alpha_2| + |\alpha_3| < 2$. Theorems 6–7: Conrey (1989) unconditional 1-piece mollifier asymptotic at $\theta = 4/7$. |

---

## Standalone Lean 4 Verification

No external repository checkout is required. With Lean 4 (`elan`) installed:

```bash
lake exe cache get
lake build ZetaZeroCertificates
lake env lean AxiomCheck.lean
```

Every theorem in `AxiomCheck.lean` (`77` declarations) prints only `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero custom axioms.

---

## Repository Layout

- `ZetaZeroCertificates/` — Standalone Lean 4.34 + Mathlib certificate library (`13` modules / `14` Lean files, `77` audited declarations).
- `ZetaZeroCertificates.lean`, `AxiomCheck.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Standalone Lake 4 build and CI axiom audit.
- `.github/workflows/ci.yml` — Automated GitHub Actions build + axiom check + exact Python check.
- `paper/bramson_binary_mitosis_lean4.tex` — Draft arXiv LaTeX preprint on complete non-asymptotic two-sided Lean 4 Bramson fronts, exact non-Gaussian Steinhaus prime-cosine upper tail, and Riemann–Siegel $1/f$ pink-noise benchmark.
- `paper/lukacs_katz_sarnak.tex` — Draft arXiv LaTeX preprint summarizing the Lukács Tail-Markov method (degrees 3, 4 & 6), literature comparison, and Lean 4 formalization.
- `c99/` — Independent C99 + OpenMP evaluators, variational optimizers, 128-bit quad-precision Feng/PRZZ verifier (`feng_verify_quad.c`), background polynomial search daemon (`ks_zero_token_daemon.c`), BRW / prime-shell / Steinhaus audits (`brw_bramson_cert.c`, `prime_mitosis_audit.c`, `steinhaus_mod10_audit.c`, `brw_subsol_audit.c`, `inhomog_subsol_audit.c`), and acoustic $1/f$ pink-noise / Riemann–Siegel benchmarks (`prime_pink_noise_acoustic.c`, `zeta_riemann_siegel_pink_noise.c`).
- `scripts/exact_cert_check.py` — Exact `fractions.Fraction` symbolic verifier for $c(P, Q, R, 4/7) = A_0 + B_0 e^{2R}$ (agrees with 2D GL64 to $4.4 \times 10^{-16}$).
- `scripts/monotone_cubic_audit.py` — Exact Richardson/rational audit of Katz–Sarnak Fejér cumulants.
- `notes/proof_mt_star.md`, `notes/m3_rational_candidates.txt` — Detailed notes and 128-bit verified rational mollifier polynomials.
- `CITATION.cff`, `LICENSE` — MIT license and citation metadata.
