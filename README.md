# Zeta Zero Certificates

[![Lean 4 & Rational Certificate CI](https://github.com/OWNER/zeta-zero-certificates/actions/workflows/ci.yml/badge.svg)](https://github.com/OWNER/zeta-zero-certificates/actions/workflows/ci.yml)

Standalone **Lean 4.34 + Mathlib** formal certificates (`19` theorems + `9` exact `intervalIntegral` cumulant proofs across `6` modules, `36` audited declarations in `AxiomCheck.lean`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`) and independent C99 / exact-rational verifiers for:

1. **Lukács Tail-Markov High-Rank Vanishing Bounds for Katz–Sarnak $L$-Function Families (Degrees 3, 4 & 6)** — beating published GRH records of Bołdyriew et al. (2023) and Dutta–Miller (2024) by up to **3x**.
2. **Binary Mitosis Branching Random Walk Explicit Non-Asymptotic Bramson Upper Tail** — first Lean 4 formalization of the Bramson $-\frac{3}{4}\ln n$ logarithmic shift for the binary-tree Gaussian BRW model of $\log|\zeta(1/2 + it)|$ ($\sigma^2 = \frac{1}{2}\ln 2$), proving $\mathbb{P}(M_n > n\ln 2 - \frac{3}{4}\ln n + y) \le 200(1 + y)e^{-2y}$ for **all** $n \ge 1$ and $y \ge 0$ with zero finite-step precomputation.
3. **Exact Obstructions & Off-Line Energy Inequalities for Montgomery–Taylor / Lamzouri 2-Point Pair Correlation**.
4. **3-Point Bispectrum PSD Trace ($\operatorname{Tr}(A^3)$) Simple-Zero Certificate (under RH / Rudnick–Sarnak)**.
5. **Quadrature-Free Exact Rational Conrey (1989) & 128-Bit Quad-Precision Feng / PRZZ Mollifier Certificates**.

---

## Headline Literature Comparison (Katz–Sarnak Central Vanishing under GRH)

Using optimal nonnegative **Lukács tail polynomials**—$Q_{3,a}(x) = x(x - a)^2$ for degree $n = 3$, $Q_{4,c_1,c_2}(x) = (1 + c_1(x - r) + c_2(x - r)^2)^2$ for degree $n = 4$, and $Q_{6,c_1,c_2,c_3}(x) = (1 + c_1(x - r) + c_2(x - r)^2 + c_3(x - r)^3)^2$ ($c_i \ge 0$) for degree $n = 6$—with the standard Fejér test function strictly improves upon single centered even moments $(X - \mu)^{2k} / (r - \mu)^{2k}$ (Hughes–Miller 2007, Dutta–Miller 2024) and 2-level test-function optimization (Bołdyriew et al. 2023):

| Family & Event | Prior Published Record (GRH) | Lean 4 Certified Bound (Fejér) | Exact Witness | Lean 4 Theorem |
| :--- | :--- | :---: | :--- | :--- |
| **$SO_{\mathrm{even}}$: $\limsup \mathbb{P}(m_0 \ge 4)$** | `0.06667` (Dutta–Miller 2024) · `0.04731` (Bołdyriew et al. 2023) | **`< 0.03873`** (`3.87%`) | $n = 3, \sigma \to (2/3)^-$, $Q_3$ ($a = 101/50$) | `lukacs_deg3_katz_sarnak_records` |
| **$SO_{\mathrm{even}}$: $\limsup \mathbb{P}(m_0 \ge 6)$** | `0.00335` (Dutta–Miller 2024, $n = 6$) | **`< 0.00110`** (`0.110%`, **3.04x** tighter) | $n = 6, \sigma \to (1/3)^-$, $Q_6$ | `lukacs_deg6_katz_sarnak_records` |
| **$SO_{\mathrm{even}}$: $\limsup \mathbb{P}(m_0 \ge 8)$** | — | **`< 0.000030`** (`0.0030%`) | $n = 6, \sigma \to (1/3)^-$, $Q_6$ | `lukacs_deg6_katz_sarnak_records` |
| **$USp$: $\limsup \mathbb{P}(m_0 \ge 4)$ / $SO_{\mathrm{odd}}$: $m_0 \ge 5$** | `0.00756` (centered 4th moment, Fejér $\sigma = 1/2$) | **`< 0.00484`** (`0.484%`) | $n = 4, \sigma \to (1/2)^-$, $Q_4$ | `lukacs_deg4_katz_sarnak_records` |
| **$USp$: $\limsup \mathbb{P}(m_0 \ge 6)$ / $SO_{\mathrm{odd}}$: $m_0 \ge 7$** | `0.00072` (centered 4th moment, Fejér $\sigma = 1/2$) | **`< 0.000123`** (`0.0123%`, **5.8x** tighter) | $n = 6, \sigma \to (1/3)^-$, $Q_6$ | `lukacs_deg6_katz_sarnak_records` |
| **$USp$: $\limsup \mathbb{P}(m_0 \ge 8)$ / $SO_{\mathrm{odd}}$: $m_0 \ge 9$** | — | **`< 0.000008`** (`0.0008%`) | $n = 6, \sigma \to (1/3)^-$, $Q_6$ | `lukacs_deg6_katz_sarnak_records` |

---

## Binary Mitosis Branching Random Walk (Theorem 19)

In `ZetaZeroCertificates/BinaryMitosisBramson.lean`, define the exact binary mitosis Gaussian BRW upper-tail recursion ($\sigma^2 = \frac{1}{2}\ln 2$):
$$u_0(x) = \mathbf{1}_{x < 0}, \qquad u_{n+1}(x) = 1 - \big(1 - (u_n * \phi_\sigma)(x)\big)^2.$$
Theorem `binary_mitosis_bramson_upper_tail` proves from first principles (with **no** external analytic hypotheses and **no** numerical axioms):
$$\forall n \ge 1,\; \forall y \ge 0,\qquad u_n\!\left(n\ln 2 - \frac{3}{4}\ln n + y\right) \le 200\,(1 + y)\,e^{-2y}.$$
This certifies an explicit non-asymptotic constant for the Bramson $-\frac{3}{4}\ln n$ logarithmic shift in the exact binary-tree model of $\log|\zeta(1/2 + it)|$ via a global Ebert–van Saarloos heat-kernel derivative supersolution. (Note: this certifies the branching-tree model of $\log|\zeta(1/2 + it)|$, not yet the Riemann zeta function itself.)

---

## Scope & Exact Analytic Assumptions Table

Each Lean 4 module formally certifies the algebraic inequalities, spectral pinching bounds, rational arithmetic bounds, integral identities, and supersolution inductions, taking the cited analytic asymptotic theorems as external hypotheses where noted:

| Lean 4 Module | Formally Certified in Lean 4 | Cited Analytic Input / Family Hypothesis |
| :--- | :--- | :--- |
| `ZetaZeroCertificates/BinaryMitosisBramson.lean` | Self-contained end-to-end proof of Theorem 19 (`binary_mitosis_bramson_upper_tail`): tilted-frame identity, closed-form Gaussian derivative convolution, zero-calculus cubic smooth step, time-independent boundary deficit via concavity, and monotone induction for all $n \ge 1, y \ge 0$. | **None (100% self-contained in Lean 4 + Mathlib).** Applies to the binary mitosis Gaussian BRW model ($\sigma^2 = \frac{1}{2}\ln 2$) of $\log|\zeta(1/2 + it)|$. |
| `ZetaZeroCertificates/LukacsDeg6Certificates.lean` | Exact `intervalIntegral` proofs of Fejér $\sigma = 1/3$ cumulants ($\kappa_2 = 1/3$, $\kappa_4 = \pm 1/5040$, $\kappa_5 = \mp 11/2700$, $\kappa_6 = \pm 81481/4989600$); degree-6 tail-Markov (`lukacs_deg6_tail_bound`); exact degree-6 cumulant bridge (`lukacs_deg6_cumulant_bridge`); Theorems 16–18 (`< 0.00110`, `< 0.000030`, `< 0.000123`, `< 0.000008`). | Under GRH, open support $(-2/n, 2/n)$ at $n = 6$ ($\sigma \to (1/3)^-$) holds for: **(i) $USp$:** quadratic Dirichlet $L$-functions with natural weights (Gao 2014; Entin–Roditty-Gershon–Rudnick 2013); **(ii) $SO_{\mathrm{even}} / SO_{\mathrm{odd}}$:** prime-level even-weight cuspidal newforms split by sign with **harmonic weights** (Cohen et al., arXiv:2208.02625, *ANT* 2026). |
| `ZetaZeroCertificates/LukacsTailMarkovCertificates.lean` | Exact `intervalIntegral` proofs of Fejér $\kappa_2 \in \{1/3, 65/192, 21/64\}$, $\kappa_3 \in \{\mp 1/180, \mp 73/1280\}$, $\kappa_4 = \pm 4/105$; exact shifted-moment $\leftrightarrow$ cumulant bridge (`lukacs_deg4_cumulant_bridge`); Theorems 12–15 (`Q_3`, `Q_4` bounds). | Same GRH support $(-2/n, 2/n)$ above for $n = 3, 4$. |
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

Every theorem in `AxiomCheck.lean` (`36` declarations) prints only `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero custom axioms.

---

## Repository Layout

- `ZetaZeroCertificates/` — Standalone Lean 4.34 + Mathlib certificate library (`6` modules, `19` theorems, `9` exact cumulant integral proofs).
- `ZetaZeroCertificates.lean`, `AxiomCheck.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Standalone Lake 4 build and CI axiom audit.
- `.github/workflows/ci.yml` — Automated GitHub Actions build + axiom check + exact Python check.
- `paper/lukacs_katz_sarnak.tex` — Draft arXiv LaTeX preprint summarizing the Lukács Tail-Markov method (degrees 3, 4 & 6), literature comparison, and Lean 4 formalization.
- `c99/` — Independent C99 + OpenMP evaluators, variational optimizers, 128-bit quad-precision Feng/PRZZ verifier (`feng_verify_quad.c`), background polynomial search daemon (`ks_zero_token_daemon.c`), and BRW supersolution verifier (`brw_bramson_cert.c`).
- `scripts/exact_cert_check.py` — Exact `fractions.Fraction` symbolic verifier for $c(P, Q, R, 4/7) = A_0 + B_0 e^{2R}$ (agrees with 2D GL64 to $4.4 \times 10^{-16}$).
- `scripts/monotone_cubic_audit.py` — Exact Richardson/rational audit of Katz–Sarnak Fejér cumulants.
- `notes/proof_mt_star.md`, `notes/m3_rational_candidates.txt` — Detailed notes and 128-bit verified rational mollifier polynomials.
- `CITATION.cff`, `LICENSE` — MIT license and citation metadata.
