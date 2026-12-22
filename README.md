# Zeta Zero Certificates

[![Lean 4 & Rational Certificate CI](https://github.com/OWNER/zeta-zero-certificates/actions/workflows/ci.yml/badge.svg)](https://github.com/OWNER/zeta-zero-certificates/actions/workflows/ci.yml)

Standalone **Lean 4.34 + Mathlib** formal certificates (`15` theorems + `5` exact `intervalIntegral` cumulant proofs, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` verified by `AxiomCheck.lean`) and independent C99 / exact-rational verifiers for:

1. **Lukács Tail-Markov High-Rank Vanishing Bounds for Katz–Sarnak $L$-Function Families** (beating published GRH records of Bołdyriew et al. 2023 and Dutta–Miller 2024).
2. **Exact Obstructions & Off-Line Energy Inequalities for Montgomery–Taylor / Lamzouri 2-Point Pair Correlation**.
3. **3-Point Bispectrum PSD Trace ($\operatorname{Tr}(A^3)$) Simple-Zero Certificate (under RH / Rudnick–Sarnak)**.
4. **Quadrature-Free Exact Rational Conrey (1989) & 128-Bit Quad-Precision Feng / PRZZ Mollifier Certificates**.

---

## Headline Literature Comparison (Katz–Sarnak Central Vanishing under GRH)

Using optimal nonnegative **Lukács tail polynomials**—$Q_{3,a}(x) = x(x - a)^2$ for odd degree $n = 3$ and $Q_{4,c_1,c_2}(x) = (1 + c_1(x - r) + c_2(x - r)^2)^2$ ($c_1, c_2 \ge 0$) for degree $n = 4$—with the standard Fejér test function strictly improves upon single centered even moments $(X - \mu)^{2k} / (r - \mu)^{2k}$ (Hughes–Miller 2007, Dutta–Miller 2024) and 2-level test-function optimization (Bołdyriew et al. 2023):

| Family & Event | Prior Published Record (GRH) | Lean 4 Certified Bound (Fejér) | Exact Witness | Lean 4 Theorem |
| :--- | :--- | :---: | :--- | :--- |
| **$SO_{\mathrm{even}}$: $\limsup \mathbb{P}(m_0 \ge 4)$** | `0.06667` (Dutta–Miller 2024) · `0.04731` (Bołdyriew et al. 2023) | **`< 0.03873`** (`3.87%`) | $n = 3, \sigma \to (2/3)^-$, $Q_3$ ($a = 101/50$) | `lukacs_deg3_katz_sarnak_records` |
| **$SO_{\mathrm{even}}$: $\limsup \mathbb{P}(m_0 \ge 6)$** | `0.00335` (Dutta–Miller 2024, $n = 6$) | **`< 0.00171`** (`0.171%`) | $n = 4, \sigma \to (1/2)^-$, $Q_4$ ($c_1 = 569/1000, c_2 = 79/1000$) | `lukacs_deg4_katz_sarnak_records` |
| **$USp$: $\limsup \mathbb{P}(m_0 \ge 4)$ / $SO_{\mathrm{odd}}$: $m_0 \ge 5$** | `0.00756` (centered 4th moment, Fejér $\sigma = 1/2$) | **`< 0.00484`** (`0.484%`) | $n = 4, \sigma \to (1/2)^-$, $Q_4$ ($c_1 = 81/100, c_2 = 39/250$) | `lukacs_deg4_katz_sarnak_records` |
| **$USp$: $\limsup \mathbb{P}(m_0 \ge 6)$ / $SO_{\mathrm{odd}}$: $m_0 \ge 7$** | `0.00072` (centered 4th moment, Fejér $\sigma = 1/2$) | **`< 0.00049`** (`0.049%`) | $n = 4, \sigma \to (1/2)^-$, $Q_4$ ($c_1 = 113/250, c_2 = 1/20$) | `lukacs_deg4_katz_sarnak_records` |

---

## Scope & Exact Analytic Assumptions Table

Each Lean 4 module formally certifies the algebraic inequalities, spectral pinching bounds, rational arithmetic bounds, and exact Fejér cumulant integrals (`intervalIntegral`), taking the cited analytic asymptotic theorems as external hypotheses:

| Lean 4 Module | Formally Certified in Lean 4 | Cited Analytic Input / Family Hypothesis |
| :--- | :--- | :--- |
| `ZetaZeroCertificates/LukacsTailMarkovCertificates.lean` | Exact `intervalIntegral` proofs of Fejér $\kappa_2 \in \{1/3, 65/192, 21/64\}$, $\kappa_3 \in \{\mp 1/180, \mp 73/1280\}$, $\kappa_4 = \pm 4/105$; exact shifted-moment $\leftrightarrow$ cumulant bridge (`lukacs_deg4_cumulant_bridge`); Theorems 12–15 (`Q_3`, `Q_4` bounds). | Under GRH, open support $(-2/n, 2/n)$ holds for: **(i) $USp$:** quadratic Dirichlet $L$-functions with natural weights (Gao 2014; Entin–Roditty-Gershon–Rudnick 2013); **(ii) $SO_{\mathrm{even}} / SO_{\mathrm{odd}}$:** prime-level even-weight cuspidal newforms split by sign with **harmonic weights** (Cohen et al., arXiv:2208.02625, *ANT* 2026). Take $\sigma \to (2/n)^-$ for $\limsup$ bounds. |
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

Every theorem in `AxiomCheck.lean` prints only `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero custom axioms.

---

## Repository Layout

- `ZetaZeroCertificates/` — Standalone Lean 4.34 + Mathlib certificate library (`4` modules, `15` theorems, `5` exact cumulant integral proofs).
- `ZetaZeroCertificates.lean`, `AxiomCheck.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Standalone Lake 4 build and CI axiom audit.
- `.github/workflows/ci.yml` — Automated GitHub Actions build + axiom check + exact Python check.
- `paper/lukacs_katz_sarnak.tex` — Draft arXiv LaTeX preprint summarizing the Lukács Tail-Markov method, literature comparison, and Lean 4 formalization.
- `c99/` — Independent C99 + OpenMP evaluators, variational optimizers, 128-bit quad-precision Feng/PRZZ verifier (`feng_verify_quad.c`, reproducing PRZZ 2019 `0.417293` to 6 decimal places), and background polynomial search daemon (`ks_zero_token_daemon.c`).
- `scripts/exact_cert_check.py` — Exact `fractions.Fraction` symbolic verifier for $c(P, Q, R, 4/7) = A_0 + B_0 e^{2R}$ (agrees with 2D GL64 to $4.4 \times 10^{-16}$).
- `scripts/monotone_cubic_audit.py` — Exact Richardson/rational audit of Katz–Sarnak Fejér cumulants.
- `notes/proof_mt_star.md`, `notes/m3_rational_candidates.txt` — Detailed notes and 128-bit verified rational mollifier polynomials.
- `CITATION.cff`, `LICENSE` — MIT license and citation metadata.
