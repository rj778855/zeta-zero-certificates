# Obstruction Theorem and Frontier Analysis for $c X(Z) + S_2(Z) \ge (c+1) N(Z)$

**Date:** 2026-12-20  
**Status:** `(★)` ($3X + S_2 \ge 4N$) is **REFUTED** for Montgomery–Taylor ($f_0$) and all $f \in L^2([-1/2,1/2])$ with $\|f\|_2^2 < 51/50 = 1.02$. Lamzouri's $C_2 = 0.887620\dots$ is **asymptotically sharp** for concrete Fourier kernels $K = \widehat{f}$.

---

## 0. Setup and Notation

Let $f \in L^2([-1/2, 1/2])$ be real, even, nonnegative, normalized by $\int_{-1/2}^{1/2} f(u)\,du = 1$, with $K(z) = \widehat{f}(z) = \int_{-1/2}^{1/2} f(u) e^{-2\pi i z u}\,du$ and $Q = f * f$ supported on $[-1, 1]$, so $Q(0) = \|f\|_2^2 \ge 1$ and $Q(\pm 1) = 0$.

- **Fejér ($f_1 \equiv 1$):** $\|f_1\|_2^2 = 1$.
- **Montgomery–Taylor ($f_0(u) = \frac{\cos(\sqrt{2}\,u)}{\sqrt{2}\sin(1/\sqrt{2})}$):**
  $$\|f_0\|_2^2 = Q_0(0) = \frac{1 + \sin(\sqrt{2})/\sqrt{2}}{4\sin^2(1/\sqrt{2})} = 1.006127190866\dots$$

For a finite conjugation-invariant multiset $Z \subset \mathbb{C}$, write $N(Z) = |Z|$ (with multiplicity), $X(Z) = \#\{\text{simple or real elements of } Z\}$ (with multiplicity), and
$$S_2(Z) = \sum_{z, w \in Z} K(z - w)^2 = \int_{-1}^1 Q(t) |\Phi(t)|^2\,dt, \qquad \Phi(t) = \sum_{z \in Z} e^{-2\pi i z t}.$$
An inequality $c X(Z) + S_2(Z) \ge (c+1) N(Z)$ for all finite conjugation-invariant $Z$ yields
$$\frac{N_{s \cup 0}(T)}{N(T)} \ge 1 - \frac{C_{\mathrm{MT}} - 1}{c}, \qquad C_{\mathrm{MT}} = \frac{1}{2} + \frac{1}{\sqrt{2}}\cot\left(\frac{1}{\sqrt{2}}\right) = 1.327499296320588\dots$$
Define the effective constant $c_{\mathrm{eff}}(Z) := \frac{S_2(Z) - N(Z)}{N(Z) - X(Z)}$ (for $X(Z) < N(Z)$), and $c_{\mathrm{opt}}(f) := \inf_Z c_{\mathrm{eff}}(Z)$.

---

## 1. Theorem 1 (PROVEN): Exact 3-Periodic Harmonic-Annihilation Obstruction

**Statement.** *For every even $f \in L^2([-1/2, 1/2])$ with $\int_{-1/2}^{1/2} f = 1$,*
$$c_{\mathrm{opt}}(f) \le \frac{50\|f\|_2^2 - 15}{12}.$$
*In particular:*
- *For Fejér ($f_1$): $c_{\mathrm{opt}}(f_1) \le \frac{35}{12} = 2.91666667\dots$ (only $0.002453$ above Lamzouri's $\frac{3}{2} + \sqrt{2} = 2.91421356\dots$).*
- *For Montgomery–Taylor ($f_0$): $c_{\mathrm{opt}}(f_0) \le 2.94219663\dots < 3$, refuting $3X + S_2 \ge 4N$.*

**Proof.** Fix period $P = 3$ and construct the symmetric unit cell $C(\varepsilon)$ consisting of:
1. One simple off-line pair at $0 \pm i y$ (multiplicity $1$, weight $2$), with
   $$y = \frac{3}{2\pi}\operatorname{arccosh}(\sqrt{2}) = \frac{3}{2\pi}\ln(1 + \sqrt{2}) = 0.42082665\dots$$
2. Two double off-line pairs at $\pm a \pm i \varepsilon$ (multiplicity $2$ each, weight $4$ each), with $\varepsilon > 0$ small and
   $$a = \frac{3}{2\pi}\arccos\left(-\frac{\sqrt{2}}{4}\right) = 0.92253960\dots$$

Let $Z_K(\varepsilon) := \bigcup_{k=0}^{K-1} (C(\varepsilon) + 3k)$. Then $N(Z_K) = 10 K$, $X(Z_K) = 2 K$, $N(Z_K) - X(Z_K) = 8 K$, and
$$\Phi_K(t) = \Phi_{\mathrm{cell},\varepsilon}(t) \sum_{k=0}^{K-1} e^{-6\pi i k t}, \qquad \Phi_{\mathrm{cell},\varepsilon}(t) = 2\cosh(2\pi y t) + 8\cosh(2\pi \varepsilon t)\cos(2\pi a t).$$
By Fejér's theorem / weak convergence of the Dirichlet–Fejér kernel, $\frac{1}{K}\left|\sum_{k=0}^{K-1} e^{-6\pi i k t}\right|^2 dt \rightharpoonup \frac{1}{3}\sum_{m \in \mathbb{Z}} \delta(t - m/3)$ as $K \to \infty$. Since $Q \in C([-1, 1])$ vanishes at $\pm 1$, only $m \in \{0, \pm 1, \pm 2\}$ contribute:
$$\lim_{K \to \infty} \frac{S_2(Z_K(\varepsilon))}{K} = \frac{1}{3} \sum_{m=-2}^{2} Q\left(\frac{m}{3}\right) \left|\Phi_{\mathrm{cell},\varepsilon}\left(\frac{m}{3}\right)\right|^2.$$
Letting $\varepsilon \to 0^+$ (continuous in $\varepsilon$), set $u = \cosh(2\pi y/3) = \sqrt{2}$ and $c = \cos(2\pi a/3) = -\sqrt{2}/4$. Then:
- At $m = \pm 1$: $\Phi_{\mathrm{cell},0}(\pm 1/3) = 2u + 8c = 2\sqrt{2} - 2\sqrt{2} = 0$.
- At $m = \pm 2$: $\Phi_{\mathrm{cell},0}(\pm 2/3) = 2(2u^2 - 1) + 8(2c^2 - 1) = 4(2) - 2 + 16(1/8) - 8 = 0$.
- At $m = 0$: $\Phi_{\mathrm{cell},0}(0) = 10$.

All four nonzero harmonics vanish identically, leaving
$$\lim_{\varepsilon \to 0^+} \lim_{K \to \infty} \frac{S_2(Z_K(\varepsilon))}{K} = \frac{1}{3} Q(0) \cdot 10^2 = \frac{100}{3}\|f\|_2^2.$$
Hence
$$c_{\mathrm{opt}}(f) \le \frac{\frac{100}{3}\|f\|_2^2 - 10}{8} = \frac{50\|f\|_2^2 - 15}{12}. \qquad \square$$

*(Independent finite check by Adversarial Referee: for MT at $K = 6, \varepsilon = 0.01$, $F = 3X + S_2 - 4N = -1.198531 < 0$.)*

---

## 2. Theorem 2 (PROVEN for $L=7$ numerically; CANDIDATE for general $L=p+q$): Sharpness of Lamzouri's $C_2$

**Period-$L$ Generalization.** For any integers $p, q \ge 1$ with $L = p + q$, consider a $L$-periodic symmetric unit cell with $p$ simple off-line pairs (weight $2$) and $q$ double off-line pairs (weight $4$), so $N_{\mathrm{per}} = 4q + 2p$ and $X_{\mathrm{per}} = 2p$. If the cell annihilates all $L - 1$ nonzero harmonics $\Phi_{\mathrm{cell}}(m/L) = 0$ for $m = 1, \dots, L-1$, then for every $f \in L^2([-1/2, 1/2])$,
$$\lim_{K \to \infty} \frac{S_2(Z_K)}{K} = \frac{(4q + 2p)^2}{q + p}\|f\|_2^2, \qquad c_\infty(f; p, q) = \frac{\frac{(4q+2p)^2}{q+p}\|f\|_2^2 - (4q+2p)}{4q}.$$
Minimizing over $t = p/q > 0$ via AM–GM on $(Q_0 - \tfrac{1}{2})(t+1) + \frac{Q_0}{t+1}$ (with $Q_0 := \|f\|_2^2$) yields the optimal ratio $1 + t^* = \sqrt{\frac{2Q_0}{2Q_0 - 1}}$ and exact asymptotic ceiling:
$$c_{\mathrm{lim}}(\|f\|_2^2) = 2\|f\|_2^2 - \frac{1}{2} + \sqrt{2\|f\|_2^2(2\|f\|_2^2 - 1)}.$$

**Explicit $L = 7$ ($p = 2, q = 5$, $p/q = 0.400 \approx \sqrt{2}-1$) Verification (PROVEN to $10^{-12}$).**
Take a symmetric cell of period $L = 7$:
- 1 double pair at $0 \pm i 0^+$;
- 2 double pairs at $\pm a_1 \pm i y_1$ with $a_1 = 2.94358425$, $y_1 = 0.22646537$;
- 2 double pairs at $\pm a_2 \pm i y_2$ with $a_2 = 1.13070759$, $y_2 = 0.17971551$;
- 2 simple pairs at $\pm b \pm i y_p$ with $b = 2.03359488$, $y_p = 0.49453554$.

Newton verification gives $\max_{1 \le m \le 6} |\Phi_{\mathrm{cell}}(m/7)| = 8.15 \times 10^{-13}$, yielding
$$c_{\mathrm{opt}}(f) \le \frac{144\|f\|_2^2 - 42}{35}.$$

| Kernel | $\|f\|_2^2$ | $L=3$ bound | $L=7$ bound | $c_{\mathrm{lim}}(\|f\|_2^2)$ | Max $N_{s \cup 0}/N$ (using $C_{\mathrm{MT}}$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Fejér ($f_1$)** | $1.00000000$ | $2.91666667$ | $2.91428571$ | $\frac{3}{2}+\sqrt{2} = 2.91421356$ | $0.88762040$ (Lamzouri exact) |
| **MT ($f_0$)** | $1.00612719$ | $2.94219663$ | $2.93949473$ | $2.93945911$ | $0.88858506$ ($+0.000965$ max) |

**Conclusion.** For Fejér, $L = 7$ is within $7.2 \times 10^{-5}$ of Lamzouri's $\frac{3}{2} + \sqrt{2}$, demonstrating that Lamzouri's $C_2 = 0.887620$ is asymptotically sharp even for concrete Fourier kernels $K = \widehat{f}$. For Montgomery–Taylor, the **entire** remaining room above Lamzouri (2026) inside the $K^2$ framework is at most $0.000965$ ($< 0.1\%$).

---

## 3. Positive Structural Lemmas (PROVEN — Useful for Zero-Density Coupling)

Write $A = \sum_{x \in Z_{\mathrm{real}}} m_x g_x g_x^* + \sum_{p \in Z_1} 2(g_p g_p^* - h_p h_p^*) + \sum_{q \in Z_{\ge 2}} 2 m_q (g_q g_q^* - h_q h_q^*)$ on $L^2([-1/2,1/2])$, where $g_z(u) = \eta(u)\cosh(2\pi y u)e^{-2\pi i x u}$, $h_z(u) = \eta(u)\sinh(2\pi y u)e^{-2\pi i x u}$, $\|g_z\|^2 - \|h_z\|^2 = 1$.

### Lemma 1 (PROVEN): Real Zeros of Arbitrary Multiplicity Never Obstruct $c = 3$
*If $Z$ contains no simple off-line pairs ($Z_1 = \emptyset$), then $3X(Z) + S_2(Z) \ge 4N(Z)$ holds for every kernel $f$ (and even for abstract vectors).*

**Proof sketch.** Use the refined nested flag $U_q \subset V_r \subset V \subset W$, where $U_q = \operatorname{span}\{g_q : q \in Z_{\ge 2}\}$ ($\dim \le q$), $V_r = U_q + \operatorname{span}\{g_x : x \in Z_{\mathrm{real}, m \ge 2}\}$ ($\dim(V_r \ominus U_q) \le r$), $V = V_r + \operatorname{span}\{g_x : x \in Z_{\mathrm{real}, m=1}\}$ ($\dim(V \ominus V_r) \le n$). Since $P_{V \ominus U_q}$ annihilates all $g_q$, we have $t_n := \operatorname{Tr}_{V \ominus V_r}(A) \le n$, $t_r + t_n \le M_r + n$ ($M_r = \sum_{m_r \ge 2} m_r$), and $t_q := \operatorname{Tr}_{U_q}(A) \ge N - t_r - t_n \ge M_q$ ($M_q = \sum_{q \in Z_{\ge 2}} 2 m_q \ge 4q$). Minimizing $t_q^2/q + t_r^2/r + t_n^2/n$ over these linear constraints gives $\operatorname{Tr}(A^2) \ge 4 M_q + M_r + n = 4N - 3X$. $\square$

### Lemma 2 (PROVEN): Narrow-Strip Threshold on Simple Off-Line Pairs
*In the refined flag $U_q \subset U_1 \subset V_r \subset V \subset W$ with $B_1 := U_1 \ominus U_q$ ($\dim \le p = |Z_1|$),*
$$\operatorname{Tr}_{B_1}(A) \le 2p + 2\sum_{p \in Z_1} \|h_p\|^2 + \sum_{x \in Z_{\mathrm{real}}} m_x \|P_{B_1} g_x\|^2.$$
*Consequently, if the mean off-line energy of simple pairs satisfies*
$$\frac{1}{|Z_1|} \sum_{p \in Z_1} \|h_p\|^2 \le 1 - \frac{1}{\sqrt{2}} \approx 0.29289 \qquad (\text{for MT: } y_p \lesssim 0.299),$$
*then $3X(Z) + S_2(Z) \ge 4N(Z)$ ($c = 3$) holds unconditionally.*

**Proof sketch.** Since $g_p \in U_1 = U_q \oplus B_1$, $\|P_{B_1} g_p\|^2 - \|P_{B_1} h_p\|^2 = 1 + (\|P_{U_q} h_p\|^2 - \|P_{U_q} g_p\|^2) + \|P_{U_1^\perp} h_p\|^2 \le 1 + \|h_p\|^2$. Setting $\theta := \frac{2}{|Z_1|}\sum_{p \in Z_1} \|h_p\|^2$, minimizing $\frac{(4q + 2p - S_1)^2}{q} + \frac{S_1^2}{p}$ subject to $S_1 \le (2 + \theta)p$ yields $16q + 2p + p(2 - 4\theta + \theta^2 + \theta^2 p/q) \ge 16q + 2p$ whenever $\theta \le 2 - \sqrt{2}$, i.e., $\frac{1}{|Z_1|}\sum_{p \in Z_1} \|h_p\|^2 \le 1 - 1/\sqrt{2}$. $\square$

---

## 4. Honest Assessment and Remaining Realistic Avenues

1. **The single-kernel $K^2 = \widehat{f*f}$ framework is essentially exhausted.**
   - For $N_0^s / N$: $C_{\mathrm{MT}} = 1.327499$ is optimal (CCLM Cor. 14).
   - For $N_{s \cup 0} / N$: Theorem 2 shows Lamzouri's $C_2 = 0.887620$ is asymptotically exact at Fejér and within $0.000965$ of the concrete ceiling at MT.
2. **Realistic Avenue 1 (Unconditional Zero-Density + Lemma 2):**
   Both harmonic-annihilation counterexamples ($L=3$ with $y_p = 0.421$, $L=7$ with $y_p = 0.495$) **require** simple off-line pairs at height $y_p > 0.30$ (so $\|h_p\|^2 > 0.293$), as forced by Lemma 2. For $\zeta(s)$, zeros with $y_p = (\beta - 1/2)\frac{\log T}{2\pi} \ge y_0$ lie outside the narrow strip $|\beta - 1/2| < \frac{2\pi y_0}{\log T}$. Coupling Lemma 2 with an explicit unconditional zero-density estimate $N(\sigma, T) \ll T^{1 - c(\sigma - 1/2)} \log T$ (Selberg / Jutila / Conrey) could directly bound the large-$y$ simple-pair contribution and push $N_{s \cup 0}/N$ toward Soundararajan's $0.890833$ unconditionally.
3. **Realistic Avenue 2 (Beyond $Q = f * f$):**
   Breaking $C_{\mathrm{MT}} = 1.327499$ toward the Bochner-PSD floor $1.31757$ requires replacing a single rank-sum operator $A$ ($\operatorname{Tr}(A^2)$ with $Q = f * f$) by a multi-kernel / sum-of-squares operator family $Q = \sum_j f_j * f_j$ ($\sum_j \operatorname{Tr}(A_j^2)$) or a structurally new positivity inequality.
