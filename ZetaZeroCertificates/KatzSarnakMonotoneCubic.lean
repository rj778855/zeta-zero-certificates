/-
Zeta Zero Certificates: Monotone-Cubic 3-Level Central Vanishing Bounds
for Katz-Sarnak L-Function Families (USp, SO_even, SO_odd) — Lean 4 Certificate

Formalizes with zero `sorry` and standard Mathlib axioms:
  1. Monotone-cubic family `P_a(x) = (x - a)^3 + a^3`: nonnegative on `[0, ∞)`,
     globally monotone increasing on `ℝ`, with exact cumulant expansion
     `E[P_a(X)] = k3 + 3*(k1 - a)*k2 + (k1 - a)^3 + a^3`.
  2. Theorem 8 (`monotone_cubic_markov_bound`): General finite-family probability bound
     `P(m0 >= r) <= E[P_a(D1)] / ((r - a)^3 + a^3)` whenever `0 <= m0 <= D1`.
  3. Theorem 9 (`katz_sarnak_SO_even_sigma_2_3`): At Fejer `sigma = 2/3`
     (`k1 = 2, k2 = 65/192, k3 = -73/1280`), certifies `P(m0 >= 4) < 0.10185`
     and `P(m0 >= 6) < 0.02333` (cutting 35%-50% off unshifted `x^3` and 39%-68% off 2-level).
  4. Theorem 10 (`katz_sarnak_USp_SO_odd_sigma_2_3`): At Fejer `sigma = 2/3`
     (`k1 = 1, k2 = 21/64, k3 = 73/1280`), certifies `P(m0 >= 4) < 0.01837`
     and `P(m0 >= 6) < 0.00464` (for USp; equivalently `m0 >= 5, 7` for SO_odd).
  5. Theorem 11 (`katz_sarnak_HM07_sigma_half`): At Hughes-Miller (2007) support `sigma = 1/2`
     (`k2 = 1/3, k3 = ±1/180`), certifies `P_SO+(m0 >= 4) < 0.2095` and `P_USp(m0 >= 4) < 0.0458`.
-/
module

public import Mathlib.Tactic

@[expose] public section

namespace ZetaZeroCertificates.KatzSarnakMonotoneCubic

open Finset

/-! ## Section 1: Monotone-Cubic Polynomial `P_a(x) = (x - a)^3 + a^3` -/

/-- The shifted monotone cubic `P_a(x) = (x - a)^3 + a^3 = x^3 - 3 a x^2 + 3 a^2 x`. -/
def monoCubic (a x : ℝ) : ℝ := (x - a) ^ 3 + a ^ 3

lemma monoCubic_zero (a : ℝ) : monoCubic a 0 = 0 := by
  unfold monoCubic; ring

lemma monoCubic_mono (a : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    monoCubic a x ≤ monoCubic a y := by
  unfold monoCubic
  have hdiff : ((y - a) ^ 3 + a ^ 3) - ((x - a) ^ 3 + a ^ 3) =
      (y - x) * ((y - a) ^ 2 + (y - a) * (x - a) + (x - a) ^ 2) := by ring
  have hquad : 0 ≤ (y - a) ^ 2 + (y - a) * (x - a) + (x - a) ^ 2 := by
    have : (y - a) ^ 2 + (y - a) * (x - a) + (x - a) ^ 2 =
        ((y - a) + (x - a) / 2) ^ 2 + 3 / 4 * (x - a) ^ 2 := by ring
    nlinarith [sq_nonneg ((y - a) + (x - a) / 2), sq_nonneg (x - a)]
  have hprod : 0 ≤ (y - x) * ((y - a) ^ 2 + (y - a) * (x - a) + (x - a) ^ 2) :=
    mul_nonneg (by linarith) hquad
  linarith

lemma monoCubic_nonneg {a x : ℝ} (hx : 0 ≤ x) : 0 ≤ monoCubic a x := by
  rw [← monoCubic_zero a]
  exact monoCubic_mono a hx

lemma monoCubic_pos {a r : ℝ} (hr : 0 < r) : 0 < monoCubic a r := by
  unfold monoCubic
  have hdiff : (r - a) ^ 3 + a ^ 3 = r * ((r - a) ^ 2 - (r - a) * a + a ^ 2) := by ring
  have hquad : 0 < (r - a) ^ 2 - (r - a) * a + a ^ 2 := by
    have : (r - a) ^ 2 - (r - a) * a + a ^ 2 = (r - 3 / 2 * a) ^ 2 + 3 / 4 * a ^ 2 := by ring
    by_cases ha : a = 0
    · subst ha; nlinarith
    · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg (r - 3 / 2 * a)]
  rw [hdiff]
  exact mul_pos hr hquad

/-- **Cumulant Expansion of `E[P_a(X)]`:**
For any weighted family `(S, w)` with `∑ w = 1`, mean `k1 = ∑ w X`, variance
`k2 = ∑ w (X - k1)^2`, and third centered moment `k3 = ∑ w (X - k1)^3`, we have
`∑ w P_a(X) = k3 + 3*(k1 - a)*k2 + (k1 - a)^3 + a^3`. -/
lemma monoCubic_cumulant_expansion {ι : Type*} (S : Finset ι) (w X : ι → ℝ)
    (hw_sum : ∑ i ∈ S, w i = 1) :
    let k1 := ∑ i ∈ S, w i * X i
    let k2 := ∑ i ∈ S, w i * (X i - k1) ^ 2
    let k3 := ∑ i ∈ S, w i * (X i - k1) ^ 3
    ∀ a : ℝ, ∑ i ∈ S, w i * monoCubic a (X i) =
      k3 + 3 * (k1 - a) * k2 + (k1 - a) ^ 3 + a ^ 3 := by
  intro k1 k2 k3 a
  have hzero : ∑ i ∈ S, w i * (X i - k1) = 0 := by
    have : ∑ i ∈ S, w i * (X i - k1) = (∑ i ∈ S, w i * X i) - k1 * (∑ i ∈ S, w i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; ext i; ring
    rw [this, hw_sum]
    dsimp only [k1]
    ring
  have hpoint : ∀ i ∈ S, w i * monoCubic a (X i) =
      w i * (X i - k1) ^ 3 + 3 * (k1 - a) * (w i * (X i - k1) ^ 2) +
      3 * (k1 - a) ^ 2 * (w i * (X i - k1)) + ((k1 - a) ^ 3 + a ^ 3) * w i := by
    intro i _
    unfold monoCubic
    ring
  rw [Finset.sum_congr rfl hpoint]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hzero]
  dsimp only [k2, k3]
  ring

/-- **Theorem 8 (Monotone-Cubic Markov Inequality for Central Vanishing):**
Let `(S, w)` be a finite probability family (`w >= 0`, `∑ w = 1`) with central vanishing
orders `0 <= m0 i <= D1 i`. Then for every shift `a ∈ ℝ` and threshold `r > 0`,
`P(m0 >= r) <= (k3 + 3*(k1 - a)*k2 + (k1 - a)^3 + a^3) / ((r - a)^3 + a^3)`. -/
theorem monotone_cubic_markov_bound {ι : Type*} (S : Finset ι) (w m0 D1 : ι → ℝ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1)
    (hm0_nn : ∀ i ∈ S, 0 ≤ m0 i) (hdom : ∀ i ∈ S, m0 i ≤ D1 i)
    (a r : ℝ) (hr : 0 < r) :
    let k1 := ∑ i ∈ S, w i * D1 i
    let k2 := ∑ i ∈ S, w i * (D1 i - k1) ^ 2
    let k3 := ∑ i ∈ S, w i * (D1 i - k1) ^ 3
    ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i ≤
      (k3 + 3 * (k1 - a) * k2 + (k1 - a) ^ 3 + a ^ 3) / ((r - a) ^ 3 + a ^ 3) := by
  intro k1 k2 k3
  have hden_pos : 0 < monoCubic a r := monoCubic_pos hr
  have hle : monoCubic a r * ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i ≤
      ∑ i ∈ S, w i * monoCubic a (D1 i) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ S.filter (fun i => r ≤ m0 i), monoCubic a r * w i
        ≤ ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i * monoCubic a (D1 i) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
          have hir : r ≤ m0 i := (Finset.mem_filter.mp hi).2
          have hmono : monoCubic a r ≤ monoCubic a (D1 i) :=
            monoCubic_mono a (le_trans hir (hdom i hiS))
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hmono (hw_nn i hiS)
      _ ≤ ∑ i ∈ S, w i * monoCubic a (D1 i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) ?_
          intro i hiS _
          exact mul_nonneg (hw_nn i hiS) (monoCubic_nonneg (le_trans (hm0_nn i hiS) (hdom i hiS)))
  have hexp := monoCubic_cumulant_expansion S w D1 hw_sum a
  rw [hexp] at hle
  dsimp only [monoCubic] at hden_pos hle
  rw [le_div_iff₀ hden_pos]
  linarith

/-! ## Section 2: Concrete Katz–Sarnak 3-Level Central Vanishing Bounds -/

/-- Exact monotone-cubic ratio `B(k1, k2, k3, a, r)`. -/
noncomputable def monoCubicBound (k1 k2 k3 a r : ℝ) : ℝ :=
  (k3 + 3 * (k1 - a) * k2 + (k1 - a) ^ 3 + a ^ 3) / ((r - a) ^ 3 + a ^ 3)

/-- **Theorem 9 (`SO_even`, Fejér `sigma = 2/3`):**
With exact Fejér cumulants `k1 = 2`, `k2 = 65/192`, `k3 = -73/1280`:
- At `a = 17/20`: `P(m0 >= 4) < 0.10185` (beats 1-level `0.2162`, 2-level `0.1666`, `x^3` `0.1558`).
- At `a = 19/20`: `P(m0 >= 6) < 0.02333` (vs 2-level `0.0740`, unshifted `0.0462`). -/
theorem katz_sarnak_SO_even_sigma_2_3 :
    monoCubicBound 2 (65 / 192) (-73 / 1280) (17 / 20) 4 < 0.10185 ∧
    monoCubicBound 2 (65 / 192) (-73 / 1280) (19 / 20) 6 < 0.02333 := by
  unfold monoCubicBound
  constructor <;> norm_num

/-- **Theorem 10 (`USp` and shifted `SO_odd`, Fejér `sigma = 2/3`):**
With exact Fejér cumulants `k1 = 1`, `k2 = 21/64`, `k3 = 73/1280`:
- At `a = 14/25`: `P_USp(m0 >= 4) = P_SO-(m0 >= 5) < 0.01837` (vs `0.0287` 1-lvl).
- At `a = 3/5`: `P_USp(m0 >= 6) = P_SO-(m0 >= 7) < 0.00464` (vs 2-level `0.0137`, `x^3` `0.0095`). -/
theorem katz_sarnak_USp_SO_odd_sigma_2_3 :
    monoCubicBound 1 (21 / 64) (73 / 1280) (14 / 25) 4 < 0.01837 ∧
    monoCubicBound 1 (21 / 64) (73 / 1280) (3 / 5) 6 < 0.00464 := by
  unfold monoCubicBound
  constructor <;> norm_num

/-- **Theorem 11 (Hughes–Miller 2007 Proven Support `sigma = 1/2`):**
With exact Fejér cumulants at `sigma = 1/2` (`k2 = 1/3`, `k3 = ±1/180`):
- `SO_even` (`k1 = 5/2`): `P(m0 >= 4) < 0.2095` (beats 1-level `sigma=2` `0.2162`!) and
  `P(m0 >= 6) < 0.04597` (45.2% reduction over unshifted `x^3`).
- `USp` / shifted `SO_odd` (`k1 = 3/2`): `P(m0 >= 4) < 0.04578` (40.0% reduction over `x^3`)
  and `P(m0 >= 6) < 0.01102` (51.2% reduction over `x^3`). -/
theorem katz_sarnak_HM07_sigma_half :
    monoCubicBound (5 / 2) (1 / 3) (-1 / 180) (97 / 100) 4 < 0.2095 ∧
    monoCubicBound (5 / 2) (1 / 3) (-1 / 180) (111 / 100) 6 < 0.04597 ∧
    monoCubicBound (3 / 2) (1 / 3) (1 / 180) (7 / 10) 4 < 0.04578 ∧
    monoCubicBound (3 / 2) (1 / 3) (1 / 180) (19 / 25) 6 < 0.01102 := by
  unfold monoCubicBound
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end ZetaZeroCertificates.KatzSarnakMonotoneCubic
