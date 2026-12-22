/-
Obstruction & Narrow-Strip Certificates (Lean 4)
Formalizes:
  1. Theorem 1: Exact 3-periodic harmonic-annihilation obstruction
     c_opt(f) <= (50 * ||f||_2^2 - 15) / 12, refuting 3X + S2 >= 4N for MT.
  2. Theorem 2: Period-L harmonic-annihilation formula, AM-GM asymptotic floor
     c_lim(Q0) = 2*Q0 - 1/2 + sqrt(2*Q0*(2*Q0 - 1)), and L=7 sharpness bound
     (144 * ||f||_2^2 - 42) / 35 (with residual perturbation bound).
  3. Lemma 2: Narrow-strip threshold: mean ||h_p||^2 <= 1 - 1/sqrt(2)
     implies 3X + S2 >= 4N unconditionally.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ZetaZeroCertificates.ObstructionCertificates

open Finset Real

/-! ## Section 1: Theorem 1 — Exact 3-Periodic Harmonic-Annihilation Obstruction -/

/-- The limiting unit-cell exponential sum `Φ_cell,0(t) = 2 cosh(2π y t) + 8 cos(2π a t)`
for the 3-periodic configuration with 1 simple off-line pair `(0 ± i y)` and
2 double off-line pairs `(± a ± i 0⁺)`. -/
noncomputable def phiCell3 (y a t : ℝ) : ℝ :=
  2 * Real.cosh (2 * Real.pi * y * t) + 8 * Real.cos (2 * Real.pi * a * t)

/-- The Dirichlet–Fejér asymptotic spectral sum per period:
`S_lim = (1/3) ∑_{m=-2}^{2} Q(m/3) Φ(m/3)^2`. -/
noncomputable def dirichletLimit3 (Q : ℝ → ℝ) (y a : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ∑ m ∈ Finset.Icc (-2 : ℤ) 2, Q ((m : ℝ) / 3) * (phiCell3 y a ((m : ℝ) / 3)) ^ 2

/-- The effective constant `c_eff` for the 3-periodic cell (`N = 10`, `X = 2`, `N - X = 8`). -/
noncomputable def cEff3 (S_lim : ℝ) : ℝ :=
  (S_lim - 10) / 8

/-- Explicit height `y = (3 / (2π)) * log(1 + √2)` satisfying `cosh(2π y / 3) = √2`. -/
noncomputable def yCell3 : ℝ :=
  (3 / (2 * Real.pi)) * Real.log (1 + Real.sqrt 2)

/-- Explicit shift `a = (3 / (2π)) * arccos(-√2 / 4)` satisfying `cos(2π a / 3) = -√2 / 4`. -/
noncomputable def aCell3 : ℝ :=
  (3 / (2 * Real.pi)) * Real.arccos (-Real.sqrt 2 / 4)

lemma cosh_yCell3 : Real.cosh (2 * Real.pi * yCell3 / 3) = Real.sqrt 2 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : 2 * Real.pi * yCell3 / 3 = Real.log (1 + Real.sqrt 2) := by
    unfold yCell3
    field_simp [hpi]
  rw [harg, Real.cosh_eq]
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    field_simp [hpos.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

lemma cos_aCell3 : Real.cos (2 * Real.pi * aCell3 / 3) = -Real.sqrt 2 / 4 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : 2 * Real.pi * aCell3 / 3 = Real.arccos (-Real.sqrt 2 / 4) := by
    unfold aCell3
    field_simp [hpi]
  rw [harg, Real.cos_arccos]
  · have hsq : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  · have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith

lemma phiCell3_zero : phiCell3 yCell3 aCell3 0 = 10 := by
  unfold phiCell3
  simp
  norm_num

lemma phiCell3_one_third : phiCell3 yCell3 aCell3 (1 / 3) = 0 := by
  unfold phiCell3
  have h1 : 2 * Real.pi * yCell3 * (1 / 3) = 2 * Real.pi * yCell3 / 3 := by ring
  have h2 : 2 * Real.pi * aCell3 * (1 / 3) = 2 * Real.pi * aCell3 / 3 := by ring
  rw [h1, h2, cosh_yCell3, cos_aCell3]
  ring

lemma phiCell3_neg_one_third : phiCell3 yCell3 aCell3 (-1 / 3) = 0 := by
  unfold phiCell3
  have h1 : 2 * Real.pi * yCell3 * (-1 / 3) = -(2 * Real.pi * yCell3 / 3) := by ring
  have h2 : 2 * Real.pi * aCell3 * (-1 / 3) = -(2 * Real.pi * aCell3 / 3) := by ring
  rw [h1, h2, Real.cosh_neg, Real.cos_neg, cosh_yCell3, cos_aCell3]
  ring

lemma phiCell3_two_thirds : phiCell3 yCell3 aCell3 (2 / 3) = 0 := by
  unfold phiCell3
  have h1 : 2 * Real.pi * yCell3 * (2 / 3) = 2 * (2 * Real.pi * yCell3 / 3) := by ring
  have h2 : 2 * Real.pi * aCell3 * (2 / 3) = 2 * (2 * Real.pi * aCell3 / 3) := by ring
  have hsh := Real.cosh_sq_sub_sinh_sq (2 * Real.pi * yCell3 / 3)
  rw [h1, h2, Real.cosh_two_mul, Real.cos_two_mul, cosh_yCell3, cos_aCell3]
  rw [cosh_yCell3] at hsh
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma phiCell3_neg_two_thirds : phiCell3 yCell3 aCell3 (-2 / 3) = 0 := by
  unfold phiCell3
  have h1 : 2 * Real.pi * yCell3 * (-2 / 3) = -(2 * (2 * Real.pi * yCell3 / 3)) := by ring
  have h2 : 2 * Real.pi * aCell3 * (-2 / 3) = -(2 * (2 * Real.pi * aCell3 / 3)) := by ring
  have hsh := Real.cosh_sq_sub_sinh_sq (2 * Real.pi * yCell3 / 3)
  rw [h1, h2, Real.cosh_neg, Real.cos_neg, Real.cosh_two_mul, Real.cos_two_mul,
    cosh_yCell3, cos_aCell3]
  rw [cosh_yCell3] at hsh
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- **Theorem 1 (Spectral Collapse):** All four nonzero harmonics `m = ±1, ±2` vanish
identically, so the Dirichlet–Fejér limit equals `(100 / 3) * Q(0)`. -/
theorem dirichletLimit3_eq (Q : ℝ → ℝ) :
    dirichletLimit3 Q yCell3 aCell3 = (100 / 3 : ℝ) * Q 0 := by
  unfold dirichletLimit3
  have hset : (Finset.Icc (-2 : ℤ) 2) = {-2, -1, 0, 1, 2} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceNeg, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
    show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide,
    show (-2 : ℤ) ≠ 2 by decide, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide,
    show (-1 : ℤ) ≠ 2 by decide, show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide,
    show (1 : ℤ) ≠ 2 by decide, or_self, not_false_eq_true]
  have h0 : (0 : ℝ) / 3 = 0 := by ring
  rw [h0, phiCell3_neg_two_thirds, phiCell3_neg_one_third, phiCell3_zero,
    phiCell3_one_third, phiCell3_two_thirds]
  ring

/-- **Theorem 1 (Exact 3-Periodic Obstruction):** For any kernel with `Q(0) = ||f||_2^2`,
the 3-periodic cell achieves `c_eff = (50 * Q(0) - 15) / 12`. -/
theorem theorem1_obstruction_formula (Q : ℝ → ℝ) :
    cEff3 (dirichletLimit3 Q yCell3 aCell3) = (50 * Q 0 - 15) / 12 := by
  rw [cEff3, dirichletLimit3_eq]
  ring

/-- **Corollary (Fejér):** For `Q(0) = 1`, the 3-periodic cell gives `c_eff = 35 / 12`. -/
theorem theorem1_fejer_bound (Q : ℝ → ℝ) (hQ0 : Q 0 = 1) :
    cEff3 (dirichletLimit3 Q yCell3 aCell3) = 35 / 12 := by
  rw [theorem1_obstruction_formula, hQ0]
  norm_num

/-- **Corollary (Refutation of `3X + S2 >= 4N`):** Whenever `Q(0) < 51 / 50`,
the 3-periodic cell achieves `c_eff < 3`. -/
theorem theorem1_refutes_c3 (Q : ℝ → ℝ) (hQ0 : Q 0 < 51 / 50) :
    cEff3 (dirichletLimit3 Q yCell3 aCell3) < 3 := by
  rw [theorem1_obstruction_formula]
  linarith

/-- The Montgomery–Taylor kernel norm squared `Q_0(0) = ||f_0||_2^2`. -/
noncomputable def mtNormSq : ℝ :=
  (1 + Real.sin (Real.sqrt 2) / Real.sqrt 2) / (4 * (Real.sin (1 / Real.sqrt 2)) ^ 2)

/-- Analytic bound: `||f_0||_2^2 < 51 / 50`, proving that Montgomery–Taylor is strictly below
the 3-periodic obstruction threshold and therefore violates `3X + S2 >= 4N`. -/
theorem mtNormSq_lt_threshold : mtNormSq < 51 / 50 := by
  unfold mtNormSq
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
    nlinarith [hs2_sq, Real.sqrt_nonneg 2]
  have hx_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hx_le : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one hs2_pos]
    linarith
  have hsin_lb : 1 / Real.sqrt 2 - (1 / Real.sqrt 2) ^ 3 / 6 < Real.sin (1 / Real.sqrt 2) :=
    Real.sin_gt_sub_cube hx_pos
  have hsin_lb_simpl : 11 / (12 * Real.sqrt 2) < Real.sin (1 / Real.sqrt 2) := by
    have hcube : (1 / Real.sqrt 2) ^ 3 = 1 / (2 * Real.sqrt 2) := by
      have : (1 / Real.sqrt 2) ^ 3 = 1 / ((Real.sqrt 2) ^ 2 * Real.sqrt 2) := by ring
      rw [this, hs2_sq]
    have h11 : 1 / Real.sqrt 2 - (1 / Real.sqrt 2) ^ 3 / 6 = 11 / (12 * Real.sqrt 2) := by
      rw [hcube]
      ring
    linarith
  have hsin_pos : 0 < Real.sin (1 / Real.sqrt 2) := by
    have : 0 < 11 / (12 * Real.sqrt 2) := by positivity
    linarith
  have hden_lb : (121 / 72 : ℝ) < 4 * (Real.sin (1 / Real.sqrt 2)) ^ 2 := by
    have hsq_lb : (11 / (12 * Real.sqrt 2)) ^ 2 < (Real.sin (1 / Real.sqrt 2)) ^ 2 :=
      pow_lt_pow_left₀ hsin_lb_simpl (by positivity) (by norm_num)
    have hval : 4 * (11 / (12 * Real.sqrt 2)) ^ 2 = 121 / 72 := by
      field_simp [hs2_pos.ne']
      nlinarith [hs2_sq]
    linarith
  have hnum_ub : 1 + Real.sin (Real.sqrt 2) / Real.sqrt 2 ≤ 1 + 1 / Real.sqrt 2 := by
    have h1 : Real.sin (Real.sqrt 2) ≤ 1 := Real.sin_le_one (Real.sqrt 2)
    have h2 : Real.sin (Real.sqrt 2) / Real.sqrt 2 ≤ 1 / Real.sqrt 2 :=
      div_le_div_of_nonneg_right h1 hs2_pos.le
    linarith
  have hinv_ub : 1 / Real.sqrt 2 < 0.7072 := by
    rw [div_lt_iff₀ hs2_pos]
    linarith
  have hden_pos : 0 < 4 * (Real.sin (1 / Real.sqrt 2)) ^ 2 := by positivity
  rw [div_lt_iff₀ hden_pos]
  nlinarith

/-- **Corollary (Montgomery–Taylor Refutation):** `c_eff_3(Q_MT) < 3`. -/
theorem theorem1_mt_refutes_c3 (Q : ℝ → ℝ) (hQ0 : Q 0 = mtNormSq) :
    cEff3 (dirichletLimit3 Q yCell3 aCell3) < 3 :=
  theorem1_refutes_c3 Q (hQ0.symm ▸ mtNormSq_lt_threshold)

/-! ## Section 2: Theorem 2 — Period-`L` Sharpness Formula and `L = 7` Bound -/

/-- Effective constant for a period-`L = p + q` harmonic-annihilating cell with `p` simple
off-line pairs and `q` double off-line pairs (`N = 4q + 2p`, `X = 2p`). -/
noncomputable def cInfty (Q0 p q : ℝ) : ℝ :=
  ((4 * q + 2 * p) ^ 2 / (p + q) * Q0 - (4 * q + 2 * p)) / (4 * q)

/-- The exact AM–GM asymptotic ceiling `c_lim(Q0) = 2 Q0 - 1/2 + √(2 Q0 (2 Q0 - 1))`. -/
noncomputable def cLim (Q0 : ℝ) : ℝ :=
  2 * Q0 - 1 / 2 + Real.sqrt (2 * Q0 * (2 * Q0 - 1))

/-- **Theorem 2 (AM–GM Lower Bound):** For every `Q0 > 1/2` and `p, q > 0`,
`cInfty Q0 p q >= cLim Q0`. -/
theorem cInfty_ge_cLim {Q0 p q : ℝ} (hQ : 1 / 2 < Q0) (hp : 0 < p) (hq : 0 < q) :
    cLim Q0 ≤ cInfty Q0 p q := by
  unfold cLim cInfty
  have hpq : 0 < p + q := by linarith
  have hQ0_pos : 0 < Q0 := by linarith
  have hQ_sub : 0 < Q0 - 1 / 2 := by linarith
  set u := (p + q) / q with hu_def
  have hu_pos : 0 < u := by positivity
  have hrew : ((4 * q + 2 * p) ^ 2 / (p + q) * Q0 - (4 * q + 2 * p)) / (4 * q) =
      (Q0 - 1 / 2) * u + Q0 / u + (2 * Q0 - 1 / 2) := by
    rw [hu_def]
    field_simp [hq.ne', hpq.ne']
    ring
  rw [hrew]
  have hamgm : Real.sqrt (2 * Q0 * (2 * Q0 - 1)) ≤ (Q0 - 1 / 2) * u + Q0 / u := by
    have hprod : 2 * Q0 * (2 * Q0 - 1) = 4 * ((Q0 - 1 / 2) * u) * (Q0 / u) := by
      field_simp [hu_pos.ne']
      ring
    have hsq_nonneg : 0 ≤ ((Q0 - 1 / 2) * u - Q0 / u) ^ 2 := sq_nonneg _
    have hsum_nn : 0 ≤ (Q0 - 1 / 2) * u + Q0 / u := by positivity
    rw [← Real.sqrt_sq hsum_nn]
    apply Real.sqrt_le_sqrt
    nlinarith [hprod, hsq_nonneg]
  linarith

/-- **Theorem 2 (`L = 7`, `p = 2, q = 5` Exact Formula):**
`cInfty Q0 2 5 = (144 * Q0 - 42) / 35`. -/
theorem theorem2_L7_formula (Q0 : ℝ) :
    cInfty Q0 2 5 = (144 * Q0 - 42) / 35 := by
  unfold cInfty
  ring

/-- **Theorem 2 (`L = 7` Fejér Sharpness):** For Fejér (`Q0 = 1`),
`cInfty 1 2 5 = 102 / 35` and lies within `10⁻⁴` of Lamzouri's `3/2 + √2`. -/
theorem theorem2_L7_fejer_sharp :
    cInfty 1 2 5 = 102 / 35 ∧ cInfty 1 2 5 - cLim 1 < 1 / 10000 := by
  constructor
  · rw [theorem2_L7_formula]; norm_num
  · rw [theorem2_L7_formula]
    unfold cLim
    have hs2 : (1.4142 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have h2 : Real.sqrt (2 * (1 : ℝ) * (2 * 1 - 1)) = Real.sqrt 2 := by norm_num
    rw [h2]
    linarith

/-- **Theorem 2 (`L = 7` Perturbed Spectral Bound):** If an even cell with `Φ(0) = 24`
satisfies `|Φ(m/7)| <= δ` for `m = 1, ..., 6` and `0 <= Q(m/7) <= Q(0)`, then the
Dirichlet–Fejér limit satisfies `c_eff <= (144 * Q(0) - 42) / 35 + (3 / 35) * Q(0) * δ^2`. -/
theorem theorem2_L7_perturbed_bound
    (Q Phi : ℝ → ℝ) (δ : ℝ)
    (hPhi0 : Phi 0 = 24)
    (hQ_le : ∀ m ∈ Finset.Icc (1 : ℤ) 6, Q ((m : ℝ) / 7) ≤ Q 0)
    (hQ_nn : ∀ m ∈ Finset.Icc (1 : ℤ) 6, 0 ≤ Q ((m : ℝ) / 7))
    (hQ_even : ∀ m ∈ Finset.Icc (1 : ℤ) 6, Q (-(m : ℝ) / 7) = Q ((m : ℝ) / 7))
    (hPhi_even : ∀ m ∈ Finset.Icc (1 : ℤ) 6, Phi (-(m : ℝ) / 7) = Phi ((m : ℝ) / 7))
    (hδ : ∀ m ∈ Finset.Icc (1 : ℤ) 6, |Phi ((m : ℝ) / 7)| ≤ δ) :
    let S_lim := (1 / 7 : ℝ) * ∑ m ∈ Finset.Icc (-6 : ℤ) 6,
      Q ((m : ℝ) / 7) * (Phi ((m : ℝ) / 7)) ^ 2
    (S_lim - 24) / 20 ≤ (144 * Q 0 - 42) / 35 + (3 / 35 : ℝ) * Q 0 * δ ^ 2 := by
  intro S_lim
  have hQ0_nn : 0 ≤ Q 0 := le_trans (hQ_nn 1 (by decide)) (hQ_le 1 (by decide))
  have hterm : ∀ m ∈ Finset.Icc (1 : ℤ) 6,
      Q ((m : ℝ) / 7) * (Phi ((m : ℝ) / 7)) ^ 2 ≤ Q 0 * δ ^ 2 := by
    intro m hm
    have h1 : (Phi ((m : ℝ) / 7)) ^ 2 ≤ δ ^ 2 := by
      have habs := hδ m hm
      rw [← sq_abs (Phi ((m : ℝ) / 7))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul (hQ_le m hm) h1 (sq_nonneg _) hQ0_nn
  have hsum_pos : ∑ m ∈ Finset.Icc (1 : ℤ) 6, Q ((m : ℝ) / 7) * (Phi ((m : ℝ) / 7)) ^ 2
      ≤ 6 * (Q 0 * δ ^ 2) := by
    have hcard : (Finset.Icc (1 : ℤ) 6).card = 6 := by decide
    calc ∑ m ∈ Finset.Icc (1 : ℤ) 6, Q ((m : ℝ) / 7) * (Phi ((m : ℝ) / 7)) ^ 2
        ≤ ∑ _m ∈ Finset.Icc (1 : ℤ) 6, (Q 0 * δ ^ 2) := Finset.sum_le_sum hterm
      _ = 6 * (Q 0 * δ ^ 2) := by simp [hcard]
  have hsplit : ∑ m ∈ Finset.Icc (-6 : ℤ) 6, Q ((m : ℝ) / 7) * (Phi ((m : ℝ) / 7)) ^ 2 =
      Q 0 * (Phi 0) ^ 2 +
      2 * ∑ m ∈ Finset.Icc (1 : ℤ) 6, Q ((m : ℝ) / 7) * (Phi ((m : ℝ) / 7)) ^ 2 := by
    have h1 : (Finset.Icc (-6 : ℤ) 6) =
        {-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} := by decide
    have h2 : (Finset.Icc (1 : ℤ) 6) = {1, 2, 3, 4, 5, 6} := by decide
    rw [h1, h2]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Int.reduceNeg, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
      zero_div, or_self, not_false_eq_true,
      show (-6 : ℤ) ≠ -5 by decide, show (-6 : ℤ) ≠ -4 by decide, show (-6 : ℤ) ≠ -3 by decide,
      show (-6 : ℤ) ≠ -2 by decide, show (-6 : ℤ) ≠ -1 by decide, show (-6 : ℤ) ≠ 0 by decide,
      show (-6 : ℤ) ≠ 1 by decide, show (-6 : ℤ) ≠ 2 by decide, show (-6 : ℤ) ≠ 3 by decide,
      show (-6 : ℤ) ≠ 4 by decide, show (-6 : ℤ) ≠ 5 by decide, show (-6 : ℤ) ≠ 6 by decide,
      show (-5 : ℤ) ≠ -4 by decide, show (-5 : ℤ) ≠ -3 by decide, show (-5 : ℤ) ≠ -2 by decide,
      show (-5 : ℤ) ≠ -1 by decide, show (-5 : ℤ) ≠ 0 by decide, show (-5 : ℤ) ≠ 1 by decide,
      show (-5 : ℤ) ≠ 2 by decide, show (-5 : ℤ) ≠ 3 by decide, show (-5 : ℤ) ≠ 4 by decide,
      show (-5 : ℤ) ≠ 5 by decide, show (-5 : ℤ) ≠ 6 by decide,
      show (-4 : ℤ) ≠ -3 by decide, show (-4 : ℤ) ≠ -2 by decide, show (-4 : ℤ) ≠ -1 by decide,
      show (-4 : ℤ) ≠ 0 by decide, show (-4 : ℤ) ≠ 1 by decide, show (-4 : ℤ) ≠ 2 by decide,
      show (-4 : ℤ) ≠ 3 by decide, show (-4 : ℤ) ≠ 4 by decide, show (-4 : ℤ) ≠ 5 by decide,
      show (-4 : ℤ) ≠ 6 by decide,
      show (-3 : ℤ) ≠ -2 by decide, show (-3 : ℤ) ≠ -1 by decide, show (-3 : ℤ) ≠ 0 by decide,
      show (-3 : ℤ) ≠ 1 by decide, show (-3 : ℤ) ≠ 2 by decide, show (-3 : ℤ) ≠ 3 by decide,
      show (-3 : ℤ) ≠ 4 by decide, show (-3 : ℤ) ≠ 5 by decide, show (-3 : ℤ) ≠ 6 by decide,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide,
      show (-2 : ℤ) ≠ 2 by decide, show (-2 : ℤ) ≠ 3 by decide, show (-2 : ℤ) ≠ 4 by decide,
      show (-2 : ℤ) ≠ 5 by decide, show (-2 : ℤ) ≠ 6 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 3 by decide, show (-1 : ℤ) ≠ 4 by decide, show (-1 : ℤ) ≠ 5 by decide,
      show (-1 : ℤ) ≠ 6 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (0 : ℤ) ≠ 3 by decide,
      show (0 : ℤ) ≠ 4 by decide, show (0 : ℤ) ≠ 5 by decide, show (0 : ℤ) ≠ 6 by decide,
      show (1 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 3 by decide, show (1 : ℤ) ≠ 4 by decide,
      show (1 : ℤ) ≠ 5 by decide, show (1 : ℤ) ≠ 6 by decide,
      show (2 : ℤ) ≠ 3 by decide, show (2 : ℤ) ≠ 4 by decide, show (2 : ℤ) ≠ 5 by decide,
      show (2 : ℤ) ≠ 6 by decide,
      show (3 : ℤ) ≠ 4 by decide, show (3 : ℤ) ≠ 5 by decide, show (3 : ℤ) ≠ 6 by decide,
      show (4 : ℤ) ≠ 5 by decide, show (4 : ℤ) ≠ 6 by decide,
      show (5 : ℤ) ≠ 6 by decide]
    have e1 := hQ_even 1 (by decide); have p1 := hPhi_even 1 (by decide)
    have e2 := hQ_even 2 (by decide); have p2 := hPhi_even 2 (by decide)
    have e3 := hQ_even 3 (by decide); have p3 := hPhi_even 3 (by decide)
    have e4 := hQ_even 4 (by decide); have p4 := hPhi_even 4 (by decide)
    have e5 := hQ_even 5 (by decide); have p5 := hPhi_even 5 (by decide)
    have e6 := hQ_even 6 (by decide); have p6 := hPhi_even 6 (by decide)
    simp only [Int.cast_one, Int.cast_ofNat] at e1 p1 e2 p2 e3 p3 e4 p4 e5 p5 e6 p6
    rw [e1, p1, e2, p2, e3, p3, e4, p4, e5, p5, e6, p6]
    ring
  have hS_le : S_lim ≤ (576 / 7 : ℝ) * Q 0 + (12 / 7 : ℝ) * Q 0 * δ ^ 2 := by
    dsimp only [S_lim]
    rw [hsplit, hPhi0]
    linarith
  linarith

/-! ## Section 3: Lemma 2 — Narrow-Strip Threshold on Simple Off-Line Pairs -/

/-- **Core Quadratic Variational Inequality (Lemma 2):**
If `q > 0`, `p > 0`, `0 <= θ <= 2 - √2`, and `S₁ <= (2 + θ) * p`, then
`(4q + 2p - S₁)^2 / q + S₁^2 / p >= 16q + 2p`. -/
theorem narrow_strip_quadratic {q p θ S₁ : ℝ}
    (hq : 0 < q) (hp : 0 < p) (hθ_ub : θ ≤ 2 - Real.sqrt 2)
    (hS₁ : S₁ ≤ (2 + θ) * p) :
    16 * q + 2 * p ≤ (4 * q + 2 * p - S₁) ^ 2 / q + S₁ ^ 2 / p := by
  have hpq : 0 < p + q := by linarith
  have hpoly : 0 ≤ 2 - 4 * θ + θ ^ 2 := by
    have h2 : Real.sqrt 2 ≤ 2 - θ := by linarith
    have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : (Real.sqrt 2) ^ 2 ≤ (2 - θ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg 2) h2 2
    nlinarith
  have hθ_lt_one : θ < 1 := by
    have hs2 : (1.4142 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  by_cases hcase : (2 + θ) * p ≤ p * (4 * q + 2 * p) / (p + q)
  · have hmono : (4 * q + 2 * p - (2 + θ) * p) ^ 2 / q + ((2 + θ) * p) ^ 2 / p ≤
        (4 * q + 2 * p - S₁) ^ 2 / q + S₁ ^ 2 / p := by
      have hdiff : ((4 * q + 2 * p - S₁) ^ 2 / q + S₁ ^ 2 / p) -
          ((4 * q + 2 * p - (2 + θ) * p) ^ 2 / q + ((2 + θ) * p) ^ 2 / p) =
          ((2 + θ) * p - S₁) *
            ((p + q) * ((2 + θ) * p + S₁) - 2 * p * (4 * q + 2 * p)) / (- (p * q)) := by
        field_simp [hp.ne', hq.ne']
        ring
      have hd1 : 0 ≤ (2 + θ) * p - S₁ := by linarith
      have hd2 : (p + q) * ((2 + θ) * p) ≤ p * (4 * q + 2 * p) := by
        rwa [le_div_iff₀ hpq, mul_comm] at hcase
      have hd3 : (p + q) * S₁ ≤ p * (4 * q + 2 * p) := by
        calc (p + q) * S₁ ≤ (p + q) * ((2 + θ) * p) := mul_le_mul_of_nonneg_left hS₁ hpq.le
          _ ≤ p * (4 * q + 2 * p) := hd2
      have hnum : (p + q) * ((2 + θ) * p + S₁) - 2 * p * (4 * q + 2 * p) ≤ 0 := by linarith
      have hprod_le : ((2 + θ) * p - S₁) *
          ((p + q) * ((2 + θ) * p + S₁) - 2 * p * (4 * q + 2 * p)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd1 hnum
      have hneg_den : -(p * q) < 0 := by nlinarith
      have hquot : 0 ≤ ((2 + θ) * p - S₁) *
          ((p + q) * ((2 + θ) * p + S₁) - 2 * p * (4 * q + 2 * p)) / (-(p * q)) :=
        div_nonneg_of_nonpos hprod_le hneg_den.le
      linarith
    have hat : 16 * q + 2 * p ≤
        (4 * q + 2 * p - (2 + θ) * p) ^ 2 / q + ((2 + θ) * p) ^ 2 / p := by
      have hid : (4 * q + 2 * p - (2 + θ) * p) ^ 2 / q + ((2 + θ) * p) ^ 2 / p -
          (16 * q + 2 * p) = p * (2 - 4 * θ + θ ^ 2) + θ ^ 2 * p ^ 2 / q := by
        field_simp [hp.ne', hq.ne']
        ring
      have h1 : 0 ≤ p * (2 - 4 * θ + θ ^ 2) := mul_nonneg hp.le hpoly
      have h2 : 0 ≤ θ ^ 2 * p ^ 2 / q := by positivity
      linarith
    linarith
  · push Not at hcase
    have hqp : q < p := by
      have h1 : p * (4 * q + 2 * p) < (2 + θ) * p * (p + q) := by
        rwa [div_lt_iff₀ hpq] at hcase
      have h2 : 4 * q + 2 * p < (2 + θ) * (p + q) := by nlinarith
      nlinarith
    have hcs : (4 * q + 2 * p) ^ 2 / (p + q) ≤ (4 * q + 2 * p - S₁) ^ 2 / q + S₁ ^ 2 / p := by
      have hid : ((4 * q + 2 * p - S₁) ^ 2 / q + S₁ ^ 2 / p) -
          (4 * q + 2 * p) ^ 2 / (p + q) =
          (p * (4 * q + 2 * p) - (p + q) * S₁) ^ 2 / (p * q * (p + q)) := by
        field_simp [hp.ne', hq.ne', hpq.ne']
        ring
      have hnn : 0 ≤ (p * (4 * q + 2 * p) - (p + q) * S₁) ^ 2 / (p * q * (p + q)) := by positivity
      linarith
    have hgap : 16 * q + 2 * p ≤ (4 * q + 2 * p) ^ 2 / (p + q) := by
      rw [le_div_iff₀ hpq]
      nlinarith
    linarith

/-- **Lemma 2 (Narrow-Strip Threshold):**
Let `Z₁` be a nonempty finite set of simple off-line pairs (`p = |Z₁|`), `q > 0` the number of
multiplicity-`>= 2` off-line pairs, `N = 4q + 2p`, `X = 2p`, and `h : Z₁ → ℝ` the squared
off-line energies `||h_i||^2 >= 0`. If the mean off-line energy satisfies
`(1 / p) ∑_{i ∈ Z₁} h_i <= 1 - 1 / √2`, then for any trace decomposition `(t_q, t_1)`
satisfying `t_q + t_1 >= N`, `t_1 <= 2p + 2 ∑_{i ∈ Z₁} h_i`, and `S₂ >= t_q^2 / q + t_1^2 / p`,
we have `3 * X + S₂ >= 4 * N`. -/
theorem lemma2_narrow_strip_implies_c3
    {ι : Type*} (Z₁ : Finset ι) (hZ₁ : Z₁.Nonempty)
    (q : ℝ) (hq : 0 < q)
    (h : ι → ℝ) (hh_nn : ∀ i ∈ Z₁, 0 ≤ h i)
    (hmean : (∑ i ∈ Z₁, h i) / (Z₁.card : ℝ) ≤ 1 - 1 / Real.sqrt 2)
    (t_q t_1 S₂ : ℝ)
    (htrace : 4 * q + 2 * (Z₁.card : ℝ) ≤ t_q + t_1)
    (ht1_ub : t_1 ≤ 2 * (Z₁.card : ℝ) + 2 * ∑ i ∈ Z₁, h i)
    (hS₂ : t_q ^ 2 / q + t_1 ^ 2 / (Z₁.card : ℝ) ≤ S₂) :
    4 * (4 * q + 2 * (Z₁.card : ℝ)) ≤ 3 * (2 * (Z₁.card : ℝ)) + S₂ := by
  set p : ℝ := (Z₁.card : ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr hZ₁.card_pos
  set θ : ℝ := 2 * (∑ i ∈ Z₁, h i) / p
  have hsum_nn : 0 ≤ ∑ i ∈ Z₁, h i := Finset.sum_nonneg hh_nn
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_ub : θ ≤ 2 - Real.sqrt 2 := by
    have hs2_pos : 0 < Real.sqrt 2 := by positivity
    have h2 : 2 * (1 - 1 / Real.sqrt 2) = 2 - Real.sqrt 2 := by
      field_simp [hs2_pos.ne']
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : 2 * ((∑ i ∈ Z₁, h i) / p) ≤ 2 * (1 - 1 / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hmean (by norm_num)
    have hθ_eq : θ = 2 * ((∑ i ∈ Z₁, h i) / p) := by ring
    linarith
  have ht1_theta : t_1 ≤ (2 + θ) * p := by
    have h1 : θ * p = 2 * ∑ i ∈ Z₁, h i := by
      dsimp only [θ]
      field_simp [hp.ne']
    linarith
  have htarget : 16 * q + 2 * p ≤ t_q ^ 2 / q + t_1 ^ 2 / p := by
    by_cases hrem : 0 ≤ 4 * q + 2 * p - t_1
    · have htq_ge : 4 * q + 2 * p - t_1 ≤ t_q := by linarith
      have htq_sq : (4 * q + 2 * p - t_1) ^ 2 ≤ t_q ^ 2 :=
        pow_le_pow_left₀ hrem htq_ge 2
      have hdiv_le : (4 * q + 2 * p - t_1) ^ 2 / q ≤ t_q ^ 2 / q :=
        div_le_div_of_nonneg_right htq_sq hq.le
      have hquad := narrow_strip_quadratic hq hp hθ_ub ht1_theta
      linarith
    · push Not at hrem
      have ht1_gt : 4 * q + 2 * p < t_1 := by linarith
      have htq_nn : 0 ≤ t_q ^ 2 / q := by positivity
      have hsq : (4 * q + 2 * p) ^ 2 ≤ t_1 ^ 2 :=
        pow_le_pow_left₀ (by linarith) ht1_gt.le 2
      have hdiv : (4 * q + 2 * p) ^ 2 / p ≤ t_1 ^ 2 / p :=
        div_le_div_of_nonneg_right hsq hp.le
      have hbig : 16 * q + 2 * p ≤ (4 * q + 2 * p) ^ 2 / p := by
        rw [le_div_iff₀ hp]
        nlinarith
      linarith
  linarith

/-! ## Section 4: Theorem 3 — Unconditional Quantitative Off-Line Energy Inequality -/

/-- **Core Quadratic Energy Bound (Theorem 3):**
For all `q > 0`, `p > 0`, `E >= 0`, and `S₁ <= 2p + 2E` (with NO threshold assumption on `E`),
`(4q + 2p - S₁)^2 / q + S₁^2 / p + 4 * (2 - √2) * E >= 16q + 2p`. -/
theorem quantitative_energy_quadratic {q p E S₁ : ℝ}
    (hq : 0 < q) (hp : 0 < p) (hE : 0 ≤ E) (hS₁ : S₁ ≤ 2 * p + 2 * E) :
    16 * q + 2 * p ≤ (4 * q + 2 * p - S₁) ^ 2 / q + S₁ ^ 2 / p + 4 * (2 - Real.sqrt 2) * E := by
  have hpq : 0 < p + q := by linarith
  by_cases hcase : 2 * p + 2 * E ≤ p * (4 * q + 2 * p) / (p + q)
  · have hmono : (4 * q + 2 * p - (2 * p + 2 * E)) ^ 2 / q + (2 * p + 2 * E) ^ 2 / p ≤
        (4 * q + 2 * p - S₁) ^ 2 / q + S₁ ^ 2 / p := by
      have hdiff : ((4 * q + 2 * p - S₁) ^ 2 / q + S₁ ^ 2 / p) -
          ((4 * q + 2 * p - (2 * p + 2 * E)) ^ 2 / q + (2 * p + 2 * E) ^ 2 / p) =
          ((2 * p + 2 * E) - S₁) *
            ((p + q) * ((2 * p + 2 * E) + S₁) - 2 * p * (4 * q + 2 * p)) / (-(p * q)) := by
        field_simp [hp.ne', hq.ne']
        ring
      have hd1 : 0 ≤ (2 * p + 2 * E) - S₁ := by linarith
      have hd2 : (p + q) * (2 * p + 2 * E) ≤ p * (4 * q + 2 * p) := by
        rwa [le_div_iff₀ hpq, mul_comm] at hcase
      have hd3 : (p + q) * S₁ ≤ p * (4 * q + 2 * p) := by
        calc (p + q) * S₁ ≤ (p + q) * (2 * p + 2 * E) := mul_le_mul_of_nonneg_left hS₁ hpq.le
          _ ≤ p * (4 * q + 2 * p) := hd2
      have hnum : (p + q) * ((2 * p + 2 * E) + S₁) - 2 * p * (4 * q + 2 * p) ≤ 0 := by linarith
      have hprod_le : ((2 * p + 2 * E) - S₁) *
          ((p + q) * ((2 * p + 2 * E) + S₁) - 2 * p * (4 * q + 2 * p)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd1 hnum
      have hneg_den : -(p * q) < 0 := by nlinarith
      have hquot : 0 ≤ ((2 * p + 2 * E) - S₁) *
          ((p + q) * ((2 * p + 2 * E) + S₁) - 2 * p * (4 * q + 2 * p)) / (-(p * q)) :=
        div_nonneg_of_nonpos hprod_le hneg_den.le
      linarith
    have hat : 16 * q + 2 * p ≤
        (4 * q + 2 * p - (2 * p + 2 * E)) ^ 2 / q + (2 * p + 2 * E) ^ 2 / p +
          4 * (2 - Real.sqrt 2) * E := by
      have hid : ((4 * q + 2 * p - (2 * p + 2 * E)) ^ 2 / q + (2 * p + 2 * E) ^ 2 / p +
          4 * (2 - Real.sqrt 2) * E) - (16 * q + 2 * p) =
          (2 * p + 4 * E ^ 2 / p - 4 * Real.sqrt 2 * E) + 4 * E ^ 2 / q := by
        field_simp [hp.ne', hq.ne']
        ring
      have hamgm : 0 ≤ 2 * p + 4 * E ^ 2 / p - 4 * Real.sqrt 2 * E := by
        have hsq : 0 ≤ (Real.sqrt 2 * p - 2 * E) ^ 2 / p := by positivity
        have hrew : (Real.sqrt 2 * p - 2 * E) ^ 2 / p =
            2 * p + 4 * E ^ 2 / p - 4 * Real.sqrt 2 * E := by
          have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          field_simp [hp.ne']
          nlinarith [hs2]
        linarith
      have hqterm : 0 ≤ 4 * E ^ 2 / q := by positivity
      linarith
    linarith
  · push Not at hcase
    have hE_gt : p * q / (p + q) < E := by
      have h1 : p * (4 * q + 2 * p) < (2 * p + 2 * E) * (p + q) := by
        rwa [div_lt_iff₀ hpq] at hcase
      rw [div_lt_iff₀ hpq]
      nlinarith
    have hcs : (4 * q + 2 * p) ^ 2 / (p + q) ≤ (4 * q + 2 * p - S₁) ^ 2 / q + S₁ ^ 2 / p := by
      have hid : ((4 * q + 2 * p - S₁) ^ 2 / q + S₁ ^ 2 / p) -
          (4 * q + 2 * p) ^ 2 / (p + q) =
          (p * (4 * q + 2 * p) - (p + q) * S₁) ^ 2 / (p * q * (p + q)) := by
        field_simp [hp.ne', hq.ne', hpq.ne']
        ring
      have hnn : 0 ≤ (p * (4 * q + 2 * p) - (p + q) * S₁) ^ 2 / (p * q * (p + q)) := by positivity
      linarith
    have hgap : (4 * q + 2 * p) ^ 2 / (p + q) - (16 * q + 2 * p) =
        2 * p ^ 2 / (p + q) - 2 * (p * q / (p + q)) := by
      field_simp [hpq.ne']
      ring
    have hp2_nn : 0 ≤ 2 * p ^ 2 / (p + q) := by positivity
    have hcoeff : (2 : ℝ) ≤ 4 * (2 - Real.sqrt 2) := by
      have hs2 : Real.sqrt 2 ≤ 1.5 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      linarith
    nlinarith

/-- **Theorem 3 (Quantitative Off-Line Energy Inequality):**
For any nonempty finite set `Z₁` of simple off-line pairs (`p = |Z₁|`), `q > 0`, and
nonnegative off-line energies `h : Z₁ → ℝ`, if `t_q + t_1 >= 4q + 2p`,
`t_1 <= 2p + 2 ∑_{i ∈ Z₁} h_i`, and `S₂ >= t_q^2 / q + t_1^2 / p`, then
`3 * X + S₂ + 4 * (2 - √2) * ∑_{i ∈ Z₁} h_i >= 4 * N` holds unconditionally. -/
theorem theorem3_quantitative_energy_bound
    {ι : Type*} (Z₁ : Finset ι) (hZ₁ : Z₁.Nonempty)
    (q : ℝ) (hq : 0 < q)
    (h : ι → ℝ) (hh_nn : ∀ i ∈ Z₁, 0 ≤ h i)
    (t_q t_1 S₂ : ℝ)
    (htrace : 4 * q + 2 * (Z₁.card : ℝ) ≤ t_q + t_1)
    (ht1_ub : t_1 ≤ 2 * (Z₁.card : ℝ) + 2 * ∑ i ∈ Z₁, h i)
    (hS₂ : t_q ^ 2 / q + t_1 ^ 2 / (Z₁.card : ℝ) ≤ S₂) :
    4 * (4 * q + 2 * (Z₁.card : ℝ)) ≤
      3 * (2 * (Z₁.card : ℝ)) + S₂ + 4 * (2 - Real.sqrt 2) * ∑ i ∈ Z₁, h i := by
  set p : ℝ := (Z₁.card : ℝ)
  set E : ℝ := ∑ i ∈ Z₁, h i
  have hp : 0 < p := Nat.cast_pos.mpr hZ₁.card_pos
  have hE : 0 ≤ E := Finset.sum_nonneg hh_nn
  have htarget : 16 * q + 2 * p ≤ t_q ^ 2 / q + t_1 ^ 2 / p + 4 * (2 - Real.sqrt 2) * E := by
    by_cases hrem : 0 ≤ 4 * q + 2 * p - t_1
    · have htq_ge : 4 * q + 2 * p - t_1 ≤ t_q := by linarith
      have htq_sq : (4 * q + 2 * p - t_1) ^ 2 ≤ t_q ^ 2 :=
        pow_le_pow_left₀ hrem htq_ge 2
      have hdiv_le : (4 * q + 2 * p - t_1) ^ 2 / q ≤ t_q ^ 2 / q :=
        div_le_div_of_nonneg_right htq_sq hq.le
      have hquad := quantitative_energy_quadratic hq hp hE ht1_ub
      linarith
    · push Not at hrem
      have ht1_gt : 4 * q + 2 * p < t_1 := by linarith
      have htq_nn : 0 ≤ t_q ^ 2 / q := by positivity
      have hsq : (4 * q + 2 * p) ^ 2 ≤ t_1 ^ 2 :=
        pow_le_pow_left₀ (by linarith) ht1_gt.le 2
      have hdiv : (4 * q + 2 * p) ^ 2 / p ≤ t_1 ^ 2 / p :=
        div_le_div_of_nonneg_right hsq hp.le
      have hbig : 16 * q + 2 * p ≤ (4 * q + 2 * p) ^ 2 / p := by
        rw [le_div_iff₀ hp]
        nlinarith
      have hpen_nn : 0 ≤ 4 * (2 - Real.sqrt 2) * E := by
        have hs2 : Real.sqrt 2 ≤ 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        nlinarith
      linarith
  linarith

/-! ## Section 5: Theorem 4 — Multi-Channel Sum-of-Squares Non-Improvement -/

/-- **Theorem 4 (Multi-Channel SOS Floor):**
If each channel `j ∈ S` satisfies the single-channel variational lower bound
`J j >= C * (I j)^2` and the total normalization satisfies `∑ j ∈ S, (I j)^2 = 1`,
then `∑ j ∈ S, J j >= C`. Hence multi-channel sum-of-squares kernels `Q = ∑ f_j * ~f_j`
cannot break the Montgomery–Taylor constant `C_MT`. -/
theorem theorem4_multi_channel_sos_floor
    {ι : Type*} (S : Finset ι) (C : ℝ) (J I : ι → ℝ)
    (hch : ∀ j ∈ S, C * (I j) ^ 2 ≤ J j)
    (hnorm : ∑ j ∈ S, (I j) ^ 2 = 1) :
    C ≤ ∑ j ∈ S, J j := by
  calc C = C * ∑ j ∈ S, (I j) ^ 2 := by rw [hnorm, mul_one]
    _ = ∑ j ∈ S, C * (I j) ^ 2 := Finset.mul_sum S _ C
    _ ≤ ∑ j ∈ S, J j := Finset.sum_le_sum hch

end ZetaZeroCertificates.ObstructionCertificates
