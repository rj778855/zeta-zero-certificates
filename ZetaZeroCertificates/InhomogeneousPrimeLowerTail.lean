/-
Inhomogeneous Prime-Shell Mitosis BRW: Explicit Non-Asymptotic Bramson Lower Tail (Lean 4)

Formalizes with zero `sorry` and standard Mathlib axioms:
  For ANY step-variance sequence `varSeq : ℕ → ℝ` lying in the real-prime Mertens shell
  envelope of Theorem 20 (`ZetaZeroCertificates.InhomogeneousPrimeMitosis`):
      `(7 / 10) * sigma2 ≤ varSeq k ≤ (7 / 4) * sigma2`  (∀ k)
      `|cumDelta varSeq k| ≤ 1 / 4`                      (∀ k)
  where `sigma2 = (1 / 2) * ln 2`, `cumVar varSeq n = ∑_{j < n} varSeq j`, and
  `uInhomog varSeq` is the exact inhomogeneous binary mitosis branching random walk:
      `u_0(x) = 1_{x < 0}`,
      `u_{n+1}(x) = 1 - (1 - (u_n * phiVar (varSeq n))(x))^2`,
  we construct an explicit global variance-clock shifted-Gaussian subsolution `vSubM` in the
  exact zero-drift gauge (`x = 2 * V_n + z`, Mertens weight `exp(-2 * Delta_n) * exp(-2 * z)`)
  with rational parameters `(n0, B, A, c_nl, gamma, eps) = (17, 1, 5, 1/4, 1, 10^{-8})`
  and prove end-to-end:

  - Theorem 25 (`inhomogeneous_prime_shell_bramson_lower_tail_diffusive`):
      `∀ n ≥ 17, ∀ y ≥ 1,`
        `u_n((n / 2) * ln 2 + V_n - (3 / 4) * ln n + y) ≥`
          `(1 / 100000000) * y * exp(-2 * y) *`
            `exp(-y^2 / (2 * (V_n - sqrt(sigma2 * V_n))))`.

  - Theorem 26 (`inhomogeneous_prime_shell_bramson_front_lower_bound`):
      `∀ n ≥ 1, ∀ y ≤ 0,`
        `u_n((n / 2) * ln 2 + V_n - (3 / 4) * ln n + y) ≥ 1 / 1000000000`.

  - Corollary 26b (`inhomogeneous_prime_shell_bramson_two_sided_front`):
      Combines Theorem 20 (inhomogeneous upper tail) with Theorems 25 and 26 to pin the exact
      `(n / 2) * ln 2 + V_n - (3 / 4) * ln n` Mertens-shifted Bramson front from both above
      and below for EVERY `n ≥ 1` and EVERY variance sequence in the real-prime Mertens envelope.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic
public import ZetaZeroCertificates.InhomogeneousPrimeMitosis

@[expose] public section

namespace ZetaZeroCertificates.InhomogeneousPrimeLowerTail

noncomputable section

open MeasureTheory Set Filter
open ZetaZeroCertificates.InhomogeneousPrimeMitosis

/-! ## Section 1: Numerical Helpers, Monotonicity & Variable-Variance Gaussian Semigroup -/

lemma exp_2_lt : Real.exp 2 < 74 / 10 := by
  have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsq]
  have hp := pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num : 2 ≠ 0)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 2 < 74 / 10 := by norm_num
  linarith

lemma exp_14_lt : Real.exp 14 < 1250000 := by
  have h14 : Real.exp 14 = (Real.exp 1) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h14]
  have hp := pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num : 14 ≠ 0)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 14 < 1250000 := by norm_num
  linarith

lemma exp_5_4_lt : Real.exp (5 / 4 : ℝ) < 37 / 10 := by
  have hsp : Real.exp (5 / 4 : ℝ) = Real.exp 1 * Real.exp (1 / 4) := by
    rw [← Real.exp_add]; norm_num
  rw [hsp]
  have hf : Real.exp (1 / 4 : ℝ) ≤ (1 - 1 / 4 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 1))
  have h2 := mul_lt_mul_of_pos_right exp_1_lt (by norm_num : (0 : ℝ) < (1 - 1 / 4 : ℝ)⁻¹)
  have hnum : (27182818286 / 10000000000 : ℝ) * (1 - 1 / 4 : ℝ)⁻¹ < 37 / 10 := by norm_num
  linarith

lemma exp_17_8_lt : Real.exp (17 / 8 : ℝ) < 10 := by
  have hsp : Real.exp (17 / 8 : ℝ) = Real.exp 2 * Real.exp (1 / 8) := by
    rw [← Real.exp_add]; norm_num
  rw [hsp]
  have hf : Real.exp (1 / 8 : ℝ) ≤ (1 - 1 / 8 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 2))
  have h2 := mul_lt_mul_of_pos_right exp_2_lt (by norm_num : (0 : ℝ) < (1 - 1 / 8 : ℝ)⁻¹)
  have hnum : (74 / 10 : ℝ) * (1 - 1 / 8 : ℝ)⁻¹ < 10 := by norm_num
  linarith

lemma log_lt_half_sub {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 - 3 / 10 := by
  have hsplit : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [← Real.log_mul (ne_of_gt (by positivity)) (by norm_num)]
    congr 1; ring
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  linarith

lemma log_twelve_gt : (246 / 100 : ℝ) < Real.log 12 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 12)]
  have h2 : Real.exp 2 < (27182818286 / 10000000000 : ℝ) ^ 2 := by
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hf1 : Real.exp (92 / 1000 : ℝ) ≤ (1 - 92 / 1000 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
  have hf5 : Real.exp (46 / 100 : ℝ) ≤ ((1 - 92 / 1000 : ℝ)⁻¹) ^ 5 := by
    have : Real.exp (46 / 100 : ℝ) = (Real.exp (92 / 1000)) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hf1 5
  have hsp : Real.exp (246 / 100 : ℝ) = Real.exp 2 * Real.exp (46 / 100) := by
    rw [← Real.exp_add]; norm_num
  rw [hsp]
  have h1 := mul_le_mul_of_nonneg_left hf5 (le_of_lt (Real.exp_pos 2))
  have h2' := mul_lt_mul_of_pos_right h2 (by norm_num : (0 : ℝ) < ((1 - 92 / 1000 : ℝ)⁻¹) ^ 5)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 2 * ((1 - 92 / 1000 : ℝ)⁻¹) ^ 5 < 12 := by
    norm_num
  linarith

/-- Centered Gaussian upper tail `P(N(0, v) > x) = ∫ s in Ioi x, phiVar v s`. -/
def gaussTailVar (v x : ℝ) : ℝ := ∫ s in Ioi x, phiVar v s

lemma gaussTailVar_eq_conv_ind {v : ℝ} (_hv : 0 < v) (x : ℝ) :
    gaussTailVar v x = convVar v (fun y => if y < 0 then 1 else 0) x := by
  unfold gaussTailVar convVar
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1; ext s
  by_cases h : x < s
  · have h1 : x - s < 0 := by linarith
    simp [Set.indicator, Set.mem_Ioi, h, h1]
  · have h1 : ¬(x - s < 0) := by linarith
    simp [Set.indicator, Set.mem_Ioi, h, h1]

lemma gaussTailVar_bounds {v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 ≤ gaussTailVar v x ∧ gaussTailVar v x ≤ 1 := by
  rw [gaussTailVar_eq_conv_ind hv]
  exact convVar_bounds hv
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)
    (fun y => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num) x

lemma gaussTailVar_measurable {v : ℝ} (hv : 0 < v) : Measurable (gaussTailVar v) := by
  have heq : gaussTailVar v = convVar v (fun y => if y < 0 then 1 else 0) := by
    ext x; exact gaussTailVar_eq_conv_ind hv x
  rw [heq]
  exact convVar_measurable v
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)

lemma uInhomog_antitone {varSeq : ℕ → ℝ} (hpos : ∀ k, 0 < varSeq k) (n : ℕ) :
    Antitone (uInhomog varSeq n) := by
  induction n with
  | zero =>
    intro x y hxy; unfold uInhomog
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_le_of_lt hxy h1))
    · norm_num
    · exact le_rfl
  | succ n ih =>
    intro x y hxy
    have ⟨hm, h0, h1⟩ := uInhomog_props hpos n
    have ⟨hp0, hp1⟩ := convVar_bounds (hpos n) hm h0 h1 x
    have ⟨hq0, hq1⟩ := convVar_bounds (hpos n) hm h0 h1 y
    have hconv : convVar (varSeq n) (uInhomog varSeq n) y ≤
        convVar (varSeq n) (uInhomog varSeq n) x :=
      integral_mono (integrable_convVar (hpos n) hm h0 h1 y)
        (integrable_convVar (hpos n) hm h0 h1 x)
        (fun s => mul_le_mul_of_nonneg_right (ih (by linarith)) (phiVar_nonneg (hpos n) s))
    change mitosisVar (varSeq n) (uInhomog varSeq n) y ≤
      mitosisVar (varSeq n) (uInhomog varSeq n) x
    unfold mitosisVar; dsimp only; nlinarith

/-- Exact Gaussian convolution identity for normalized densities:
`∫ w, phiVar v1 (x - w) * phiVar v2 w = phiVar (v1 + v2) x`. -/
lemma phiVar_convVar {v1 v2 : ℝ} (hv1 : 0 < v1) (hv2 : 0 < v2) (x : ℝ) :
    ∫ w : ℝ, phiVar v1 (x - w) * phiVar v2 w = phiVar (v1 + v2) x := by
  have hsum : 0 < v1 + v2 := by linarith
  set a : ℝ := (v1 + v2) / (2 * v1 * v2) with ha_def
  set c : ℝ := (v2 / (v1 + v2)) * x with hc_def
  have ha_pos : 0 < a := by positivity
  have hsq : ∀ w : ℝ,
      -((x - w) ^ 2) / (2 * v1) + (-(w ^ 2) / (2 * v2)) =
        -(x ^ 2) / (2 * (v1 + v2)) + (-a * (w - c) ^ 2) := by
    intro w; rw [ha_def, hc_def]
    field_simp [ne_of_gt hv1, ne_of_gt hv2, ne_of_gt hsum]; ring
  have hrew : (fun w : ℝ => phiVar v1 (x - w) * phiVar v2 w) =
      fun w : ℝ =>
        ((Real.sqrt (2 * Real.pi) * Real.sqrt v1)⁻¹ *
          (Real.sqrt (2 * Real.pi) * Real.sqrt v2)⁻¹ *
          Real.exp (-(x ^ 2) / (2 * (v1 + v2)))) * Real.exp (-a * (w - c) ^ 2) := by
    ext w; unfold phiVar
    calc (Real.sqrt (2 * Real.pi) * Real.sqrt v1)⁻¹ * Real.exp (-((x - w) ^ 2) / (2 * v1)) *
            ((Real.sqrt (2 * Real.pi) * Real.sqrt v2)⁻¹ * Real.exp (-(w ^ 2) / (2 * v2)))
        = (Real.sqrt (2 * Real.pi) * Real.sqrt v1)⁻¹ *
            (Real.sqrt (2 * Real.pi) * Real.sqrt v2)⁻¹ *
            Real.exp (-((x - w) ^ 2) / (2 * v1) + (-(w ^ 2) / (2 * v2))) := by
          rw [Real.exp_add]; ring
      _ = _ := by rw [hsq w, Real.exp_add]; ring
  rw [hrew, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun w : ℝ => Real.exp (-a * w ^ 2)) c,
      integral_gaussian]
  unfold phiVar
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / a = (2 * Real.pi) * v1 * v2 / (v1 + v2) := by
    rw [ha_def]; field_simp [ne_of_gt hv1, ne_of_gt hv2, ne_of_gt hsum]
  rw [hdiv, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * v1),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hne2 : Real.sqrt v1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv1)
  have hne3 : Real.sqrt v2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv2)
  have hne4 : Real.sqrt (v1 + v2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsum)
  field_simp [hne1, hne2, hne3, hne4]

/-- Exact Gaussian tail semigroup identity via Fubini:
`convVar v2 (gaussTailVar v1) x = gaussTailVar (v1 + v2) x`. -/
lemma gaussTailVar_convVar {v1 v2 : ℝ} (hv1 : 0 < v1) (hv2 : 0 < v2) (x : ℝ) :
    convVar v2 (gaussTailVar v1) x = gaussTailVar (v1 + v2) x := by
  unfold convVar gaussTailVar
  have hinner : ∀ w : ℝ, (∫ s in Ioi (x - w), phiVar v1 s) * phiVar v2 w =
      ∫ t : ℝ, (if x < t then phiVar v1 (t - w) * phiVar v2 w else 0) := by
    intro w
    rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have htr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun t : ℝ => Set.indicator (Ioi (x - w)) (fun s => phiVar v1 s * phiVar v2 w) t) w
    rw [← htr]
    congr 1; ext t
    by_cases ht : x < t
    · have hmem : t - w ∈ Ioi (x - w) := by simp [Set.mem_Ioi]; linarith
      simp [Set.indicator, hmem, ht]
    · have hmem : t - w ∉ Ioi (x - w) := by simp [Set.mem_Ioi]; linarith
      simp [Set.indicator, hmem, ht]
  simp_rw [hinner]
  have hf_int : Integrable (fun p : ℝ × ℝ =>
      if x < p.2 then phiVar v1 (p.2 - p.1) * phiVar v2 p.1 else 0) (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => phiVar v1 (p.2 - p.1) * phiVar v2 p.1)
        (volume.prod volume) := by
      rw [MeasureTheory.integrable_prod_iff]
      · refine ⟨ae_of_all _ fun w => ?_, ?_⟩
        · exact ((integrable_phiVar hv1).comp_sub_right w).mul_const (phiVar v2 w)
        · refine (integrable_phiVar hv2).congr (ae_of_all _ fun w => ?_)
          have hnn : ∀ t : ℝ, 0 ≤ phiVar v1 (t - w) * phiVar v2 w :=
            fun t => mul_nonneg (phiVar_nonneg hv1 _) (phiVar_nonneg hv2 _)
          simp only [Real.norm_eq_abs]
          conv_rhs =>
            arg 2; ext t
            rw [abs_of_nonneg (hnn t)]
          rw [MeasureTheory.integral_mul_const,
              MeasureTheory.integral_sub_right_eq_self (μ := volume) (phiVar v1) w,
              integral_phiVar hv1, one_mul]
      · exact (Continuous.aestronglyMeasurable (by unfold phiVar; fun_prop))
    refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        (Continuous.measurable (by unfold phiVar; fun_prop)) measurable_const).aestronglyMeasurable
    · split_ifs
      · rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (phiVar_nonneg hv1 _) (phiVar_nonneg hv2 _))]
      · simp [mul_nonneg (phiVar_nonneg hv1 _) (phiVar_nonneg hv2 _)]
  rw [MeasureTheory.integral_integral_swap hf_int]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1; ext t
  by_cases ht : x < t
  · simp [Set.indicator, Set.mem_Ioi, ht, phiVar_convVar hv1 hv2 t]
  · simp [Set.indicator, Set.mem_Ioi, ht]

/-- **Universal Linear Lower Bound for Inhomogeneous Binary Mitosis:**
For ANY positive step-variance sequence `varSeq`, EVERY `n ≥ 1`, and EVERY `x : ℝ`,
`gaussTailVar (cumVar varSeq n) x ≤ uInhomog varSeq n x`. -/
lemma gaussTailVar_le_uInhomog {varSeq : ℕ → ℝ} (hpos : ∀ k, 0 < varSeq k)
    (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    gaussTailVar (cumVar varSeq n) x ≤ uInhomog varSeq n x := by
  induction n generalizing x with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hV1 : cumVar varSeq 1 = varSeq 0 := by unfold cumVar; simp
      rw [hV1, gaussTailVar_eq_conv_ind (hpos 0)]
      change convVar (varSeq 0) (uInhomog varSeq 0) x ≤
        mitosisVar (varSeq 0) (uInhomog varSeq 0) x
      unfold mitosisVar
      have ⟨hm, h0, h1⟩ := uInhomog_props hpos 0
      have ⟨hp0, hp1⟩ := convVar_bounds (hpos 0) hm h0 h1 x
      dsimp only; nlinarith
    | succ k =>
      have hkm : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hVpos : 0 < cumVar varSeq (k + 1) := by
        unfold cumVar
        exact Finset.sum_pos (fun j _ => hpos j) ⟨0, Finset.mem_range.mpr (by omega)⟩
      rw [cumVar_succ, ← gaussTailVar_convVar hVpos (hpos (k + 1))]
      have hconv_le : convVar (varSeq (k + 1)) (gaussTailVar (cumVar varSeq (k + 1))) x ≤
          convVar (varSeq (k + 1)) (uInhomog varSeq (k + 1)) x := by
        have ⟨hm, h0, h1⟩ := uInhomog_props hpos (k + 1)
        exact integral_mono
          (integrable_convVar (hpos (k + 1)) (gaussTailVar_measurable hVpos)
            (fun y => (gaussTailVar_bounds hVpos y).1) (fun y => (gaussTailVar_bounds hVpos y).2) x)
          (integrable_convVar (hpos (k + 1)) hm h0 h1 x)
          (fun w => mul_le_mul_of_nonneg_right (ih hkm (x - w)) (phiVar_nonneg (hpos (k + 1)) w))
      have hmit_ge : convVar (varSeq (k + 1)) (uInhomog varSeq (k + 1)) x ≤
          uInhomog varSeq (k + 2) x := by
        change convVar (varSeq (k + 1)) (uInhomog varSeq (k + 1)) x ≤
          mitosisVar (varSeq (k + 1)) (uInhomog varSeq (k + 1)) x
        unfold mitosisVar
        have ⟨hm, h0, h1⟩ := uInhomog_props hpos (k + 1)
        have ⟨hp0, hp1⟩ := convVar_bounds (hpos (k + 1)) hm h0 h1 x
        dsimp only; nlinarith
      linarith

/-- Width-`1/4` rectangle lower bound on `gaussTailVar v x` for `x ≥ 0`. -/
lemma gaussTailVar_ge_quarter_rect {v : ℝ} (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x) :
    (1 / 4 : ℝ) * phiVar v (x + 1 / 4) ≤ gaussTailVar v x := by
  unfold gaussTailVar
  have hsub : Ioc x (x + 1 / 4) ⊆ Ioi x := fun s hs => hs.1
  have hle1 : ∫ s in Ioc x (x + 1 / 4), phiVar v s ≤ ∫ s in Ioi x, phiVar v s :=
    MeasureTheory.setIntegral_mono_set (integrable_phiVar hv).integrableOn
      (ae_of_all _ (phiVar_nonneg hv)) (Eventually.of_forall hsub)
  have hconst : ∫ s in Ioc x (x + 1 / 4), phiVar v (x + 1 / 4) =
      (1 / 4 : ℝ) * phiVar v (x + 1 / 4) := by
    rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc,
        show x + 1 / 4 - x = (1 / 4 : ℝ) by ring,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  have hle2 : ∫ s in Ioc x (x + 1 / 4), phiVar v (x + 1 / 4) ≤
      ∫ s in Ioc x (x + 1 / 4), phiVar v s := by
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      (integrable_phiVar hv).integrableOn measurableSet_Ioc fun s hs => ?_
    unfold phiVar
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hs_pos : 0 ≤ s := by linarith [hs.1]
    have hs_le : s ≤ x + 1 / 4 := hs.2
    have hsq : s ^ 2 ≤ (x + 1 / 4) ^ 2 := by nlinarith
    rw [neg_div, neg_div]
    linarith [div_le_div_of_nonneg_right hsq (le_of_lt (mul_pos two_pos hv))]
  linarith

/-! ## Section 2: Variable-Variance Shifted-Gaussian & Exponential Convolution Identities -/

/-- Exact exponential-Gaussian convolution for arbitrary variance `vs > 0`:
`∫ s, exp(-c * (x - s)) * phiVar vs s = exp(-c * x + c^2 * vs / 2)`. -/
lemma exp_convVar {vs : ℝ} (hvs : 0 < vs) (c x : ℝ) :
    ∫ s : ℝ, Real.exp (-(c * (x - s))) * phiVar vs s =
      Real.exp (-(c * x) + c ^ 2 * vs / 2) := by
  have hrew : (fun s : ℝ => Real.exp (-(c * (x - s))) * phiVar vs s) =
      fun s : ℝ => Real.exp (-(c * x) + c ^ 2 * vs / 2) * phiVar vs (s - c * vs) := by
    ext s; unfold phiVar
    have hexp : -(c * (x - s)) + (-(s ^ 2) / (2 * vs)) =
        (-(c * x) + c ^ 2 * vs / 2) + (-((s - c * vs) ^ 2) / (2 * vs)) := by
      field_simp [ne_of_gt hvs]; ring
    calc Real.exp (-(c * (x - s))) *
            ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(s ^ 2) / (2 * vs)))
        = (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
            Real.exp (-(c * (x - s)) + (-(s ^ 2) / (2 * vs))) := by rw [Real.exp_add]; ring
      _ = (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
            Real.exp ((-(c * x) + c ^ 2 * vs / 2) + (-((s - c * vs) ^ 2) / (2 * vs))) := by
          rw [hexp]
      _ = _ := by rw [Real.exp_add]; ring
  rw [hrew, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (μ := volume) (phiVar vs) (c * vs),
      integral_phiVar hvs, mul_one]

/-- Exact Gaussian-Gaussian convolution for arbitrary `v > 0`, `vs > 0`:
`∫ s, exp(-((x - s)^2) / (2*v)) * phiVar vs s = sqrt(v / (v + vs)) * exp(-(x^2) / (2*(v + vs)))`. -/
lemma gaussian_convVar {v vs : ℝ} (hv : 0 < v) (hvs : 0 < vs) (x : ℝ) :
    ∫ s : ℝ, Real.exp (-((x - s) ^ 2) / (2 * v)) * phiVar vs s =
      Real.sqrt (v / (v + vs)) * Real.exp (-(x ^ 2) / (2 * (v + vs))) := by
  have hsum : 0 < v + vs := by linarith
  have hphi := phiVar_convVar hv hvs x
  have hrew : (fun w : ℝ => Real.exp (-((x - w) ^ 2) / (2 * v)) * phiVar vs w) =
      fun w : ℝ => (Real.sqrt (2 * Real.pi) * Real.sqrt v) * (phiVar v (x - w) * phiVar vs w) := by
    ext w; unfold phiVar
    have hne : Real.sqrt (2 * Real.pi) * Real.sqrt v ≠ 0 := by
      have := Real.pi_pos; have := Real.sqrt_pos.mpr hv; positivity
    field_simp [hne]
  rw [hrew, MeasureTheory.integral_const_mul, hphi]
  unfold phiVar
  rw [Real.sqrt_div (le_of_lt hv)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hne2 : Real.sqrt (v + vs) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsum)
  field_simp [hne1, hne2]

/-- Exact Term 1 full-line shifted-Gaussian convolution for arbitrary `v > 0`, `vs > 0`:
`∫ s, (X - s - 1/4) * exp(-((X - s - 5/4)^2) / (2*v)) * phiVar vs s =`
`  (v/(v+vs)) * sqrt(v/(v+vs)) * ((X - 1/4) + vs/v) * exp(-((X - 5/4)^2) / (2*(v+vs)))`. -/
lemma term1_full_convVar {v vs : ℝ} (hv : 0 < v) (hvs : 0 < vs) (X : ℝ) :
    ∫ s : ℝ, (X - s - 1 / 4) * Real.exp (-((X - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vs s =
      (v / (v + vs)) * Real.sqrt (v / (v + vs)) * ((X - 1 / 4) + vs / v) *
        Real.exp (-((X - 5 / 4) ^ 2) / (2 * (v + vs))) := by
  set W : ℝ := X - 5 / 4
  have hsplit : (fun s : ℝ =>
        (X - s - 1 / 4) * Real.exp (-((X - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vs s) =
      fun s : ℝ =>
        (W - s) * Real.exp (-((W - s) ^ 2) / (2 * v)) * phiVar vs s +
        Real.exp (-((W - s) ^ 2) / (2 * v)) * phiVar vs s := by
    ext s
    have hW : X - s - 5 / 4 = W - s := by dsimp only [W]; ring
    rw [hW]; dsimp only [W]; ring
  have hi1 : Integrable (fun s : ℝ =>
      (W - s) * Real.exp (-((W - s) ^ 2) / (2 * v)) * phiVar vs s) volume := by
    have hb : 0 < (2 * v)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
    refine (((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_left W).const_mul
      (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹).mono'
      (Continuous.aestronglyMeasurable (by unfold phiVar; fun_prop))
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _)),
        abs_of_nonneg (phiVar_nonneg hvs _)]
    unfold phiVar
    have he2 : Real.exp (-(s ^ 2) / (2 * vs)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have heq : Real.exp (-(2 * v)⁻¹ * (W - s) ^ 2) = Real.exp (-((W - s) ^ 2) / (2 * v)) := by
      congr 1; ring
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (Real.exp_pos _)), heq]
    have hbase : 0 ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
        (|W - s| * Real.exp (-((W - s) ^ 2) / (2 * v))) := by
      have := Real.pi_pos; have := Real.sqrt_pos.mpr hvs; positivity
    linarith [mul_le_of_le_one_right hbase he2,
      show |W - s| * Real.exp (-((W - s) ^ 2) / (2 * v)) *
          ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(s ^ 2) / (2 * vs))) =
        (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
          (|W - s| * Real.exp (-((W - s) ^ 2) / (2 * v))) *
          Real.exp (-(s ^ 2) / (2 * vs)) by ring]
  have hi2 : Integrable (fun s : ℝ =>
      Real.exp (-((W - s) ^ 2) / (2 * v)) * phiVar vs s) volume := by
    refine (integrable_phiVar hvs).mono'
      (Continuous.aestronglyMeasurable (by unfold phiVar; fun_prop))
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (phiVar_nonneg hvs _))]
    exact mul_le_of_le_one_left (phiVar_nonneg hvs s)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)))
  rw [hsplit, MeasureTheory.integral_add hi1 hi2,
      gaussian_deriv_convVar hv hvs W, gaussian_convVar hv hvs W]
  have hsum : 0 < v + vs := by linarith
  have hlin : (v / (v + vs)) * W + 1 = (v / (v + vs)) * ((X - 1 / 4) + vs / v) := by
    dsimp only [W]; field_simp [ne_of_gt hv, ne_of_gt hsum]; ring
  calc (v / (v + vs)) * Real.sqrt (v / (v + vs)) * W * Real.exp (-(W ^ 2) / (2 * (v + vs))) +
          Real.sqrt (v / (v + vs)) * Real.exp (-(W ^ 2) / (2 * (v + vs)))
      = ((v / (v + vs)) * W + 1) * Real.sqrt (v / (v + vs)) *
          Real.exp (-(W ^ 2) / (2 * (v + vs))) := by ring
    _ = ((v / (v + vs)) * ((X - 1 / 4) + vs / v)) * Real.sqrt (v / (v + vs)) *
          Real.exp (-(W ^ 2) / (2 * (v + vs))) := by rw [hlin]
    _ = _ := by dsimp only [W]; ring

/-- Exact Term 2 full-line exponential-Gaussian convolution for arbitrary `v > 0`, `vs > 0`. -/
lemma term2_full_convVar {v vs : ℝ} (hv : 0 < v) (hvs : 0 < vs) (X : ℝ) :
    ∫ s : ℝ, (1 / 4) * Real.exp (-(X - s)) *
        Real.exp (-((X - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vs s =
      (1 / 4 : ℝ) * Real.sqrt (v / (v + vs)) *
        Real.exp (-X + (vs / (v + vs)) * (X - 5 / 4) + (vs / 2) * (v / (v + vs))) *
        Real.exp (-((X - 5 / 4) ^ 2) / (2 * (v + vs))) := by
  have hsum : 0 < v + vs := by linarith
  set W : ℝ := X - 5 / 4
  have hrew : (fun s : ℝ =>
        (1 / 4) * Real.exp (-(X - s)) *
          Real.exp (-((X - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vs s) =
      fun s : ℝ =>
        ((1 / 4) * Real.exp (-(5 / 4) + v / 2)) *
          (Real.exp (-(((W + v) - s) ^ 2) / (2 * v)) * phiVar vs s) := by
    ext s
    have hexp : -(X - s) + (-((X - s - 5 / 4) ^ 2) / (2 * v)) =
        (-(5 / 4) + v / 2) + (-(((W + v) - s) ^ 2) / (2 * v)) := by
      dsimp only [W]; field_simp [ne_of_gt hv]; ring
    calc (1 / 4) * Real.exp (-(X - s)) *
            Real.exp (-((X - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vs s
        = (1 / 4) * Real.exp (-(X - s) + (-((X - s - 5 / 4) ^ 2) / (2 * v))) * phiVar vs s := by
          rw [Real.exp_add]; ring
      _ = (1 / 4) * Real.exp ((-(5 / 4) + v / 2) + (-(((W + v) - s) ^ 2) / (2 * v))) *
            phiVar vs s := by rw [hexp]
      _ = _ := by rw [Real.exp_add]; ring
  rw [hrew, MeasureTheory.integral_const_mul, gaussian_convVar hv hvs (W + v)]
  have hexp2 : (-(5 / 4) + v / 2) + (-((W + v) ^ 2) / (2 * (v + vs))) =
      (-X + (vs / (v + vs)) * W + (vs / 2) * (v / (v + vs))) + (-(W ^ 2) / (2 * (v + vs))) := by
    dsimp only [W]; field_simp [ne_of_gt hsum]; ring
  calc (1 / 4) * Real.exp (-(5 / 4) + v / 2) *
          (Real.sqrt (v / (v + vs)) * Real.exp (-((W + v) ^ 2) / (2 * (v + vs))))
      = (1 / 4) * Real.sqrt (v / (v + vs)) *
          Real.exp ((-(5 / 4) + v / 2) + (-((W + v) ^ 2) / (2 * (v + vs)))) := by
        rw [Real.exp_add (-(5 / 4) + v / 2) (-((W + v) ^ 2) / (2 * (v + vs)))]; ring
    _ = (1 / 4) * Real.sqrt (v / (v + vs)) *
          Real.exp ((-X + (vs / (v + vs)) * W + (vs / 2) * (v / (v + vs))) +
            (-(W ^ 2) / (2 * (v + vs)))) := by rw [hexp2]
    _ = _ := by rw [Real.exp_add]; dsimp only [W]; ring

/-! ## Section 3: Variance-Clock Shifted-Gaussian Subsolution & Basic Properties -/

/-- Effective variance-clock scale `sM(t) = t - sqrt(t)`. -/
def sM (t : ℝ) : ℝ := t - Real.sqrt t

/-- Subsolution variance `vM(t) = sigma2 * sM(t)`. -/
def vM (t : ℝ) : ℝ := sigma2 * sM t

/-- Moving Bramson shift `bM(t) = (3 / 4) * ln(sM(t)) + 1`. -/
def bM (t : ℝ) : ℝ := (3 / 4) * Real.log (sM t) + 1

/-- Nonlinear-killer profile `hM(X) = (X - 1 / 4) + (1 / 4) * exp(-X)`. -/
def hM (X : ℝ) : ℝ := (X - 1 / 4) + (1 / 4) * Real.exp (-X)

/-- Shifted-Gaussian profile `subGM t X = hM X * exp(-((X - 5/4)^2) / (2 * vM t))`. -/
def subGM (t X : ℝ) : ℝ := hM X * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))

/-- Explicit small amplitude `epsM = 10^{-8}`. -/
def epsM : ℝ := 1 / 100000000

/-- Variance clock for step `n`: `tOf varSeq n = cumVar varSeq n / sigma2`. -/
def tOf (varSeq : ℕ → ℝ) (n : ℕ) : ℝ := cumVar varSeq n / sigma2

/-- Global inhomogeneous shifted-Gaussian subsolution in the exact zero-drift gauge. -/
def vSubM (t Δ z : ℝ) : ℝ :=
  if 0 < z + bM t then
    epsM * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
      (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) * subGM t (z + bM t)
  else 0

lemma sM_ge_twelve {t : ℝ} (ht : 16 ≤ t) : 12 ≤ sM t := by
  unfold sM
  have hu : 4 ≤ Real.sqrt t := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (by linarith)
  nlinarith only [hu, hsq]

lemma sM_pos {t : ℝ} (ht : 16 ≤ t) : 0 < sM t := by linarith [sM_ge_twelve ht]

lemma vM_pos {t : ℝ} (ht : 16 ≤ t) : 0 < vM t := mul_pos sigma2_pos (sM_pos ht)

lemma hM_pos {X : ℝ} (hX : 0 < X) : 0 < hM X := by
  unfold hM
  have h1 : 1 - X ≤ Real.exp (-X) := by linarith [Real.add_one_le_exp (-X)]
  linarith

lemma hM_le_X {X : ℝ} (hX : 0 < X) : hM X ≤ X := by
  unfold hM
  have h1 : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

lemma vSubM_measurable (t Δ : ℝ) : Measurable (vSubM t Δ) := by
  unfold vSubM subGM hM
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_const (measurable_id.add measurable_const)
  · exact Continuous.measurable (by fun_prop)

lemma vSubM_nonneg {t : ℝ} (ht : 16 ≤ t) (Δ z : ℝ) : 0 ≤ vSubM t Δ z := by
  unfold vSubM
  split_ifs with hX
  · unfold subGM
    have hs := sM_pos ht
    have hh := hM_pos hX
    have he : 0 < epsM := by unfold epsM; positivity
    positivity
  · exact le_rfl

/-- Exact exponential `3/2`-decay upper bound on `vSubM t Δ z` for `t ≥ 16, |Δ| ≤ 1/4`. -/
lemma vSubM_le_exp_three_halves {t Δ : ℝ} (ht : 16 ≤ t) (hΔ : |Δ| ≤ 1 / 4) (z : ℝ) :
    vSubM t Δ z ≤ (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * (z + bM t))) := by
  have hD_lo : -(1 / 4 : ℝ) ≤ Δ := (abs_le.mp hΔ).1
  unfold vSubM
  split_ifs with hX
  · set X : ℝ := z + bM t
    have hs := sM_pos ht
    have hv := vM_pos ht
    have hcancel : Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹ =
        Real.exp 2 * Real.exp (-(2 * X)) := by
      have hb : (sM t * Real.sqrt (sM t))⁻¹ = Real.exp 2 * Real.exp (-(2 * bM t)) := by
        unfold bM
        have h1 : -(2 * ((3 / 4) * Real.log (sM t) + 1)) =
            -(Real.log (sM t) + (1 / 2) * Real.log (sM t)) - 2 := by ring
        rw [h1, Real.exp_sub, Real.exp_neg, Real.exp_add, Real.exp_log hs]
        have hrt : Real.exp ((1 / 2) * Real.log (sM t)) = Real.sqrt (sM t) := by
          have hsq : (Real.exp ((1 / 2) * Real.log (sM t))) ^ 2 = sM t := by
            rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hs
          rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq]
        rw [hrt]
        have hne : Real.exp 2 ≠ 0 := ne_of_gt (Real.exp_pos 2)
        field_simp [hne]
      rw [hb]
      have harg : -(2 * z) + -(2 * bM t) = -(2 * X) := by dsimp only [X]; ring
      calc Real.exp (-(2 * z)) * (Real.exp 2 * Real.exp (-(2 * bM t)))
          = Real.exp 2 * (Real.exp (-(2 * z)) * Real.exp (-(2 * bM t))) := by ring
        _ = Real.exp 2 * Real.exp (-(2 * z) + -(2 * bM t)) := by rw [← Real.exp_add]
        _ = Real.exp 2 * Real.exp (-(2 * X)) := by rw [harg]
    have hX_exp : hM X ≤ 2 * Real.exp (X / 2) := by
      have h1 := hM_le_X hX
      have h2 : X / 2 ≤ Real.exp (X / 2) := by linarith [Real.add_one_le_exp (X / 2)]
      linarith
    have hg_le1 : Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have hamp : Real.exp (5 / Real.sqrt t) ≤ 37 / 10 := by
      have hu : 4 ≤ Real.sqrt t := by
        calc (4 : ℝ) = Real.sqrt 16 := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
      have h1 : Real.exp (5 / Real.sqrt t) ≤ Real.exp (5 / 4) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu)
      linarith [exp_5_4_lt]
    have hD_le : Real.exp (-(2 * Δ)) ≤ 5 / 3 := by
      have h1 : Real.exp (-(2 * Δ)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith [exp_half_lt]
    have hconst : Real.exp (-(2 * Δ)) * Real.exp 2 * Real.exp (5 / Real.sqrt t) ≤ 50 := by
      have h1 := mul_le_mul hD_le (le_of_lt exp_2_lt) (le_of_lt (Real.exp_pos 2)) (by norm_num)
      have h2 := mul_le_mul h1 hamp (le_of_lt (Real.exp_pos _)) (by norm_num)
      linarith
    have hcomb : Real.exp (-(2 * X)) * (2 * Real.exp (X / 2)) = 2 * Real.exp (-((3 / 2) * X)) := by
      have : Real.exp (-(2 * X)) * Real.exp (X / 2) = Real.exp (-((3 / 2) * X)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hXh : Real.exp (-(2 * X)) * hM X ≤ 2 * Real.exp (-((3 / 2) * X)) := by
      have h1 := mul_le_mul_of_nonneg_left hX_exp (le_of_lt (Real.exp_pos (-(2 * X))))
      linarith
    unfold subGM
    have hrew : epsM * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹ *
          Real.exp (5 / Real.sqrt t) * (hM X * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))) =
        epsM * (Real.exp (-(2 * Δ)) * Real.exp 2 * Real.exp (5 / Real.sqrt t)) *
          (Real.exp (-(2 * X)) * hM X) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
      calc epsM * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹ *
              Real.exp (5 / Real.sqrt t) * (hM X * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)))
          = epsM * Real.exp (-(2 * Δ)) * (Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹) *
              Real.exp (5 / Real.sqrt t) * hM X * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
            ring
        _ = epsM * Real.exp (-(2 * Δ)) * (Real.exp 2 * Real.exp (-(2 * X))) *
              Real.exp (5 / Real.sqrt t) * hM X * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
            rw [hcancel]
        _ = _ := by ring
    rw [hrew]
    have hdrop : epsM * (Real.exp (-(2 * Δ)) * Real.exp 2 * Real.exp (5 / Real.sqrt t)) *
          (Real.exp (-(2 * X)) * hM X) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) ≤
        epsM * (Real.exp (-(2 * Δ)) * Real.exp 2 * Real.exp (5 / Real.sqrt t)) *
          (Real.exp (-(2 * X)) * hM X) := by
      have hnn : 0 ≤ epsM * (Real.exp (-(2 * Δ)) * Real.exp 2 * Real.exp (5 / Real.sqrt t)) *
          (Real.exp (-(2 * X)) * hM X) := by
        have := hM_pos hX; unfold epsM; positivity
      exact mul_le_of_le_one_right hnn hg_le1
    have hprod := mul_le_mul hconst hXh (by have := hM_pos hX; positivity) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hprod (by unfold epsM; positivity : (0 : ℝ) ≤ epsM)
    have heq : epsM * (50 * (2 * Real.exp (-((3 / 2) * X)))) =
        (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * X)) := by unfold epsM; ring
    linarith
  · positivity

lemma vSubM_le_one {t Δ : ℝ} (ht : 16 ≤ t) (hΔ : |Δ| ≤ 1 / 4) (z : ℝ) : vSubM t Δ z ≤ 1 := by
  by_cases hX : 0 < z + bM t
  · have h1 := vSubM_le_exp_three_halves ht hΔ z
    have h2 : Real.exp (-((3 / 2) * (z + bM t))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · unfold vSubM; rw [ite_eq_right_iff.mpr (fun h => False.elim (hX h))]; norm_num

/-- Bounds on the barrier shift `delta = bM (t + r) - bM t` for `16 ≤ t`, `7/10 ≤ r ≤ 7/4`. -/
lemma deltaM_bounds {t r : ℝ} (ht : 16 ≤ t) (hr_lo : 7 / 10 ≤ r) (hr_hi : r ≤ 7 / 4) :
    0 < bM (t + r) - bM t ∧
    bM (t + r) - bM t < (3 / 4) * (r / sM t) ∧
    bM (t + r) - bM t ≤ 1 / 8 := by
  set u := Real.sqrt t
  set w := Real.sqrt (t + r)
  have hu4 : 4 ≤ u := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = t + r := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = r := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos, hr_lo]
  have hwu_lt : w - u < r / 8 := by
    have : 8 < w + u := by nlinarith only [hu4, hwu_pos]
    nlinarith only [hwu_prod, this, hr_lo]
  have hs0_ge : 12 ≤ sM t := sM_ge_twelve ht
  have hs0_pos : 0 < sM t := by linarith
  have hs_diff : sM (t + r) - sM t = r - (w - u) := by unfold sM; dsimp only [u, w]; ring
  have hs_gt : sM t < sM (t + r) := by linarith
  have hs1_pos : 0 < sM (t + r) := by linarith
  have hdb_eq : bM (t + r) - bM t = (3 / 4) * Real.log (sM (t + r) / sM t) := by
    unfold bM; rw [Real.log_div (ne_of_gt hs1_pos) (ne_of_gt hs0_pos)]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hdb_eq]; exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hs0_pos).mpr hs_gt))
  · rw [hdb_eq]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
    have hsub : sM (t + r) / sM t - 1 = (r - (w - u)) / sM t := by
      rw [← hs_diff]; field_simp [ne_of_gt hs0_pos]
    have hstrict : (r - (w - u)) / sM t < r / sM t :=
      div_lt_div_of_pos_right (by linarith) hs0_pos
    nlinarith only [hlog, hsub, hstrict]
  · rw [hdb_eq]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
    have hsub : sM (t + r) / sM t - 1 = (r - (w - u)) / sM t := by
      rw [← hs_diff]; field_simp [ne_of_gt hs0_pos]
    have h1 : (r - (w - u)) / sM t ≤ (7 / 4) / 12 := by
      calc (r - (w - u)) / sM t ≤ r / sM t :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hs0_pos)
        _ ≤ (7 / 4) / sM t := div_le_div_of_nonneg_right hr_hi (le_of_lt hs0_pos)
        _ ≤ (7 / 4) / 12 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs0_ge
    linarith

/-! ## Section 4: Uniform Negative-Halfline Boundary Integral (`≤ 0`) -/

lemma hM_nonpos_Icc {u : ℝ} (hu_lo : -2 ≤ u) (hu_hi : u ≤ 0) : hM u ≤ 0 := by
  set α : ℝ := -u / 2
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by linarith : 0 ≤ 1 - α) hα0 (by ring : (1 - α) + α = 1)
  have harg : (1 - α) • (0 : ℝ) + α • (2 : ℝ) = -u := by
    simp only [smul_eq_mul]; dsimp only [α]; ring
  rw [harg] at hconv
  simp only [smul_eq_mul, Real.exp_zero, mul_one] at hconv
  have he2 := exp_2_lt
  unfold hM
  have hu_eq : u = -(2 * α) := by dsimp only [α]; ring
  nlinarith only [hconv, he2, hα0, hu_eq]

lemma hM_le_neg_third {u : ℝ} (hu_lo : -(5 / 4 : ℝ) ≤ u) (hu_hi : u ≤ -(1 / 2)) :
    hM u ≤ -(1 / 3) := by
  set α : ℝ := (-u - 1 / 2) / (3 / 4)
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (1 / 2 : ℝ)) (Set.mem_univ (5 / 4 : ℝ))
    (by linarith : 0 ≤ 1 - α) hα0 (by ring : (1 - α) + α = 1)
  have harg : (1 - α) • (1 / 2 : ℝ) + α • (5 / 4 : ℝ) = -u := by
    simp only [smul_eq_mul]; dsimp only [α]; ring
  rw [harg] at hconv
  simp only [smul_eq_mul] at hconv
  have he1 := exp_half_lt
  have he2 := exp_5_4_lt
  unfold hM
  have hu_eq : u = (1 - α) * (-(1 / 2)) + α * (-(5 / 4)) := by dsimp only [α]; ring
  nlinarith only [hconv, he1, he2, hα0, hα1, hu_eq]

/-- **Uniform Boundary Integral Bound for ALL `vs ∈ [(7/10)*sigma2, (7/4)*sigma2]`:**
For any `v > 0`, `vs ∈ [(7/10)*sigma2, (7/4)*sigma2]`, and `w0 ≥ -1/8`,
`∫ s in {s | w0 - s ≤ 0}, hM (w0 - s) * exp(-((w0 - s - 5/4)^2) / (2 * v)) * phiVar vs s ≤ 0`. -/
lemma bdry_integral_nonposVar {v vs : ℝ} (hv : 0 < v)
    (hvs_lo : (7 / 10) * sigma2 ≤ vs) (hvs_hi : vs ≤ (7 / 4) * sigma2)
    {w0 : ℝ} (hw0 : -(1 / 8) ≤ w0) :
    ∫ s in {s : ℝ | w0 - s ≤ 0},
      hM (w0 - s) * Real.exp (-((w0 - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vs s ≤ 0 := by
  have hvs_pos : 0 < vs := by linarith [sigma2_pos]
  -- Step 1: Change variable u = w0 - s (maps {s | w0 - s ≤ 0} to Iic 0).
  have hchg : ∫ s in {s : ℝ | w0 - s ≤ 0},
        hM (w0 - s) * Real.exp (-((w0 - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vs s =
      ∫ u in Iic (0 : ℝ),
        hM u * Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) * phiVar vs (w0 - u) := by
    have hm1 : MeasurableSet {s : ℝ | w0 - s ≤ 0} :=
      measurableSet_le (measurable_const.sub measurable_id) measurable_const
    rw [← MeasureTheory.integral_indicator hm1,
        ← MeasureTheory.integral_indicator measurableSet_Iic]
    have htr := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ => Set.indicator (Iic (0 : ℝ))
        (fun u => hM u * Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) * phiVar vs (w0 - u)) u)
      volume w0
    rw [← htr]
    congr 1; ext s
    by_cases hs : w0 - s ≤ 0
    · have hs' : w0 ≤ s := by linarith
      simp [Set.indicator, Set.mem_Iic, hs, hs', sub_sub_cancel]
    · have hs' : s < w0 := by linarith
      simp [Set.indicator, Set.mem_Iic, hs, not_le.mpr hs']
  rw [hchg]
  set f : ℝ → ℝ := fun u => hM u * Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) * phiVar vs (w0 - u)
  -- Step 2: Global integrability of f on ℝ (hence IntegrableOn on any measurable set).
  have hf_int : Integrable f volume := by
    have hb : 0 < (2 * vs)⁻¹ := inv_pos.mpr (mul_pos two_pos hvs_pos)
    have h1 : Integrable (fun u : ℝ => |w0 - u| * phiVar vs (w0 - u)) volume := by
      refine (((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_left w0).const_mul
        (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹).congr (ae_of_all _ fun u => ?_)
      dsimp only; unfold phiVar
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      rw [show -(2 * vs)⁻¹ * (w0 - u) ^ 2 = -((w0 - u) ^ 2) / (2 * vs) by ring]
      ring
    have h2 : Integrable (fun u : ℝ => (|w0| + 1 / 4) * phiVar vs (w0 - u)) volume :=
      ((integrable_phiVar hvs_pos).comp_sub_left w0).const_mul (|w0| + 1 / 4)
    have h3 : Integrable (fun u : ℝ => (1 / 4) * Real.exp (-u) * phiVar vs (w0 - u)) volume := by
      refine (((integrable_exp_neg_mul_sq hb).comp_sub_left (w0 - vs)).const_mul
        ((1 / 4) * Real.exp (-w0 + vs / 2) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹)).congr
        (ae_of_all _ fun u => ?_)
      dsimp only; unfold phiVar
      have hexp : -u + (-((w0 - u) ^ 2) / (2 * vs)) =
          (-w0 + vs / 2) + (-(2 * vs)⁻¹ * ((w0 - vs) - u) ^ 2) := by
        field_simp [ne_of_gt hvs_pos]; ring
      calc (1 / 4) * Real.exp (-w0 + vs / 2) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
              Real.exp (-(2 * vs)⁻¹ * ((w0 - vs) - u) ^ 2)
          = (1 / 4) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
              Real.exp ((-w0 + vs / 2) + (-(2 * vs)⁻¹ * ((w0 - vs) - u) ^ 2)) := by
            rw [Real.exp_add (-w0 + vs / 2) (-(2 * vs)⁻¹ * ((w0 - vs) - u) ^ 2)]; ring
        _ = (1 / 4) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
              Real.exp (-u + (-((w0 - u) ^ 2) / (2 * vs))) := by rw [← hexp]
        _ = _ := by rw [Real.exp_add]; ring
    refine ((h1.add h2).add h3).mono'
      (Continuous.aestronglyMeasurable (by dsimp only [f]; unfold hM phiVar; fun_prop))
      (ae_of_all _ fun u => ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _)),
        abs_of_nonneg (phiVar_nonneg hvs_pos _)]
    have he1 : Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have habs : |hM u| ≤ |w0 - u| + (|w0| + 1 / 4) + (1 / 4) * Real.exp (-u) := by
      unfold hM
      have h1' := abs_add_le (u - 1 / 4) ((1 / 4) * Real.exp (-u))
      rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * Real.exp (-u))] at h1'
      have h2' : |u - 1 / 4| ≤ |w0 - u| + (|w0| + 1 / 4) := by
        have ha := abs_add_le (u - w0) (w0 - 1 / 4)
        rw [show u - w0 + (w0 - 1 / 4) = u - 1 / 4 by ring, abs_sub_comm u w0] at ha
        have hb := abs_sub w0 (1 / 4 : ℝ)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hb
        linarith
      linarith
    have hphi_nn := phiVar_nonneg hvs_pos (w0 - u)
    have hdrop : |hM u| * Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) * phiVar vs (w0 - u) ≤
        |hM u| * phiVar vs (w0 - u) := by
      have : 0 ≤ |hM u| * phiVar vs (w0 - u) := mul_nonneg (abs_nonneg _) hphi_nn
      linarith [mul_le_of_le_one_right this he1,
        show |hM u| * Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) * phiVar vs (w0 - u) =
          |hM u| * phiVar vs (w0 - u) * Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) by ring]
    have hmul := mul_le_mul_of_nonneg_right habs hphi_nn
    simp only [Pi.add_apply]; linarith
  -- Step 3: Split Iic 0 = Iic (-2) ∪ Ioc (-2) 0
  have hunion : Iic (0 : ℝ) = Iic (-2 : ℝ) ∪ Ioc (-2 : ℝ) 0 :=
    (Set.Iic_union_Ioc_eq_Iic (by norm_num : (-2 : ℝ) ≤ 0)).symm
  have hdisj : Disjoint (Iic (-2 : ℝ)) (Ioc (-2 : ℝ) 0) :=
    Set.disjoint_left.mpr fun u hu1 hu2 => not_lt.mpr hu1 hu2.1
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    hf_int.integrableOn hf_int.integrableOn]
  set Cfac : ℝ := Real.exp (-(25 / 4) / (2 * v)) * phiVar vs (w0 + 5 / 4)
  have hCfac_nn : 0 ≤ Cfac := mul_nonneg (le_of_lt (Real.exp_pos _)) (phiVar_nonneg hvs_pos _)
  -- Step 4: Upper bound on Iic (-2) ≤ (25 / 119) * Cfac
  set lam : ℝ := 3 / (2 * vs) - 1
  have hvs_num : vs < 60652 / 100000 := by
    have := sigma2_lt; nlinarith only [hvs_hi, this]
  have hlam_ge : (7 / 5 : ℝ) < lam := by
    dsimp only [lam]
    have : (12 / 5 : ℝ) < 3 / (2 * vs) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith only [hvs_num]
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hexp_tail_le : Real.exp (2 - 9 / (8 * vs)) ≤ 20 / 17 := by
    have h9 : (37 / 20 : ℝ) < 9 / (8 * vs) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith only [hvs_num]
    have h1 : Real.exp (2 - 9 / (8 * vs)) ≤ Real.exp (3 / 20) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (3 / 20 : ℝ) ≤ (1 - 3 / 20 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
    norm_num at h2; linarith
  have hI1 : ∫ u in Iic (-2 : ℝ), f u ≤ (25 / 119) * Cfac := by
    have hdom_int : IntegrableOn (fun u : ℝ =>
        (Cfac * ((1 / 4) * Real.exp (2 - 9 / (8 * vs)) * Real.exp (2 * lam))) *
          Real.exp (lam * u)) (Iic (-2 : ℝ)) volume :=
      (integrableOn_exp_mul_Iic hlam_pos (-2 : ℝ)).const_mul _
    have hpt : ∀ u ∈ Iic (-2 : ℝ), f u ≤
        (Cfac * ((1 / 4) * Real.exp (2 - 9 / (8 * vs)) * Real.exp (2 * lam))) *
          Real.exp (lam * u) := by
      intro u hu
      have hu2 : u ≤ -2 := hu
      dsimp only [f]
      have hh : hM u ≤ (1 / 4) * Real.exp (-u) := by unfold hM; linarith
      have hg : Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) ≤ Real.exp (-(25 / 4) / (2 * v)) := by
        apply Real.exp_le_exp.mpr; rw [neg_div, neg_div]
        have hsq : (25 / 4 : ℝ) ≤ (u - 5 / 4) ^ 2 := by nlinarith only [hu2]
        linarith [div_le_div_of_nonneg_right hsq (le_of_lt (mul_pos two_pos hv))]
      have hquad : 9 / 4 + 3 * (-2 - u) ≤ (w0 - u) ^ 2 - (w0 + 5 / 4) ^ 2 := by
        have hfac : (w0 - u) ^ 2 - (w0 + 5 / 4) ^ 2 = (-(5 / 4) - u) * (2 * w0 + 5 / 4 - u) := by
          ring
        rw [hfac]; nlinarith only [hw0, hu2]
      have hphi_le : phiVar vs (w0 - u) ≤
          phiVar vs (w0 + 5 / 4) * Real.exp (-(9 / (8 * vs))) *
            Real.exp (-((3 / (2 * vs)) * (-2 - u))) := by
        unfold phiVar
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        have hdiv := div_le_div_of_nonneg_right hquad (le_of_lt (mul_pos two_pos hvs_pos))
        have heq1 : (9 / 4 + 3 * (-2 - u)) / (2 * vs) =
            9 / (8 * vs) + (3 / (2 * vs)) * (-2 - u) := by
          field_simp [ne_of_gt hvs_pos]; ring
        have heq2 : ((w0 - u) ^ 2 - (w0 + 5 / 4) ^ 2) / (2 * vs) =
            (w0 - u) ^ 2 / (2 * vs) - (w0 + 5 / 4) ^ 2 / (2 * vs) := sub_div _ _ _
        rw [heq1, heq2] at hdiv; rw [neg_div, neg_div]; linarith
      have hstep1 : hM u * Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) * phiVar vs (w0 - u) ≤
          (1 / 4) * Real.exp (-u) * Real.exp (-(25 / 4) / (2 * v)) * phiVar vs (w0 - u) := by
        have h1 := mul_le_mul_of_nonneg_right hh
          (le_of_lt (Real.exp_pos (-((u - 5 / 4) ^ 2) / (2 * v))))
        have h2 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (1 / 4 : ℝ) * Real.exp (-u))
        exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (phiVar_nonneg hvs_pos _)
      have hstep2 := mul_le_mul_of_nonneg_left hphi_le
        (by positivity : 0 ≤ (1 / 4 : ℝ) * Real.exp (-u) * Real.exp (-(25 / 4) / (2 * v)))
      have halg : (1 / 4 : ℝ) * Real.exp (-u) * Real.exp (-(25 / 4) / (2 * v)) *
            (phiVar vs (w0 + 5 / 4) * Real.exp (-(9 / (8 * vs))) *
              Real.exp (-((3 / (2 * vs)) * (-2 - u)))) =
          (Cfac * ((1 / 4) * Real.exp (2 - 9 / (8 * vs)) * Real.exp (2 * lam))) *
            Real.exp (lam * u) := by
        dsimp only [Cfac]
        have hexp_eq : Real.exp (-u) * Real.exp (-(9 / (8 * vs))) *
              Real.exp (-((3 / (2 * vs)) * (-2 - u))) =
            Real.exp (2 - 9 / (8 * vs)) * Real.exp (2 * lam) * Real.exp (lam * u) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; dsimp only [lam]; ring
        calc (1 / 4 : ℝ) * Real.exp (-u) * Real.exp (-(25 / 4) / (2 * v)) *
                (phiVar vs (w0 + 5 / 4) * Real.exp (-(9 / (8 * vs))) *
                  Real.exp (-((3 / (2 * vs)) * (-2 - u))))
            = Real.exp (-(25 / 4) / (2 * v)) * phiVar vs (w0 + 5 / 4) * (1 / 4) *
                (Real.exp (-u) * Real.exp (-(9 / (8 * vs))) *
                  Real.exp (-((3 / (2 * vs)) * (-2 - u)))) := by ring
          _ = Real.exp (-(25 / 4) / (2 * v)) * phiVar vs (w0 + 5 / 4) * (1 / 4) *
                (Real.exp (2 - 9 / (8 * vs)) * Real.exp (2 * lam) * Real.exp (lam * u)) := by
              rw [hexp_eq]
          _ = _ := by ring
      linarith
    have hmono := MeasureTheory.setIntegral_mono_on hf_int.integrableOn hdom_int
      measurableSet_Iic hpt
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic hlam_pos (-2 : ℝ)] at hmono
    have hcancel : Real.exp (2 * lam) * (Real.exp (lam * (-2)) / lam) = 1 / lam := by
      rw [mul_div_assoc', ← Real.exp_add, show 2 * lam + lam * (-2) = 0 by ring, Real.exp_zero]
    have hrew : Cfac * ((1 / 4) * Real.exp (2 - 9 / (8 * vs)) * Real.exp (2 * lam)) *
          (Real.exp (lam * (-2)) / lam) =
        Cfac * ((1 / 4) * Real.exp (2 - 9 / (8 * vs)) * (1 / lam)) := by
      calc Cfac * ((1 / 4) * Real.exp (2 - 9 / (8 * vs)) * Real.exp (2 * lam)) *
              (Real.exp (lam * (-2)) / lam)
          = Cfac * ((1 / 4) * Real.exp (2 - 9 / (8 * vs)) *
              (Real.exp (2 * lam) * (Real.exp (lam * (-2)) / lam))) := by ring
        _ = _ := by rw [hcancel]
    rw [hrew] at hmono
    have hlam_inv : 1 / lam ≤ 5 / 7 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7 / 5) (le_of_lt hlam_ge)
      norm_num at this; rwa [one_div]
    have hcoeff : (1 / 4 : ℝ) * Real.exp (2 - 9 / (8 * vs)) * (1 / lam) ≤ 25 / 119 := by
      have hm := mul_le_mul hexp_tail_le hlam_inv (by positivity) (by norm_num)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcoeff hCfac_nn
    linarith
  -- Step 5: Upper bound on Ioc (-2) 0 ≤ -(1 / 4) * Cfac via rectangle Ioc (-5/4) (-1/2)
  have hI2 : ∫ u in Ioc (-2 : ℝ) 0, f u ≤ -(1 / 4) * Cfac := by
    set R : Set ℝ := Ioc (-(5 / 4) : ℝ) (-(1 / 2))
    set g : ℝ → ℝ := Set.indicator R (fun _ => -(1 / 3) * Cfac)
    have hR_sub : R ⊆ Ioc (-2 : ℝ) 0 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hg_int : IntegrableOn g (Ioc (-2 : ℝ) 0) volume := by
      dsimp only [g]
      exact (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).indicator
        measurableSet_Ioc
    have hpt : ∀ u ∈ Ioc (-2 : ℝ) 0, f u ≤ g u := by
      intro u hu
      dsimp only [g, Set.indicator]
      split_ifs with hR
      · dsimp only [f]
        have hh := hM_le_neg_third (le_of_lt hR.1) hR.2
        have hg_ge : Real.exp (-(25 / 4) / (2 * v)) ≤ Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) := by
          apply Real.exp_le_exp.mpr; rw [neg_div, neg_div]
          have hsq : (u - 5 / 4) ^ 2 ≤ 25 / 4 := by nlinarith only [hR.1, hR.2]
          linarith [div_le_div_of_nonneg_right hsq (le_of_lt (mul_pos two_pos hv))]
        have hphi_ge : phiVar vs (w0 + 5 / 4) ≤ phiVar vs (w0 - u) := by
          unfold phiVar
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          have hsq : (w0 - u) ^ 2 ≤ (w0 + 5 / 4) ^ 2 := by nlinarith only [hw0, hR.1, hR.2]
          rw [neg_div, neg_div]
          linarith [div_le_div_of_nonneg_right hsq (le_of_lt (mul_pos two_pos hvs_pos))]
        have hprod_ge : Cfac ≤ Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) * phiVar vs (w0 - u) :=
          mul_le_mul hg_ge hphi_ge (phiVar_nonneg hvs_pos _) (le_of_lt (Real.exp_pos _))
        have hstep1 : hM u * (Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) * phiVar vs (w0 - u)) ≤
            (-(1 / 3)) * (Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) * phiVar vs (w0 - u)) :=
          mul_le_mul_of_nonneg_right hh
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (phiVar_nonneg hvs_pos _))
        nlinarith only [hstep1, hprod_ge]
      · dsimp only [f]
        have hh := hM_nonpos_Icc (le_of_lt hu.1) hu.2
        have hpos : 0 ≤ Real.exp (-((u - 5 / 4) ^ 2) / (2 * v)) * phiVar vs (w0 - u) :=
          mul_nonneg (le_of_lt (Real.exp_pos _)) (phiVar_nonneg hvs_pos _)
        have := mul_nonpos_of_nonpos_of_nonneg hh hpos
        linarith
    have hmono := MeasureTheory.setIntegral_mono_on hf_int.integrableOn hg_int
      measurableSet_Ioc hpt
    have hg_val : ∫ u in Ioc (-2 : ℝ) 0, g u = -(1 / 4) * Cfac := by
      dsimp only [g]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr hR_sub, MeasureTheory.setIntegral_const]
      dsimp only [R]
      rw [Measure.real_def, Real.volume_Ioc, show (-(1 / 2) : ℝ) - -(5 / 4) = 3 / 4 by ring,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      ring
    linarith
  nlinarith only [hI1, hI2, hCfac_nn]

/-! ## Section 5: Closed-Form Inhomogeneous Step Inequality (`r ∈ [7/10, 7/4]`, `t ≥ 16`) -/

/-- Key Term 1 algebraic margin for arbitrary step ratio `r ∈ [7/10, 7/4]` and `t ≥ 16`:
`5*(1/√t - 1/√(t+r)) - (3/2)*ln((s0+r)/s1) - δ/vp - δ^2/(2*vp) ≥ 0`. -/
lemma term1_log_margin_nonnegVar {t r : ℝ} (ht : 16 ≤ t) (hr_lo : 7 / 10 ≤ r) (hr_hi : r ≤ 7 / 4) :
    0 ≤ 5 * (1 / Real.sqrt t - 1 / Real.sqrt (t + r)) -
      (3 / 2) * Real.log ((sM t + r) / sM (t + r)) -
      (bM (t + r) - bM t) / (vM t + r * sigma2) -
      (bM (t + r) - bM t) ^ 2 / (2 * (vM t + r * sigma2)) := by
  set u := Real.sqrt t
  set w := Real.sqrt (t + r)
  have hu4 : 4 ≤ u := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = t + r := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = r := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos, hr_lo]
  have hwu_le : w - u ≤ r / (2 * u) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hwu_prod, hwu_pos]
  have hw_le : w ≤ (17 / 16) * u := by
    have hsq : w ^ 2 ≤ ((17 / 16) * u) ^ 2 := by nlinarith only [hu_sq, hw_sq, hr_hi, hu4]
    nlinarith only [hsq, hu_pos, hw_pos]
  set s0 := sM t
  set s1 := sM (t + r)
  set sp := s0 + r
  set vp := vM t + r * sigma2
  set delta := bM (t + r) - bM t
  have hs0_ge : 12 ≤ s0 := sM_ge_twelve ht
  have hs0_pos : 0 < s0 := by linarith
  have hs0_eq : s0 = u ^ 2 - u := by dsimp only [s0, sM, u]; rw [hu_sq]
  have hs0_lb : (3 / 4 : ℝ) * u ^ 2 ≤ s0 := by rw [hs0_eq]; nlinarith only [hu4]
  have hsp_sub : sp - s1 = w - u := by dsimp only [sp, s0, s1, sM, u, w]; ring
  have hs1_gt : s0 < s1 := by
    have h1 : s1 - s0 = r - (w - u) := by dsimp only [s1, s0, sM, u, w]; ring
    have h2 : w - u < r := by
      have : r / (2 * u) ≤ r / 8 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      linarith
    linarith
  have hs1_pos : 0 < s1 := by linarith
  have hsp_pos : 0 < sp := by linarith
  have hvp_eq : vp = sigma2 * sp := by dsimp only [vp, vM, sp, s0]; ring
  have hvp_pos : 0 < vp := by rw [hvp_eq]; exact mul_pos sigma2_pos hsp_pos
  have ⟨hd_pos, hd_lt, hd_8⟩ := deltaM_bounds ht hr_lo hr_hi
  -- Term 1 positive gain: 5 * (1/u - 1/w) ≥ (25/11) * r / u^3
  have hpos_gain : (25 / 11 : ℝ) * r / u ^ 3 ≤ 5 * (1 / u - 1 / w) := by
    have heq : 1 / u - 1 / w = r / (u * w * (w + u)) := by
      have hwu_sum : 0 < w + u := by linarith
      rw [← hwu_prod]; field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos, ne_of_gt hwu_sum]
    rw [heq]
    have hden : u * w * (w + u) ≤ (11 / 5) * u ^ 3 := by
      have h1 : w + u ≤ (33 / 16) * u := by linarith
      have h2 := mul_le_mul hw_le h1 (by linarith) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hu_pos)
      have hnum : u * ((17 / 16) * u * ((33 / 16) * u)) ≤ (11 / 5) * u ^ 3 := by
        have : 0 ≤ u ^ 3 := by positivity
        nlinarith only [this]
      linarith [show u * (w * (w + u)) = u * w * (w + u) by ring]
    have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ r)
      (by positivity : 0 < u * w * (w + u)) hden
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 5)
    have hsimp : 5 * (r / ((11 / 5) * u ^ 3)) = (25 / 11) * r / u ^ 3 := by
      field_simp [ne_of_gt hu_pos]; ring
    linarith
  -- Term 2 log loss: (3/2) * log(sp / s1) ≤ r / u^3
  have hlog_loss : (3 / 2 : ℝ) * Real.log (sp / s1) ≤ r / u ^ 3 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hsp_pos hs1_pos)
    have hsub : sp / s1 - 1 = (w - u) / s1 := by rw [← hsp_sub]; field_simp [ne_of_gt hs1_pos]
    have h1 : (w - u) / s1 ≤ (r / (2 * u)) / ((3 / 4) * u ^ 2) := by
      calc (w - u) / s1 ≤ (r / (2 * u)) / s1 :=
            div_le_div_of_nonneg_right hwu_le (le_of_lt hs1_pos)
        _ ≤ (r / (2 * u)) / ((3 / 4) * u ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : (3 / 2 : ℝ) * ((r / (2 * u)) / ((3 / 4) * u ^ 2)) = r / u ^ 3 := by
      field_simp [ne_of_gt hu_pos]; ring
    nlinarith only [hlog, hsub, h1, h2]
  -- Term 3: delta / vp ≤ (30 / 31) * r / u^3
  have hdv_loss : delta / vp ≤ (30 / 31 : ℝ) * r / u ^ 3 := by
    have h1 : delta / vp ≤ ((3 / 4) * (r / s0)) / vp :=
      div_le_div_of_nonneg_right (le_of_lt hd_lt) (le_of_lt hvp_pos)
    have hvp_lb : sigma2 * s0 ≤ vp := by
      rw [hvp_eq]; have := sigma2_pos; dsimp only [sp]; nlinarith only [this, hr_lo]
    have h2 : ((3 / 4) * (r / s0)) / vp ≤ (3 * r) / (4 * sigma2 * s0 ^ 2) := by
      calc ((3 / 4) * (r / s0)) / vp
          ≤ ((3 / 4) * (r / s0)) / (sigma2 * s0) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos sigma2_pos hs0_pos) hvp_lb
        _ = (3 * r) / (4 * sigma2 * s0 ^ 2) := by
            field_simp [ne_of_gt hs0_pos, ne_of_gt sigma2_pos]
    have hden_lb : (31 / 10 : ℝ) * u ^ 3 ≤ 4 * sigma2 * s0 ^ 2 := by
      have hs0_sq : (9 / 16 : ℝ) * u ^ 4 ≤ s0 ^ 2 := by nlinarith only [hs0_lb, hu_pos]
      have hs2 := sigma2_gt
      have hmul : 4 * (34657 / 100000 : ℝ) * ((9 / 16) * u ^ 4) ≤ 4 * sigma2 * s0 ^ 2 := by
        have hm := mul_le_mul (le_of_lt hs2) hs0_sq (by positivity) (by positivity)
        linarith
      have hu4_ge : 4 * u ^ 3 ≤ u ^ 4 := by
        have : 0 ≤ u ^ 3 := by positivity
        nlinarith only [hu4, this]
      have hu3_nn : 0 ≤ u ^ 3 := by positivity
      nlinarith only [hmul, hu4_ge, hu3_nn]
    have h3 : (3 * r) / (4 * sigma2 * s0 ^ 2) ≤ (3 * r) / ((31 / 10) * u ^ 3) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hden_lb
    have h4 : (3 * r) / ((31 / 10) * u ^ 3) = (30 / 31) * r / u ^ 3 := by
      field_simp [ne_of_gt hu_pos]; norm_num
    linarith
  -- Term 4: delta^2 / (2 * vp) = (delta / 2) * (delta / vp) ≤ (1 / 16) * ((30/31) * r / u^3)
  have hd2_loss : delta ^ 2 / (2 * vp) ≤ (15 / 248 : ℝ) * r / u ^ 3 := by
    have hrew : delta ^ 2 / (2 * vp) = (delta / 2) * (delta / vp) := by
      field_simp [ne_of_gt hvp_pos]
    rw [hrew]
    have h1 := mul_le_mul (by linarith : delta / 2 ≤ 1 / 16) hdv_loss
      (div_nonneg (le_of_lt hd_pos) (le_of_lt hvp_pos)) (by norm_num)
    have h2 : (1 / 16 : ℝ) * ((30 / 31) * r / u ^ 3) = (15 / 248) * r / u ^ 3 := by ring
    linarith
  have hru3_nn : 0 ≤ r / u ^ 3 := by positivity
  have hfin : (1 + 30 / 31 + 15 / 248 : ℝ) * (r / u ^ 3) ≤ (25 / 11) * (r / u ^ 3) := by
    nlinarith only [hru3_nn]
  have h1' : (25 / 11 : ℝ) * r / u ^ 3 = (25 / 11) * (r / u ^ 3) := by ring
  have h2' : (30 / 31 : ℝ) * r / u ^ 3 = (30 / 31) * (r / u ^ 3) := by ring
  have h3' : (15 / 248 : ℝ) * r / u ^ 3 = (15 / 248) * (r / u ^ 3) := by ring
  linarith

/-- Key Term 1 algebraic inequality on `X ∈ (0, 1/4]` for `t ≥ 16, r ∈ [7/10, 7/4]`:
`exp(5*(1/√t - 1/√(t+r)) + (25/16)*(1/(2*v1) - 1/(2*vp))) - 1 ≤ 4*(r/s0 - delta)`. -/
lemma term1_smallX_ratio_leVar {t r : ℝ} (ht : 16 ≤ t) (hr_lo : 7 / 10 ≤ r) (hr_hi : r ≤ 7 / 4) :
    Real.exp (5 * (1 / Real.sqrt t - 1 / Real.sqrt (t + r)) +
      (25 / 16) * (1 / (2 * vM (t + r)) - 1 / (2 * (vM t + r * sigma2)))) - 1 ≤
    4 * (r / sM t - (bM (t + r) - bM t)) := by
  set u := Real.sqrt t
  set w := Real.sqrt (t + r)
  have hu4 : 4 ≤ u := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = t + r := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = r := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos, hr_lo]
  have hwu_le : w - u ≤ r / (2 * u) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hwu_prod, hwu_pos]
  set s0 := sM t
  set s1 := sM (t + r)
  set sp := s0 + r
  have hs0_ge : 12 ≤ s0 := sM_ge_twelve ht
  have hs0_pos : 0 < s0 := by linarith
  have hs0_eq : s0 = u ^ 2 - u := by dsimp only [s0, sM, u]; rw [hu_sq]
  have hsp_sub : sp - s1 = w - u := by dsimp only [sp, s0, s1, sM, u, w]; ring
  have hs1_gt : s0 < s1 := by
    have h1 : s1 - s0 = r - (w - u) := by dsimp only [s1, s0, sM, u, w]; ring
    have h2 : w - u < r := by
      have : r / (2 * u) ≤ r / 8 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      linarith
    linarith
  have hs1_pos : 0 < s1 := by linarith
  have hsp_pos : 0 < sp := by linarith
  have h1 : 5 * (1 / u - 1 / w) ≤ 5 * r / (2 * u ^ 3) := by
    have heq : 1 / u - 1 / w = (w - u) / (u * w) := by field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
    rw [heq]
    have ha : (w - u) / (u * w) ≤ (r / (2 * u)) / (u * w) :=
      div_le_div_of_nonneg_right hwu_le (by positivity)
    have hb : (r / (2 * u)) / (u * w) ≤ r / (2 * u ^ 3) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1' : u ^ 2 ≤ u * w := by nlinarith only [hu_pos, hwu_pos]
      have h2' : 2 * u ^ 3 ≤ 2 * u * (u * w) := by nlinarith only [h1', hu_pos]
      nlinarith only [h2', hr_lo]
    have h5eq : 5 * (r / (2 * u ^ 3)) = 5 * r / (2 * u ^ 3) := by ring
    linarith
  have h2 : (25 / 16 : ℝ) * (1 / (2 * vM (t + r)) - 1 / (2 * (vM t + r * sigma2))) ≤
      r / (2 * u ^ 3) := by
    have hvp_eq : vM t + r * sigma2 = sigma2 * sp := by unfold vM; dsimp only [sp, s0]; ring
    have hv1_eq : vM (t + r) = sigma2 * s1 := rfl
    rw [hvp_eq, hv1_eq]
    have hs2 := sigma2_pos
    have hdiff : 1 / (2 * (sigma2 * s1)) - 1 / (2 * (sigma2 * sp)) =
        (w - u) / (2 * sigma2 * s1 * sp) := by
      rw [← hsp_sub]; field_simp [ne_of_gt hs2, ne_of_gt hs1_pos, ne_of_gt hsp_pos]
    rw [hdiff]
    have ha : (w - u) / (2 * sigma2 * s1 * sp) ≤ (r / (2 * u)) / (2 * sigma2 * s0 * s0) := by
      have hden : 2 * sigma2 * s0 * s0 ≤ 2 * sigma2 * s1 * sp := by
        have h1' : s0 ≤ s1 := le_of_lt hs1_gt
        have h2' : s0 ≤ sp := by dsimp only [sp]; linarith
        have := mul_le_mul h1' h2' (le_of_lt hs0_pos) (le_of_lt hs1_pos)
        nlinarith only [this, hs2]
      calc (w - u) / (2 * sigma2 * s1 * sp)
          ≤ (r / (2 * u)) / (2 * sigma2 * s1 * sp) :=
            div_le_div_of_nonneg_right hwu_le (by positivity)
        _ ≤ (r / (2 * u)) / (2 * sigma2 * s0 * s0) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hb : (25 / 16 : ℝ) * ((r / (2 * u)) / (2 * sigma2 * s0 * s0)) ≤ r / (2 * u ^ 3) := by
      rw [div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hs0_lb : (3 / 4 : ℝ) * u ^ 2 ≤ s0 := by rw [hs0_eq]; nlinarith only [hu4]
      have hs0_sq : (9 / 16 : ℝ) * u ^ 4 ≤ s0 * s0 := by nlinarith only [hs0_lb, hu_pos]
      have hs2_gt := sigma2_gt
      have hmul : (34657 / 100000 : ℝ) * ((9 / 16) * u ^ 4) ≤ sigma2 * (s0 * s0) :=
        mul_le_mul (le_of_lt hs2_gt) hs0_sq (by positivity) (by positivity)
      have hu3_nn : 0 ≤ u ^ 3 := by positivity
      have hu5 : 16 * u ^ 3 ≤ u ^ 5 := by
        have : 16 ≤ u ^ 2 := by nlinarith only [hu4]
        nlinarith only [this, hu3_nn]
      have hstep : (25 / 16 : ℝ) * (2 * u ^ 3) ≤
          4 * u * ((34657 / 100000) * ((9 / 16) * u ^ 4)) := by
        have hrew5 : 4 * u * ((34657 / 100000 : ℝ) * ((9 / 16) * u ^ 4)) =
            (4 * (34657 / 100000) * (9 / 16)) * u ^ 5 := by ring
        rw [hrew5]; nlinarith only [hu5, hu3_nn]
      have hstep_r := mul_le_mul_of_nonneg_left hstep (by linarith : 0 ≤ r)
      have halg : r * (2 * u * (2 * sigma2 * s0 * s0)) =
          r * (4 * u * (sigma2 * (s0 * s0))) := by ring
      have hmul_r : r * (4 * u * ((34657 / 100000) * ((9 / 16) * u ^ 4))) ≤
          r * (4 * u * (sigma2 * (s0 * s0))) := by
        have : 0 ≤ r * (4 * u) := by positivity
        nlinarith only [hmul, this]
      have hlhs : 25 / 16 * r * (2 * u ^ 3) = r * ((25 / 16) * (2 * u ^ 3)) := by ring
      linarith
    linarith
  set E : ℝ := 5 * (1 / u - 1 / w) +
    (25 / 16) * (1 / (2 * vM (t + r)) - 1 / (2 * (vM t + r * sigma2)))
  have hE_le : E ≤ 3 * r / u ^ 3 := by
    have hsum3 : 5 * r / (2 * u ^ 3) + r / (2 * u ^ 3) = 3 * r / u ^ 3 := by ring
    dsimp only [E]; linarith
  have hE_lt : E ≤ 1 / 10 := by
    have hu2 : 16 ≤ u ^ 2 := by nlinarith only [hu4]
    have hu3 : (64 : ℝ) ≤ u ^ 3 := by nlinarith only [hu4, hu2]
    have h1' : 3 * r / u ^ 3 ≤ 3 * (7 / 4) / 64 := by
      calc 3 * r / u ^ 3 ≤ 3 * (7 / 4) / u ^ 3 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 3 * (7 / 4) / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu3
    linarith
  have hE_nn : 0 ≤ E := by
    have ha : 0 ≤ 1 / u - 1 / w := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hu_pos (by linarith)
    have hb : 0 ≤ 1 / (2 * vM (t + r)) - 1 / (2 * (vM t + r * sigma2)) := by
      rw [sub_nonneg]
      apply one_div_le_one_div_of_le (by linarith [vM_pos (by linarith : (16 : ℝ) ≤ t + r)])
      have : vM (t + r) ≤ vM t + r * sigma2 := by
        unfold vM; have : sM (t + r) ≤ sM t + r := by dsimp only [s1, s0] at hsp_sub; linarith
        nlinarith only [this, sigma2_pos]
      linarith
    dsimp only [E]; positivity
  have hexp_sub : Real.exp E - 1 ≤ (10 / 9) * E := by
    have h1' : Real.exp E ≤ (1 - E)⁻¹ := exp_le_inv_one_sub (by linarith)
    have hpos : 0 < 1 - E := by linarith
    have h2' : (1 - E)⁻¹ - 1 = E / (1 - E) := by field_simp [ne_of_gt hpos]; ring
    have h3' : E / (1 - E) ≤ (10 / 9) * E := by
      rw [div_le_iff₀ hpos]; nlinarith only [hE_lt, hE_nn]
    linarith
  have h4d : r / s0 ≤ 4 * (r / s0 - (bM (t + r) - bM t)) := by
    have ⟨_, hd_lt, _⟩ := deltaM_bounds ht hr_lo hr_hi
    change bM (t + r) - bM t < (3 / 4) * (r / s0) at hd_lt
    linarith
  have hs0_le : s0 ≤ u ^ 2 := by rw [hs0_eq]; linarith
  have hu_comp : (10 / 9 : ℝ) * (3 * r / u ^ 3) ≤ r / s0 := by
    have h1' : r / u ^ 2 ≤ r / s0 :=
      div_le_div_of_nonneg_left (by linarith) hs0_pos hs0_le
    have h2' : (10 / 9 : ℝ) * (3 * r / u ^ 3) ≤ r / u ^ 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ r * u ^ 2 := by positivity
      nlinarith only [hu4, this]
    linarith
  linarith

/-- Key Term 2 uniform `+4%` surplus for ALL `t ≥ 16`, `r ∈ [7/10, 7/4]`, and `X > 0`. -/
lemma term2_surplus_geVar {t r : ℝ} (ht : 16 ≤ t) (hr_lo : 7 / 10 ≤ r) (hr_hi : r ≤ 7 / 4)
    {X : ℝ} (hX : 0 < X) :
    (104 / 100 : ℝ) * ((sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ *
        Real.exp (5 / Real.sqrt (t + r)) * (1 / 4) * Real.exp (-X) *
        Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r)))) ≤
      (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
        ((1 / 4 : ℝ) * Real.sqrt (vM t / (vM t + r * sigma2)) *
          Real.exp (-(X - (bM (t + r) - bM t)) +
            (r * sigma2 / (vM t + r * sigma2)) * (X - (bM (t + r) - bM t) - 5 / 4) +
            (r * sigma2 / 2) * (vM t / (vM t + r * sigma2))) *
          Real.exp (-((X - (bM (t + r) - bM t) - 5 / 4) ^ 2) / (2 * (vM t + r * sigma2)))) := by
  set u := Real.sqrt t
  set w := Real.sqrt (t + r)
  have hu4 : 4 ≤ u := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = t + r := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = r := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos, hr_lo]
  have hwu_lt : w - u < r / 8 := by
    have : 8 < w + u := by nlinarith only [hu4, hwu_pos]
    nlinarith only [hwu_prod, this, hr_lo]
  set s0 := sM t
  set s1 := sM (t + r)
  set sp := s0 + r
  set v0 := vM t
  set v1 := vM (t + r)
  set vs := r * sigma2
  set vp := v0 + vs
  set delta := bM (t + r) - bM t
  set W := X - 5 / 4
  have hs0_ge : 12 ≤ s0 := sM_ge_twelve ht
  have hs0_pos : 0 < s0 := by linarith
  have hs1_pos : 0 < s1 := sM_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hv0_pos : 0 < v0 := vM_pos ht
  have hv1_pos : 0 < v1 := vM_pos (by linarith)
  have hvs_pos : 0 < vs := mul_pos (by linarith) sigma2_pos
  have hvp_pos : 0 < vp := by linarith
  have hs1_eq_diff : s1 = s0 + (r - (w - u)) := by dsimp only [s1, s0, sM, u, w]; ring
  have hvp_eq : vp = sigma2 * sp := by dsimp only [vp, v0, vM, vs, sp, s0]; ring
  have hv1_lt_vp : v1 < vp := by
    rw [hvp_eq]; change sigma2 * s1 < sigma2 * sp
    have : s1 < sp := by dsimp only [sp]; linarith
    nlinarith only [this, sigma2_pos]
  -- Step 1: Prefactor ratio (s1*√s1)⁻¹ ≤ (s0*√s0)⁻¹ * √(v0/vp) (since s1^3 ≥ s0^2 * sp)
  have hpref_ge1 : (s1 * Real.sqrt s1)⁻¹ ≤ (s0 * Real.sqrt s0)⁻¹ * Real.sqrt (v0 / vp) := by
    have hrat : v0 / vp = s0 / sp := by
      rw [hvp_eq]; dsimp only [v0, vM, s0]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
    rw [hrat, Real.sqrt_div (le_of_lt hs0_pos)]
    have hsq_ge : s0 ^ 2 * sp ≤ s1 ^ 3 := by
      have hs1_lb : s0 + (7 / 8) * r ≤ s1 := by linarith
      have h1 : (s0 + (7 / 8) * r) ^ 3 ≤ s1 ^ 3 := pow_le_pow_left₀ (by linarith) hs1_lb 3
      have h2 : s0 ^ 2 * (s0 + r) ≤ (s0 + (7 / 8) * r) ^ 3 := by
        have hr_pos : 0 ≤ r := by linarith
        nlinarith only [hs0_pos, hr_pos, sq_nonneg r, sq_nonneg s0]
      dsimp only [sp]; linarith
    have hrt : s0 * Real.sqrt sp ≤ s1 * Real.sqrt s1 := by
      have hsq : (s0 * Real.sqrt sp) ^ 2 ≤ (s1 * Real.sqrt s1) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hsp_pos), Real.sq_sqrt (le_of_lt hs1_pos)]
        nlinarith only [hsq_ge]
      have hl : 0 ≤ s0 * Real.sqrt sp := by positivity
      have hr : 0 ≤ s1 * Real.sqrt s1 := by positivity
      nlinarith only [hsq, hl, hr]
    have hsp_ne : Real.sqrt sp ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsp_pos)
    have hrew : (s0 * Real.sqrt s0)⁻¹ * (Real.sqrt s0 / Real.sqrt sp) = (s0 * Real.sqrt sp)⁻¹ := by
      field_simp [ne_of_gt hs0_pos, ne_of_gt (Real.sqrt_pos.mpr hs0_pos), hsp_ne]
    rw [hrew]
    exact inv_anti₀ (by positivity) hrt
  -- Step 2: Amplitude ratio exp(5/u) ≥ exp(5/w)
  have hamp_ge : Real.exp (5 / w) ≤ Real.exp (5 / u) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) hu_pos (by linarith))
  -- Step 3: Exponential gain ≥ 4/100
  have ⟨hd_pos, _, hd_8⟩ := deltaM_bounds ht hr_lo hr_hi
  have hexp_gain : 4 / 100 ≤
      (-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp) -
        (W - delta) ^ 2 / (2 * vp)) - (-X - W ^ 2 / (2 * v1)) := by
    have hquad : -((5 / 4) * delta / vp) - delta ^ 2 / (2 * vp) ≤
        W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp) := by
      have hp : 0 < 1 / (2 * v1) - 1 / (2 * vp) := by
        rw [sub_pos]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hrew : W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp) =
          (1 / (2 * v1) - 1 / (2 * vp)) * W ^ 2 + (delta / vp) * W - delta ^ 2 / (2 * vp) := by
        field_simp [ne_of_gt hv1_pos, ne_of_gt hvp_pos]; ring
      rw [hrew]
      have hW_lb : -(5 / 4 : ℝ) ≤ W := by dsimp only [W]; linarith
      have hlin : -((5 / 4) * delta / vp) ≤ (delta / vp) * W := by
        have := mul_le_mul_of_nonneg_left hW_lb (div_nonneg (le_of_lt hd_pos) (le_of_lt hvp_pos))
        linarith [show (delta / vp) * (-(5 / 4)) = -((5 / 4) * delta / vp) by ring]
      have hsq_nn : 0 ≤ (1 / (2 * v1) - 1 / (2 * vp)) * W ^ 2 :=
        mul_nonneg (le_of_lt hp) (sq_nonneg W)
      linarith
    have hlinW : -(5 / 4) * (vs / vp) - (vs / vp) * delta ≤ (vs / vp) * (W - delta) := by
      have hW_lb : -(5 / 4 : ℝ) - delta ≤ W - delta := by dsimp only [W]; linarith
      have := mul_le_mul_of_nonneg_left hW_lb (div_nonneg (le_of_lt hvs_pos) (le_of_lt hvp_pos))
      linarith
    -- Part A: delta * (1 - vs/vp - 5/(4*vp) - delta/(2*vp)) ≥ 0
    have hvp_ge : 44 / 10 ≤ vp := by
      rw [hvp_eq]; have hs := sigma2_gt; dsimp only [sp]; nlinarith only [hs, hs0_ge, hr_lo]
    have hvs_vp : vs / vp ≤ 1 / 5 := by
      rw [hvp_eq, show vs / (sigma2 * sp) = r / sp by
        dsimp only [vs]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]]
      rw [div_le_iff₀ hsp_pos]; dsimp only [sp]; linarith
    have h54_vp : 5 / (4 * vp) ≤ 3 / 10 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hd_2vp : delta / (2 * vp) ≤ 1 / 50 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hdelta_part :
        0 ≤ delta - (vs / vp) * delta - (5 / 4) * delta / vp - delta ^ 2 / (2 * vp) := by
      have hrew : delta - (vs / vp) * delta - (5 / 4) * delta / vp - delta ^ 2 / (2 * vp) =
          delta * (1 - vs / vp - 5 / (4 * vp) - delta / (2 * vp)) := by
        field_simp [ne_of_gt hvp_pos]
      rw [hrew]
      exact mul_nonneg (le_of_lt hd_pos) (by linarith)
    -- Part B: (vs / 2) * (v0 / vp) - (5 / 4) * (vs / vp) ≥ 4 / 100
    have hmain_part : 4 / 100 ≤ (vs / 2) * (v0 / vp) - (5 / 4) * (vs / vp) := by
      have hrew : (vs / 2) * (v0 / vp) - (5 / 4) * (vs / vp) =
          r * ((sigma2 / 2) * s0 - 5 / 4) / sp := by
        rw [hvp_eq]; dsimp only [vs, v0, vM, s0]
        field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
      rw [hrew, le_div_iff₀ hsp_pos]
      have hs := sigma2_gt
      have hcoef : 0 ≤ (sigma2 / 2) * r - 4 / 100 := by nlinarith only [hs, hr_lo]
      have h12 : ((sigma2 / 2) * r - 4 / 100) * 12 ≤ ((sigma2 / 2) * r - 4 / 100) * s0 :=
        mul_le_mul_of_nonneg_left hs0_ge hcoef
      dsimp only [sp]
      nlinarith only [h12, hs, hr_lo]
    linarith
  have hexp_104 : (104 / 100 : ℝ) * (Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1))) ≤
      Real.exp (-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp)) *
        Real.exp (-((W - delta) ^ 2) / (2 * vp)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h1 : (104 / 100 : ℝ) ≤ Real.exp (4 / 100) := by
      linarith [Real.add_one_le_exp (4 / 100 : ℝ)]
    have h2 : Real.exp (4 / 100) * Real.exp (-X + -(W ^ 2) / (2 * v1)) ≤
        Real.exp ((-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp)) +
          -((W - delta) ^ 2) / (2 * vp)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]; linarith
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-X + -(W ^ 2) / (2 * v1))))
    linarith
  have hcomb1 : (s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) ≤
      (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) := by
    have hm := mul_le_mul hpref_ge1 hamp_ge (le_of_lt (Real.exp_pos _)) (by positivity)
    linarith [show (s0 * Real.sqrt s0)⁻¹ * Real.sqrt (v0 / vp) * Real.exp (5 / u) =
      (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) by ring]
  have hfinal := mul_le_mul hcomb1 hexp_104 (by positivity) (by positivity)
  have hquarter := mul_le_mul_of_nonneg_left hfinal (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hW_arg : X - (bM (t + r) - bM t) - 5 / 4 = W - delta := by dsimp only [W, delta]; ring
  rw [hW_arg]
  calc (104 / 100 : ℝ) * ((s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) * (1 / 4) *
          Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1)))
      = (1 / 4 : ℝ) * ((s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) *
          ((104 / 100) * (Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1))))) := by ring
    _ ≤ (1 / 4 : ℝ) * ((s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) *
          (Real.exp (-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp)) *
            Real.exp (-((W - delta) ^ 2) / (2 * vp)))) := hquarter
    _ = _ := by ring

/-- Pointwise Term 1 domination for ALL `t ≥ 16`, `r ∈ [7/10, 7/4]`, and `X > 0`. -/
lemma term1_pointwise_geVar {t r : ℝ} (ht : 16 ≤ t) (hr_lo : 7 / 10 ≤ r) (hr_hi : r ≤ 7 / 4)
    {X : ℝ} (hX : 0 < X) :
    (sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ * Real.exp (5 / Real.sqrt (t + r)) *
        (X - 1 / 4) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r))) ≤
      (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
        ((vM t / (vM t + r * sigma2)) * Real.sqrt (vM t / (vM t + r * sigma2)) *
          ((X - (bM (t + r) - bM t) - 1 / 4) + (r * sigma2) / vM t) *
          Real.exp (-((X - (bM (t + r) - bM t) - 5 / 4) ^ 2) / (2 * (vM t + r * sigma2)))) := by
  set u := Real.sqrt t
  set w := Real.sqrt (t + r)
  set s0 := sM t
  set s1 := sM (t + r)
  set sp := s0 + r
  set v0 := vM t
  set v1 := vM (t + r)
  set vs := r * sigma2
  set vp := v0 + vs
  set delta := bM (t + r) - bM t
  set Y := X - 1 / 4
  set W := X - 5 / 4
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hs0_pos : 0 < s0 := sM_pos ht
  have hs1_pos : 0 < s1 := sM_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hv0_pos : 0 < v0 := vM_pos ht
  have hv1_pos : 0 < v1 := vM_pos (by linarith)
  have hvs_pos : 0 < vs := mul_pos (by linarith) sigma2_pos
  have hvp_pos : 0 < vp := by linarith
  have hvp_eq : vp = sigma2 * sp := by dsimp only [vp, v0, vM, vs, sp, s0]; ring
  have hv_rat : v0 / vp = s0 / sp := by
    rw [hvp_eq]; dsimp only [v0, vM, s0]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
  have hcancel : (s0 * Real.sqrt s0)⁻¹ * ((v0 / vp) * Real.sqrt (v0 / vp)) =
      (sp * Real.sqrt sp)⁻¹ := by
    rw [hv_rat, Real.sqrt_div (le_of_lt hs0_pos)]
    field_simp [ne_of_gt hs0_pos, ne_of_gt (Real.sqrt_pos.mpr hs0_pos),
      ne_of_gt hsp_pos, ne_of_gt (Real.sqrt_pos.mpr hsp_pos)]
  have hvs_v0 : vs / v0 = r / s0 := by
    dsimp only [vs, v0, vM, s0]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hs0_pos]
  have ⟨hd_pos, hd_lt, _⟩ := deltaM_bounds ht hr_lo hr_hi
  have hd0_pos : 0 < r / s0 - delta := by
    have : (3 / 4 : ℝ) * (r / s0) < r / s0 := by
      have : 0 < r / s0 := div_pos (by linarith) hs0_pos
      linarith
    linarith
  have hrew_rhs : (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) *
        ((v0 / vp) * Real.sqrt (v0 / vp) * ((X - delta - 1 / 4) + vs / v0) *
          Real.exp (-((W - delta) ^ 2) / (2 * vp))) =
      (sp * Real.sqrt sp)⁻¹ * Real.exp (5 / u) * (Y + (r / s0 - delta)) *
        Real.exp (-((W - delta) ^ 2) / (2 * vp)) := by
    rw [hvs_v0]
    have hY_eq : X - delta - 1 / 4 + r / s0 = Y + (r / s0 - delta) := by dsimp only [Y]; ring
    rw [hY_eq]
    calc (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) *
            ((v0 / vp) * Real.sqrt (v0 / vp) * (Y + (r / s0 - delta)) *
              Real.exp (-((W - delta) ^ 2) / (2 * vp)))
        = ((s0 * Real.sqrt s0)⁻¹ * ((v0 / vp) * Real.sqrt (v0 / vp))) * Real.exp (5 / u) *
            (Y + (r / s0 - delta)) * Real.exp (-((W - delta) ^ 2) / (2 * vp)) := by ring
      _ = _ := by rw [hcancel]
  have hW_arg : X - (bM (t + r) - bM t) - 5 / 4 = W - delta := by dsimp only [W, delta]; ring
  rw [hW_arg, hrew_rhs]
  have hv1_lt_vp : v1 < vp := by
    rw [hvp_eq]; change sigma2 * s1 < sigma2 * sp
    have hwu : 0 < w - u := by
      have h1 : u ^ 2 = t := Real.sq_sqrt (by linarith)
      have h2 : w ^ 2 = t + r := Real.sq_sqrt (by linarith)
      nlinarith only [h1, h2, hu_pos, hw_pos, hr_lo]
    have : s1 < sp := by dsimp only [s1, sp, s0, sM, u, w]; linarith
    nlinarith only [this, sigma2_pos]
  have hexp_32 : (sp * Real.sqrt sp)⁻¹ / (s1 * Real.sqrt s1)⁻¹ =
      Real.exp (-((3 / 2 : ℝ) * Real.log (sp / s1))) := by
    rw [div_inv_eq_mul, inv_mul_eq_div]
    have h1 : Real.exp (-((3 / 2 : ℝ) * Real.log (sp / s1))) =
        (Real.exp ((3 / 2 : ℝ) * Real.log (sp / s1)))⁻¹ := Real.exp_neg _
    have h2 : Real.exp ((3 / 2 : ℝ) * Real.log (sp / s1)) =
        (sp * Real.sqrt sp) / (s1 * Real.sqrt s1) := by
      have ha : Real.exp ((3 / 2 : ℝ) * Real.log (sp / s1)) =
          Real.exp (Real.log (sp / s1)) * Real.exp ((1 / 2 : ℝ) * Real.log (sp / s1)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (Real.log (sp / s1)) = sp / s1 := Real.exp_log (div_pos hsp_pos hs1_pos)
      have hc : Real.exp ((1 / 2 : ℝ) * Real.log (sp / s1)) = Real.sqrt (sp / s1) := by
        have hsq : (Real.exp ((1 / 2 : ℝ) * Real.log (sp / s1))) ^ 2 = sp / s1 := by
          rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log (div_pos hsp_pos hs1_pos)
        rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq]
      rw [ha, hb, hc, Real.sqrt_div (le_of_lt hsp_pos)]
      field_simp [ne_of_gt hs1_pos, ne_of_gt (Real.sqrt_pos.mpr hs1_pos)]
    rw [h1, h2, inv_div]
  have hrat_id : (sp * Real.sqrt sp)⁻¹ * Real.exp (5 / u) *
        Real.exp (-((W - delta) ^ 2) / (2 * vp)) =
      ((s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) * Real.exp (-(W ^ 2) / (2 * v1))) *
      Real.exp (5 * (1 / u - 1 / w) - (3 / 2) * Real.log (sp / s1) +
        (W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp))) := by
    have hne : (s1 * Real.sqrt s1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hsp_eq : (sp * Real.sqrt sp)⁻¹ =
        (s1 * Real.sqrt s1)⁻¹ * Real.exp (-((3 / 2 : ℝ) * Real.log (sp / s1))) := by
      rw [← hexp_32, mul_div_cancel₀ _ hne]
    rw [hsp_eq]
    have he1 : Real.exp (5 / w) * Real.exp (5 * (1 / u - 1 / w)) = Real.exp (5 / u) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(W ^ 2) / (2 * v1)) *
        Real.exp (W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp)) =
        Real.exp (-((W - delta) ^ 2) / (2 * vp)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsplit : Real.exp (5 * (1 / u - 1 / w) - (3 / 2) * Real.log (sp / s1) +
          (W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp))) =
        Real.exp (-((3 / 2 : ℝ) * Real.log (sp / s1))) * Real.exp (5 * (1 / u - 1 / w)) *
          Real.exp (W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc (s1 * Real.sqrt s1)⁻¹ * Real.exp (-((3 / 2 : ℝ) * Real.log (sp / s1))) *
            Real.exp (5 / u) * Real.exp (-((W - delta) ^ 2) / (2 * vp))
        = (s1 * Real.sqrt s1)⁻¹ * Real.exp (-((3 / 2 : ℝ) * Real.log (sp / s1))) *
            (Real.exp (5 / w) * Real.exp (5 * (1 / u - 1 / w))) *
            (Real.exp (-(W ^ 2) / (2 * v1)) *
              Real.exp (W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp))) := by rw [he1, he2]
      _ = _ := by ring
  set Bbase : ℝ := (s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) * Real.exp (-(W ^ 2) / (2 * v1))
  have hB_pos : 0 < Bbase := by positivity
  set Rtot : ℝ := Real.exp (5 * (1 / u - 1 / w) - (3 / 2) * Real.log (sp / s1) +
    (W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp)))
  have hgoal_rew : (s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) * Y * Real.exp (-(W ^ 2) / (2 * v1)) =
      Bbase * Y := by dsimp only [Bbase]; ring
  have hrhs_rew : (sp * Real.sqrt sp)⁻¹ * Real.exp (5 / u) * (Y + (r / s0 - delta)) *
        Real.exp (-((W - delta) ^ 2) / (2 * vp)) =
      Bbase * (Rtot * (Y + (r / s0 - delta))) := by
    have : (sp * Real.sqrt sp)⁻¹ * Real.exp (5 / u) * (Y + (r / s0 - delta)) *
          Real.exp (-((W - delta) ^ 2) / (2 * vp)) =
        ((sp * Real.sqrt sp)⁻¹ * Real.exp (5 / u) * Real.exp (-((W - delta) ^ 2) / (2 * vp))) *
          (Y + (r / s0 - delta)) := by ring
    rw [this, hrat_id]; dsimp only [Bbase, Rtot]; ring
  rw [hgoal_rew, hrhs_rew]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hB_pos)
  by_cases hY0 : 0 ≤ Y
  · have hW_ge : -1 ≤ W := by dsimp only [W, Y] at *; linarith
    have hp_pos : 0 < 1 / (2 * v1) - 1 / (2 * vp) := by
      rw [sub_pos]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hquad_lb : -(delta / vp) - delta ^ 2 / (2 * vp) ≤
        W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp) := by
      have hrew : W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp) =
          (1 / (2 * v1) - 1 / (2 * vp)) * W ^ 2 + (delta / vp) * W - delta ^ 2 / (2 * vp) := by
        field_simp [ne_of_gt hv1_pos, ne_of_gt hvp_pos]; ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hW_ge (div_nonneg (le_of_lt hd_pos) (le_of_lt hvp_pos))
      have h2 : 0 ≤ (1 / (2 * v1) - 1 / (2 * vp)) * W ^ 2 :=
        mul_nonneg (le_of_lt hp_pos) (sq_nonneg W)
      linarith
    have hm := term1_log_margin_nonnegVar ht hr_lo hr_hi
    have hR_ge1 : 1 ≤ Rtot :=
      Real.one_le_exp (by dsimp only [s0, s1, vp, v0, vs, delta, u, w] at *; linarith)
    have hY_le : Y ≤ Y + (r / s0 - delta) := by linarith
    calc Y ≤ Y + (r / s0 - delta) := hY_le
      _ ≤ Rtot * (Y + (r / s0 - delta)) := le_mul_of_one_le_left (by linarith) hR_ge1
  · by_cases hYsum : 0 ≤ Y + (r / s0 - delta)
    · have : 0 ≤ Rtot * (Y + (r / s0 - delta)) := mul_nonneg (le_of_lt (Real.exp_pos _)) hYsum
      linarith
    · have hW_neg : W < 0 := by dsimp only [W, Y] at *; linarith
      have hW_lo : -(5 / 4) < W := by dsimp only [W]; linarith
      have hW_sq : W ^ 2 ≤ 25 / 16 := by nlinarith only [hW_neg, hW_lo]
      have hsp_gt : s1 < sp := by
        have : v1 < vp := hv1_lt_vp
        rw [hvp_eq] at this; change sigma2 * s1 < sigma2 * sp at this
        nlinarith only [this, sigma2_pos]
      have hlog_pos : 0 < Real.log (sp / s1) :=
        Real.log_pos ((one_lt_div hs1_pos).mpr hsp_gt)
      have hp_pos : 0 < 1 / (2 * v1) - 1 / (2 * vp) := by
        rw [sub_pos]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hgauss_ub : W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp) ≤
          (25 / 16) * (1 / (2 * v1) - 1 / (2 * vp)) := by
        have hrew : W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp) =
            (1 / (2 * v1) - 1 / (2 * vp)) * W ^ 2 + (delta / vp) * W - delta ^ 2 / (2 * vp) := by
          field_simp [ne_of_gt hv1_pos, ne_of_gt hvp_pos]; ring
        rw [hrew]
        have h1 : (1 / (2 * v1) - 1 / (2 * vp)) * W ^ 2 ≤
            (1 / (2 * v1) - 1 / (2 * vp)) * (25 / 16) :=
          mul_le_mul_of_nonneg_left hW_sq (le_of_lt hp_pos)
        have h2 : (delta / vp) * W ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_of_lt hd_pos) (le_of_lt hvp_pos))
            (le_of_lt hW_neg)
        have h3 : 0 ≤ delta ^ 2 / (2 * vp) := by positivity
        linarith
      have hR_le : Rtot ≤ Real.exp (5 * (1 / u - 1 / w) +
          (25 / 16) * (1 / (2 * v1) - 1 / (2 * vp))) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsm := term1_smallX_ratio_leVar ht hr_lo hr_hi
      have hR_sub : Rtot - 1 ≤ 4 * (r / s0 - delta) := by
        dsimp only [s0, v1, vp, v0, vs, delta, u, w] at *; linarith
      have hnegY_le : -Y ≤ 1 / 4 := by dsimp only [Y]; linarith
      have hnegY_pos : 0 < -Y := by linarith
      have hR_ge_one_or : Rtot * (r / s0 - delta) ≥ (Rtot - 1) * (-Y) := by
        by_cases hR1 : Rtot ≤ 1
        · have : (Rtot - 1) * (-Y) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hnegY_pos)
          have : 0 ≤ Rtot * (r / s0 - delta) :=
            mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hd0_pos)
          linarith
        · have h1 : (Rtot - 1) * (-Y) ≤ (4 * (r / s0 - delta)) * (1 / 4) :=
            mul_le_mul hR_sub hnegY_le (le_of_lt hnegY_pos) (by linarith)
          have h2 : (4 * (r / s0 - delta)) * (1 / 4) = r / s0 - delta := by ring
          have h3 : r / s0 - delta ≤ Rtot * (r / s0 - delta) :=
            le_mul_of_one_le_left (le_of_lt hd0_pos) (by linarith)
          linarith
      linarith

/-- Helper Step 1: Exponential `3/2`-decay upper bound on `convVar (r * sigma2) (vSubM t Δ)`. -/
lemma subsol_p_ubVar {t r Δ : ℝ} (ht : 16 ≤ t) (hr_lo : 7 / 10 ≤ r) (hr_hi : r ≤ 7 / 4)
    (hΔ : |Δ| ≤ 1 / 4) (z : ℝ) :
    convVar (r * sigma2) (vSubM t Δ) (z + 2 * (r * sigma2)) ≤
      (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * (z + bM (t + r)))) := by
  set vs : ℝ := r * sigma2
  have hvs_pos : 0 < vs := mul_pos (by linarith) sigma2_pos
  set X : ℝ := z + bM (t + r)
  set delta : ℝ := bM (t + r) - bM t
  have ⟨_, _, hd_8⟩ := deltaM_bounds ht hr_lo hr_hi
  unfold convVar
  have hpt : ∀ s : ℝ, vSubM t Δ (z + 2 * vs - s) * phiVar vs s ≤
      (1 / 1000000 : ℝ) * (Real.exp (-((3 / 2) * (z + 2 * vs + bM t - s))) * phiVar vs s) := by
    intro s
    have h1 := vSubM_le_exp_three_halves ht hΔ (z + 2 * vs - s)
    have h2 : z + 2 * vs - s + bM t = z + 2 * vs + bM t - s := by ring
    rw [h2] at h1
    have hm := mul_le_mul_of_nonneg_right h1 (phiVar_nonneg hvs_pos s)
    linarith [show (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * (z + 2 * vs + bM t - s))) *
          phiVar vs s =
        (1 / 1000000 : ℝ) * (Real.exp (-((3 / 2) * (z + 2 * vs + bM t - s))) * phiVar vs s) by ring]
  have hint_r : Integrable (fun s : ℝ =>
      (1 / 1000000 : ℝ) *
        (Real.exp (-((3 / 2) * (z + 2 * vs + bM t - s))) * phiVar vs s)) volume := by
    have hb : 0 < (2 * vs)⁻¹ := inv_pos.mpr (mul_pos two_pos hvs_pos)
    refine (((integrable_exp_neg_mul_sq hb).comp_sub_right ((3 / 2) * vs)).const_mul
      ((1 / 1000000 : ℝ) *
        Real.exp (-((3 / 2) * (z + 2 * vs + bM t)) + (3 / 2) ^ 2 * vs / 2) *
        (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹)).congr (ae_of_all _ fun s => ?_)
    dsimp only; unfold phiVar
    have hexp : -((3 / 2) * (z + 2 * vs + bM t - s)) + (-(s ^ 2) / (2 * vs)) =
        (-((3 / 2) * (z + 2 * vs + bM t)) + (3 / 2) ^ 2 * vs / 2) +
          (-((2 * vs)⁻¹) * (s - (3 / 2) * vs) ^ 2) := by
      field_simp [ne_of_gt hvs_pos]; ring
    calc (1 / 1000000 : ℝ) *
            Real.exp (-((3 / 2) * (z + 2 * vs + bM t)) + (3 / 2) ^ 2 * vs / 2) *
            (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
            Real.exp (-((2 * vs)⁻¹) * (s - (3 / 2) * vs) ^ 2)
        = (1 / 1000000 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
            (Real.exp (-((3 / 2) * (z + 2 * vs + bM t)) + (3 / 2) ^ 2 * vs / 2) *
              Real.exp (-((2 * vs)⁻¹) * (s - (3 / 2) * vs) ^ 2)) := by ring
      _ = (1 / 1000000 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
            Real.exp ((-((3 / 2) * (z + 2 * vs + bM t)) + (3 / 2) ^ 2 * vs / 2) +
              (-((2 * vs)⁻¹) * (s - (3 / 2) * vs) ^ 2)) := by rw [← Real.exp_add]
      _ = (1 / 1000000 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
            (Real.exp (-((3 / 2) * (z + 2 * vs + bM t - s))) *
              Real.exp (-(s ^ 2) / (2 * vs))) := by rw [← hexp, Real.exp_add]
      _ = _ := by ring
  have hmono := integral_mono
    (integrable_convVar hvs_pos (vSubM_measurable t Δ) (vSubM_nonneg ht Δ) (vSubM_le_one ht hΔ) _)
    hint_r hpt
  rw [MeasureTheory.integral_const_mul, exp_convVar hvs_pos (3 / 2) (z + 2 * vs + bM t)] at hmono
  have harg : -((3 / 2) * (z + 2 * vs + bM t)) + (3 / 2) ^ 2 * vs / 2 =
      -((3 / 2) * X) + ((3 / 2) * delta - (15 / 8) * vs) := by
    dsimp only [X, delta]; ring
  rw [harg, Real.exp_add] at hmono
  have hexp_le1 : Real.exp ((3 / 2) * delta - (15 / 8) * vs) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hs := sigma2_gt
    have hvs_lb : 24 / 100 < vs := by dsimp only [vs]; nlinarith only [hs, hr_lo]
    linarith
  have hdrop := mul_le_of_le_one_right
    (by positivity : 0 ≤ (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * X))) hexp_le1
  linarith [show (1 / 1000000 : ℝ) * (Real.exp (-((3 / 2) * X)) *
        Real.exp ((3 / 2) * delta - (15 / 8) * vs)) =
      (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * X)) *
        Real.exp ((3 / 2) * delta - (15 / 8) * vs) by ring]

/-- Helper Step 2: Exact full-line convolution identity for `hM` against `phiVar vs`. -/
lemma subsol_full_conv_eqVar {t vs : ℝ} (ht : 16 ≤ t) (hvs : 0 < vs) (X_arg : ℝ) :
    ∫ s : ℝ, hM (X_arg - s) *
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s =
      (vM t / (vM t + vs)) * Real.sqrt (vM t / (vM t + vs)) *
        ((X_arg - 1 / 4) + vs / vM t) *
        Real.exp (-((X_arg - 5 / 4) ^ 2) / (2 * (vM t + vs))) +
      (1 / 4 : ℝ) * Real.sqrt (vM t / (vM t + vs)) *
        Real.exp (-X_arg + (vs / (vM t + vs)) * (X_arg - 5 / 4) +
          (vs / 2) * (vM t / (vM t + vs))) *
        Real.exp (-((X_arg - 5 / 4) ^ 2) / (2 * (vM t + vs))) := by
  have hv := vM_pos ht
  have hsplit : (fun s : ℝ => hM (X_arg - s) *
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s) =
      fun s : ℝ =>
        (X_arg - s - 1 / 4) * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s +
        (1 / 4) * Real.exp (-(X_arg - s)) *
          Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s := by
    ext s; unfold hM; ring
  have hi1 : Integrable (fun s : ℝ =>
      (X_arg - s - 1 / 4) * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) *
        phiVar vs s) volume := by
    set w0 := X_arg - 5 / 4
    have hb : 0 < (2 * vM t)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
    have ha := ((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_left w0).const_mul
      (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹
    have hc := integrable_phiVar hvs
    refine (ha.add hc).mono' (Continuous.aestronglyMeasurable (by unfold phiVar; fun_prop))
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _)),
        abs_of_nonneg (phiVar_nonneg hvs _)]
    have htri : |X_arg - s - 1 / 4| ≤ |w0 - s| + 1 := by
      have := abs_add_le (w0 - s) (1 : ℝ); norm_num at this
      rwa [show w0 - s + 1 = X_arg - s - 1 / 4 by dsimp only [w0]; ring] at this
    have he1 : Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have he2 : Real.exp (-(s ^ 2) / (2 * vs)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have heq : Real.exp (-(2 * vM t)⁻¹ * (w0 - s) ^ 2) =
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) := by dsimp only [w0]; congr 1; ring
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    rw [heq]
    have hpart1 : |w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s ≤
        (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
          (|w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t))) := by
      unfold phiVar
      have hbase : 0 ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
          (|w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t))) := by
        have := Real.pi_pos; have := Real.sqrt_pos.mpr hvs; positivity
      linarith [mul_le_of_le_one_right hbase he2,
        show |w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) *
            ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(s ^ 2) / (2 * vs))) =
          (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
            (|w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t))) *
            Real.exp (-(s ^ 2) / (2 * vs)) by ring]
    have hpart2 : Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s ≤
        phiVar vs s := mul_le_of_le_one_left (phiVar_nonneg hvs s) he1
    have hnn : 0 ≤ Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (phiVar_nonneg hvs s)
    nlinarith only [htri, hpart1, hpart2, hnn]
  have hi2 : Integrable (fun s : ℝ =>
      (1 / 4) * Real.exp (-(X_arg - s)) *
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s) volume := by
    set w0 := X_arg - 5 / 4
    have hb : 0 < (2 * vM t)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
    have ha := ((integrable_exp_neg_mul_sq hb).comp_sub_left (w0 + vM t)).const_mul
      ((1 / 4) * Real.exp (-(5 / 4) + vM t / 2) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹)
    refine ha.mono' (Continuous.aestronglyMeasurable (by unfold phiVar; fun_prop))
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := phiVar_nonneg hvs s; positivity)]
    have hexp : -(X_arg - s) + (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) =
        (-(5 / 4) + vM t / 2) + (-(2 * vM t)⁻¹ * ((w0 + vM t) - s) ^ 2) := by
      dsimp only [w0]; field_simp [ne_of_gt hv]; ring
    have hrew : (1 / 4) * Real.exp (-(X_arg - s)) *
          Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) =
        (1 / 4) * Real.exp (-(5 / 4) + vM t / 2) *
          Real.exp (-(2 * vM t)⁻¹ * ((w0 + vM t) - s) ^ 2) := by
      rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add]; ring
    rw [hrew]; unfold phiVar
    have he2 : Real.exp (-(s ^ 2) / (2 * vs)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have hbase : 0 ≤ (1 / 4) * Real.exp (-(5 / 4) + vM t / 2) *
        (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
        Real.exp (-(2 * vM t)⁻¹ * ((w0 + vM t) - s) ^ 2) := by
      have := Real.pi_pos; have := Real.sqrt_pos.mpr hvs; positivity
    linarith [mul_le_of_le_one_right hbase he2,
      show (1 / 4) * Real.exp (-(5 / 4) + vM t / 2) *
          Real.exp (-(2 * vM t)⁻¹ * ((w0 + vM t) - s) ^ 2) *
          ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(s ^ 2) / (2 * vs))) =
        (1 / 4) * Real.exp (-(5 / 4) + vM t / 2) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
          Real.exp (-(2 * vM t)⁻¹ * ((w0 + vM t) - s) ^ 2) *
          Real.exp (-(s ^ 2) / (2 * vs)) by ring]
  rw [hsplit, MeasureTheory.integral_add hi1 hi2,
      term1_full_convVar hv hvs X_arg, term2_full_convVar hv hvs X_arg]

/-- Helper Step 2b: Global integrability of `subGM t (X_arg - s) * phiVar vs s`. -/
lemma subsol_integrableVar {t vs : ℝ} (ht : 16 ≤ t) (hvs_pos : 0 < vs) (X_arg : ℝ) :
    Integrable (fun s : ℝ => subGM t (X_arg - s) * phiVar vs s) volume := by
  have hv := vM_pos ht
  have hsplit : (fun s : ℝ => subGM t (X_arg - s) * phiVar vs s) =
      fun s : ℝ =>
        (X_arg - s - 1 / 4) * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s +
        (1 / 4) * Real.exp (-(X_arg - s)) *
          Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s := by
    ext s; unfold subGM hM; ring
  rw [hsplit]
  have hb : 0 < (2 * vM t)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
  have hi1 : Integrable (fun s : ℝ =>
      (X_arg - s - 1 / 4) * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) *
        phiVar vs s) volume := by
    set w0 := X_arg - 5 / 4
    have ha := ((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_left w0).const_mul
      (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹
    refine (ha.add (integrable_phiVar hvs_pos)).mono'
      (Continuous.aestronglyMeasurable (by unfold phiVar; fun_prop))
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _)),
        abs_of_nonneg (phiVar_nonneg hvs_pos _)]
    have htri : |X_arg - s - 1 / 4| ≤ |w0 - s| + 1 := by
      have := abs_add_le (w0 - s) (1 : ℝ); norm_num at this
      rwa [show w0 - s + 1 = X_arg - s - 1 / 4 by dsimp only [w0]; ring] at this
    have he1 : Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have he2 : Real.exp (-(s ^ 2) / (2 * vs)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have heq : Real.exp (-(2 * vM t)⁻¹ * (w0 - s) ^ 2) =
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) := by dsimp only [w0]; congr 1; ring
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    rw [heq]
    have hpart1 : |w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s ≤
        (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
          (|w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t))) := by
      unfold phiVar
      have hbase : 0 ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
          (|w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t))) := by
        have := Real.pi_pos; have := Real.sqrt_pos.mpr hvs_pos; positivity
      linarith [mul_le_of_le_one_right hbase he2,
        show |w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) *
            ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(s ^ 2) / (2 * vs))) =
          (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
            (|w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t))) *
            Real.exp (-(s ^ 2) / (2 * vs)) by ring]
    have hpart2 : Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s ≤
        phiVar vs s := mul_le_of_le_one_left (phiVar_nonneg hvs_pos s) he1
    have hnn : 0 ≤ Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (phiVar_nonneg hvs_pos s)
    nlinarith only [htri, hpart1, hpart2, hnn]
  have hi2 : Integrable (fun s : ℝ =>
      (1 / 4) * Real.exp (-(X_arg - s)) *
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) * phiVar vs s) volume := by
    set w0 := X_arg - 5 / 4
    have ha := ((integrable_exp_neg_mul_sq hb).comp_sub_left (w0 + vM t)).const_mul
      ((1 / 4) * Real.exp (-(5 / 4) + vM t / 2) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹)
    refine ha.mono' (Continuous.aestronglyMeasurable (by unfold phiVar; fun_prop))
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := phiVar_nonneg hvs_pos s; positivity)]
    have hexp : -(X_arg - s) + (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) =
        (-(5 / 4) + vM t / 2) + (-(2 * vM t)⁻¹ * ((w0 + vM t) - s) ^ 2) := by
      dsimp only [w0]; field_simp [ne_of_gt hv]; ring
    have hrew : (1 / 4) * Real.exp (-(X_arg - s)) *
          Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vM t)) =
        (1 / 4) * Real.exp (-(5 / 4) + vM t / 2) *
          Real.exp (-(2 * vM t)⁻¹ * ((w0 + vM t) - s) ^ 2) := by
      rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add]; ring
    rw [hrew]; unfold phiVar
    have he2 : Real.exp (-(s ^ 2) / (2 * vs)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have hbase : 0 ≤ (1 / 4) * Real.exp (-(5 / 4) + vM t / 2) *
        (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
        Real.exp (-(2 * vM t)⁻¹ * ((w0 + vM t) - s) ^ 2) := by
      have := Real.pi_pos; have := Real.sqrt_pos.mpr hvs_pos; positivity
    linarith [mul_le_of_le_one_right hbase he2,
      show (1 / 4) * Real.exp (-(5 / 4) + vM t / 2) *
          Real.exp (-(2 * vM t)⁻¹ * ((w0 + vM t) - s) ^ 2) *
          ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(s ^ 2) / (2 * vs))) =
        (1 / 4) * Real.exp (-(5 / 4) + vM t / 2) * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
          Real.exp (-(2 * vM t)⁻¹ * ((w0 + vM t) - s) ^ 2) *
          Real.exp (-(s ^ 2) / (2 * vs)) by ring]
  exact hi1.add hi2

/-- **Full Inductive Inhomogeneous Subsolution Step:**
For ANY `t ≥ 16`, `r ∈ [7/10, 7/4]`, `|Δ| ≤ 1/4`, and ANY `z : ℝ`:
`vSubM (t + r) (Δ + (r * sigma2 - sigma2)) z ≤`
`  mitosisVar (r * sigma2) (vSubM t Δ) (z + 2 * (r * sigma2))`. -/
lemma subsol_step_leVar {t r Δ : ℝ} (ht : 16 ≤ t) (hr_lo : 7 / 10 ≤ r) (hr_hi : r ≤ 7 / 4)
    (hΔ : |Δ| ≤ 1 / 4) (z : ℝ) :
    vSubM (t + r) (Δ + (r * sigma2 - sigma2)) z ≤
      mitosisVar (r * sigma2) (vSubM t Δ) (z + 2 * (r * sigma2)) := by
  set vs : ℝ := r * sigma2
  set Δ' : ℝ := Δ + (vs - sigma2)
  have hvs_pos : 0 < vs := mul_pos (by linarith) sigma2_pos
  have hvs_lo : (7 / 10) * sigma2 ≤ vs := by dsimp only [vs]; nlinarith only [hr_lo, sigma2_pos]
  have hvs_hi : vs ≤ (7 / 4) * sigma2 := by dsimp only [vs]; nlinarith only [hr_hi, sigma2_pos]
  by_cases hX : 0 < z + bM (t + r)
  · set X : ℝ := z + bM (t + r)
    set delta : ℝ := bM (t + r) - bM t
    set X_arg : ℝ := X - delta
    have hXa_eq : X_arg = z + bM t := by dsimp only [X_arg, X, delta]; ring
    have ⟨_, _, hd_8⟩ := deltaM_bounds ht hr_lo hr_hi
    have hXa_ge : -(1 / 8) ≤ X_arg := by dsimp only [X_arg]; linarith
    set p : ℝ := convVar vs (vSubM t Δ) (z + 2 * vs)
    have hp_ub : p ≤ (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * X)) :=
      subsol_p_ubVar ht hr_lo hr_hi hΔ z
    have hp_nn : 0 ≤ p :=
      (convVar_bounds hvs_pos (vSubM_measurable t Δ) (vSubM_nonneg ht Δ) (vSubM_le_one ht hΔ) _).1
    have hmit_lb : (1 - (1 / 2000000 : ℝ) * Real.exp (-((3 / 2) * X))) * (2 * p) ≤
        mitosisVar vs (vSubM t Δ) (z + 2 * vs) := by
      unfold mitosisVar; dsimp only
      have : 1 - (1 - p) ^ 2 = (1 - p / 2) * (2 * p) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    -- Apply exact zero-drift tilted-frame identity `tilted_convVar_eq`!
    have hm_pos : MeasurableSet {s : ℝ | 0 < X_arg - s} :=
      measurableSet_lt measurable_const (measurable_const.sub measurable_id)
    have h2p_eq : 2 * p = epsM * Real.exp (-(2 * Δ')) * Real.exp (-(2 * z)) *
        (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
        ∫ s in {s : ℝ | 0 < X_arg - s}, subGM t (X_arg - s) * phiVar vs s := by
      dsimp only [p]
      rw [tilted_convVar_eq hvs_pos (vSubM t Δ) z]
      have hD_comb : Real.exp (-(2 * (vs - sigma2))) * Real.exp (-(2 * Δ)) =
          Real.exp (-(2 * Δ')) := by
        rw [← Real.exp_add]; congr 1; dsimp only [Δ']; ring
      have hbody : (fun s : ℝ => (Real.exp (2 * (z - s)) * vSubM t Δ (z - s)) * phiVar vs s) =
          fun s : ℝ => (epsM * Real.exp (-(2 * Δ)) * (sM t * Real.sqrt (sM t))⁻¹ *
              Real.exp (5 / Real.sqrt t)) *
            Set.indicator {s : ℝ | 0 < X_arg - s}
              (fun s => subGM t (X_arg - s) * phiVar vs s) s := by
        ext s; unfold vSubM
        have harg : z - s + bM t = X_arg - s := by rw [hXa_eq]; ring
        rw [harg]
        by_cases hpos : 0 < X_arg - s
        · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hpos))]
          simp only [Set.indicator, Set.mem_ofPred_eq, hpos, ite_true]
          have hcancel : Real.exp (2 * (z - s)) * Real.exp (-(2 * (z - s))) = 1 := by
            rw [← Real.exp_add]; simp
          calc Real.exp (2 * (z - s)) *
                  (epsM * Real.exp (-(2 * Δ)) * Real.exp (-(2 * (z - s))) *
                    (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
                    subGM t (X_arg - s)) * phiVar vs s
              = (Real.exp (2 * (z - s)) * Real.exp (-(2 * (z - s)))) *
                  (epsM * Real.exp (-(2 * Δ)) * (sM t * Real.sqrt (sM t))⁻¹ *
                    Real.exp (5 / Real.sqrt t) * (subGM t (X_arg - s) * phiVar vs s)) := by ring
            _ = _ := by rw [hcancel, one_mul]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hpos h))]
          simp only [Set.indicator, Set.mem_ofPred_eq, hpos, ite_false, mul_zero, zero_mul]
      rw [hbody, MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator hm_pos]
      calc Real.exp (-(2 * (vs - sigma2))) * Real.exp (-(2 * z)) *
              (epsM * Real.exp (-(2 * Δ)) * (sM t * Real.sqrt (sM t))⁻¹ *
                Real.exp (5 / Real.sqrt t) *
                ∫ s in {s : ℝ | 0 < X_arg - s}, subGM t (X_arg - s) * phiVar vs s)
          = epsM * (Real.exp (-(2 * (vs - sigma2))) * Real.exp (-(2 * Δ))) *
              Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
              ∫ s in {s : ℝ | 0 < X_arg - s}, subGM t (X_arg - s) * phiVar vs s := by ring
        _ = _ := by rw [hD_comb]
    -- Compare truncated integral ≥ full-line integral (since boundary integral on ≤ 0 is ≤ 0)
    have htrunc_ge : ∫ s : ℝ, subGM t (X_arg - s) * phiVar vs s ≤
        ∫ s in {s : ℝ | 0 < X_arg - s}, subGM t (X_arg - s) * phiVar vs s := by
      have hcompl : {s : ℝ | 0 < X_arg - s}ᶜ = {s : ℝ | X_arg - s ≤ 0} := by
        ext s; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      have hadd := MeasureTheory.integral_add_compl hm_pos (subsol_integrableVar ht hvs_pos X_arg)
      rw [hcompl] at hadd
      have hbdry := bdry_integral_nonposVar (vM_pos ht) hvs_lo hvs_hi hXa_ge
      change ∫ s in {s : ℝ | X_arg - s ≤ 0}, subGM t (X_arg - s) * phiVar vs s ≤ 0 at hbdry
      linarith
    -- Evaluate full-line convolution and combine Term 1 + Term 2 (+4% surplus) for nonlinearity!
    have hfull_eq : ∫ s : ℝ, subGM t (X_arg - s) * phiVar vs s =
        (vM t / (vM t + vs)) * Real.sqrt (vM t / (vM t + vs)) *
          ((X_arg - 1 / 4) + vs / vM t) *
          Real.exp (-((X_arg - 5 / 4) ^ 2) / (2 * (vM t + vs))) +
        (1 / 4 : ℝ) * Real.sqrt (vM t / (vM t + vs)) *
          Real.exp (-X_arg + (vs / (vM t + vs)) * (X_arg - 5 / 4) +
            (vs / 2) * (vM t / (vM t + vs))) *
          Real.exp (-((X_arg - 5 / 4) ^ 2) / (2 * (vM t + vs))) :=
      subsol_full_conv_eqVar ht hvs_pos X_arg
    have hT1 := term1_pointwise_geVar ht hr_lo hr_hi hX
    have hT2 := term2_surplus_geVar ht hr_lo hr_hi hX
    set A1 : ℝ := (sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ * Real.exp (5 / Real.sqrt (t + r)) *
      (X - 1 / 4) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r)))
    set A2 : ℝ := (sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ * Real.exp (5 / Real.sqrt (t + r)) *
      (1 / 4) * Real.exp (-X) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r)))
    have hA2_pos : 0 < A2 := by
      dsimp only [A2]; have := sM_pos (by linarith : (16 : ℝ) ≤ t + r); positivity
    have hG1_eq : (sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ * Real.exp (5 / Real.sqrt (t + r)) *
        subGM (t + r) X = A1 + A2 := by
      dsimp only [A1, A2]; unfold subGM hM; ring
    have hsum_ge : A1 + (104 / 100) * A2 ≤
        (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
          ∫ s in {s : ℝ | 0 < X_arg - s}, subGM t (X_arg - s) * phiVar vs s := by
      have h1 : (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
            ∫ s : ℝ, subGM t (X_arg - s) * phiVar vs s ≤
          (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
            ∫ s in {s : ℝ | 0 < X_arg - s}, subGM t (X_arg - s) * phiVar vs s :=
        mul_le_mul_of_nonneg_left htrunc_ge (by have := sM_pos ht; positivity)
      rw [hfull_eq, mul_add] at h1
      dsimp only [A1, A2, X_arg, delta, vs] at hT1 hT2 ⊢
      linarith
    -- Absorb the nonlinearity (1 - 1e-6/2 * exp(-(3/2)*X)) * (A1 + 1.04*A2) ≥ A1 + A2!
    have hnonlin : A1 + A2 ≤
        (1 - (1 / 2000000 : ℝ) * Real.exp (-((3 / 2) * X))) * (A1 + (104 / 100) * A2) := by
      have hexp_half : Real.exp (-(X / 2)) * X ≤ 2 := by
        have h1 : X / 2 ≤ Real.exp (X / 2) := by linarith [Real.add_one_le_exp (X / 2)]
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-(X / 2))))
        have h3 : Real.exp (-(X / 2)) * Real.exp (X / 2) = 1 := by rw [← Real.exp_add]; simp
        linarith
      have hA1_le : A1 ≤ 4 * X * Real.exp X * A2 := by
        dsimp only [A1, A2]
        have h1 : X - 1 / 4 ≤ X := by linarith
        have h2 : X ≤ X * Real.exp X := by
          have : 1 ≤ Real.exp X := Real.one_le_exp (le_of_lt hX)
          nlinarith only [this, hX]
        have h3 : Real.exp X * Real.exp (-X) = 1 := by rw [← Real.exp_add]; simp
        have h4 : (X - 1 / 4) ≤ 4 * X * Real.exp X * ((1 / 4) * Real.exp (-X)) := by
          have : 4 * X * Real.exp X * ((1 / 4) * Real.exp (-X)) =
              X * (Real.exp X * Real.exp (-X)) := by ring
          rw [this, h3]; linarith
        have hfac : 0 ≤ (sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ *
            Real.exp (5 / Real.sqrt (t + r)) *
            Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r))) := by
          have := sM_pos (by linarith : (16 : ℝ) ≤ t + r); positivity
        have hm := mul_le_mul_of_nonneg_left h4 hfac
        linarith [show (sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ * Real.exp (5 / Real.sqrt (t + r)) *
              Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r))) * (X - 1 / 4) =
            (sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ * Real.exp (5 / Real.sqrt (t + r)) *
              (X - 1 / 4) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r))) by ring,
          show (sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ * Real.exp (5 / Real.sqrt (t + r)) *
              Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r))) *
              (4 * X * Real.exp X * ((1 / 4) * Real.exp (-X))) =
            4 * X * Real.exp X *
              ((sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ * Real.exp (5 / Real.sqrt (t + r)) *
                (1 / 4) * Real.exp (-X) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r)))) by ring]
      have hprod_bound : Real.exp (-((3 / 2) * X)) * (A1 + (104 / 100) * A2) ≤ 10 * A2 := by
        have h1 : Real.exp (-((3 / 2) * X)) * (4 * X * Real.exp X) =
            4 * (Real.exp (-(X / 2)) * X) := by
          have : Real.exp (-((3 / 2) * X)) * Real.exp X = Real.exp (-(X / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-((3 / 2) * X)) * (4 * X * Real.exp X)
              = 4 * ((Real.exp (-((3 / 2) * X)) * Real.exp X) * X) := by ring
            _ = 4 * (Real.exp (-(X / 2)) * X) := by rw [this]
        have h2 : Real.exp (-((3 / 2) * X)) * A1 ≤ 8 * A2 := by
          have hm := mul_le_mul_of_nonneg_left hA1_le (le_of_lt (Real.exp_pos (-((3 / 2) * X))))
          have hrew : Real.exp (-((3 / 2) * X)) * (4 * X * Real.exp X * A2) =
              (Real.exp (-((3 / 2) * X)) * (4 * X * Real.exp X)) * A2 := by ring
          rw [hrew, h1] at hm
          nlinarith only [hm, hexp_half, hA2_pos]
        have h3 : Real.exp (-((3 / 2) * X)) * ((104 / 100) * A2) ≤ (104 / 100) * A2 := by
          have he1 : Real.exp (-((3 / 2) * X)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact mul_le_of_le_one_left (by linarith) he1
        linarith
      nlinarith only [hprod_bound, hA2_pos]
    have hfac_nn : 0 ≤ 1 - (1 / 2000000 : ℝ) * Real.exp (-((3 / 2) * X)) := by
      have : Real.exp (-((3 / 2) * X)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hpref_nn : 0 ≤ epsM * Real.exp (-(2 * Δ')) * Real.exp (-(2 * z)) := by
      unfold epsM; positivity
    have hcomb := mul_le_mul_of_nonneg_left hsum_ge hpref_nn
    have h2p_ge : epsM * Real.exp (-(2 * Δ')) * Real.exp (-(2 * z)) * (A1 + (104 / 100) * A2) ≤
        2 * p := by
      rw [h2p_eq]
      linarith [show epsM * Real.exp (-(2 * Δ')) * Real.exp (-(2 * z)) *
            ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
              ∫ s in {s : ℝ | 0 < X_arg - s}, subGM t (X_arg - s) * phiVar vs s) =
          epsM * Real.exp (-(2 * Δ')) * Real.exp (-(2 * z)) *
            (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
            ∫ s in {s : ℝ | 0 < X_arg - s}, subGM t (X_arg - s) * phiVar vs s by ring]
    have hstep := mul_le_mul_of_nonneg_left h2p_ge hfac_nn
    have hsub_le := mul_le_mul_of_nonneg_left hnonlin hpref_nn
    have hvSub_eq : vSubM (t + r) Δ' z =
        epsM * Real.exp (-(2 * Δ')) * Real.exp (-(2 * z)) * (A1 + A2) := by
      unfold vSubM; rw [ite_eq_left_iff.mpr (fun h => False.elim (h hX))]
      rw [← hG1_eq]; ring
    rw [hvSub_eq]
    have hrearr : (1 - (1 / 2000000 : ℝ) * Real.exp (-((3 / 2) * X))) *
          (epsM * Real.exp (-(2 * Δ')) * Real.exp (-(2 * z)) * (A1 + (104 / 100) * A2)) =
        epsM * Real.exp (-(2 * Δ')) * Real.exp (-(2 * z)) *
          ((1 - (1 / 2000000 : ℝ) * Real.exp (-((3 / 2) * X))) * (A1 + (104 / 100) * A2)) := by
      ring
    linarith
  · conv_lhs => unfold vSubM
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hX h))]
    unfold mitosisVar
    have ⟨hp0, hp1⟩ :=
      convVar_bounds hvs_pos (vSubM_measurable t Δ) (vSubM_nonneg ht Δ) (vSubM_le_one ht hΔ)
        (z + 2 * vs)
    dsimp only; nlinarith

/-! ## Section 6: Base Case at `n = 17` & Global Induction -/

lemma exp_15_lt : Real.exp 15 < 3300000 := by
  have h15 : Real.exp 15 = (Real.exp 1) ^ 15 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h15]
  have hp := pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num : 15 ≠ 0)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 15 < 3300000 := by norm_num
  linarith

lemma log_18_lt_three : Real.log 18 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 18)]
  have h3 : (27182818283 / 10000000000 : ℝ) ^ 3 < Real.exp 3 := by
    have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ exp_1_gt (by norm_num) (by norm_num)
  have hnum : (18 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 3 := by norm_num
  linarith

/-- Helper: `tOf varSeq n = n + cumDelta varSeq n / sigma2`, so `16 ≤ tOf varSeq n` for `n ≥ 17`. -/
lemma tOf_ge_sixteen {varSeq : ℕ → ℝ} (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4)
    {n : ℕ} (hn : 17 ≤ n) : (16 : ℝ) ≤ tOf varSeq n := by
  unfold tOf
  have hV : cumVar varSeq n = (n : ℝ) * sigma2 + cumDelta varSeq n := by unfold cumDelta; ring
  rw [hV, add_div, mul_div_cancel_right₀ _ (ne_of_gt sigma2_pos)]
  have hD_lo : -(1 / 4 : ℝ) ≤ cumDelta varSeq n := (abs_le.mp (hdel n)).1
  have hn17 : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv : -(1 : ℝ) ≤ cumDelta varSeq n / sigma2 := by
    rw [le_div_iff₀ sigma2_pos]; linarith [sigma2_gt]
  linarith

/-- **Base Case at `n = 17`:** For ANY variance sequence in the Mertens envelope and ANY `z : ℝ`,
`vSubM (tOf varSeq 17) (cumDelta varSeq 17) z ≤ uInhomog varSeq 17 (2 * cumVar varSeq 17 + z)`. -/
lemma vSubM_le_uInhomog_17 {varSeq : ℕ → ℝ}
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ varSeq k) (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4) (z : ℝ) :
    vSubM (tOf varSeq 17) (cumDelta varSeq 17) z ≤
      uInhomog varSeq 17 (2 * cumVar varSeq 17 + z) := by
  have hpos : ∀ k, 0 < varSeq k := fun k => by linarith [hlo k, sigma2_pos]
  set V : ℝ := cumVar varSeq 17
  set Δ : ℝ := cumDelta varSeq 17
  set t : ℝ := tOf varSeq 17
  have hD_lo : -(1 / 4 : ℝ) ≤ Δ := (abs_le.mp (hdel 17)).1
  have hD_hi : Δ ≤ 1 / 4 := (abs_le.mp (hdel 17)).2
  have hV_eq : V = 17 * sigma2 + Δ := by dsimp only [V, Δ]; unfold cumDelta; push_cast; ring
  have hV_lo : (564 / 100 : ℝ) < V := by
    have := sigma2_gt; nlinarith only [hV_eq, hD_lo, this]
  have hV_hi : V < 615 / 100 := by
    have := sigma2_lt; nlinarith only [hV_eq, hD_hi, this]
  have hV_pos : 0 < V := by linarith
  have ht_ge16 : (16 : ℝ) ≤ t := tOf_ge_sixteen hdel le_rfl
  have ht_lt18 : t < 18 := by
    dsimp only [t]; unfold tOf; rw [div_lt_iff₀ sigma2_pos]
    have := sigma2_gt; nlinarith only [hV_hi, this]
  by_cases hX : 0 < z + bM t
  · set X : ℝ := z + bM t
    set s : ℝ := sM t
    set v : ℝ := vM t
    set b : ℝ := bM t
    have hs_ge12 : 12 ≤ s := sM_ge_twelve ht_ge16
    have hs_pos : 0 < s := by linarith
    have hs_lt18 : s < 18 := by dsimp only [s, sM]; linarith [Real.sqrt_nonneg t]
    have hv_pos : 0 < v := vM_pos ht_ge16
    have hv_eq : v = V - sigma2 * Real.sqrt t := by
      dsimp only [v, vM, sM, t, tOf, V]; field_simp [ne_of_gt sigma2_pos]
    have hu_lo : 4 ≤ Real.sqrt t := by
      calc (4 : ℝ) = Real.sqrt 16 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht_ge16
    have hu_hi : Real.sqrt t < 43 / 10 := by
      have hsq : (Real.sqrt t) ^ 2 < (43 / 10) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; norm_num; linarith
      nlinarith only [hsq, Real.sqrt_nonneg t]
    have hVv_ge : (138 / 100 : ℝ) < V - v := by
      have := sigma2_gt; nlinarith only [hv_eq, hu_lo, this]
    have hv_lo : (415 / 100 : ℝ) < v := by
      dsimp only [v, vM]; have := sigma2_gt; nlinarith only [hs_ge12, this]
    have hv_hi : v < 48 / 10 := by
      have := sigma2_gt; nlinarith only [hv_eq, hV_hi, hu_lo, this]
    have hb_lo : (284 / 100 : ℝ) < b := by
      dsimp only [b, bM]
      have h1 : Real.log 12 ≤ Real.log s := Real.log_le_log (by norm_num) hs_ge12
      linarith [log_twelve_gt]
    have hb_hi : b < 13 / 4 := by
      dsimp only [b, bM]
      have h1 : Real.log s < Real.log 18 := Real.log_lt_log hs_pos hs_lt18
      linarith [log_18_lt_three]
    set x : ℝ := 2 * V + z
    have hx_nn : 0 ≤ x := by dsimp only [x, X, b] at *; linarith
    refine le_trans ?_ (gaussTailVar_le_uInhomog hpos 17 (by norm_num) x)
    refine le_trans ?_ (gaussTailVar_ge_quarter_rect hV_pos hx_nn)
    -- Bound vSubM t Δ z ≤ (1/4) * phiVar V (x + 1/4) via hM X ≤ 4 * exp(X/4) + square completion!
    unfold vSubM subGM phiVar
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h hX))]
    have hh_ub : hM X ≤ 4 * Real.exp (X / 4) := by
      have h1 := hM_le_X hX
      have h2 : X / 4 ≤ Real.exp (X / 4) := by linarith [Real.add_one_le_exp (X / 4)]
      linarith
    -- Complete square in u = z + 1/4, c = b - 3/2:
    set u0 : ℝ := z + 1 / 4
    set c0 : ℝ := b - 3 / 2
    have hdiff_exp : (-(2 * Δ) - 2 * z + X / 4 - (X - 5 / 4) ^ 2 / (2 * v)) -
        (-((x + 1 / 4) ^ 2) / (2 * V)) ≤ 15 := by
      have hrew : (-(2 * Δ) - 2 * z + X / 4 - (X - 5 / 4) ^ 2 / (2 * v)) -
            (-((x + 1 / 4) ^ 2) / (2 * V)) =
          (2 * V + 1 / 2 - 2 * Δ + (b - 1 / 4) / 4) +
          (-(1 / (2 * v) - 1 / (2 * V)) * u0 ^ 2 + (1 / 4 - c0 / v) * u0 - c0 ^ 2 / (2 * v)) := by
        dsimp only [x, X, u0, c0, b]
        field_simp [ne_of_gt hv_pos, ne_of_gt hV_pos]; ring
      rw [hrew]
      have hquad_coef : (1 / 50 : ℝ) ≤ 1 / (2 * v) - 1 / (2 * V) := by
        have heq : 1 / (2 * v) - 1 / (2 * V) = (V - v) / (2 * v * V) := by
          field_simp [ne_of_gt hv_pos, ne_of_gt hV_pos]
        rw [heq, le_div_iff₀ (by positivity)]
        nlinarith only [hVv_ge, hv_hi, hV_hi, hv_pos, hV_pos]
      have hlin_abs : |1 / 4 - c0 / v| ≤ 1 / 5 := by
        rw [abs_le]
        have hc_lo : (134 / 100 : ℝ) < c0 := by dsimp only [c0]; linarith
        have hc_hi : c0 < 7 / 4 := by dsimp only [c0]; linarith
        have hcv_lo : 1 / 4 - 1 / 5 ≤ c0 / v := by
          rw [le_div_iff₀ hv_pos]; nlinarith only [hc_lo, hv_hi]
        have hcv_hi : c0 / v ≤ 1 / 4 + 1 / 5 := by
          rw [div_le_iff₀ hv_pos]; nlinarith only [hc_hi, hv_lo]
        constructor <;> linarith
      have hquad_le : -(1 / (2 * v) - 1 / (2 * V)) * u0 ^ 2 + (1 / 4 - c0 / v) * u0 -
          c0 ^ 2 / (2 * v) ≤ 1 / 2 := by
        have h1 : -(1 / (2 * v) - 1 / (2 * V)) * u0 ^ 2 ≤ -(1 / 50) * u0 ^ 2 := by
          nlinarith only [hquad_coef, sq_nonneg u0]
        have h2 : (1 / 4 - c0 / v) * u0 ≤ (1 / 5) * |u0| := by
          have := le_abs_self ((1 / 4 - c0 / v) * u0)
          rw [abs_mul] at this
          have hm := mul_le_mul_of_nonneg_right hlin_abs (abs_nonneg u0)
          linarith
        have h3 : 0 ≤ c0 ^ 2 / (2 * v) := by positivity
        have h4 : -(1 / 50 : ℝ) * u0 ^ 2 + (1 / 5) * |u0| ≤ 1 / 2 := by
          have hsq : u0 ^ 2 = |u0| ^ 2 := (sq_abs u0).symm
          rw [hsq]; nlinarith [sq_nonneg (|u0| - 5)]
        linarith
      linarith
    -- Prefactor comparison: epsM * 4 * (s*√s)⁻¹ * exp(5/√t) * exp 15 ≤ (1/4) * (√(2π)*√V)⁻¹
    have hs32_ge : (36 : ℝ) ≤ s * Real.sqrt s := by
      have hrt : (3 : ℝ) ≤ Real.sqrt s := by
        calc (3 : ℝ) = Real.sqrt 9 := by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt s := Real.sqrt_le_sqrt (by linarith)
      nlinarith only [hs_ge12, hrt]
    have hinv_s : (s * Real.sqrt s)⁻¹ ≤ 1 / 36 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 36) hs32_ge
      norm_num at this ⊢; exact this
    have hamp_le : Real.exp (5 / Real.sqrt t) ≤ 37 / 10 := by
      have h1 : Real.exp (5 / Real.sqrt t) ≤ Real.exp (5 / 4) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu_lo)
      linarith [exp_5_4_lt]
    have hden_lt : Real.sqrt (2 * Real.pi) * Real.sqrt V < 8 := by
      have hpi := Real.pi_lt_four
      have hpi0 := Real.pi_pos
      have hsq : (Real.sqrt (2 * Real.pi) * Real.sqrt V) ^ 2 < 64 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hV_pos)]
        nlinarith only [hpi, hpi0, hV_hi, hV_pos]
      have hnn : 0 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt V := by positivity
      nlinarith only [hsq, hnn]
    have hinv_V : (1 / 8 : ℝ) < (Real.sqrt (2 * Real.pi) * Real.sqrt V)⁻¹ := by
      have := inv_strictAnti₀ (by have := Real.pi_pos; positivity) hden_lt
      norm_num at this ⊢; exact this
    have hpref_cmp : epsM * 4 * (s * Real.sqrt s)⁻¹ * Real.exp (5 / Real.sqrt t) * Real.exp 15 ≤
        (1 / 4 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt V)⁻¹ := by
      have h1 := mul_le_mul hinv_s hamp_le (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 := mul_le_mul h1 (le_of_lt exp_15_lt) (le_of_lt (Real.exp_pos 15)) (by norm_num)
      have heps : epsM = 1 / 100000000 := rfl
      rw [heps]
      nlinarith only [h2, hinv_V]
    have hexp_cmp : Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * Real.exp (X / 4) *
          Real.exp (-((X - 5 / 4) ^ 2) / (2 * v)) ≤
        Real.exp 15 * Real.exp (-((x + 1 / 4) ^ 2) / (2 * V)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [neg_div] at hdiff_exp ⊢
      linarith
    have hstep1 : epsM * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (s * Real.sqrt s)⁻¹ *
          Real.exp (5 / Real.sqrt t) * (hM X * Real.exp (-((X - 5 / 4) ^ 2) / (2 * v))) ≤
        epsM * 4 * (s * Real.sqrt s)⁻¹ * Real.exp (5 / Real.sqrt t) *
          (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * Real.exp (X / 4) *
            Real.exp (-((X - 5 / 4) ^ 2) / (2 * v))) := by
      have hfac_nn : 0 ≤ epsM * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (s * Real.sqrt s)⁻¹ *
          Real.exp (5 / Real.sqrt t) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * v)) := by
        unfold epsM; positivity
      have hm := mul_le_mul_of_nonneg_left hh_ub hfac_nn
      linarith [show epsM * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (s * Real.sqrt s)⁻¹ *
            Real.exp (5 / Real.sqrt t) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * v)) * hM X =
          epsM * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (s * Real.sqrt s)⁻¹ *
            Real.exp (5 / Real.sqrt t) * (hM X * Real.exp (-((X - 5 / 4) ^ 2) / (2 * v))) by ring,
        show epsM * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (s * Real.sqrt s)⁻¹ *
            Real.exp (5 / Real.sqrt t) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * v)) *
            (4 * Real.exp (X / 4)) =
          epsM * 4 * (s * Real.sqrt s)⁻¹ * Real.exp (5 / Real.sqrt t) *
            (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * Real.exp (X / 4) *
              Real.exp (-((X - 5 / 4) ^ 2) / (2 * v))) by ring]
    have hstep2 := mul_le_mul_of_nonneg_left hexp_cmp
      (by unfold epsM; positivity : 0 ≤ epsM * 4 * (s * Real.sqrt s)⁻¹ * Real.exp (5 / Real.sqrt t))
    have hstep3 := mul_le_mul_of_nonneg_right hpref_cmp
      (le_of_lt (Real.exp_pos (-((x + 1 / 4) ^ 2) / (2 * V))))
    have hrearr1 : epsM * 4 * (s * Real.sqrt s)⁻¹ * Real.exp (5 / Real.sqrt t) *
          (Real.exp 15 * Real.exp (-((x + 1 / 4) ^ 2) / (2 * V))) =
        (epsM * 4 * (s * Real.sqrt s)⁻¹ * Real.exp (5 / Real.sqrt t) * Real.exp 15) *
          Real.exp (-((x + 1 / 4) ^ 2) / (2 * V)) := by ring
    have hrearr2 : (1 / 4 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt V)⁻¹ *
          Real.exp (-((x + 1 / 4) ^ 2) / (2 * V)) =
        (1 / 4 : ℝ) * ((Real.sqrt (2 * Real.pi) * Real.sqrt V)⁻¹ *
          Real.exp (-((x + 1 / 4) ^ 2) / (2 * V))) := by ring
    linarith
  · unfold vSubM; rw [ite_eq_right_iff.mpr (fun h => False.elim (hX h))]
    exact (uInhomog_props hpos 17).2.1 _

/-- **Global Inductive Lower Bound for All `n ≥ 17`:**
For ANY variance sequence in the Mertens envelope, EVERY `n ≥ 17`, and EVERY `z : ℝ`:
`vSubM (tOf varSeq n) (cumDelta varSeq n) z ≤ uInhomog varSeq n (2 * cumVar varSeq n + z)`. -/
lemma vSubM_le_uInhomog {varSeq : ℕ → ℝ}
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ varSeq k) (hhi : ∀ k, varSeq k ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4)
    (n : ℕ) (hn : 17 ≤ n) (z : ℝ) :
    vSubM (tOf varSeq n) (cumDelta varSeq n) z ≤
      uInhomog varSeq n (2 * cumVar varSeq n + z) := by
  have hpos : ∀ k, 0 < varSeq k := fun k => by linarith [hlo k, sigma2_pos]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m generalizing z with
  | zero => exact vSubM_le_uInhomog_17 hlo hdel z
  | succ k ih =>
    set n0 : ℕ := 17 + k
    have hn0 : 17 ≤ n0 := Nat.le_add_right 17 k
    have ht0 : 16 ≤ tOf varSeq n0 := tOf_ge_sixteen hdel hn0
    set r : ℝ := varSeq n0 / sigma2
    have hr_lo : 7 / 10 ≤ r := by
      dsimp only [r]; rw [le_div_iff₀ sigma2_pos]; linarith [hlo n0]
    have hr_hi : r ≤ 7 / 4 := by
      dsimp only [r]; rw [div_le_iff₀ sigma2_pos]; linarith [hhi n0]
    have hrs_eq : r * sigma2 = varSeq n0 := div_mul_cancel₀ _ (ne_of_gt sigma2_pos)
    have ht_succ : tOf varSeq (n0 + 1) = tOf varSeq n0 + r := by
      unfold tOf; rw [cumVar_succ, add_div]
    have hD_succ : cumDelta varSeq (n0 + 1) = cumDelta varSeq n0 + (r * sigma2 - sigma2) := by
      rw [cumDelta_succ, hrs_eq]
    have hstep_sub : vSubM (tOf varSeq (n0 + 1)) (cumDelta varSeq (n0 + 1)) z ≤
        mitosisVar (varSeq n0) (vSubM (tOf varSeq n0) (cumDelta varSeq n0))
          (z + 2 * varSeq n0) := by
      rw [ht_succ, hD_succ, ← hrs_eq]
      exact subsol_step_leVar ht0 hr_lo hr_hi (hdel n0) z
    have htrans := mitosisVar_translate (varSeq n0)
      (vSubM (tOf varSeq n0) (cumDelta varSeq n0)) (2 * cumVar varSeq n0) (z + 2 * varSeq n0)
    have harg : z + 2 * varSeq n0 + 2 * cumVar varSeq n0 = 2 * cumVar varSeq (n0 + 1) + z := by
      rw [cumVar_succ]; ring
    rw [harg] at htrans
    have hmono : mitosisVar (varSeq n0)
          (fun x => vSubM (tOf varSeq n0) (cumDelta varSeq n0) (x - 2 * cumVar varSeq n0))
          (2 * cumVar varSeq (n0 + 1) + z) ≤
        mitosisVar (varSeq n0) (uInhomog varSeq n0) (2 * cumVar varSeq (n0 + 1) + z) := by
      have ⟨hm, h0, h1⟩ := uInhomog_props hpos n0
      refine mitosisVar_mono (hpos n0)
        ((vSubM_measurable (tOf varSeq n0) (cumDelta varSeq n0)).comp
          (measurable_id.sub measurable_const))
        (fun x => vSubM_nonneg ht0 _ _) (fun x => vSubM_le_one ht0 (hdel n0) _)
        hm h0 h1 (fun x => ?_) _
      have hx : x = 2 * cumVar varSeq n0 + (x - 2 * cumVar varSeq n0) := by ring
      conv_rhs => rw [hx]
      exact ih (x - 2 * cumVar varSeq n0)
    have hrew_n : 17 + (k + 1) = n0 + 1 := by dsimp only [n0]; omega
    rw [hrew_n]
    change vSubM (tOf varSeq (n0 + 1)) (cumDelta varSeq (n0 + 1)) z ≤
      mitosisVar (varSeq n0) (uInhomog varSeq n0) (2 * cumVar varSeq (n0 + 1) + z)
    linarith

/-! ## Section 7: Main Theorems 25, 26 & Complete Two-Sided Inhomogeneous Bramson Front -/

/-- **Theorem 25 (Inhomogeneous Prime-Shell Mitosis BRW — Matching Diffusive Bramson Lower Tail):**
For ANY step-variance sequence `varSeq` in the real-prime Mertens shell envelope
`(7/10)*sigma2 ≤ varSeq k ≤ (7/4)*sigma2` and `|cumDelta varSeq k| ≤ 1/4`,
for EVERY `n ≥ 17` and EVERY `y ≥ 1`:
`u_n((n/2)*ln 2 + V_n - (3/4)*ln n + y) ≥`
`  (1 / 100000000) * y * exp(-2 * y) * exp(-y^2 / (2 * (V_n - sqrt(sigma2 * V_n))))`. -/
theorem inhomogeneous_prime_shell_bramson_lower_tail_diffusive {varSeq : ℕ → ℝ}
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ varSeq k) (hhi : ∀ k, varSeq k ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4)
    (n : ℕ) (hn : 17 ≤ n) (y : ℝ) (hy : 1 ≤ y) :
    (1 / 100000000 : ℝ) * y * Real.exp (-(2 * y)) *
        Real.exp (-(y ^ 2) / (2 * (cumVar varSeq n - Real.sqrt (sigma2 * cumVar varSeq n)))) ≤
      uInhomog varSeq n
        (((n : ℝ) / 2) * Real.log 2 + cumVar varSeq n - (3 / 4) * Real.log (n : ℝ) + y) := by
  set V : ℝ := cumVar varSeq n
  set Δ : ℝ := cumDelta varSeq n
  set t : ℝ := tOf varSeq n
  set z : ℝ := -Δ - (3 / 4) * Real.log (n : ℝ) + y
  have hx_eq : ((n : ℝ) / 2) * Real.log 2 + V - (3 / 4) * Real.log (n : ℝ) + y = 2 * V + z := by
    dsimp only [z, V, Δ]; unfold cumDelta sigma2; ring
  rw [hx_eq]
  refine le_trans ?_ (vSubM_le_uInhomog hlo hhi hdel n hn z)
  have ht16 : (16 : ℝ) ≤ t := tOf_ge_sixteen hdel hn
  have hD_lo : -(1 / 4 : ℝ) ≤ Δ := (abs_le.mp (hdel n)).1
  have hD_hi : Δ ≤ 1 / 4 := (abs_le.mp (hdel n)).2
  have hn17 : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs_pos : 0 < sM t := sM_pos ht16
  have hs12 : 12 ≤ sM t := sM_ge_twelve ht16
  have hv_pos : 0 < vM t := vM_pos ht16
  have ht_eq : t = (n : ℝ) + Δ / sigma2 := by
    dsimp only [t, V, Δ]; unfold tOf cumDelta
    field_simp [ne_of_gt sigma2_pos]; ring
  have hu_ge4 : 4 ≤ Real.sqrt t := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht16
  -- Show sM t < n (since Δ / sigma2 < 1 < 4 ≤ √t)!
  have hs_lt_n : sM t < (n : ℝ) := by
    unfold sM; rw [ht_eq]; rw [ht_eq] at hu_ge4
    have hdiv : Δ / sigma2 < 1 := by
      rw [div_lt_one sigma2_pos]; linarith [sigma2_gt]
    linarith
  -- Show (12 / 17) * n ≤ sM t (since t ≥ n - 1 and sM t ≥ (3/4)*t ≥ (3/4)*(n - 1) ≥ (12/17)*n)!
  have hs_lb_n : (12 / 17 : ℝ) * (n : ℝ) ≤ sM t := by
    have ht_ge : (n : ℝ) - 1 ≤ t := by
      rw [ht_eq]
      have : -(1 : ℝ) ≤ Δ / sigma2 := by rw [le_div_iff₀ sigma2_pos]; linarith [sigma2_gt]
      linarith
    have hs_34 : (3 / 4 : ℝ) * t ≤ sM t := by
      unfold sM
      have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (by linarith)
      nlinarith only [hu_ge4, hsq]
    nlinarith only [hs_34, ht_ge, hn17]
  -- Bound (3/4) * log(sM t / n) ≥ -1/2 (actually ≥ -0.27, since 12/17 > exp(-1/2) > 3/5!)
  have hlog_lb : -(1 / 2 : ℝ) ≤ (3 / 4) * Real.log (sM t / (n : ℝ)) := by
    have h1 : (12 / 17 : ℝ) ≤ sM t / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
    have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 12 / 17 := by
      rw [Real.exp_neg]
      have h3 : (17 / 12 : ℝ) ≤ Real.exp (1 / 2) := by
        have hsq1 : (17 / 12 : ℝ) ^ 2 < Real.exp 1 := by
          have := exp_1_gt; norm_num at this ⊢; linarith
        have hsq2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [hsq1, hsq2, Real.exp_pos (1 / 2 : ℝ)]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 17 / 12) h3
      norm_num at hinv; exact hinv
    have h3 : -(1 / 2 : ℝ) ≤ Real.log (sM t / (n : ℝ)) := by
      rw [Real.le_log_iff_exp_le (div_pos hs_pos hn_pos)]; linarith
    linarith
  have hlog_neg : Real.log (sM t / (n : ℝ)) < 0 :=
    Real.log_neg (div_pos hs_pos hn_pos) ((div_lt_one hn_pos).mpr hs_lt_n)
  set X : ℝ := z + bM t
  have hX_eq : X = y - Δ + 1 + (3 / 4) * Real.log (sM t / (n : ℝ)) := by
    dsimp only [X, z]; unfold bM
    rw [Real.log_div (ne_of_gt hs_pos) (ne_of_gt hn_pos)]; ring
  have hX_lb : y + 1 / 4 ≤ X := by linarith
  have hX_ub : X ≤ y + 5 / 4 := by linarith
  have hX_pos : 0 < X := by linarith
  unfold vSubM subGM
  rw [ite_eq_left_iff.mpr (fun h => False.elim (h hX_pos))]
  -- Exact cancellation of Δ and n^(3/2): exp(-2*Δ) * exp(-2*z) * (sM t * √(sM t))⁻¹ ≥ exp(-2*y)!
  have hexp_pref : Real.exp (-(2 * y)) ≤
      Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹ := by
    have hdz : Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) =
        Real.exp (-(2 * y)) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have hn32 : (n : ℝ) * Real.sqrt (n : ℝ) = Real.exp ((3 / 2) * Real.log (n : ℝ)) := by
        have h1 : Real.exp ((3 / 2) * Real.log (n : ℝ)) =
            Real.exp (Real.log (n : ℝ)) * Real.exp ((1 / 2) * Real.log (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (Real.log (n : ℝ)) = (n : ℝ) := Real.exp_log hn_pos
        have h3 : Real.exp ((1 / 2) * Real.log (n : ℝ)) = Real.sqrt (n : ℝ) := by
          have hsq : (Real.exp ((1 / 2) * Real.log (n : ℝ))) ^ 2 = (n : ℝ) := by
            rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hn_pos
          rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq]
        rw [h1, h2, h3]
      rw [hn32, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [z]; ring
    rw [hdz, mul_assoc]
    have hrat : 1 ≤ ((n : ℝ) * Real.sqrt (n : ℝ)) * (sM t * Real.sqrt (sM t))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact mul_le_mul (le_of_lt hs_lt_n) (Real.sqrt_le_sqrt (le_of_lt hs_lt_n))
        (Real.sqrt_nonneg _) (le_of_lt hn_pos)
    exact le_mul_of_one_le_right (le_of_lt (Real.exp_pos _)) hrat
  have hamp_ge : (1 : ℝ) ≤ Real.exp (5 / Real.sqrt t) :=
    Real.one_le_exp (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hh_ge : y ≤ hM X := by
    unfold hM; have : 0 < Real.exp (-X) := Real.exp_pos _; linarith
  -- Exact identity vM t = V - sqrt(sigma2 * V)!
  have hv_ident : vM t = V - Real.sqrt (sigma2 * V) := by
    have hV_pos : 0 < V := by
      have : 0 < t := by linarith
      have : V = t * sigma2 := by dsimp only [t, V]; unfold tOf; field_simp [ne_of_gt sigma2_pos]
      rw [this]; exact mul_pos ‹0 < t› sigma2_pos
    have hrt : sigma2 * Real.sqrt (V / sigma2) = Real.sqrt (sigma2 * V) := by
      rw [Real.sqrt_div (le_of_lt hV_pos), Real.sqrt_mul (le_of_lt sigma2_pos)]
      have hne : Real.sqrt sigma2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr sigma2_pos)
      field_simp [hne]; rw [Real.sq_sqrt (le_of_lt sigma2_pos)]
    dsimp only [vM, sM, t, tOf]
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt sigma2_pos), hrt]
  have hgauss_ge : Real.exp (-(y ^ 2) / (2 * (V - Real.sqrt (sigma2 * V)))) ≤
      Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
    rw [hv_ident]
    apply Real.exp_le_exp.mpr
    have hsq : (X - 5 / 4) ^ 2 ≤ y ^ 2 := by
      have h1 : -y ≤ X - 5 / 4 := by linarith
      have h2 : X - 5 / 4 ≤ y := by linarith
      nlinarith
    have hden_pos : 0 < 2 * (V - Real.sqrt (sigma2 * V)) := by rw [← hv_ident]; linarith
    rw [neg_div, neg_div]
    linarith [div_le_div_of_nonneg_right hsq (le_of_lt hden_pos)]
  have hh_pos : 0 < hM X := hM_pos hX_pos
  have h1 := mul_le_mul hexp_pref hamp_ge (by norm_num) (by positivity)
  have h2 := mul_le_mul h1 hh_ge (by linarith) (by positivity)
  have h3 := mul_le_mul h2 hgauss_ge (le_of_lt (Real.exp_pos _)) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (by unfold epsM; positivity : 0 ≤ epsM)
  have heps : epsM = 1 / 100000000 := rfl
  calc (1 / 100000000 : ℝ) * y * Real.exp (-(2 * y)) *
          Real.exp (-(y ^ 2) / (2 * (V - Real.sqrt (sigma2 * V))))
      = epsM * (Real.exp (-(2 * y)) * 1 * y *
          Real.exp (-(y ^ 2) / (2 * (V - Real.sqrt (sigma2 * V))))) := by rw [heps]; ring
    _ ≤ epsM * (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹ *
          Real.exp (5 / Real.sqrt t) * hM X * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))) := h4
    _ = _ := by ring

/-- **Theorem 26 (Uniform Non-Asymptotic Lower Bound at the Exact Inhomogeneous Mertens Front):**
For ANY variance sequence in the real-prime Mertens envelope, EVERY `n ≥ 1`, and EVERY `y ≤ 0`:
`u_n((n/2)*ln 2 + V_n - (3/4)*ln n + y) ≥ 1 / 1000000000`. -/
theorem inhomogeneous_prime_shell_bramson_front_lower_bound {varSeq : ℕ → ℝ}
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ varSeq k) (hhi : ∀ k, varSeq k ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4)
    (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : y ≤ 0) :
    (1 / 1000000000 : ℝ) ≤
      uInhomog varSeq n
        (((n : ℝ) / 2) * Real.log 2 + cumVar varSeq n - (3 / 4) * Real.log (n : ℝ) + y) := by
  have hpos : ∀ k, 0 < varSeq k := fun k => by linarith [hlo k, sigma2_pos]
  by_cases h17 : 17 ≤ n
  · -- For n ≥ 17: antitonicity + Theorem 25 at y = 1!
    have hanti : uInhomog varSeq n
          (((n : ℝ) / 2) * Real.log 2 + cumVar varSeq n - (3 / 4) * Real.log (n : ℝ) + 1) ≤
        uInhomog varSeq n
          (((n : ℝ) / 2) * Real.log 2 + cumVar varSeq n - (3 / 4) * Real.log (n : ℝ) + y) :=
      uInhomog_antitone hpos n (by linarith)
    have h25 := inhomogeneous_prime_shell_bramson_lower_tail_diffusive hlo hhi hdel n h17 1 le_rfl
    set V : ℝ := cumVar varSeq n
    set t : ℝ := tOf varSeq n
    have ht16 : 16 ≤ t := tOf_ge_sixteen hdel h17
    have hV_pos : 0 < V := by
      have : V = t * sigma2 := by dsimp only [t, V]; unfold tOf; field_simp [ne_of_gt sigma2_pos]
      rw [this]; exact mul_pos (by linarith) sigma2_pos
    have hv_ident : vM t = V - Real.sqrt (sigma2 * V) := by
      have hrt : sigma2 * Real.sqrt (V / sigma2) = Real.sqrt (sigma2 * V) := by
        rw [Real.sqrt_div (le_of_lt hV_pos), Real.sqrt_mul (le_of_lt sigma2_pos)]
        have hne : Real.sqrt sigma2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr sigma2_pos)
        field_simp [hne]; rw [Real.sq_sqrt (le_of_lt sigma2_pos)]
      dsimp only [vM, sM, t, tOf]
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt sigma2_pos), hrt]
    have hden_ge8 : 8 ≤ 2 * (V - Real.sqrt (sigma2 * V)) := by
      rw [← hv_ident]; unfold vM
      have hs := sigma2_gt; have hs12 := sM_ge_twelve ht16
      nlinarith only [hs, hs12]
    have hgauss : Real.exp (-(1 / 8)) ≤
        Real.exp (-((1 : ℝ) ^ 2) / (2 * (V - Real.sqrt (sigma2 * V)))) := by
      apply Real.exp_le_exp.mpr; rw [neg_div, one_pow]
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) hden_ge8
      linarith
    have he_lb : (1 / 10 : ℝ) ≤ Real.exp (-(2 * 1)) * Real.exp (-(1 / 8)) := by
      rw [← Real.exp_add, show -(2 * (1 : ℝ)) + -(1 / 8) = -(17 / 8) by ring, Real.exp_neg]
      have := inv_strictAnti₀ (Real.exp_pos (17 / 8 : ℝ)) exp_17_8_lt
      linarith
    have hstep := mul_le_mul_of_nonneg_left hgauss
      (by positivity : 0 ≤ (1 / 100000000 : ℝ) * 1 * Real.exp (-(2 * 1)))
    have hstep2 : (1 / 1000000000 : ℝ) ≤
        (1 / 100000000 : ℝ) * 1 * Real.exp (-(2 * 1)) * Real.exp (-(1 / 8)) := by
      have : (1 / 100000000 : ℝ) * 1 * Real.exp (-(2 * 1)) * Real.exp (-(1 / 8)) =
          (1 / 100000000 : ℝ) * (Real.exp (-(2 * 1)) * Real.exp (-(1 / 8))) := by ring
      rw [this]; linarith
    linarith
  · -- For 1 ≤ n ≤ 16: uniform width-1/4 Gaussian rectangle lower bound!
    have hn16 : n ≤ 16 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_le16 : (n : ℝ) ≤ 16 := by exact_mod_cast hn16
    set V : ℝ := cumVar varSeq n
    set Δ : ℝ := cumDelta varSeq n
    have hD_lo : -(1 / 4 : ℝ) ≤ Δ := (abs_le.mp (hdel n)).1
    have hD_hi : Δ ≤ 1 / 4 := (abs_le.mp (hdel n)).2
    have hV_eq : V = (n : ℝ) * sigma2 + Δ := by dsimp only [V, Δ]; unfold cumDelta; ring
    have hV_ge : (24 / 100 : ℝ) ≤ V := by
      have h1 : varSeq 0 ≤ V := by
        dsimp only [V]; unfold cumVar
        have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        exact Finset.single_le_sum (fun j _ => le_of_lt (hpos j)) hmem
      have h2 := hlo 0
      have hs := sigma2_gt
      nlinarith only [h1, h2, hs]
    have hV_pos : 0 < V := by linarith
    have hV_le : V ≤ 58 / 10 := by
      have hs := sigma2_lt
      nlinarith only [hV_eq, hn_le16, hD_hi, hs]
    set x0 : ℝ := ((n : ℝ) / 2) * Real.log 2 + V - (3 / 4) * Real.log (n : ℝ)
    have hanti : uInhomog varSeq n x0 ≤ uInhomog varSeq n (x0 + y) :=
      uInhomog_antitone hpos n (by linarith)
    have hx0_nn : 0 ≤ x0 := by
      dsimp only [x0]
      have hlog := log_lt_half_sub hn_pos
      have hln2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hV_alt : (n : ℝ) * sigma2 - 1 / 4 ≤ V := by linarith
      have hs2 : sigma2 = Real.log 2 / 2 := rfl
      nlinarith only [hlog, hln2, hV_alt, hs2, hn_ge1]
    have hx0_le : x0 ≤ 2 * V + 1 / 4 := by
      dsimp only [x0]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
      have hrew : ((n : ℝ) / 2) * Real.log 2 + V = 2 * V - Δ := by
        rw [hV_eq]; unfold sigma2; ring
      linarith
    have hu_ge := le_trans (gaussTailVar_ge_quarter_rect hV_pos hx0_nn)
      (gaussTailVar_le_uInhomog hpos n hn x0)
    -- Uniform bound (x0 + 1/4)^2 / (2 * V) ≤ 14 for ALL V ∈ [0.24, 5.80]!
    have hexp_le14 : (x0 + 1 / 4) ^ 2 / (2 * V) ≤ 14 := by
      rw [div_le_iff₀ (by linarith)]
      have hsq : (x0 + 1 / 4) ^ 2 ≤ (2 * V + 1 / 2) ^ 2 := by nlinarith only [hx0_nn, hx0_le]
      have hquad : (2 * V + 1 / 2) ^ 2 ≤ 28 * V := by nlinarith only [hV_ge, hV_le]
      linarith
    have hden_lt : Real.sqrt (2 * Real.pi) * Real.sqrt V < 7 := by
      have hpi := Real.pi_lt_four
      have hpi0 := Real.pi_pos
      have hsq : (Real.sqrt (2 * Real.pi) * Real.sqrt V) ^ 2 < 49 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hV_pos)]
        nlinarith only [hpi, hpi0, hV_le, hV_pos]
      have hnn : 0 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt V := by positivity
      nlinarith only [hsq, hnn]
    have hinv_den : (1 / 7 : ℝ) < (Real.sqrt (2 * Real.pi) * Real.sqrt V)⁻¹ := by
      have := inv_strictAnti₀ (by have := Real.pi_pos; positivity) hden_lt
      norm_num at this ⊢; exact this
    have hexp_ge : (1 / 1250000 : ℝ) < Real.exp (-((x0 + 1 / 4) ^ 2) / (2 * V)) := by
      have h1 : Real.exp (-14 : ℝ) ≤ Real.exp (-((x0 + 1 / 4) ^ 2) / (2 * V)) := by
        apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
      have h2 : (1 / 1250000 : ℝ) < Real.exp (-14) := by
        rw [Real.exp_neg]
        have := inv_strictAnti₀ (Real.exp_pos 14) exp_14_lt
        linarith
      linarith
    have hphi_ge : (1 / 4 : ℝ) * ((1 / 7 : ℝ) * (1 / 1250000)) ≤
        (1 / 4 : ℝ) * phiVar V (x0 + 1 / 4) := by
      unfold phiVar
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_of_lt (mul_lt_mul'' hinv_den hexp_ge (by norm_num) (by norm_num))
    linarith

/-- **Corollary 26b (Complete Two-Sided Non-Asymptotic Inhomogeneous Bramson Theorem):**
For ANY step-variance sequence `varSeq` lying in the real-prime Mertens shell envelope
`(7/10)*sigma2 ≤ varSeq k ≤ (7/4)*sigma2` and `|cumDelta varSeq k| ≤ 1/4`,
pins the exact Mertens-shifted Bramson front `(n/2)*ln 2 + V_n - (3/4)*ln n` from BOTH
above (Theorem 20) and below (Theorem 26) for ALL `n ≥ 1`, and proves matching diffusive
`y * exp(-2*y)` right-tail decay (Theorem 25) for ALL `n ≥ 17, y ≥ 1`. -/
theorem inhomogeneous_prime_shell_bramson_two_sided_front {varSeq : ℕ → ℝ}
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ varSeq k) (hhi : ∀ k, varSeq k ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4) :
    (∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, 0 ≤ y →
      uInhomog varSeq n
          (((n : ℝ) / 2) * Real.log 2 + cumVar varSeq n - (3 / 4) * Real.log (n : ℝ) + y) ≤
        600 * (1 + y) * Real.exp (-(2 * y))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, y ≤ 0 →
      (1 / 1000000000 : ℝ) ≤
        uInhomog varSeq n
          (((n : ℝ) / 2) * Real.log 2 + cumVar varSeq n - (3 / 4) * Real.log (n : ℝ) + y)) ∧
    (∀ n : ℕ, 17 ≤ n → ∀ y : ℝ, 1 ≤ y →
      (1 / 100000000 : ℝ) * y * Real.exp (-(2 * y)) *
          Real.exp (-(y ^ 2) / (2 * (cumVar varSeq n - Real.sqrt (sigma2 * cumVar varSeq n)))) ≤
        uInhomog varSeq n
          (((n : ℝ) / 2) * Real.log 2 + cumVar varSeq n - (3 / 4) * Real.log (n : ℝ) + y)) :=
  ⟨inhomogeneous_prime_shell_bramson_upper_tail hlo hhi hdel,
   inhomogeneous_prime_shell_bramson_front_lower_bound hlo hhi hdel,
   inhomogeneous_prime_shell_bramson_lower_tail_diffusive hlo hhi hdel⟩

end

end ZetaZeroCertificates.InhomogeneousPrimeLowerTail
