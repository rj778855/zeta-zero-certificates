/-
Exact Non-Gaussian Steinhaus Prime-Cosine Binary Mitosis BRW: Bramson Lower Tail (Lean 4)

Formalizes with zero `sorry` and standard Mathlib axioms (Theorem 30; see below):
  For ANY sequence of finite prime shells `shells : ℕ → List ℕ` satisfying:
    - `∀ k, ∀ p ∈ shells k, 2 ≤ p`,
    - `(7 / 10) * sigma2 ≤ shellVar (shells k) ≤ (7 / 4) * sigma2`,
    - `|cumPrimeDelta shells k| ≤ 1 / 4`,
    - `cumPrimeQuartic shells n ≤ 1 / 2` (where `cumPrimeQuartic` sums `1 / p^2`,
      a sharp necessary condition satisfied by all distinct primes since `∑_p 1/p^2 < 0.453`),
  the goal is the matching non-Gaussian lower tail and complete two-sided Bramson front for
  `uPrime shells` (with zero Gaussian approximation on either side).

  Proved in this file:
    - Theorem 30 (`steinhaus_single_prime_subsol_ge`): exact single-prime Steinhaus lower
      comparison on the shifted-Gaussian subsolution profile with `exp(-5 / p^2)` quartic defect.

  Planned (NOT yet proved in this file; no declarations below carry these names):
    - Theorem 31 (`steinhaus_prime_shell_bramson_lower_tail_diffusive`): non-asymptotic
      diffusive `y * exp(-2*y) * exp(-y^2 / (2*(V_n - √(sigma2 * V_n))))` lower tail for all
      `n ≥ 82` and `1 ≤ y ≤ √(V_n - √(sigma2 * V_n))`.
    - Theorem 32 (`steinhaus_prime_shell_bramson_front_lower_bound`): uniform non-asymptotic
      front lower bound for all `n ≥ 1` and `y ≤ 0`.
    - Corollary 32b (`steinhaus_prime_shell_bramson_two_sided_front`): complete two-sided
      non-Gaussian Steinhaus Bramson front combining Module 10 (Theorem 28) and Module 11.
    - Theorem 33 (`real_steinhaus_shells_1_2_verify_quartic`): certifies the real first two
      dyadic prime shells `[2, 3, 5, 7]` and `[11..53]` satisfy the full quartic envelope.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic
public import ZetaZeroCertificates.InhomogeneousPrimeLowerTail
public import ZetaZeroCertificates.SteinhausPrimeMitosis

@[expose] public section

namespace ZetaZeroCertificates.SteinhausPrimeLowerTail

noncomputable section

open MeasureTheory Set Filter Finset
open ZetaZeroCertificates.InhomogeneousPrimeMitosis
open ZetaZeroCertificates.InhomogeneousPrimeLowerTail
open ZetaZeroCertificates.SteinhausPrimeMitosis

/-! ## Section 1: Quartic Prime-Shell Sum & Bessel-Free Riccati Engine -/

/-- Exact quartic cumulant sum `Q(ps) = ∑_{p ∈ ps} 1 / p^2` of a prime shell. -/
def shellQuartic : List ℕ → ℝ
  | [] => 0
  | p :: ps => 1 / ((p : ℝ) ^ 2) + shellQuartic ps

/-- Cumulative quartic prime sum `Q_n = ∑_{k < n} shellQuartic (shells k)`. -/
def cumPrimeQuartic (shells : ℕ → List ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, shellQuartic (shells k)

lemma shellQuartic_nonneg (ps : List ℕ) : 0 ≤ shellQuartic ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => unfold shellQuartic; positivity

lemma cumPrimeQuartic_nonneg (shells : ℕ → List ℕ) (n : ℕ) : 0 ≤ cumPrimeQuartic shells n :=
  Finset.sum_nonneg fun k _ => shellQuartic_nonneg (shells k)

lemma cumPrimeQuartic_succ (shells : ℕ → List ℕ) (n : ℕ) :
    cumPrimeQuartic shells (n + 1) = cumPrimeQuartic shells n + shellQuartic (shells n) := by
  unfold cumPrimeQuartic; rw [Finset.sum_range_succ]

/-- Modified Bessel function `I_0(a)`. -/
def besselI0 (a : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (a * Real.cos θ)

/-- Modified Bessel function `I_1(a)`. -/
def besselI1 (a : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.exp (a * Real.cos θ)

/-- Bessel ratio `c(a) = I_1(a) / I_0(a) = E_a[cos θ]`. -/
def besselRatio (a : ℝ) : ℝ := besselI1 a / besselI0 a

lemma besselI0_zero : besselI0 0 = 1 := by
  unfold besselI0
  simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by positivity)

lemma besselI1_zero : besselI1 0 = 0 := by
  unfold besselI1
  simp only [zero_mul, Real.exp_zero, mul_one]
  have hcos : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
  rw [hcos, mul_zero]

lemma besselRatio_zero : besselRatio 0 = 0 := by
  unfold besselRatio; rw [besselI1_zero, zero_div]

lemma besselI0_eq_cosh (a : ℝ) :
    besselI0 a = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cosh (a * Real.cos θ) := by
  unfold besselI0; congr 1
  set g : ℝ → ℝ := fun θ => Real.exp (a * Real.cos θ)
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) := by
    have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := 2 * Real.pi)
    rw [zero_add, show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring] at hcomp
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro θ; dsimp only [g]; simp [Real.cos_add_two_pi]
    have hper_eq := hper.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at hper_eq; linarith
  have hi1 : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) _ _
  have hi2 : IntervalIntegrable (fun θ => g (θ + Real.pi)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) _ _
  have havg : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + g (θ + Real.pi)) / 2 := by
    simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, ← hshift]; ring
  rw [havg]; congr 1; ext θ
  dsimp only [g]; rw [Real.cos_add_pi, Real.cosh_eq]; congr 1; ring_nf

lemma besselI1_eq_sinh (a : ℝ) :
    besselI1 a = (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sinh (a * Real.cos θ) := by
  unfold besselI1; congr 1
  set g : ℝ → ℝ := fun θ => Real.cos θ * Real.exp (a * Real.cos θ)
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) := by
    have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := 2 * Real.pi)
    rw [zero_add, show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring] at hcomp
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro θ; dsimp only [g]; simp [Real.cos_add_two_pi]
    have hper_eq := hper.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at hper_eq; linarith
  have hi1 : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) _ _
  have hi2 : IntervalIntegrable (fun θ => g (θ + Real.pi)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) _ _
  have havg : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + g (θ + Real.pi)) / 2 := by
    simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, ← hshift]; ring
  rw [havg]; congr 1; ext θ
  dsimp only [g]; rw [Real.cos_add_pi, Real.sinh_eq]
  have h1 : a * -Real.cos θ = -(a * Real.cos θ) := by ring
  rw [h1]; ring

lemma besselI0_ge_one (a : ℝ) : 1 ≤ besselI0 a := by
  rw [besselI0_eq_cosh]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hle : ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cosh (a * Real.cos θ) :=
    intervalIntegral.integral_mono_on (le_of_lt hpi) intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun θ _ => Real.one_le_cosh _)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
  have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hpi))
  rwa [inv_mul_cancel₀ (ne_of_gt hpi)] at hm

lemma besselI0_pos (a : ℝ) : 0 < besselI0 a := by linarith [besselI0_ge_one a]

lemma besselI1_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ besselI1 a := by
  rw [besselI1_eq_sinh]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
  by_cases hc : 0 ≤ Real.cos θ
  · exact mul_nonneg hc (Real.sinh_nonneg_iff.mpr (mul_nonneg ha hc))
  · push Not at hc
    have hs : Real.sinh (a * Real.cos θ) ≤ 0 :=
      Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha (le_of_lt hc))
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hc) hs

lemma besselRatio_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ besselRatio a :=
  div_nonneg (besselI1_nonneg ha) (le_of_lt (besselI0_pos a))

/-- **Exact Integration-by-Parts Identity for `sin^2 θ * exp(a * cos θ)`:**
`∫_0^{2π} sin^2 θ * exp(a * cos θ) = (1 / a) * ∫_0^{2π} cos θ * exp(a * cos θ)` for `a ≠ 0`. -/
lemma integral_sin_sq_exp_cos {a : ℝ} (ha : a ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.sin θ) ^ 2 * Real.exp (a * Real.cos θ) =
      a⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.exp (a * Real.cos θ) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun θ => Real.sin θ)
    (u' := fun θ => Real.cos θ)
    (v := fun θ => -(a⁻¹ * Real.exp (a * Real.cos θ)))
    (v' := fun θ => Real.sin θ * Real.exp (a * Real.cos θ))
    (a := 0) (b := 2 * Real.pi)
    (fun θ _ => Real.hasDerivAt_sin θ)
    (fun θ _ => by
      have h1 : HasDerivAt (fun θ => a * Real.cos θ) (a * -Real.sin θ) θ :=
        (Real.hasDerivAt_cos θ).const_mul a
      have h2 := ((Real.hasDerivAt_exp (a * Real.cos θ)).comp θ h1).const_mul a⁻¹
      have h3 := h2.neg
      refine h3.congr_deriv ?_
      field_simp [ha])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h1 : (fun θ : ℝ => Real.sin θ * (Real.sin θ * Real.exp (a * Real.cos θ))) =
      fun θ : ℝ => (Real.sin θ) ^ 2 * Real.exp (a * Real.cos θ) := by ext θ; ring
  have h2 : (fun θ : ℝ => Real.cos θ * -(a⁻¹ * Real.exp (a * Real.cos θ))) =
      fun θ : ℝ => (-a⁻¹) * (Real.cos θ * Real.exp (a * Real.cos θ)) := by ext θ; ring
  rw [h1, h2, Real.sin_two_pi, Real.sin_zero, intervalIntegral.integral_const_mul] at hibp
  simp only [zero_mul, sub_zero, neg_mul, sub_neg_eq_add, zero_add] at hibp
  exact hibp

/-- **Exact Second Moment Identity:**
`(2π)⁻¹ ∫_0^{2π} cos^2 θ * exp(a * cos θ) = besselI0 a - besselI1 a / a` for `a ≠ 0`. -/
lemma integral_cos_sq_exp_cos {a : ℝ} (ha : a ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 * Real.exp (a * Real.cos θ) =
      besselI0 a - besselI1 a / a := by
  have hsplit : (fun θ : ℝ => (Real.cos θ) ^ 2 * Real.exp (a * Real.cos θ)) =
      fun θ : ℝ => Real.exp (a * Real.cos θ) - (Real.sin θ) ^ 2 * Real.exp (a * Real.cos θ) := by
    ext θ
    have hsc : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsc]; ring
  rw [hsplit, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_sq_exp_cos ha]
  unfold besselI0 besselI1; ring

lemma integral_cos_sq_cosh_cos {a : ℝ} (ha : a ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 * Real.cosh (a * Real.cos θ) =
      besselI0 a - besselI1 a / a := by
  rw [← integral_cos_sq_exp_cos ha]; congr 1
  set g : ℝ → ℝ := fun θ => (Real.cos θ) ^ 2 * Real.exp (a * Real.cos θ)
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) := by
    have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := 2 * Real.pi)
    rw [zero_add, show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring] at hcomp
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro θ; dsimp only [g]; simp [Real.cos_add_two_pi]
    have hper_eq := hper.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at hper_eq; linarith
  have hi1 : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) _ _
  have hi2 : IntervalIntegrable (fun θ => g (θ + Real.pi)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) _ _
  have havg : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + g (θ + Real.pi)) / 2 := by
    simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, ← hshift]; ring
  rw [havg]; congr 1; ext θ
  dsimp only [g]; rw [Real.cos_add_pi, Real.cosh_eq]
  have h1 : a * -Real.cos θ = -(a * Real.cos θ) := by ring
  rw [h1]; ring

/-- Derivative `d/da besselI0 a = besselI1 a` by differentiation under the integral sign. -/
lemma hasDerivAt_besselI0 (a : ℝ) : HasDerivAt besselI0 (besselI1 a) a := by
  unfold besselI0 besselI1
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x θ => Real.exp (x * Real.cos θ))
    (F' := fun x θ => Real.cos θ * Real.exp (x * Real.cos θ))
    (x₀ := a) (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
    (s := Metric.ball a 1) (bound := fun _ => Real.exp (|a| + 1))
    (Metric.ball_mem_nhds a one_pos)
    (Eventually.of_forall fun x => (Continuous.aestronglyMeasurable (by fun_prop)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun θ _ x hx => by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hx_le : x * Real.cos θ ≤ |a| + 1 := by
        have h1 : |x * Real.cos θ| = |x| * |Real.cos θ| := abs_mul x (Real.cos θ)
        have h2 : |x| ≤ |a| + 1 := by
          have := abs_sub_abs_le_abs_sub x a; linarith
        have h3 : |x| * |Real.cos θ| ≤ |x| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg x)
        linarith [le_abs_self (x * Real.cos θ)]
      calc |Real.cos θ| * Real.exp (x * Real.cos θ)
          ≤ 1 * Real.exp (x * Real.cos θ) :=
            mul_le_mul_of_nonneg_right hc (le_of_lt (Real.exp_pos _))
        _ = Real.exp (x * Real.cos θ) := one_mul _
        _ ≤ Real.exp (|a| + 1) := Real.exp_le_exp.mpr hx_le)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ x _ => by
      have hlin : HasDerivAt (fun y => y * Real.cos θ) (Real.cos θ) x := by
        simpa using (hasDerivAt_id x).mul_const (Real.cos θ)
      exact hlin.exp.congr_deriv (mul_comm _ _))
  exact hmain.2.const_mul (2 * Real.pi)⁻¹

/-- Derivative `d/da besselI1 a = (2π)⁻¹ ∫ cos^2 θ * exp(a * cos θ)`. -/
lemma hasDerivAt_besselI1 (a : ℝ) :
    HasDerivAt besselI1
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos θ) ^ 2 * Real.exp (a * Real.cos θ)) a := by
  unfold besselI1
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x θ => Real.cos θ * Real.exp (x * Real.cos θ))
    (F' := fun x θ => (Real.cos θ) ^ 2 * Real.exp (x * Real.cos θ))
    (x₀ := a) (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
    (s := Metric.ball a 1) (bound := fun _ => Real.exp (|a| + 1))
    (Metric.ball_mem_nhds a one_pos)
    (Eventually.of_forall fun x => (Continuous.aestronglyMeasurable (by fun_prop)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun θ _ x hx => by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      have hc : (Real.cos θ) ^ 2 ≤ 1 := by
        have := Real.cos_sq_le_one θ; exact this
      have hx_le : x * Real.cos θ ≤ |a| + 1 := by
        have h1 : |x * Real.cos θ| = |x| * |Real.cos θ| := abs_mul x (Real.cos θ)
        have h2 : |x| ≤ |a| + 1 := by
          have := abs_sub_abs_le_abs_sub x a; linarith
        have h3 : |x| * |Real.cos θ| ≤ |x| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg x)
        linarith [le_abs_self (x * Real.cos θ)]
      calc (Real.cos θ) ^ 2 * Real.exp (x * Real.cos θ)
          ≤ 1 * Real.exp (x * Real.cos θ) :=
            mul_le_mul_of_nonneg_right hc (le_of_lt (Real.exp_pos _))
        _ = Real.exp (x * Real.cos θ) := one_mul _
        _ ≤ Real.exp (|a| + 1) := Real.exp_le_exp.mpr hx_le)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ x _ => by
      have hlin : HasDerivAt (fun y => y * Real.cos θ) (Real.cos θ) x := by
        simpa using (hasDerivAt_id x).mul_const (Real.cos θ)
      have he := (Real.hasDerivAt_exp (x * Real.cos θ)).comp x hlin
      exact (he.const_mul (Real.cos θ)).congr_deriv (by ring))
  exact hmain.2.const_mul (2 * Real.pi)⁻¹

/-- **Exact Riccati ODE for `besselRatio a = I_1(a) / I_0(a)`:**
`c'(a) = 1 - c(a) / a - c(a)^2` for all `a ≠ 0`. -/
lemma hasDerivAt_besselRatio {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt besselRatio (1 - besselRatio a / a - (besselRatio a) ^ 2) a := by
  have hI0_ne : besselI0 a ≠ 0 := ne_of_gt (besselI0_pos a)
  have hd1 := hasDerivAt_besselI1 a
  rw [integral_cos_sq_exp_cos ha] at hd1
  have hd := hd1.div (hasDerivAt_besselI0 a) hI0_ne
  refine hd.congr_deriv ?_
  unfold besselRatio
  field_simp [hI0_ne, ha]

lemma continuous_besselRatio : Continuous besselRatio := by
  unfold besselRatio
  exact (fun a => (hasDerivAt_besselI1 a).continuousAt) |> continuous_iff_continuousAt.mpr
    |> fun h1 => h1.div
      (continuous_iff_continuousAt.mpr fun a => (hasDerivAt_besselI0 a).continuousAt)
      (fun a => ne_of_gt (besselI0_pos a))

/-- **Generic Riccati Subsolution Comparison:**
If `f 0 = 0`, `ContinuousOn f (Icc 0 b)`, `HasDerivAt f (f' x) x` on `Ioc 0 b`,
and `f' x < 1 - f x / x - (f x)^2` on `Ioc 0 b`, then `f x ≤ besselRatio x` on `[0, b]`. -/
lemma riccati_subsolution_le {b : ℝ} (hb : 0 ≤ b) {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Icc 0 b))
    (hf_deriv : ∀ x ∈ Ioc 0 b, HasDerivAt f (f' x) x)
    (hf_strict : ∀ x ∈ Ioc 0 b, f' x < 1 - f x / x - (f x) ^ 2) :
    ∀ x ∈ Icc 0 b, f x ≤ besselRatio x := by
  set g : ℝ → ℝ := fun x => besselRatio x - f x
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    continuous_besselRatio.continuousOn.sub hf_cont
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hb⟩ hg_cont
  suffices h0 : 0 ≤ g x₀ by
    intro x hx
    have hle : g x₀ ≤ g x := hx₀_min hx
    dsimp only [g] at hle h0; linarith
  by_contra hneg
  push Not at hneg
  have hx₀_pos : 0 < x₀ := by
    by_contra hle0
    have heq : x₀ = 0 := le_antisymm (not_lt.mp hle0) hx₀_mem.1
    rw [heq] at hneg
    dsimp only [g] at hneg
    rw [besselRatio_zero, hf0, sub_self] at hneg
    linarith
  have hx₀_ioc : x₀ ∈ Ioc 0 b := ⟨hx₀_pos, hx₀_mem.2⟩
  have hg_deriv : HasDerivAt g ((1 - besselRatio x₀ / x₀ - (besselRatio x₀) ^ 2) - f' x₀) x₀ :=
    (hasDerivAt_besselRatio (ne_of_gt hx₀_pos)).sub (hf_deriv x₀ hx₀_ioc)
  -- Since x₀ is a minimum of g on Icc 0 b and 0 < x₀, g'(x₀) ≤ 0!
  have hg_nonpos : (1 - besselRatio x₀ / x₀ - (besselRatio x₀) ^ 2) - f' x₀ ≤ 0 := by
    have hwithin : HasDerivWithinAt g
        ((1 - besselRatio x₀ / x₀ - (besselRatio x₀) ^ 2) - f' x₀) (Iic x₀) x₀ :=
      hg_deriv.hasDerivWithinAt
    -- For every t ∈ [0, x₀), (g t - g x₀) / (t - x₀) ≤ 0
    have hslope : ∀ᶠ t in nhdsWithin x₀ (Iio x₀), (t - x₀)⁻¹ * (g t - g x₀) ≤ 0 := by
      have hmem : Ioo (0 : ℝ) x₀ ∈ nhdsWithin x₀ (Iio x₀) :=
        Ioo_mem_nhdsLT hx₀_pos
      filter_upwards [hmem] with t ht
      have hge : g x₀ ≤ g t := hx₀_min ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hx₀_mem.2⟩
      have hneg_d : t - x₀ < 0 := sub_neg.mpr ht.2
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (le_of_lt hneg_d)) (sub_nonneg.mpr hge)
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp
      (hwithin.mono Iio_subset_Iic_self)
    have hdiff : Iio x₀ \ {x₀} = Iio x₀ := sdiff_singleton_eq_self (lt_irrefl x₀)
    rw [hdiff] at htend
    have hlim := le_of_tendsto htend (by
      filter_upwards [hslope] with t ht
      simpa [slope_def_field, div_eq_inv_mul] using ht)
    exact hlim
  -- On the other hand, 0 ≤ c(x₀) < f(x₀) ⇒ 1 - c/x₀ - c^2 > 1 - f/x₀ - f^2 > f'(x₀)!
  have hc_nn : 0 ≤ besselRatio x₀ := besselRatio_nonneg (le_of_lt hx₀_pos)
  have hc_lt_f : besselRatio x₀ < f x₀ := by dsimp only [g] at hneg; linarith
  have h1 : besselRatio x₀ / x₀ < f x₀ / x₀ := div_lt_div_of_pos_right hc_lt_f hx₀_pos
  have h2 : (besselRatio x₀) ^ 2 < (f x₀) ^ 2 := by nlinarith
  have h3 := hf_strict x₀ hx₀_ioc
  linarith

/-- **Generic Riccati Supersolution Comparison:**
If `f 0 = 0`, `ContinuousOn f (Icc 0 b)`, `HasDerivAt f (f' x) x` on `Ioc 0 b`,
`0 ≤ f x` on `Ioc 0 b`, and `1 - f x / x - (f x)^2 < f' x` on `Ioc 0 b`, then
`besselRatio x ≤ f x` on `[0, b]`. -/
lemma riccati_supersolution_ge {b : ℝ} (hb : 0 ≤ b) {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Icc 0 b))
    (hf_deriv : ∀ x ∈ Ioc 0 b, HasDerivAt f (f' x) x)
    (hf_nn : ∀ x ∈ Ioc 0 b, 0 ≤ f x)
    (hf_strict : ∀ x ∈ Ioc 0 b, 1 - f x / x - (f x) ^ 2 < f' x) :
    ∀ x ∈ Icc 0 b, besselRatio x ≤ f x := by
  set g : ℝ → ℝ := fun x => f x - besselRatio x
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    hf_cont.sub continuous_besselRatio.continuousOn
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hb⟩ hg_cont
  suffices h0 : 0 ≤ g x₀ by
    intro x hx
    have hle : g x₀ ≤ g x := hx₀_min hx
    dsimp only [g] at hle h0; linarith
  by_contra hneg
  push Not at hneg
  have hx₀_pos : 0 < x₀ := by
    by_contra hle0
    have heq : x₀ = 0 := le_antisymm (not_lt.mp hle0) hx₀_mem.1
    rw [heq] at hneg
    dsimp only [g] at hneg
    rw [besselRatio_zero, hf0, sub_self] at hneg
    linarith
  have hx₀_ioc : x₀ ∈ Ioc 0 b := ⟨hx₀_pos, hx₀_mem.2⟩
  have hg_deriv : HasDerivAt g (f' x₀ - (1 - besselRatio x₀ / x₀ - (besselRatio x₀) ^ 2)) x₀ :=
    (hf_deriv x₀ hx₀_ioc).sub (hasDerivAt_besselRatio (ne_of_gt hx₀_pos))
  have hg_nonpos : f' x₀ - (1 - besselRatio x₀ / x₀ - (besselRatio x₀) ^ 2) ≤ 0 := by
    have hwithin : HasDerivWithinAt g
        (f' x₀ - (1 - besselRatio x₀ / x₀ - (besselRatio x₀) ^ 2)) (Iic x₀) x₀ :=
      hg_deriv.hasDerivWithinAt
    have hslope : ∀ᶠ t in nhdsWithin x₀ (Iio x₀), (t - x₀)⁻¹ * (g t - g x₀) ≤ 0 := by
      have hmem : Ioo (0 : ℝ) x₀ ∈ nhdsWithin x₀ (Iio x₀) := Ioo_mem_nhdsLT hx₀_pos
      filter_upwards [hmem] with t ht
      have hge : g x₀ ≤ g t := hx₀_min ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hx₀_mem.2⟩
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (le_of_lt (sub_neg.mpr ht.2)))
        (sub_nonneg.mpr hge)
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp
      (hwithin.mono Iio_subset_Iic_self)
    have hdiff : Iio x₀ \ {x₀} = Iio x₀ := sdiff_singleton_eq_self (lt_irrefl x₀)
    rw [hdiff] at htend
    exact le_of_tendsto htend (by
      filter_upwards [hslope] with t ht
      simpa [slope_def_field, div_eq_inv_mul] using ht)
  have hf_x₀_nn : 0 ≤ f x₀ := hf_nn x₀ hx₀_ioc
  have hf_lt_c : f x₀ < besselRatio x₀ := by dsimp only [g] at hneg; linarith
  have h1 : f x₀ / x₀ < besselRatio x₀ / x₀ := div_lt_div_of_pos_right hf_lt_c hx₀_pos
  have h2 : (f x₀) ^ 2 < (besselRatio x₀) ^ 2 := by nlinarith
  have h3 := hf_strict x₀ hx₀_ioc
  linarith

/-- **Global Rational Lower Bound on `I_1(a) / I_0(a)`:**
`(a^2 + 2*a) / (a^2 + 3*a + 4) ≤ besselRatio a` for ALL `a ≥ 0`. -/
lemma besselRatio_ge_rational {a : ℝ} (ha : 0 ≤ a) :
    (a ^ 2 + 2 * a) / (a ^ 2 + 3 * a + 4) ≤ besselRatio a := by
  have h := riccati_subsolution_le ha
    (f := fun x => (x ^ 2 + 2 * x) / (x ^ 2 + 3 * x + 4))
    (f' := fun x => (x ^ 2 + 8 * x + 8) / (x ^ 2 + 3 * x + 4) ^ 2)
    (by norm_num)
    (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop))
      (fun x hx => ne_of_gt (by nlinarith [hx.1])))
    (fun x hx => by
      have hD : 0 < x ^ 2 + 3 * x + 4 := by nlinarith [hx.1]
      have hn : HasDerivAt (fun y : ℝ => y ^ 2 + 2 * y) (2 * x + 2) x := by
        have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        exact h1.add h2
      have hd : HasDerivAt (fun y : ℝ => y ^ 2 + 3 * y + 4) (2 * x + 3) x := by
        have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have h2 : HasDerivAt (fun y : ℝ => 3 * y) 3 x := by
          simpa using (hasDerivAt_id x).const_mul 3
        exact (h1.add h2).add_const 4
      refine (hn.div hd (ne_of_gt hD)).congr_deriv ?_
      field_simp [ne_of_gt hD]; ring)
    (fun x hx => by
      have hx0 : 0 < x := hx.1
      have hD : 0 < x ^ 2 + 3 * x + 4 := by nlinarith
      have hdiff : (1 - (x ^ 2 + 2 * x) / (x ^ 2 + 3 * x + 4) / x -
            ((x ^ 2 + 2 * x) / (x ^ 2 + 3 * x + 4)) ^ 2) -
          (x ^ 2 + 8 * x + 8) / (x ^ 2 + 3 * x + 4) ^ 2 =
          (x ^ 3 + 7 * x ^ 2 + 6 * x) / (x ^ 2 + 3 * x + 4) ^ 2 := by
        field_simp [ne_of_gt hx0, ne_of_gt hD]; ring
      have hpos : 0 < (x ^ 3 + 7 * x ^ 2 + 6 * x) / (x ^ 2 + 3 * x + 4) ^ 2 := by positivity
      linarith)
  exact h a ⟨ha, le_rfl⟩

/-- **Sharp Taylor Lower Bound on `I_1(a) / I_0(a)`:**
`a / 2 - a ^ 3 / 16 ≤ besselRatio a` for all `0 ≤ a ≤ 4`. -/
lemma besselRatio_ge_cubic {a : ℝ} (ha0 : 0 ≤ a) (ha4 : a ≤ 4) :
    a / 2 - a ^ 3 / 16 ≤ besselRatio a := by
  by_cases ha_eq : a = 4
  · -- At a = 4, a/2 - a^3/16 = 2 - 4 = -2 ≤ 0 ≤ besselRatio 4!
    subst ha_eq; linarith [besselRatio_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  · have ha_lt : a < 4 := lt_of_le_of_ne ha4 ha_eq
    have h := riccati_subsolution_le ha0
      (f := fun x => x / 2 - x ^ 3 / 16)
      (f' := fun x => 1 / 2 - 3 * x ^ 2 / 16)
      (by norm_num)
      (Continuous.continuousOn (by fun_prop))
      (fun x _ => by
        have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
          simpa using (hasDerivAt_id x).div_const 2
        have h2 : HasDerivAt (fun y : ℝ => y ^ 3 / 16) (3 * x ^ 2 / 16) x := by
          simpa using ((hasDerivAt_pow 3 x).div_const 16).congr_deriv (by ring)
        exact h1.sub h2)
      (fun x hx => by
        have hx0 : 0 < x := hx.1
        have hx4 : x < 4 := lt_of_le_of_lt hx.2 ha_lt
        have hdiff : (1 - (x / 2 - x ^ 3 / 16) / x - (x / 2 - x ^ 3 / 16) ^ 2) -
            (1 / 2 - 3 * x ^ 2 / 16) = (x ^ 4 / 256) * (16 - x ^ 2) := by
          field_simp [ne_of_gt hx0]; ring
        have hpos : 0 < (x ^ 4 / 256) * (16 - x ^ 2) :=
          mul_pos (by positivity) (by nlinarith)
        linarith)
    exact h a ⟨ha0, le_rfl⟩

/-- **Global Linear Upper Bound on `I_1(a) / I_0(a)`:**
`besselRatio a ≤ a / 2` for ALL `a ≥ 0`. -/
lemma besselRatio_le_half {a : ℝ} (ha : 0 ≤ a) : besselRatio a ≤ a / 2 := by
  have h := riccati_supersolution_ge ha
    (f := fun x => x / 2) (f' := fun _ => 1 / 2)
    (by norm_num)
    (Continuous.continuousOn (by fun_prop))
    (fun x _ => by simpa using (hasDerivAt_id x).div_const 2)
    (fun x hx => by linarith [hx.1])
    (fun x hx => by
      have hx0 : 0 < x := hx.1
      have h1 : x / 2 / x = 1 / 2 := by field_simp [ne_of_gt hx0]
      rw [h1]; nlinarith)
  exact h a ⟨ha, le_rfl⟩

/-- **Sharp Quintic Upper Bound on `I_1(a) / I_0(a)`:**
`besselRatio a ≤ a / 2 - a ^ 3 / 16 + a ^ 5 / 96` for all `0 ≤ a ≤ 2`. -/
lemma besselRatio_le_quintic {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    besselRatio a ≤ a / 2 - a ^ 3 / 16 + a ^ 5 / 96 := by
  have h := riccati_supersolution_ge ha0
    (f := fun x => x / 2 - x ^ 3 / 16 + x ^ 5 / 96)
    (f' := fun x => 1 / 2 - 3 * x ^ 2 / 16 + 5 * x ^ 4 / 96)
    (by norm_num)
    (Continuous.continuousOn (by fun_prop))
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
        simpa using (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun y : ℝ => y ^ 3 / 16) (3 * x ^ 2 / 16) x := by
        simpa using ((hasDerivAt_pow 3 x).div_const 16).congr_deriv (by ring)
      have h3 : HasDerivAt (fun y : ℝ => y ^ 5 / 96) (5 * x ^ 4 / 96) x := by
        simpa using ((hasDerivAt_pow 5 x).div_const 96).congr_deriv (by ring)
      exact (h1.sub h2).add h3)
    (fun x hx => by
      have hx0 : 0 < x := hx.1
      have hx2 : x ≤ 2 := le_trans hx.2 ha2
      have hsq : x ^ 2 ≤ 4 := by nlinarith
      have : x / 2 - x ^ 3 / 16 + x ^ 5 / 96 = (x / 96) * ((x ^ 2 - 3) ^ 2 + 39) := by ring
      rw [this]; positivity)
    (fun x hx => by
      have hx0 : 0 < x := hx.1
      have hx2 : x ≤ 2 := le_trans hx.2 ha2
      have hsq : x ^ 2 ≤ 4 := by nlinarith
      have hdiff : (1 / 2 - 3 * x ^ 2 / 16 + 5 * x ^ 4 / 96) -
          (1 - (x / 2 - x ^ 3 / 16 + x ^ 5 / 96) / x -
            (x / 2 - x ^ 3 / 16 + x ^ 5 / 96) ^ 2) =
          (x ^ 6 / 9216) * ((x ^ 2 - 6) ^ 2 + 96) := by
        field_simp [ne_of_gt hx0]; ring
      have hpos : 0 < (x ^ 6 / 9216) * ((x ^ 2 - 6) ^ 2 + 96) :=
        mul_pos (by positivity) (by nlinarith)
      linarith)
  exact h a ⟨ha0, le_rfl⟩

/-- **Exact Quartic Lower Bound on `I_0(a)`:**
`exp(a^2 / 4 - a^4 / 64) ≤ besselI0 a` for all `0 ≤ a ≤ 4`. -/
lemma besselI0_ge_exp_quartic {a : ℝ} (ha0 : 0 ≤ a) (ha4 : a ≤ 4) :
    Real.exp (a ^ 2 / 4 - a ^ 4 / 64) ≤ besselI0 a := by
  rw [← Real.log_le_log_iff (Real.exp_pos _) (besselI0_pos a), Real.log_exp]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.log (besselI0 x))
    (f' := besselRatio)
    (a := 0) (b := a)
    (fun x _ => by
      have hd := (hasDerivAt_besselI0 x).log (ne_of_gt (besselI0_pos x))
      exact hd)
    (continuous_besselRatio.intervalIntegrable 0 a)
  rw [besselI0_zero, Real.log_one, sub_zero] at hftc
  have hpoly : ∫ x in (0 : ℝ)..a, (x / 2 - x ^ 3 / 16) = a ^ 2 / 4 - a ^ 4 / 64 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x ^ 2 / 4 - x ^ 4 / 64)
      (f' := fun x : ℝ => x / 2 - x ^ 3 / 16)
      (a := 0) (b := a)
      (fun x _ => by
        have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y : ℝ => y ^ 4 / 64) (x ^ 3 / 16) x := by
          simpa using ((hasDerivAt_pow 4 x).div_const 64).congr_deriv (by ring)
        exact h1.sub h2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [h]; ring
  rw [← hftc, ← hpoly]
  exact intervalIntegral.integral_mono_on ha0
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuous_besselRatio.intervalIntegrable 0 a)
    (fun x hx => besselRatio_ge_cubic hx.1 (le_trans hx.2 ha4))

/-- **Sharp Sextic Upper Bound on `I_0(a)`:**
`besselI0 a ≤ exp(a^2 / 4 - a^4 / 64 + a^6 / 576)` for all `0 ≤ a ≤ 2`. -/
lemma besselI0_le_exp_sextic {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    besselI0 a ≤ Real.exp (a ^ 2 / 4 - a ^ 4 / 64 + a ^ 6 / 576) := by
  rw [← Real.log_le_log_iff (besselI0_pos a) (Real.exp_pos _), Real.log_exp]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.log (besselI0 x))
    (f' := besselRatio)
    (a := 0) (b := a)
    (fun x _ => (hasDerivAt_besselI0 x).log (ne_of_gt (besselI0_pos x)))
    (continuous_besselRatio.intervalIntegrable 0 a)
  rw [besselI0_zero, Real.log_one, sub_zero] at hftc
  have hpoly : ∫ x in (0 : ℝ)..a, (x / 2 - x ^ 3 / 16 + x ^ 5 / 96) =
      a ^ 2 / 4 - a ^ 4 / 64 + a ^ 6 / 576 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x ^ 2 / 4 - x ^ 4 / 64 + x ^ 6 / 576)
      (f' := fun x : ℝ => x / 2 - x ^ 3 / 16 + x ^ 5 / 96)
      (a := 0) (b := a)
      (fun x _ => by
        have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y : ℝ => y ^ 4 / 64) (x ^ 3 / 16) x := by
          simpa using ((hasDerivAt_pow 4 x).div_const 64).congr_deriv (by ring)
        have h3 : HasDerivAt (fun y : ℝ => y ^ 6 / 576) (x ^ 5 / 96) x := by
          simpa using ((hasDerivAt_pow 6 x).div_const 576).congr_deriv (by ring)
        exact (h1.sub h2).add h3)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [h]; ring
  rw [← hftc, ← hpoly]
  exact intervalIntegral.integral_mono_on ha0
    (continuous_besselRatio.intervalIntegrable 0 a)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun x hx => besselRatio_le_quintic hx.1 (le_trans hx.2 ha2))

/-- **Global Sub-Gaussian Upper Bound on `I_0(a)`:**
`besselI0 a ≤ exp(a^2 / 4)` for ALL `a ≥ 0`. -/
lemma besselI0_le_exp_sq {a : ℝ} (ha0 : 0 ≤ a) : besselI0 a ≤ Real.exp (a ^ 2 / 4) := by
  rw [← Real.log_le_log_iff (besselI0_pos a) (Real.exp_pos _), Real.log_exp]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.log (besselI0 x))
    (f' := besselRatio)
    (a := 0) (b := a)
    (fun x _ => (hasDerivAt_besselI0 x).log (ne_of_gt (besselI0_pos x)))
    (continuous_besselRatio.intervalIntegrable 0 a)
  rw [besselI0_zero, Real.log_one, sub_zero] at hftc
  have hpoly : ∫ x in (0 : ℝ)..a, (x / 2) = a ^ 2 / 4 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x ^ 2 / 4)
      (f' := fun x : ℝ => x / 2)
      (a := 0) (b := a)
      (fun x _ => by simpa using ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [h]; ring
  rw [← hftc, ← hpoly]
  exact intervalIntegral.integral_mono_on ha0
    (continuous_besselRatio.intervalIntegrable 0 a)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun x hx => besselRatio_le_half hx.1)

/-! ## Section 2: Single-Prime Steinhaus Lower Comparison (Theorem 30) -/

/-- Elementary lower bound `1 - t ≤ exp(-t)` for all `t : ℝ`. -/
lemma one_sub_le_exp_neg (t : ℝ) : 1 - t ≤ Real.exp (-t) := by
  linarith [Real.add_one_le_exp (-t)]

/-- Elementary upper bound `exp(-t) ≤ 1 - t + t^2 / 2` for `0 ≤ t`. -/
lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y))
      (-1 + x + Real.exp (-x)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)) (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (Continuous.continuousOn (by fun_prop))
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [(hd x).deriv]; linarith [Real.add_one_le_exp (-x)])
  have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    neg_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- Elementary lower bound `1 - t + t^2 / 4 ≤ exp(-t)` for `0 ≤ t ≤ 1`. -/
lemma one_sub_add_sq_quarter_le_exp_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t + t ^ 2 / 4 ≤ Real.exp (-t) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-y) - (1 - y + y ^ 2 / 4))
      (-Real.exp (-x) + 1 - x / 2) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h3 : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by ring)
    exact (h1.sub (h2.add h3)).congr_deriv (by ring)
  have hmono : MonotoneOn (fun x : ℝ => Real.exp (-x) - (1 - x + x ^ 2 / 4)) (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (Continuous.continuousOn (by fun_prop))
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x).deriv]
        have hx0 : 0 ≤ x := (interior_subset hx).1
        have hx1 : x ≤ 1 := le_trans (interior_subset hx).2 ht1
        have he := exp_neg_le_quad hx0
        nlinarith)
  have h0 := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h0
  linarith

/-- Elementary upper bound `exp(-(5 * t)) ≤ 1 - (15 / 8) * t` for `0 ≤ t ≤ 1 / 4`. -/
lemma exp_neg_five_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    Real.exp (-(5 * t)) ≤ 1 - (15 / 8) * t := by
  have h1 := exp_neg_le_quad (by linarith : 0 ≤ 5 * t)
  nlinarith

/-- Elementary upper bound `(1 + a)⁻¹ ≤ 1 - a + a^2` for `0 ≤ a`. -/
lemma inv_one_add_le_quad {a : ℝ} (ha : 0 ≤ a) : (1 + a)⁻¹ ≤ 1 - a + a ^ 2 := by
  have h1 : 0 < 1 + a := by linarith
  rw [inv_le_iff_one_le_mul₀ h1]
  have hid : (1 - a + a ^ 2) * (1 + a) = 1 + a ^ 3 := by ring
  have h3 : 0 ≤ a ^ 3 := by positivity
  linarith

/-- Elementary upper bound `(√(1 + a))⁻¹ ≤ 1 - a / 2 + (3 / 8) * a ^ 2` for `0 ≤ a`. -/
lemma inv_sqrt_one_add_le {a : ℝ} (ha : 0 ≤ a) :
    (Real.sqrt (1 + a))⁻¹ ≤ 1 - a / 2 + (3 / 8) * a ^ 2 := by
  have h1 : 0 < 1 + a := by linarith
  have hrt : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.mpr h1
  have hrhs : 0 < 1 - a / 2 + (3 / 8) * a ^ 2 := by nlinarith
  rw [inv_le_iff_one_le_mul₀ hrt]
  have hsq : 1 ≤ ((1 - a / 2 + (3 / 8) * a ^ 2) * Real.sqrt (1 + a)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt h1)]
    have hid : (1 - a / 2 + (3 / 8) * a ^ 2) ^ 2 * (1 + a) =
        1 + (a ^ 3 / 64) * (40 - 15 * a + 9 * a ^ 2) := by ring
    rw [hid]
    have hq : 0 ≤ 40 - 15 * a + 9 * a ^ 2 := by nlinarith [sq_nonneg (6 * a - 5)]
    have : 0 ≤ (a ^ 3 / 64) * (40 - 15 * a + 9 * a ^ 2) := by positivity
    linarith
  have hnn : 0 ≤ (1 - a / 2 + (3 / 8) * a ^ 2) * Real.sqrt (1 + a) := by positivity
  nlinarith

/-- Elementary upper bound `((1 + a) * √(1 + a))⁻¹ ≤ 1 - (3 / 2) * a + (15 / 8) * a ^ 2`
for `0 ≤ a ≤ 1 / 2`. -/
lemma inv_one_add_three_halves_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    ((1 + a) * Real.sqrt (1 + a))⁻¹ ≤ 1 - (3 / 2) * a + (15 / 8) * a ^ 2 := by
  have h1 : 0 < 1 + a := by linarith
  have hrt : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.mpr h1
  have hrhs : 0 < 1 - (3 / 2) * a + (15 / 8) * a ^ 2 := by nlinarith
  rw [inv_le_iff_one_le_mul₀ (mul_pos h1 hrt)]
  have hsq : 1 ≤ ((1 - (3 / 2) * a + (15 / 8) * a ^ 2) * ((1 + a) * Real.sqrt (1 + a))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h1)]
    have hid : (1 - (3 / 2) * a + (15 / 8) * a ^ 2) ^ 2 * ((1 + a) ^ 2 * (1 + a)) =
        1 + (a ^ 3 / 64) * (280 + 105 * a - 21 * a ^ 2 + 315 * a ^ 3 + 225 * a ^ 4) := by ring
    rw [hid]
    have hq : 0 ≤ 280 + 105 * a - 21 * a ^ 2 + 315 * a ^ 3 + 225 * a ^ 4 := by
      have : 0 ≤ a ^ 3 := by positivity
      have : 0 ≤ a ^ 4 := by positivity
      nlinarith
    have : 0 ≤ (a ^ 3 / 64) * (280 + 105 * a - 21 * a ^ 2 + 315 * a ^ 3 + 225 * a ^ 4) := by
      positivity
    linarith
  have hnn : 0 ≤ (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * ((1 + a) * Real.sqrt (1 + a)) := by
    positivity
  nlinarith

/-- Full-line shifted-Gaussian subsolution kernel:
`subKernel v c y = exp(-2*y) * hM(y + c) * exp(-(y + c - 5/4)^2 / (2*v))`. -/
def subKernel (v c y : ℝ) : ℝ :=
  Real.exp (-(2 * y)) * hM (y + c) * Real.exp (-((y + c - 5 / 4) ^ 2) / (2 * v))

/-- Exact closed-form Gaussian convolution of `subKernel v c` with variance `vp = 1 / (2 * p)`. -/
lemma convVar_subKernel_eq {p : ℕ} (hp : 2 ≤ p) {v : ℝ} (hv : 0 < v) (c x : ℝ) :
    convVar (1 / (2 * (p : ℝ))) (subKernel v c) x =
      Real.exp (-(2 * x)) * Real.exp (-((x + c - 5 / 4) ^ 2) / (2 * v)) *
        (((1 + 1 / (2 * (p : ℝ) * v)) * Real.sqrt (1 + 1 / (2 * (p : ℝ) * v)))⁻¹ *
            ((x + c - 1 / (p : ℝ) - 1 / 4) + 1 / (2 * (p : ℝ) * v)) *
            Real.exp ((2 + (x + c - 5 / 4) / v) ^ 2 * (1 / (p : ℝ)) /
              (4 * (1 + 1 / (2 * (p : ℝ) * v)))) +
          (1 / 4 : ℝ) * Real.exp (-(x + c)) *
            (Real.sqrt (1 + 1 / (2 * (p : ℝ) * v)))⁻¹ *
            Real.exp ((3 + (x + c - 5 / 4) / v) ^ 2 * (1 / (p : ℝ)) /
              (4 * (1 + 1 / (2 * (p : ℝ) * v))))) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set vp : ℝ := 1 / (2 * (p : ℝ))
  set a : ℝ := 1 / (2 * (p : ℝ) * v)
  set X : ℝ := x + c
  set W : ℝ := X - 5 / 4
  have hvp_pos : 0 < vp := by dsimp only [vp]; positivity
  have ha_eq : a = vp / v := by dsimp only [a, vp]; field_simp [ne_of_gt hp_pos, ne_of_gt hv]
  have h1a_eq : 1 + a = (v + vp) / v := by rw [ha_eq]; field_simp [ne_of_gt hv]
  have hsum_pos : 0 < v + vp := by linarith
  have h2vp : 2 * vp = 1 / (p : ℝ) := by dsimp only [vp]; field_simp [ne_of_gt hp_pos]
  -- Apply tilted_convVar_eq at (x - 2 * vp)
  have htilt := tilted_convVar_eq hvp_pos (subKernel v c) (x - 2 * vp)
  have harg : x - 2 * vp + 2 * vp = x := by ring
  rw [harg] at htilt
  have h2eq : (2 : ℝ) = Real.exp (2 * sigma2) := by
    unfold sigma2; rw [show 2 * (Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log two_pos]
  -- Simplify the integrand in htilt into Term 1 + Term 2
  set X1 : ℝ := X - 2 * vp
  have hbody : (fun s : ℝ =>
        Real.exp (2 * (x - 2 * vp - s)) * subKernel v c (x - 2 * vp - s) * phiVar vp s) =
      fun s : ℝ =>
        (X1 - s - 1 / 4) * Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vp s +
        (1 / 4 : ℝ) * Real.exp (-(X1 - s)) *
          Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vp s := by
    ext s; unfold subKernel hM
    have hcanc : Real.exp (2 * (x - 2 * vp - s)) * Real.exp (-(2 * (x - 2 * vp - s))) = 1 := by
      rw [← Real.exp_add]; simp
    have hX1 : x - 2 * vp - s + c = X1 - s := by dsimp only [X1, X]; ring
    rw [hX1]
    calc Real.exp (2 * (x - 2 * vp - s)) *
            (Real.exp (-(2 * (x - 2 * vp - s))) *
              (X1 - s - 1 / 4 + 1 / 4 * Real.exp (-(X1 - s))) *
              Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v))) * phiVar vp s
        = (Real.exp (2 * (x - 2 * vp - s)) * Real.exp (-(2 * (x - 2 * vp - s)))) *
            ((X1 - s - 1 / 4 + 1 / 4 * Real.exp (-(X1 - s))) *
              Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vp s) := by ring
      _ = _ := by rw [hcanc, one_mul]; ring
  have hi1 : Integrable (fun s : ℝ =>
      (X1 - s - 1 / 4) * Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vp s) volume := by
    set W1 := X1 - 5 / 4
    have hrew : (fun s : ℝ =>
          (X1 - s - 1 / 4) * Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vp s) =
        fun s : ℝ =>
          (W1 - s) * Real.exp (-((W1 - s) ^ 2) / (2 * v)) * phiVar vp s +
          Real.exp (-((W1 - s) ^ 2) / (2 * v)) * phiVar vp s := by
      ext s; dsimp only [W1]; ring
    rw [hrew]
    refine Integrable.add ?_ ?_
    · have hb : 0 < (2 * v)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
      refine (((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_left W1).const_mul
        (Real.sqrt (2 * Real.pi) * Real.sqrt vp)⁻¹).mono'
        (Continuous.aestronglyMeasurable (by unfold phiVar; fun_prop))
        (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _)),
          abs_of_nonneg (phiVar_nonneg hvp_pos _)]
      unfold phiVar
      have he2 : Real.exp (-(s ^ 2) / (2 * vp)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
      have heq : Real.exp (-(2 * v)⁻¹ * (W1 - s) ^ 2) = Real.exp (-((W1 - s) ^ 2) / (2 * v)) := by
        congr 1; ring
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (Real.exp_pos _)), heq]
      have hbase : 0 ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt vp)⁻¹ *
          (|W1 - s| * Real.exp (-((W1 - s) ^ 2) / (2 * v))) := by
        have := Real.pi_pos; have := Real.sqrt_pos.mpr hvp_pos; positivity
      linarith [mul_le_of_le_one_right hbase he2,
        show |W1 - s| * Real.exp (-((W1 - s) ^ 2) / (2 * v)) *
            ((Real.sqrt (2 * Real.pi) * Real.sqrt vp)⁻¹ * Real.exp (-(s ^ 2) / (2 * vp))) =
          (Real.sqrt (2 * Real.pi) * Real.sqrt vp)⁻¹ *
            (|W1 - s| * Real.exp (-((W1 - s) ^ 2) / (2 * v))) *
            Real.exp (-(s ^ 2) / (2 * vp)) by ring]
    · refine (integrable_phiVar hvp_pos).mono'
        (Continuous.aestronglyMeasurable (by unfold phiVar; fun_prop))
        (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (phiVar_nonneg hvp_pos _))]
      exact mul_le_of_le_one_left (phiVar_nonneg hvp_pos s)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)))
  have hi2 : Integrable (fun s : ℝ =>
      (1 / 4 : ℝ) * Real.exp (-(X1 - s)) *
        Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vp s) volume := by
    have hrew : (fun s : ℝ =>
          (1 / 4 : ℝ) * Real.exp (-(X1 - s)) *
            Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vp s) =
        fun s : ℝ => (1 / 4 : ℝ) * Real.exp (-X1 + vp / 2) *
          (Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) * phiVar vp (s - vp)) := by
      ext s; unfold phiVar
      have hexp : -(X1 - s) + -(s ^ 2) / (2 * vp) =
          (-X1 + vp / 2) + -((s - vp) ^ 2) / (2 * vp) := by
        field_simp [ne_of_gt hvp_pos]; ring
      calc (1 / 4 : ℝ) * Real.exp (-(X1 - s)) *
              Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) *
              ((Real.sqrt (2 * Real.pi) * Real.sqrt vp)⁻¹ * Real.exp (-(s ^ 2) / (2 * vp)))
          = (1 / 4 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt vp)⁻¹ *
              Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) *
              Real.exp (-(X1 - s) + -(s ^ 2) / (2 * vp)) := by rw [Real.exp_add]; ring
        _ = (1 / 4 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt vp)⁻¹ *
              Real.exp (-((X1 - s - 5 / 4) ^ 2) / (2 * v)) *
              Real.exp ((-X1 + vp / 2) + -((s - vp) ^ 2) / (2 * vp)) := by rw [hexp]
        _ = _ := by rw [Real.exp_add]; ring
    rw [hrew]
    refine Integrable.const_mul ?_ _
    refine ((integrable_phiVar hvp_pos).comp_sub_right vp).mono'
      (Continuous.aestronglyMeasurable (by unfold phiVar; fun_prop))
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (phiVar_nonneg hvp_pos _))]
    exact mul_le_of_le_one_left (phiVar_nonneg hvp_pos (s - vp))
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)))
  rw [hbody, MeasureTheory.integral_add hi1 hi2,
      term1_full_convVar hv hvp_pos X1, term2_full_convVar hv hvp_pos X1] at htilt
  -- Divide htilt by 2 = exp(2 * sigma2) and simplify prefactors & exponents
  have hconv : convVar vp (subKernel v c) x =
      Real.exp (-(2 * x) + 2 * vp) *
        ((v / (v + vp)) * Real.sqrt (v / (v + vp)) * ((X1 - 1 / 4) + vp / v) *
            Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * (v + vp))) +
          (1 / 4 : ℝ) * Real.sqrt (v / (v + vp)) *
            Real.exp (-X1 + (vp / (v + vp)) * (X1 - 5 / 4) + (vp / 2) * (v / (v + vp))) *
            Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * (v + vp)))) := by
    have hpre : Real.exp (-(2 * (vp - sigma2))) * Real.exp (-(2 * (x - 2 * vp))) =
        2 * Real.exp (-(2 * x) + 2 * vp) := by
      rw [← Real.exp_add,
          show -(2 * (vp - sigma2)) + -(2 * (x - 2 * vp)) =
            2 * sigma2 + (-(2 * x) + 2 * vp) by ring,
          Real.exp_add, ← h2eq]
    rw [hpre] at htilt; linarith
  rw [hconv]
  -- Match prefactors and exponents for both terms
  have hpref1 : (v / (v + vp)) * Real.sqrt (v / (v + vp)) =
      ((1 + a) * Real.sqrt (1 + a))⁻¹ := by
    rw [h1a_eq, Real.sqrt_div (le_of_lt hv), Real.sqrt_div (le_of_lt hsum_pos)]
    have h1 := ne_of_gt hv; have h2 := ne_of_gt hsum_pos
    have h3 := ne_of_gt (Real.sqrt_pos.mpr hv)
    have h4 := ne_of_gt (Real.sqrt_pos.mpr hsum_pos)
    field_simp [h1, h2, h3, h4]
  have hpref2 : Real.sqrt (v / (v + vp)) = (Real.sqrt (1 + a))⁻¹ := by
    rw [h1a_eq, Real.sqrt_div (le_of_lt hv), Real.sqrt_div (le_of_lt hsum_pos)]
    have h3 := ne_of_gt (Real.sqrt_pos.mpr hv)
    have h4 := ne_of_gt (Real.sqrt_pos.mpr hsum_pos)
    field_simp [h3, h4]
  have hexp1 : Real.exp (-(2 * x) + 2 * vp) * Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * (v + vp))) =
      Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) *
        Real.exp ((2 + W / v) ^ 2 * (1 / (p : ℝ)) / (4 * (1 + a))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [h1a_eq, ← h2vp]
    have hX1W : X1 - 5 / 4 = W - 2 * vp := by dsimp only [X1, W]; ring
    rw [hX1W]
    field_simp [ne_of_gt hv, ne_of_gt hsum_pos]; ring
  have hexp2 : Real.exp (-(2 * x) + 2 * vp) *
        Real.exp (-X1 + (vp / (v + vp)) * (X1 - 5 / 4) + (vp / 2) * (v / (v + vp))) *
        Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * (v + vp))) =
      Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) *
        Real.exp (-X) * Real.exp ((3 + W / v) ^ 2 * (1 / (p : ℝ)) / (4 * (1 + a))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [h1a_eq, ← h2vp]
    have hX1W : X1 - 5 / 4 = W - 2 * vp := by dsimp only [X1, W]; ring
    have hX1X : X1 = X - 2 * vp := rfl
    rw [hX1W, hX1X]
    field_simp [ne_of_gt hv, ne_of_gt hsum_pos]; ring
  rw [mul_add, hpref1, hpref2, ← ha_eq]
  have hlin1 : X1 - 1 / 4 + a = (X - 1 / (p : ℝ) - 1 / 4) + a := by
    dsimp only [X1]; rw [h2vp]
  rw [hlin1]
  calc Real.exp (-(2 * x) + 2 * vp) *
          (((1 + a) * Real.sqrt (1 + a))⁻¹ * (X - 1 / (p : ℝ) - 1 / 4 + a) *
            Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * (v + vp)))) +
        Real.exp (-(2 * x) + 2 * vp) *
          ((1 / 4 : ℝ) * (Real.sqrt (1 + a))⁻¹ *
            Real.exp (-X1 + (vp / (v + vp)) * (X1 - 5 / 4) + (vp / 2) * (v / (v + vp))) *
            Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * (v + vp))))
      = ((1 + a) * Real.sqrt (1 + a))⁻¹ * (X - 1 / (p : ℝ) - 1 / 4 + a) *
          (Real.exp (-(2 * x) + 2 * vp) * Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * (v + vp)))) +
        (1 / 4 : ℝ) * (Real.sqrt (1 + a))⁻¹ *
          (Real.exp (-(2 * x) + 2 * vp) *
            Real.exp (-X1 + (vp / (v + vp)) * (X1 - 5 / 4) + (vp / 2) * (v / (v + vp))) *
            Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * (v + vp)))) := by ring
    _ = ((1 + a) * Real.sqrt (1 + a))⁻¹ * (X - 1 / (p : ℝ) - 1 / 4 + a) *
          (Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) *
            Real.exp ((2 + W / v) ^ 2 * (1 / (p : ℝ)) / (4 * (1 + a)))) +
        (1 / 4 : ℝ) * (Real.sqrt (1 + a))⁻¹ *
          (Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) *
            Real.exp (-X) * Real.exp ((3 + W / v) ^ 2 * (1 / (p : ℝ)) / (4 * (1 + a)))) := by
        rw [hexp1, hexp2]
    _ = _ := by ring

/-- Exact symmetrized identity for `primeConv p (subKernel v c) x`:
reduces `primeConv` to `(2π)⁻¹ ∫ exp(-a * cos^2 θ) * [Term1 + Term2] dθ`. -/
lemma primeConv_subKernel_sym {p : ℕ} (hp : 2 ≤ p) {v : ℝ} (hv : 0 < v) (c x : ℝ) :
    primeConv p (subKernel v c) x =
      Real.exp (-(2 * x)) * Real.exp (-((x + c - 5 / 4) ^ 2) / (2 * v)) *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-(1 / (2 * (p : ℝ) * v)) * (Real.cos θ) ^ 2) *
            ((x + c - 1 / 4) * Real.cosh ((2 + (x + c - 5 / 4) / v) *
                (1 / Real.sqrt (p : ℝ)) * Real.cos θ) -
              (1 / Real.sqrt (p : ℝ)) * Real.cos θ *
                Real.sinh ((2 + (x + c - 5 / 4) / v) *
                  (1 / Real.sqrt (p : ℝ)) * Real.cos θ) +
              (1 / 4 : ℝ) * Real.exp (-(x + c)) *
                Real.cosh ((3 + (x + c - 5 / 4) / v) *
                  (1 / Real.sqrt (p : ℝ)) * Real.cos θ))) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set r : ℝ := 1 / Real.sqrt (p : ℝ)
  set X : ℝ := x + c
  set W : ℝ := X - 5 / 4
  set a : ℝ := 1 / (2 * (p : ℝ) * v)
  have hr_sq : r ^ 2 = 1 / (p : ℝ) := by
    dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hp_pos)]
  set g : ℝ → ℝ := fun θ => subKernel v c (x - r * Real.cos θ)
  have hg_eq : ∀ θ : ℝ, subKernel v c (x - Real.cos θ / Real.sqrt (p : ℝ)) = g θ := by
    intro θ; dsimp only [g, r]; congr 1; ring
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) := by
    have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := 2 * Real.pi)
    rw [zero_add, show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring] at hcomp
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro θ; dsimp only [g]; simp [Real.cos_add_two_pi]
    have hper_eq := hper.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at hper_eq; linarith
  have hi1 : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp only [g]; unfold subKernel hM; fun_prop) _ _
  have hi2 : IntervalIntegrable (fun θ => g (θ + Real.pi)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp only [g]; unfold subKernel hM; fun_prop) _ _
  have havg : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + g (θ + Real.pi)) / 2 := by
    simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, ← hshift]; ring
  have hpair : ∀ θ : ℝ, (g θ + g (θ + Real.pi)) / 2 =
      Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) *
        (Real.exp (-a * (Real.cos θ) ^ 2) *
          ((X - 1 / 4) * Real.cosh ((2 + W / v) * r * Real.cos θ) -
            r * Real.cos θ * Real.sinh ((2 + W / v) * r * Real.cos θ) +
            (1 / 4 : ℝ) * Real.exp (-X) * Real.cosh ((3 + W / v) * r * Real.cos θ))) := by
    intro θ
    dsimp only [g]; rw [Real.cos_add_pi]; unfold subKernel hM
    set s : ℝ := r * Real.cos θ
    have hs_neg : r * -Real.cos θ = -s := by dsimp only [s]; ring
    have ha_s2 : -(s ^ 2) / (2 * v) = -a * (Real.cos θ) ^ 2 := by
      dsimp only [s, a]; rw [mul_pow, hr_sq]; field_simp [ne_of_gt hp_pos, ne_of_gt hv]
    have hX1 : x - s + c = X - s := by dsimp only [X]; ring
    have hX2 : x - -s + c = X + s := by dsimp only [X]; ring
    have hW1 : X - s - 5 / 4 = W - s := by dsimp only [W]; ring
    have hW2 : X + s - 5 / 4 = W + s := by dsimp only [W]; ring
    have he1p : Real.exp (-(2 * (x - s))) * Real.exp (-((W - s) ^ 2) / (2 * v)) =
        Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) * Real.exp (-a * (Real.cos θ) ^ 2) *
          Real.exp ((2 + W / v) * s) := by
      rw [← ha_s2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [ne_of_gt hv]; ring
    have he1n : Real.exp (-(2 * (x - -s))) * Real.exp (-((W + s) ^ 2) / (2 * v)) =
        Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) * Real.exp (-a * (Real.cos θ) ^ 2) *
          Real.exp (-((2 + W / v) * s)) := by
      rw [← ha_s2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [ne_of_gt hv]; ring
    have he2p : Real.exp ((2 + W / v) * s) * Real.exp (-(X - s)) =
        Real.exp (-X) * Real.exp ((3 + W / v) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2n : Real.exp (-((2 + W / v) * s)) * Real.exp (-(X + s)) =
        Real.exp (-X) * Real.exp (-((3 + W / v) * s)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hs_neg, hX1, hX2, hW1, hW2, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
    have hmul1 : (2 + W / v) * r * Real.cos θ = (2 + W / v) * s := by dsimp only [s]; ring
    have hmul2 : (3 + W / v) * r * Real.cos θ = (3 + W / v) * s := by dsimp only [s]; ring
    rw [hmul1, hmul2]
    calc (Real.exp (-(2 * (x - s))) * (X - s - 1 / 4 + 1 / 4 * Real.exp (-(X - s))) *
              Real.exp (-((W - s) ^ 2) / (2 * v)) +
            Real.exp (-(2 * (x - -s))) * (X + s - 1 / 4 + 1 / 4 * Real.exp (-(X + s))) *
              Real.exp (-((W + s) ^ 2) / (2 * v))) / 2
        = ((Real.exp (-(2 * (x - s))) * Real.exp (-((W - s) ^ 2) / (2 * v))) *
              (X - s - 1 / 4 + 1 / 4 * Real.exp (-(X - s))) +
            (Real.exp (-(2 * (x - -s))) * Real.exp (-((W + s) ^ 2) / (2 * v))) *
              (X + s - 1 / 4 + 1 / 4 * Real.exp (-(X + s)))) / 2 := by ring
      _ = (Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) * Real.exp (-a * (Real.cos θ) ^ 2)) *
            ((Real.exp ((2 + W / v) * s) * (X - 1 / 4 - s) +
              Real.exp (-((2 + W / v) * s)) * (X - 1 / 4 + s) +
              (1 / 4 : ℝ) * (Real.exp ((2 + W / v) * s) * Real.exp (-(X - s)) +
                Real.exp (-((2 + W / v) * s)) * Real.exp (-(X + s)))) / 2) := by
          rw [he1p, he1n]; ring
      _ = _ := by rw [he2p, he2n]; ring
  unfold primeConv; simp_rw [hg_eq]
  rw [havg]; simp_rw [hpair]; rw [intervalIntegral.integral_const_mul]; ring

/-- **Elementary `exp(-a * cos^2 θ)` weighted Bessel lower bound:**
For `0 ≤ a` and `0 < u ≤ 4`,
`(1 - a * (1 / 2 + u^2 / 16)) * besselI0 u ≤ (2π)⁻¹ ∫ exp(-a * cos^2 θ) * cosh(u * cos θ)`. -/
lemma avg_exp_neg_cos_sq_cosh_ge {a u : ℝ} (ha : 0 ≤ a) (hu0 : 0 < u) (hu4 : u ≤ 4) :
    (1 - a * (1 / 2 + u ^ 2 / 16)) * besselI0 u ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u * Real.cos θ) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (1 - a * (Real.cos θ) ^ 2) * Real.cosh (u * Real.cos θ) ≤
        Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u * Real.cos θ) := fun θ _ => by
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.cosh_pos _))
    have h1 := one_sub_le_exp_neg (a * (Real.cos θ) ^ 2)
    rwa [show -(a * (Real.cos θ) ^ 2) = -a * (Real.cos θ) ^ 2 by ring] at h1
  have hint := intervalIntegral.integral_mono_on (μ := volume) (le_of_lt hpi)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt hpi))
  have hsplit : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - a * (Real.cos θ) ^ 2) * Real.cosh (u * Real.cos θ) =
      besselI0 u - a * (besselI0 u - besselI1 u / u) := by
    have hrew : (fun θ : ℝ => (1 - a * (Real.cos θ) ^ 2) * Real.cosh (u * Real.cos θ)) =
        fun θ : ℝ => Real.cosh (u * Real.cos θ) -
          a * ((Real.cos θ) ^ 2 * Real.cosh (u * Real.cos θ)) := by ext θ; ring
    rw [hrew, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, mul_sub, ← besselI0_eq_cosh u]
    have h2 := integral_cos_sq_cosh_cos (ne_of_gt hu0)
    have h3 : (2 * Real.pi)⁻¹ * (a * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.cos θ) ^ 2 * Real.cosh (u * Real.cos θ)) =
        a * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.cos θ) ^ 2 * Real.cosh (u * Real.cos θ)) := by ring
    rw [h3, h2]
  rw [hsplit] at hmul
  have hrat := besselRatio_ge_cubic (le_of_lt hu0) hu4
  have hI0_pos : 0 < besselI0 u := besselI0_pos u
  have hI1_ge : (u / 2 - u ^ 3 / 16) * besselI0 u ≤ besselI1 u := by
    unfold besselRatio at hrat
    rwa [le_div_iff₀ hI0_pos] at hrat
  have hdiv_ge : (1 / 2 - u ^ 2 / 16) * besselI0 u ≤ besselI1 u / u := by
    rw [le_div_iff₀ hu0]
    have : (1 / 2 - u ^ 2 / 16) * besselI0 u * u = (u / 2 - u ^ 3 / 16) * besselI0 u := by ring
    linarith
  have hstep : (1 - a * (1 / 2 + u ^ 2 / 16)) * besselI0 u ≤
      besselI0 u - a * (besselI0 u - besselI1 u / u) := by
    nlinarith only [ha, hdiv_ge]
  linarith

/-- **Elementary `exp(-a * cos^2 θ)` weighted Bessel upper bound:**
For `0 ≤ a` and `0 < u`,
`(2π)⁻¹ ∫ exp(-a * cos^2 θ) * cosh(u * cos θ) ≤ (1 - a / 2 + a^2 / 2) * besselI0 u`. -/
lemma avg_exp_neg_cos_sq_cosh_le {a u : ℝ} (ha : 0 ≤ a) (hu0 : 0 < u) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u * Real.cos θ) ≤
      (1 - a / 2 + a ^ 2 / 2) * besselI0 u := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u * Real.cos θ) ≤
        (1 - a * (Real.cos θ) ^ 2 + a ^ 2 / 2) * Real.cosh (u * Real.cos θ) := fun θ _ => by
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.cosh_pos _))
    have h1 := exp_neg_le_quad (mul_nonneg ha (sq_nonneg (Real.cos θ)))
    have hc4 : (a * (Real.cos θ) ^ 2) ^ 2 ≤ a ^ 2 := by
      have hc1 : (Real.cos θ) ^ 2 ≤ 1 := Real.cos_sq_le_one θ
      have hc2 : (Real.cos θ) ^ 4 ≤ 1 := by nlinarith [sq_nonneg (Real.cos θ)]
      have : (a * (Real.cos θ) ^ 2) ^ 2 = a ^ 2 * (Real.cos θ) ^ 4 := by ring
      rw [this]; nlinarith [sq_nonneg a]
    have hrew : -(a * (Real.cos θ) ^ 2) = -a * (Real.cos θ) ^ 2 := by ring
    rw [hrew] at h1; linarith
  have hint := intervalIntegral.integral_mono_on (μ := volume) (le_of_lt hpi)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt hpi))
  have hsplit : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - a * (Real.cos θ) ^ 2 + a ^ 2 / 2) * Real.cosh (u * Real.cos θ) =
      (1 + a ^ 2 / 2) * besselI0 u - a * (besselI0 u - besselI1 u / u) := by
    have hrew : (fun θ : ℝ =>
          (1 - a * (Real.cos θ) ^ 2 + a ^ 2 / 2) * Real.cosh (u * Real.cos θ)) =
        fun θ : ℝ => (1 + a ^ 2 / 2) * Real.cosh (u * Real.cos θ) -
          a * ((Real.cos θ) ^ 2 * Real.cosh (u * Real.cos θ)) := by ext θ; ring
    rw [hrew, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_sub]
    have h1 : (2 * Real.pi)⁻¹ * ((1 + a ^ 2 / 2) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cosh (u * Real.cos θ)) =
        (1 + a ^ 2 / 2) * besselI0 u := by rw [besselI0_eq_cosh u]; ring
    have h2 : (2 * Real.pi)⁻¹ * (a * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.cos θ) ^ 2 * Real.cosh (u * Real.cos θ)) =
        a * (besselI0 u - besselI1 u / u) := by
      rw [← integral_cos_sq_cosh_cos (ne_of_gt hu0)]; ring
    rw [h1, h2]
  rw [hsplit] at hmul
  have hrat := besselRatio_le_half (le_of_lt hu0)
  have hI0_pos : 0 < besselI0 u := besselI0_pos u
  have hI1_le : besselI1 u ≤ (u / 2) * besselI0 u := by
    unfold besselRatio at hrat; rwa [div_le_iff₀ hI0_pos] at hrat
  have hdiv_le : besselI1 u / u ≤ (1 / 2) * besselI0 u := by
    rw [div_le_iff₀ hu0]; linarith
  have hstep : (1 + a ^ 2 / 2) * besselI0 u - a * (besselI0 u - besselI1 u / u) ≤
      (1 - a / 2 + a ^ 2 / 2) * besselI0 u := by
    nlinarith only [ha, hdiv_le]
  linarith

/-- **Elementary `exp(-a * cos^2 θ)` weighted `cos θ * sinh(u * cos θ)` upper bound:**
For `0 ≤ a` and `0 ≤ u`,
`(2π)⁻¹ ∫ exp(-a * cos^2 θ) * cos θ * sinh(u * cos θ) ≤ besselRatio u * besselI0 u`. -/
lemma avg_exp_neg_cos_sq_sinh_le {a u : ℝ} (ha : 0 ≤ a) (hu0 : 0 ≤ u) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * (Real.cos θ) ^ 2) * (Real.cos θ * Real.sinh (u * Real.cos θ)) ≤
      besselRatio u * besselI0 u := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      Real.exp (-a * (Real.cos θ) ^ 2) * (Real.cos θ * Real.sinh (u * Real.cos θ)) ≤
        Real.cos θ * Real.sinh (u * Real.cos θ) := fun θ _ => by
    have hnn : 0 ≤ Real.cos θ * Real.sinh (u * Real.cos θ) := by
      by_cases hc : 0 ≤ Real.cos θ
      · exact mul_nonneg hc (Real.sinh_nonneg_iff.mpr (mul_nonneg hu0 hc))
      · push Not at hc
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hc)
          (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu0 (le_of_lt hc)))
    have he : Real.exp (-a * (Real.cos θ) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.cos θ)])
    exact mul_le_of_le_one_left hnn he
  have hint := intervalIntegral.integral_mono_on (μ := volume) (le_of_lt hpi)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt hpi))
  rw [← besselI1_eq_sinh u] at hmul
  unfold besselRatio
  rw [div_mul_cancel₀ _ (ne_of_gt (besselI0_pos u))]
  exact hmul

/-- Elementary lower bound `(1 + a)⁻¹ ≥ 1 - a` for `0 ≤ a`. -/
lemma one_sub_le_inv_one_add {a : ℝ} (ha : 0 ≤ a) : 1 - a ≤ (1 + a)⁻¹ := by
  have h1 : 0 < 1 + a := by linarith
  rw [inv_eq_one_div, le_div_iff₀ h1]
  nlinarith

/-- Elementary lower bound `((1 + a) * √(1 + a))⁻¹ ≥ 1 - (3 / 2) * a` for `0 ≤ a`. -/
lemma one_sub_three_halves_le_inv_three_halves {a : ℝ} (ha : 0 ≤ a) :
    1 - (3 / 2) * a ≤ ((1 + a) * Real.sqrt (1 + a))⁻¹ := by
  by_cases ha_big : 2 / 3 ≤ a
  · have : 1 - (3 / 2) * a ≤ 0 := by linarith
    have : 0 ≤ ((1 + a) * Real.sqrt (1 + a))⁻¹ := by positivity
    linarith
  · push Not at ha_big
    have h1 : 0 < 1 + a := by linarith
    have hrt : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.mpr h1
    rw [inv_eq_one_div, le_div_iff₀ (mul_pos h1 hrt)]
    have hsq : ((1 - (3 / 2) * a) * ((1 + a) * Real.sqrt (1 + a))) ^ 2 ≤ 1 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h1)]
      have hid : 1 - (1 - (3 / 2) * a) ^ 2 * ((1 + a) ^ 2 * (1 + a)) =
          (a ^ 2 / 4) * (15 + 5 * a - 15 * a ^ 2 - 9 * a ^ 3) := by ring
      have hq : 0 ≤ 15 + 5 * a - 15 * a ^ 2 - 9 * a ^ 3 := by
        have ha2 : a ^ 2 ≤ 4 / 9 := by nlinarith
        have ha3 : a ^ 3 ≤ 8 / 27 := by nlinarith
        nlinarith
      have : 0 ≤ (a ^ 2 / 4) * (15 + 5 * a - 15 * a ^ 2 - 9 * a ^ 3) := by
        positivity
      linarith
    have hnn : 0 ≤ (1 - (3 / 2) * a) * ((1 + a) * Real.sqrt (1 + a)) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith

set_option maxHeartbeats 400000 in
/-- Pure algebraic core of Theorem 30 for `1 ≤ X ≤ 2 * v + 1`. -/
lemma subsol_alg_ge1 {v r r2 a X lam1 lam2 u1 u2 : ℝ}
    (hv : 40 ≤ v) (hr_pos : 0 < r) (hr2_pos : 0 < r2) (hr2_le : r2 ≤ 1 / 2)
    (ha_pos : 0 < a) (ha_eq : a = r2 / (2 * v)) (ha_le : a ≤ r2 / 80)
    (hX1 : 1 ≤ X) (hX_hi : X ≤ 2 * v + 1)
    (hlam1_eq : lam1 = 2 + (X - 5 / 4) / v) (hlam2_eq : lam2 = lam1 + 1)
    (hlam1_lo : 63 / 32 ≤ lam1) (hlam1_hi : lam1 ≤ 4) (hlam2_hi : lam2 ≤ 5)
    (hu1_pos : 0 < u1) (hu2_pos : 0 < u2) (hu1_le4 : u1 ≤ 4) (hu2_le4 : u2 ≤ 4)
    (hu1_sq : u1 ^ 2 = lam1 ^ 2 * r2) (hu2_sq : u2 ^ 2 = lam2 ^ 2 * r2)
    (hru1 : r * (u1 / 2) = r2 + a * (X - 1 / 4) - a) :
    Real.exp (-(5 * r2 ^ 2)) *
        (((1 + a) * Real.sqrt (1 + a))⁻¹ * ((X - r2 - 1 / 4) + a) *
            Real.exp (u1 ^ 2 / (4 * (1 + a))) +
          (1 / 4 : ℝ) * Real.exp (-X) * (Real.sqrt (1 + a))⁻¹ *
            Real.exp (u2 ^ 2 / (4 * (1 + a)))) ≤
      ((X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) - r * (u1 / 2)) *
          Real.exp (u1 ^ 2 / 4 - u1 ^ 4 / 64) +
        (1 / 4 : ℝ) * Real.exp (-X) *
          ((1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64)) := by
  have hv_pos : 0 < v := by linarith
  have ha_le120 : a ≤ 1 / 120 := by linarith
  have hX1_pos : 0 < X - r2 - 1 / 4 + a := by linarith
  have hu1_4 : u1 ^ 4 = lam1 ^ 4 * r2 ^ 2 := by
    calc u1 ^ 4 = (u1 ^ 2) ^ 2 := by ring
      _ = (lam1 ^ 2 * r2) ^ 2 := by rw [hu1_sq]
      _ = lam1 ^ 4 * r2 ^ 2 := by ring
  have hu2_4 : u2 ^ 4 = lam2 ^ 4 * r2 ^ 2 := by
    calc u2 ^ 4 = (u2 ^ 2) ^ 2 := by ring
      _ = (lam2 ^ 2 * r2) ^ 2 := by rw [hu2_sq]
      _ = lam2 ^ 4 * r2 ^ 2 := by ring
  have he1_le : Real.exp (u1 ^ 2 / (4 * (1 + a))) ≤ Real.exp (u1 ^ 2 / 4) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg u1) (by norm_num) (by linarith))
  have he2_le : Real.exp (u2 ^ 2 / (4 * (1 + a))) ≤ Real.exp (u2 ^ 2 / 4) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg u2) (by norm_num) (by linarith))
  set B1 : ℝ := (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) - r * (u1 / 2)
  have hB1_eq : B1 = (X - r2 - 1 / 4 + a) - a * (X - 1 / 4) * (3 / 2 + u1 ^ 2 / 16) := by
    dsimp only [B1]; rw [hru1]; ring
  have haX : a * (X - 1 / 4) ≤ r2 + a := by
    rw [ha_eq]
    have h1 : r2 / (2 * v) * (X - 1 / 4) ≤ r2 / (2 * v) * (2 * v + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : r2 / (2 * v) * (2 * v + 1) = r2 + r2 / (2 * v) := by
      field_simp [ne_of_gt hv_pos]
    linarith
  have hu1_16 : u1 ^ 2 / 16 ≤ r2 := by
    rw [hu1_sq]
    have hlsq : lam1 ^ 2 ≤ 16 := by nlinarith only [hlam1_lo, hlam1_hi]
    nlinarith only [hlsq, hr2_pos]
  have hB1_pos : 0 < B1 := by
    rw [hB1_eq]
    by_cases hX2 : X ≤ 2
    · have haX2 : a * (X - 1 / 4) ≤ (7 / 4) * a := by nlinarith only [ha_pos, hX1, hX2]
      have hterm : a * (X - 1 / 4) * (3 / 2 + u1 ^ 2 / 16) ≤ (7 / 4) * a * 2 :=
        mul_le_mul haX2 (by linarith) (by positivity) (by linarith)
      linarith
    · push Not at hX2
      have hterm : a * (X - 1 / 4) * (3 / 2 + u1 ^ 2 / 16) ≤ (r2 + a) * (3 / 2 + r2) :=
        mul_le_mul haX (by linarith) (by positivity) (by linarith)
      nlinarith only [hterm, hX2, hr2_le, ha_le120, hr2_pos, ha_pos]
  have hR1_ub : ((1 + a) * Real.sqrt (1 + a))⁻¹ * (X - r2 - 1 / 4 + a) *
        Real.exp (u1 ^ 2 / (4 * (1 + a))) ≤
      (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a) * Real.exp (u1 ^ 2 / 4) := by
    have hinv := inv_one_add_three_halves_le (le_of_lt ha_pos) (by linarith)
    have hc_nn : 0 ≤ (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a) :=
      mul_nonneg (by nlinarith only [ha_pos, ha_le120]) (le_of_lt hX1_pos)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hinv (le_of_lt hX1_pos)) he1_le
      (le_of_lt (Real.exp_pos _)) hc_nn
  have hR2_ub : (1 / 4 : ℝ) * Real.exp (-X) * (Real.sqrt (1 + a))⁻¹ *
        Real.exp (u2 ^ 2 / (4 * (1 + a))) ≤
      (1 / 4 : ℝ) * Real.exp (-X) * (1 - a / 2 + (3 / 8) * a ^ 2) * Real.exp (u2 ^ 2 / 4) := by
    have hinv := inv_sqrt_one_add_le (le_of_lt ha_pos)
    have hc_nn : 0 ≤ (1 / 4 : ℝ) * Real.exp (-X) * (1 - a / 2 + (3 / 8) * a ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith only [ha_pos, ha_le120])
    exact mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity)) he2_le
      (le_of_lt (Real.exp_pos _)) hc_nn
  have hc2_nn : 0 ≤ 1 - a * (1 / 2 + u2 ^ 2 / 16) := by
    have : u2 ^ 2 ≤ 16 := by nlinarith only [hu2_pos, hu2_le4]
    nlinarith only [this, ha_pos, ha_le120]
  by_cases hX5 : X ≤ 5
  · -- Case 1: 1 ≤ X ≤ 5
    have hWv5 : (X - 5 / 4) / v ≤ 1 / 5 := by rw [div_le_iff₀ hv_pos]; linarith
    have hlam1_5 : lam1 ≤ 11 / 5 := by linarith
    have hlam2_5 : lam2 ≤ 16 / 5 := by linarith
    have hu1_4_le : u1 ^ 4 / 64 ≤ r2 ^ 2 := by
      rw [hu1_4]
      have h1 : lam1 ^ 4 ≤ (11 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hlam1_5 4
      have : (11 / 5 : ℝ) ^ 4 / 64 ≤ 1 := by norm_num
      nlinarith only [h1, this, sq_nonneg r2]
    have hu2_4_le : u2 ^ 4 / 64 ≤ 2 * r2 ^ 2 := by
      rw [hu2_4]
      have h1 : lam2 ^ 4 ≤ (16 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hlam2_5 4
      have : (16 / 5 : ℝ) ^ 4 / 64 ≤ 2 := by norm_num
      nlinarith only [h1, this, sq_nonneg r2]
    have hT1_ge : Real.exp (-(5 * r2 ^ 2)) *
          ((1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a) * Real.exp (u1 ^ 2 / 4)) ≤
        B1 * Real.exp (u1 ^ 2 / 4 - u1 ^ 4 / 64) := by
      have hexp_fac : Real.exp (u1 ^ 2 / 4 - u1 ^ 4 / 64) =
          Real.exp (-(5 * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4) *
            Real.exp (5 * r2 ^ 2 - u1 ^ 4 / 64) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp_fac]
      have he_ge : 1 + 4 * r2 ^ 2 ≤ Real.exp (5 * r2 ^ 2 - u1 ^ 4 / 64) := by
        have h1 : 1 + 4 * r2 ^ 2 ≤ Real.exp (4 * r2 ^ 2) := by
          linarith [Real.add_one_le_exp (4 * r2 ^ 2)]
        exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
      have hcore : (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a) ≤
          B1 * (1 + 4 * r2 ^ 2) := by
        rw [hB1_eq]
        have hu : u1 ^ 2 ≤ 5 * r2 := by
          rw [hu1_sq]
          have : lam1 ^ 2 ≤ 5 := by nlinarith only [hlam1_lo, hlam1_5]
          nlinarith only [this, hr2_pos]
        have ha_u1 : a * (X - 1 / 4) * (u1 ^ 2 / 16) ≤ (1 / 10) * r2 ^ 2 := by
          have h1 : a * (X - 1 / 4) ≤ (r2 / 80) * 5 := by nlinarith only [ha_le, hX1, hX5, ha_pos]
          have := mul_le_mul h1 (by linarith : u1 ^ 2 / 16 ≤ 5 * r2 / 16) (by positivity) (by positivity)
          nlinarith only [this, sq_nonneg r2]
        have hdiff_a : (3 / 2) * a * (r2 - a) ≤ (1 / 40) * r2 ^ 2 := by
          nlinarith only [ha_pos, ha_le, hr2_pos]
        have ha2_X : (15 / 8) * a ^ 2 * (X - r2 - 1 / 4 + a) ≤ (1 / 100) * r2 ^ 2 := by
          have ha2 : a ^ 2 ≤ r2 ^ 2 / 3600 := by nlinarith only [ha_pos, ha_le]
          nlinarith only [ha2, hX1_pos, hX5, hr2_pos, ha_le120]
        have hsub : (1 / 8 : ℝ) ≤ (X - r2 - 1 / 4 + a) - a * (X - 1 / 4) * (3 / 2 + u1 ^ 2 / 16) := by
          have : a * (X - 1 / 4) * (3 / 2) ≤ (r2 / 80) * 5 * (3 / 2) := by
            nlinarith only [ha_le, hX1, hX5, ha_pos]
          nlinarith only [this, ha_u1, hX1, hr2_le, ha_pos, hr2_pos]
        have hlin : (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a) -
            ((X - r2 - 1 / 4 + a) - a * (X - 1 / 4) * (3 / 2 + u1 ^ 2 / 16)) =
            (3 / 2) * a * (r2 - a) + a * (X - 1 / 4) * (u1 ^ 2 / 16) +
              (15 / 8) * a ^ 2 * (X - r2 - 1 / 4 + a) := by ring
        nlinarith only [hlin, ha_u1, hdiff_a, ha2_X, hsub, sq_nonneg r2]
      have hstep := le_trans hcore (mul_le_mul_of_nonneg_left he_ge (le_of_lt hB1_pos))
      have hmul := mul_le_mul_of_nonneg_left hstep
        (by positivity : 0 ≤ Real.exp (-(5 * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4))
      linarith
    have hT2_ge : Real.exp (-(5 * r2 ^ 2)) *
          ((1 / 4 : ℝ) * Real.exp (-X) * (1 - a / 2 + (3 / 8) * a ^ 2) * Real.exp (u2 ^ 2 / 4)) ≤
        (1 / 4 : ℝ) * Real.exp (-X) *
          ((1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64)) := by
      have hexp_fac : Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64) =
          Real.exp (-(5 * r2 ^ 2)) * Real.exp (u2 ^ 2 / 4) *
            Real.exp (5 * r2 ^ 2 - u2 ^ 4 / 64) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp_fac]
      have he_ge : 1 + 3 * r2 ^ 2 ≤ Real.exp (5 * r2 ^ 2 - u2 ^ 4 / 64) := by
        have h1 : 1 + 3 * r2 ^ 2 ≤ Real.exp (3 * r2 ^ 2) := by
          linarith [Real.add_one_le_exp (3 * r2 ^ 2)]
        exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
      have hcore : 1 - a / 2 + (3 / 8) * a ^ 2 ≤
          (1 - a * (1 / 2 + u2 ^ 2 / 16)) * (1 + 3 * r2 ^ 2) := by
        have hu2_b : u2 ^ 2 ≤ 11 * r2 := by
          rw [hu2_sq]
          have : lam2 ^ 2 ≤ 11 := by nlinarith only [hlam1_lo, hlam2_eq, hlam2_5]
          nlinarith only [this, hr2_pos]
        have ha_u2 : a * (u2 ^ 2 / 16) ≤ (1 / 40) * r2 ^ 2 := by
          have := mul_le_mul ha_le (by linarith : u2 ^ 2 / 16 ≤ 11 * r2 / 16) (by positivity) (by positivity)
          nlinarith only [this, sq_nonneg r2]
        have ha2 : a ^ 2 ≤ r2 ^ 2 / 3600 := by nlinarith only [ha_pos, ha_le]
        have h1_sub : 1 / 2 ≤ 1 - a * (1 / 2 + u2 ^ 2 / 16) := by
          nlinarith only [ha_pos, ha_le120, ha_u2, hr2_le, hr2_pos]
        nlinarith only [ha_u2, ha2, h1_sub, sq_nonneg r2]
      have hstep := le_trans hcore (mul_le_mul_of_nonneg_left he_ge hc2_nn)
      have hmul := mul_le_mul_of_nonneg_left hstep
        (by positivity : 0 ≤ (1 / 4 : ℝ) * Real.exp (-X) *
          Real.exp (-(5 * r2 ^ 2)) * Real.exp (u2 ^ 2 / 4))
      linarith
    have hR_tot := mul_le_mul_of_nonneg_left (add_le_add hR1_ub hR2_ub)
      (le_of_lt (Real.exp_pos (-(5 * r2 ^ 2))))
    linarith
  · -- Case 2: 5 < X ≤ 2 * v + 1
    push Not at hX5
    have hu1_4_le : u1 ^ 4 / 64 ≤ 4 * r2 ^ 2 := by
      rw [hu1_4]
      have h1 : lam1 ^ 4 ≤ (4 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hlam1_hi 4
      nlinarith only [h1, sq_nonneg r2]
    have hu2_4_le : u2 ^ 4 / 64 ≤ 10 * r2 ^ 2 := by
      rw [hu2_4]
      have h1 : lam2 ^ 4 ≤ (5 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hlam2_hi 4
      nlinarith only [h1, sq_nonneg r2]
    have hT1_surp : Real.exp (-(5 * r2 ^ 2)) *
          ((1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a) * Real.exp (u1 ^ 2 / 4)) +
        r2 ^ 2 * Real.exp (-(5 * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4) ≤
      B1 * Real.exp (u1 ^ 2 / 4 - u1 ^ 4 / 64) := by
      have hexp_fac : Real.exp (u1 ^ 2 / 4 - u1 ^ 4 / 64) =
          Real.exp (-(5 * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4) *
            Real.exp (5 * r2 ^ 2 - u1 ^ 4 / 64) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp_fac]
      have he_ge : 1 + r2 ^ 2 ≤ Real.exp (5 * r2 ^ 2 - u1 ^ 4 / 64) := by
        have h1 : 1 + r2 ^ 2 ≤ Real.exp (r2 ^ 2) := by linarith [Real.add_one_le_exp (r2 ^ 2)]
        exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
      have hcore : (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a) + r2 ^ 2 ≤
          B1 * (1 + r2 ^ 2) := by
        rw [hB1_eq]
        have haX_u1 : a * (X - 1 / 4) * (u1 ^ 2 / 16) ≤ (r2 + a) * r2 :=
          mul_le_mul haX hu1_16 (by positivity) (by linarith)
        have ha2_X : (15 / 8) * a ^ 2 * (X - r2 - 1 / 4 + a) ≤ (1 / 10) * r2 ^ 2 := by
          have h1 : a * (X - r2 - 1 / 4 + a) ≤ r2 + a := by nlinarith only [haX, ha_pos, hr2_pos, ha_le]
          have h2 : a * (a * (X - r2 - 1 / 4 + a)) ≤ (r2 / 80) * (r2 + r2 / 80) :=
            mul_le_mul ha_le (by linarith) (by positivity) (by positivity)
          nlinarith only [h2, sq_nonneg r2]
        have hB_ge3 : 3 ≤ (X - r2 - 1 / 4 + a) - a * (X - 1 / 4) * (3 / 2 + u1 ^ 2 / 16) := by
          have : a * (X - 1 / 4) * (3 / 2 + u1 ^ 2 / 16) ≤ (r2 + a) * (3 / 2 + r2) :=
            mul_le_mul haX (by linarith) (by positivity) (by linarith)
          nlinarith only [this, hX5, hr2_le, ha_le120, hr2_pos, ha_pos]
        have hdiff_a : (3 / 2) * a * (r2 - a) ≤ (1 / 40) * r2 ^ 2 := by
          nlinarith only [ha_pos, ha_le, hr2_pos]
        have hlin : (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a) -
            ((X - r2 - 1 / 4 + a) - a * (X - 1 / 4) * (3 / 2 + u1 ^ 2 / 16)) =
            (3 / 2) * a * (r2 - a) + a * (X - 1 / 4) * (u1 ^ 2 / 16) +
              (15 / 8) * a ^ 2 * (X - r2 - 1 / 4 + a) := by ring
        nlinarith only [hlin, haX_u1, ha2_X, hB_ge3, hdiff_a, ha_le, hr2_pos, sq_nonneg r2]
      have hstep := le_trans hcore (mul_le_mul_of_nonneg_left he_ge (le_of_lt hB1_pos))
      have hmul := mul_le_mul_of_nonneg_left hstep
        (by positivity : 0 ≤ Real.exp (-(5 * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4))
      linarith
    have hT2_def : Real.exp (-(5 * r2 ^ 2)) *
          ((1 / 4 : ℝ) * Real.exp (-X) * (1 - a / 2 + (3 / 8) * a ^ 2) * Real.exp (u2 ^ 2 / 4)) -
        r2 ^ 2 * Real.exp (-(5 * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4) ≤
      (1 / 4 : ℝ) * Real.exp (-X) *
        ((1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64)) := by
      have hexp_fac : Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64) =
          Real.exp (-(5 * r2 ^ 2)) * Real.exp (u2 ^ 2 / 4) *
            Real.exp (5 * r2 ^ 2 - u2 ^ 4 / 64) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp_fac]
      have he_ge : 1 - 5 * r2 ^ 2 ≤ Real.exp (5 * r2 ^ 2 - u2 ^ 4 / 64) :=
        le_trans (one_sub_le_exp_neg (5 * r2 ^ 2)) (Real.exp_le_exp.mpr (by linarith))
      have hdiff_c : (1 - a / 2 + (3 / 8) * a ^ 2) -
          (1 - a * (1 / 2 + u2 ^ 2 / 16)) * (1 - 5 * r2 ^ 2) ≤ 6 * r2 ^ 2 := by
        have hu2_b : u2 ^ 2 ≤ 25 * r2 := by
          rw [hu2_sq]
          have : lam2 ^ 2 ≤ 25 := by nlinarith only [hlam1_lo, hlam2_eq, hlam2_hi]
          nlinarith only [this, hr2_pos]
        have ha_u2 : a * (u2 ^ 2 / 16) ≤ (1 / 20) * r2 ^ 2 := by
          have := mul_le_mul ha_le (by linarith : u2 ^ 2 / 16 ≤ 25 * r2 / 16) (by positivity) (by positivity)
          nlinarith only [this, sq_nonneg r2]
        have ha2 : a ^ 2 ≤ r2 ^ 2 / 3600 := by nlinarith only [ha_pos, ha_le]
        have h1_le : 1 - a * (1 / 2 + u2 ^ 2 / 16) ≤ 1 := by
          nlinarith only [ha_pos, sq_nonneg u2]
        nlinarith only [ha_u2, ha2, h1_le, sq_nonneg r2]
      have hexp_ratio : Real.exp (-X) * Real.exp (u2 ^ 2 / 4) ≤ (1 / 10 : ℝ) * Real.exp (u1 ^ 2 / 4) := by
        have h1 : Real.exp (-X) * Real.exp (u2 ^ 2 / 4) =
            Real.exp (-X + (u2 ^ 2 / 4 - u1 ^ 2 / 4)) * Real.exp (u1 ^ 2 / 4) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
        have hu_diff : u2 ^ 2 / 4 - u1 ^ 2 / 4 ≤ 9 / 8 := by
          rw [hu2_sq, hu1_sq, hlam2_eq]
          have : ((lam1 + 1) ^ 2 * r2) / 4 - (lam1 ^ 2 * r2) / 4 = (2 * lam1 + 1) * r2 / 4 := by ring
          rw [this]; nlinarith only [hlam1_hi, hlam1_lo, hr2_pos, hr2_le]
        have he3 : Real.exp (-X + (u2 ^ 2 / 4 - u1 ^ 2 / 4)) ≤ Real.exp (-3) :=
          Real.exp_le_exp.mpr (by linarith)
        have he3_lt : Real.exp (-3 : ℝ) ≤ 1 / 10 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
          have hsq : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hsq]
          have h2 : (25 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h3 : (25 / 10 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
          linarith [show (10 : ℝ) ≤ (25 / 10 : ℝ) ^ 3 by norm_num]
        linarith
      have hstep1 : (1 / 4 : ℝ) * Real.exp (-X) * Real.exp (-(5 * r2 ^ 2)) * Real.exp (u2 ^ 2 / 4) *
            ((1 - a / 2 + (3 / 8) * a ^ 2) -
              (1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (5 * r2 ^ 2 - u2 ^ 4 / 64)) ≤
          (1 / 4 : ℝ) * Real.exp (-X) * Real.exp (-(5 * r2 ^ 2)) * Real.exp (u2 ^ 2 / 4) *
            (6 * r2 ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left he_ge hc2_nn
        linarith
      have hstep2 : (1 / 4 : ℝ) * Real.exp (-X) * Real.exp (-(5 * r2 ^ 2)) * Real.exp (u2 ^ 2 / 4) *
            (6 * r2 ^ 2) ≤ r2 ^ 2 * Real.exp (-(5 * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4) := by
        have hm := mul_le_mul_of_nonneg_right hexp_ratio
          (by positivity : 0 ≤ (3 / 2 : ℝ) * r2 ^ 2 * Real.exp (-(5 * r2 ^ 2)))
        linarith [show (1 / 4 : ℝ) * Real.exp (-X) * Real.exp (-(5 * r2 ^ 2)) *
              Real.exp (u2 ^ 2 / 4) * (6 * r2 ^ 2) =
            (Real.exp (-X) * Real.exp (u2 ^ 2 / 4)) *
              ((3 / 2 : ℝ) * r2 ^ 2 * Real.exp (-(5 * r2 ^ 2))) by ring,
          show (1 / 10 : ℝ) * Real.exp (u1 ^ 2 / 4) *
              ((3 / 2 : ℝ) * r2 ^ 2 * Real.exp (-(5 * r2 ^ 2))) =
            (3 / 20 : ℝ) * (r2 ^ 2 * Real.exp (-(5 * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4)) by ring,
          show (0 : ℝ) ≤ r2 ^ 2 * Real.exp (-(5 * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4) by positivity]
      linarith
    have hR_tot := mul_le_mul_of_nonneg_left (add_le_add hR1_ub hR2_ub)
      (le_of_lt (Real.exp_pos (-(5 * r2 ^ 2))))
    linarith

set_option maxHeartbeats 1200000 in
/-- Pure algebraic core of Theorem 30 for `(59 / 60) * r2 ≤ X < 1`. -/
lemma subsol_alg_lt1 {p : ℕ} {r r2 a X lam1 lam2 u1 u2 : ℝ}
    (hp : 2 ≤ p) (hr2_def : r2 = 1 / (p : ℝ))
    (hr_pos : 0 < r) (hr2_pos : 0 < r2) (hr2_le : r2 ≤ 1 / 2)
    (ha_pos : 0 < a) (ha_le : a ≤ r2 / 80)
    (hX_lo : (59 / 60) * r2 ≤ X) (hX1 : X < 1)
    (hlam1_lo : 63 / 32 ≤ lam1) (hlam1_le2 : lam1 ≤ 2)
    (hlam2_eq : lam2 = lam1 + 1)
    (hu1_pos : 0 < u1) (hu2_pos : 0 < u2) (hu1_le2 : u1 ≤ 2) (hu2_le4 : u2 ≤ 4)
    (hu1_sq : u1 ^ 2 = lam1 ^ 2 * r2) (hu2_sq : u2 ^ 2 = lam2 ^ 2 * r2)
    (hrc1 : r * (u1 / 2 - u1 ^ 3 / 16 + u1 ^ 5 / 96) =
      (r2 + a * (X - 1 / 4) - a) - lam1 ^ 3 * r2 ^ 2 / 16 + lam1 ^ 5 * r2 ^ 3 / 96) :
    Real.exp (-(5 * r2 ^ 2)) *
        (((1 + a) * Real.sqrt (1 + a))⁻¹ * ((X - r2 - 1 / 4) + a) *
            Real.exp (u1 ^ 2 / (4 * (1 + a))) +
          (1 / 4 : ℝ) * Real.exp (-X) * (Real.sqrt (1 + a))⁻¹ *
            Real.exp (u2 ^ 2 / (4 * (1 + a)))) ≤
      ((if 1 / 4 ≤ X then (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16))
        else (X - 1 / 4) * (1 - a / 2 + a ^ 2 / 2)) -
          r * (u1 / 2 - u1 ^ 3 / 16 + u1 ^ 5 / 96)) * besselI0 u1 +
        (1 / 4 : ℝ) * Real.exp (-X) *
          ((1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have ha_le120 : a ≤ 1 / 120 := by linarith
  have hlam2_lo : (95 / 32 : ℝ) ≤ lam2 := by linarith
  have hlam2_le3 : lam2 ≤ 3 := by linarith
  have hu1_le4 : u1 ≤ 4 := by linarith
  have hu1_4 : u1 ^ 4 = lam1 ^ 4 * r2 ^ 2 := by
    calc u1 ^ 4 = (u1 ^ 2) ^ 2 := by ring
      _ = (lam1 ^ 2 * r2) ^ 2 := by rw [hu1_sq]
      _ = lam1 ^ 4 * r2 ^ 2 := by ring
  have hu2_4 : u2 ^ 4 = lam2 ^ 4 * r2 ^ 2 := by
    calc u2 ^ 4 = (u2 ^ 2) ^ 2 := by ring
      _ = (lam2 ^ 2 * r2) ^ 2 := by rw [hu2_sq]
      _ = lam2 ^ 4 * r2 ^ 2 := by ring
  have he1_le : Real.exp (u1 ^ 2 / (4 * (1 + a))) ≤ Real.exp (u1 ^ 2 / 4) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg u1) (by norm_num) (by linarith))
  have he2_le : Real.exp (u2 ^ 2 / (4 * (1 + a))) ≤ Real.exp (u2 ^ 2 / 4) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg u2) (by norm_num) (by linarith))
  have hI0_1_lb := besselI0_ge_exp_quartic (le_of_lt hu1_pos) hu1_le4
  set c1_q : ℝ := u1 / 2 - u1 ^ 3 / 16 + u1 ^ 5 / 96
  set B1 : ℝ := (if 1 / 4 ≤ X then (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16))
      else (X - 1 / 4) * (1 - a / 2 + a ^ 2 / 2)) - r * c1_q
  set R1 : ℝ := ((1 + a) * Real.sqrt (1 + a))⁻¹ * ((X - r2 - 1 / 4) + a) *
    Real.exp (u1 ^ 2 / (4 * (1 + a)))
  set R2 : ℝ := (1 / 4 : ℝ) * Real.exp (-X) * (Real.sqrt (1 + a))⁻¹ *
    Real.exp (u2 ^ 2 / (4 * (1 + a)))
  have hR1_le : R1 ≤ Real.exp (u1 ^ 2 / 4) *
      (if 0 ≤ X - r2 - 1 / 4 + a then
        (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a)
      else
        (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) * (X - r2 - 1 / 4 + a)) := by
    dsimp only [R1]
    split_ifs with hpos
    · have hinv := inv_one_add_three_halves_le (le_of_lt ha_pos) (by linarith)
      have hc_nn : 0 ≤ (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a) :=
        mul_nonneg (by nlinarith only [ha_pos, ha_le120]) hpos
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hinv hpos) he1_le
        (le_of_lt (Real.exp_pos _)) hc_nn
      linarith
    · push Not at hpos
      have hinv := one_sub_three_halves_le_inv_three_halves (le_of_lt ha_pos)
      have he_ge : Real.exp (u1 ^ 2 / 4) * (1 - a * u1 ^ 2 / 4) ≤
          Real.exp (u1 ^ 2 / (4 * (1 + a))) := by
        have hrew : Real.exp (u1 ^ 2 / (4 * (1 + a))) =
            Real.exp (u1 ^ 2 / 4) * Real.exp (-(a * u1 ^ 2 / (4 * (1 + a)))) := by
          rw [← Real.exp_add]; congr 1; field_simp [ne_of_gt (by linarith : 0 < 1 + a)]; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        have h2 : -(a * u1 ^ 2 / 4) ≤ -(a * u1 ^ 2 / (4 * (1 + a))) := by
          have : a * u1 ^ 2 / (4 * (1 + a)) ≤ a * u1 ^ 2 / 4 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          linarith
        exact le_trans (one_sub_le_exp_neg (a * u1 ^ 2 / 4)) (Real.exp_le_exp.mpr h2)
      have hu1_sq4 : u1 ^ 2 ≤ 4 := by nlinarith only [hu1_pos, hu1_le2]
      have hprod : (1 - (3 / 2) * a) * (Real.exp (u1 ^ 2 / 4) * (1 - a * u1 ^ 2 / 4)) ≤
          ((1 + a) * Real.sqrt (1 + a))⁻¹ * Real.exp (u1 ^ 2 / (4 * (1 + a))) :=
        mul_le_mul hinv he_ge
          (mul_nonneg (le_of_lt (Real.exp_pos _)) (by nlinarith only [hu1_sq4, ha_pos, ha_le120]))
          (by positivity)
      have hmul := mul_le_mul_of_nonpos_right hprod (le_of_lt hpos)
      linarith
  have hlam1_cub : (63 / 32 : ℝ) ^ 3 ≤ lam1 ^ 3 := pow_le_pow_left₀ (by norm_num) hlam1_lo 3
  have hlam1_sq_le : lam1 ^ 2 ≤ 4 := by nlinarith only [hlam1_lo, hlam1_le2]
  have hu1_4_le : u1 ^ 4 / 64 ≤ (1 / 4) * r2 ^ 2 := by
    rw [hu1_4]; have : lam1 ^ 4 ≤ 16 := by nlinarith only [hlam1_sq_le, sq_nonneg lam1]
    nlinarith only [this, sq_nonneg r2]
  have hu2_4_le : u2 ^ 4 / 64 ≤ (81 / 64) * r2 ^ 2 := by
    rw [hu2_4]
    have : lam2 ^ 4 ≤ 81 := by
      have := pow_le_pow_left₀ (by linarith) hlam2_le3 4; norm_num at this; exact this
    nlinarith only [this, sq_nonneg r2]
  have hR2_ub : R2 ≤ (1 / 4 : ℝ) * Real.exp (-X) *
      (1 - a / 2 + (3 / 8) * a ^ 2) * Real.exp (u2 ^ 2 / 4) := by
    dsimp only [R2]
    have hinv := inv_sqrt_one_add_le (le_of_lt ha_pos)
    have hc_nn : 0 ≤ (1 / 4 : ℝ) * Real.exp (-X) * (1 - a / 2 + (3 / 8) * a ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith only [ha_pos, ha_le120])
    exact mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity)) he2_le
      (le_of_lt (Real.exp_pos _)) hc_nn
  have hT2_diff : -(1 / 4 : ℝ) * Real.exp (-X) * Real.exp (u2 ^ 2 / 4) *
        ((lam2 ^ 4 / 64 + 1 / 100) * r2 ^ 2 - (u2 ^ 4 / 64) ^ 2 / 5) ≤
      (1 / 4 : ℝ) * Real.exp (-X) *
        ((1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64)) - R2 := by
    have hexp_fac : Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64) =
        Real.exp (u2 ^ 2 / 4) * Real.exp (-(u2 ^ 4 / 64)) := by
      rw [← Real.exp_add]; ring_nf
    have hu2_4_le1 : u2 ^ 4 / 64 ≤ 1 := by nlinarith only [hu2_4_le, hr2_pos, hr2_le]
    have he_ge := one_sub_add_sq_quarter_le_exp_neg (by positivity : 0 ≤ u2 ^ 4 / 64) hu2_4_le1
    have hc2_nn : 0 ≤ 1 - a * (1 / 2 + u2 ^ 2 / 16) := by
      have : u2 ^ 2 ≤ 16 := by nlinarith only [hu2_pos, hu2_le4]
      nlinarith only [this, ha_pos, ha_le120]
    have hdiff_c : (1 - a / 2 + (3 / 8) * a ^ 2) -
        (1 - a * (1 / 2 + u2 ^ 2 / 16)) * (1 - u2 ^ 4 / 64 + (u2 ^ 4 / 64) ^ 2 / 4) ≤
        (lam2 ^ 4 / 64 + 1 / 100) * r2 ^ 2 - (u2 ^ 4 / 64) ^ 2 / 5 := by
      have hu2_b : u2 ^ 2 ≤ 9 * r2 := by
        rw [hu2_sq]
        have : lam2 ^ 2 ≤ 9 := by nlinarith only [hlam2_lo, hlam2_le3]
        nlinarith only [this, hr2_pos]
      have ha_u2 : a * (u2 ^ 2 / 16) ≤ (9 / 1280) * r2 ^ 2 := by
        have := mul_le_mul ha_le (by linarith : u2 ^ 2 / 16 ≤ 9 * r2 / 16) (by positivity) (by positivity)
        nlinarith only [this, sq_nonneg r2]
      have ha2 : a ^ 2 ≤ r2 ^ 2 / 6400 := by nlinarith only [ha_pos, ha_le]
      have h1_sub_ge : 4 / 5 ≤ 1 - a * (1 / 2 + u2 ^ 2 / 16) := by
        have : u2 ^ 2 ≤ 16 := by nlinarith only [hu2_pos, hu2_le4]
        nlinarith only [this, ha_pos, ha_le120]
      have hprod1 : (1 - a * (1 / 2 + u2 ^ 2 / 16)) * (u2 ^ 4 / 64) ≤ u2 ^ 4 / 64 :=
        mul_le_of_le_one_left (by positivity) (by nlinarith only [ha_pos, sq_nonneg u2])
      have hprod2 : (u2 ^ 4 / 64) ^ 2 / 5 ≤
          (1 - a * (1 / 2 + u2 ^ 2 / 16)) * ((u2 ^ 4 / 64) ^ 2 / 4) := by
        have := mul_le_mul_of_nonneg_right h1_sub_ge (by positivity : 0 ≤ (u2 ^ 4 / 64) ^ 2 / 4)
        linarith
      have hlin : (1 - a / 2 + (3 / 8) * a ^ 2) -
          (1 - a * (1 / 2 + u2 ^ 2 / 16)) * (1 - u2 ^ 4 / 64 + (u2 ^ 4 / 64) ^ 2 / 4) =
          a * (u2 ^ 2 / 16) + (3 / 8) * a ^ 2 +
            (1 - a * (1 / 2 + u2 ^ 2 / 16)) * (u2 ^ 4 / 64) -
            (1 - a * (1 / 2 + u2 ^ 2 / 16)) * ((u2 ^ 4 / 64) ^ 2 / 4) := by ring
      have hprod1' : (1 - a * (1 / 2 + u2 ^ 2 / 16)) * (u2 ^ 4 / 64) ≤ lam2 ^ 4 / 64 * r2 ^ 2 := by
        calc (1 - a * (1 / 2 + u2 ^ 2 / 16)) * (u2 ^ 4 / 64)
            ≤ u2 ^ 4 / 64 := hprod1
          _ = lam2 ^ 4 / 64 * r2 ^ 2 := by rw [hu2_4]; ring
      rw [hlin]
      have hsq : 0 ≤ r2 ^ 2 := sq_nonneg r2
      linarith [ha_u2, ha2, hprod1', hprod2, hsq]
    have h1 : (1 - a / 2 + (3 / 8) * a ^ 2) -
        (1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (-(u2 ^ 4 / 64)) ≤
        (lam2 ^ 4 / 64 + 1 / 100) * r2 ^ 2 - (u2 ^ 4 / 64) ^ 2 / 5 := by
      have := mul_le_mul_of_nonneg_left he_ge hc2_nn
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ (1 / 4 : ℝ) * Real.exp (-X) * Real.exp (u2 ^ 2 / 4))
    rw [hexp_fac]; linarith
  have hu_diff : u2 ^ 2 / 4 - u1 ^ 2 / 4 ≤ (5 / 4) * r2 := by
    rw [hu2_sq, hu1_sq, hlam2_eq]
    have : ((lam1 + 1) ^ 2 * r2) / 4 - (lam1 ^ 2 * r2) / 4 = (2 * lam1 + 1) * r2 / 4 := by ring
    rw [this]; nlinarith only [hlam1_lo, hlam1_le2, hr2_pos]
  have hexp_u2_u1 : Real.exp (-X) * Real.exp (u2 ^ 2 / 4) =
      Real.exp (-X + (u2 ^ 2 / 4 - u1 ^ 2 / 4)) * Real.exp (u1 ^ 2 / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  set R1c : ℝ := if 0 ≤ X - r2 - 1 / 4 + a then
      (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a)
    else
      (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) * (X - r2 - 1 / 4 + a)
  have hB1_minus_R1c : lam1 ^ 3 * r2 ^ 2 / 16 - lam1 ^ 5 * r2 ^ 3 / 96 - (32 / 1000) * r2 ^ 2 ≤
      B1 - R1c := by
    dsimp only [B1, R1c, c1_q]; rw [hrc1]
    have ha2 : a ^ 2 ≤ r2 ^ 2 / 6400 := by nlinarith only [ha_pos, ha_le]
    have hu1_b : u1 ^ 2 ≤ 4 * r2 := by rw [hu1_sq]; nlinarith only [hlam1_sq_le, hr2_pos]
    have hau1 : a * u1 ^ 2 ≤ (1 / 20) * r2 ^ 2 := by
      have := mul_le_mul ha_le hu1_b (sq_nonneg u1) (by positivity)
      nlinarith only [this, sq_nonneg r2]
    have h2 : (3 / 2) * a * (r2 - a) ≤ (3 / 160) * r2 ^ 2 := by nlinarith only [ha_pos, ha_le, hr2_pos]
    split_ifs with hq1 hq2 hq3
    · have h1 : a * (X - 1 / 4) * (u1 ^ 2 / 16) ≤ (3 / 1280) * r2 ^ 2 := by
        nlinarith only [hau1, hq1, hX1]
      have h3 : (15 / 8) * a ^ 2 * (X - r2 - 1 / 4 + a) ≤ (1 / 1000) * r2 ^ 2 := by
        nlinarith only [ha2, hq2, hX1, hr2_pos, ha_le120]
      have hlin : (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) -
          (r2 + a * (X - 1 / 4) - a - lam1 ^ 3 * r2 ^ 2 / 16 + lam1 ^ 5 * r2 ^ 3 / 96) -
          (1 - (3 / 2) * a + (15 / 8) * a ^ 2) * (X - r2 - 1 / 4 + a) =
          lam1 ^ 3 * r2 ^ 2 / 16 - lam1 ^ 5 * r2 ^ 3 / 96 -
            (3 / 2) * a * (r2 - a) - a * (X - 1 / 4) * (u1 ^ 2 / 16) -
            (15 / 8) * a ^ 2 * (X - r2 - 1 / 4 + a) := by ring
      rw [hlin]; linarith only [h1, h2, h3, sq_nonneg r2]
    · have hneg : X - r2 - 1 / 4 + a < 0 := lt_of_not_ge hq2
      have h1 : a * (X - 1 / 4) * (u1 ^ 2 / 16) ≤ (3 / 1280) * r2 ^ 2 := by
        nlinarith only [hau1, hq1, hX1]
      have h3b : (1 - (3 / 2) * a) * (-(a * u1 ^ 2 / 4)) * (X - r2 - 1 / 4 + a) ≤ (1 / 100) * r2 ^ 2 := by
        have h_le1 : 1 - (3 / 2) * a ≤ 1 := by linarith
        have h_small : -(X - r2 - 1 / 4 + a) ≤ 3 / 4 := by linarith
        have h_au : a * u1 ^ 2 / 4 ≤ (1 / 80) * r2 ^ 2 := by linarith
        have hrew : (1 - (3 / 2) * a) * (-(a * u1 ^ 2 / 4)) * (X - r2 - 1 / 4 + a) =
            (1 - (3 / 2) * a) * (a * u1 ^ 2 / 4) * (-(X - r2 - 1 / 4 + a)) := by ring
        rw [hrew]
        have hm1 : (1 - (3 / 2) * a) * (a * u1 ^ 2 / 4) ≤ (1 / 80) * r2 ^ 2 :=
          le_trans (mul_le_of_le_one_left (by positivity) h_le1) h_au
        have hm2 := mul_le_mul hm1 h_small (by linarith) (by positivity)
        have : 0 ≤ r2 ^ 2 := sq_nonneg r2
        linarith
      have hlin : (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) -
          (r2 + a * (X - 1 / 4) - a - lam1 ^ 3 * r2 ^ 2 / 16 + lam1 ^ 5 * r2 ^ 3 / 96) -
          (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) * (X - r2 - 1 / 4 + a) =
          lam1 ^ 3 * r2 ^ 2 / 16 - lam1 ^ 5 * r2 ^ 3 / 96 -
            (3 / 2) * a * (r2 - a) - a * (X - 1 / 4) * (u1 ^ 2 / 16) -
            (1 - (3 / 2) * a) * (-(a * u1 ^ 2 / 4)) * (X - r2 - 1 / 4 + a) := by ring
      rw [hlin]; linarith only [h1, h2, h3b, sq_nonneg r2]
    · linarith
    · have hneg : X - r2 - 1 / 4 + a < 0 := lt_of_not_ge hq3
      have h4 : -(1 / 8) * a ^ 2 ≤ (X - 1 / 4) * (a ^ 2 / 2) := by
        have : -(1 / 4 : ℝ) ≤ X - 1 / 4 := by linarith
        nlinarith only [this, sq_nonneg a]
      have h3b : (1 - (3 / 2) * a) * (-(a * u1 ^ 2 / 4)) * (X - r2 - 1 / 4 + a) ≤ (1 / 100) * r2 ^ 2 := by
        have h_le1 : 1 - (3 / 2) * a ≤ 1 := by linarith
        have h_small : -(X - r2 - 1 / 4 + a) ≤ 3 / 4 := by linarith
        have h_au : a * u1 ^ 2 / 4 ≤ (1 / 80) * r2 ^ 2 := by linarith
        have hrew : (1 - (3 / 2) * a) * (-(a * u1 ^ 2 / 4)) * (X - r2 - 1 / 4 + a) =
            (1 - (3 / 2) * a) * (a * u1 ^ 2 / 4) * (-(X - r2 - 1 / 4 + a)) := by ring
        rw [hrew]
        have hm1 : (1 - (3 / 2) * a) * (a * u1 ^ 2 / 4) ≤ (1 / 80) * r2 ^ 2 :=
          le_trans (mul_le_of_le_one_left (by positivity) h_le1) h_au
        have hm2 := mul_le_mul hm1 h_small (by linarith) (by positivity)
        have : 0 ≤ r2 ^ 2 := sq_nonneg r2
        linarith
      have hlin : (X - 1 / 4) * (1 - a / 2 + a ^ 2 / 2) -
          (r2 + a * (X - 1 / 4) - a - lam1 ^ 3 * r2 ^ 2 / 16 + lam1 ^ 5 * r2 ^ 3 / 96) -
          (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) * (X - r2 - 1 / 4 + a) =
          lam1 ^ 3 * r2 ^ 2 / 16 - lam1 ^ 5 * r2 ^ 3 / 96 -
            (3 / 2) * a * (r2 - a) + (X - 1 / 4) * (a ^ 2 / 2) -
            (1 - (3 / 2) * a) * (-(a * u1 ^ 2 / 4)) * (X - r2 - 1 / 4 + a) := by ring
      rw [hlin]; linarith only [h2, h4, h3b, ha2, sq_nonneg r2]
  have hu2_gap2 : u1 ^ 2 / 4 + (11 / 10) * r2 ≤ u2 ^ 2 / (4 * (1 + a)) := by
    rw [hu1_sq, hu2_sq, hlam2_eq, le_div_iff₀ (by linarith : 0 < 4 * (1 + a))]
    have hdiff : (lam1 + 1) ^ 2 * r2 - (lam1 ^ 2 * r2 / 4 + (11 / 10) * r2) * (4 * (1 + a)) =
        r2 * (2 * lam1 - 17 / 5 - a * (lam1 ^ 2 + 22 / 5)) := by ring
    have hpos : 0 ≤ 2 * lam1 - 17 / 5 - a * (lam1 ^ 2 + 22 / 5) := by
      nlinarith only [hlam1_lo, hlam1_sq_le, ha_pos, ha_le120]
    nlinarith only [hdiff, hpos, hr2_pos]
  have hinv_ge : 1 - a ≤ (Real.sqrt (1 + a))⁻¹ := by
    have h1 : Real.sqrt (1 + a) ≤ 1 + a := by
      have hsq : (Real.sqrt (1 + a)) ^ 2 ≤ (1 + a) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith only [ha_pos]
      nlinarith only [hsq, Real.sqrt_nonneg (1 + a), ha_pos]
    exact le_trans (one_sub_le_inv_one_add (le_of_lt ha_pos))
      (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) h1)
  have hR2_lb_gen : (1 / 4 : ℝ) * Real.exp (-X + (11 / 10) * r2) * (1 - a) *
        Real.exp (u1 ^ 2 / 4) ≤ R2 := by
    dsimp only [R2]
    have he3 : Real.exp ((11 / 10) * r2) * Real.exp (u1 ^ 2 / 4) ≤
        Real.exp (u2 ^ 2 / (4 * (1 + a))) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp (-X + (11 / 10) * r2) * Real.exp (u1 ^ 2 / 4) ≤
        Real.exp (-X) * Real.exp (u2 ^ 2 / (4 * (1 + a))) := by
      rw [Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left he3 (le_of_lt (Real.exp_pos _))
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
      hinv_ge (by linarith) (by positivity)
    linarith
  have hR1_lb_gen : (if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4)
        else 1) * (X - r2 - 1 / 4 + a) * Real.exp (u1 ^ 2 / 4) ≤ R1 := by
    dsimp only [R1]
    split_ifs with hpos
    · have hinv := one_sub_three_halves_le_inv_three_halves (le_of_lt ha_pos)
      have he_ge : Real.exp (u1 ^ 2 / 4) * (1 - a * u1 ^ 2 / 4) ≤
          Real.exp (u1 ^ 2 / (4 * (1 + a))) := by
        have hrew : Real.exp (u1 ^ 2 / (4 * (1 + a))) =
            Real.exp (u1 ^ 2 / 4) * Real.exp (-(a * u1 ^ 2 / (4 * (1 + a)))) := by
          rw [← Real.exp_add]; congr 1; field_simp [ne_of_gt (by linarith : 0 < 1 + a)]; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        have h2 : -(a * u1 ^ 2 / 4) ≤ -(a * u1 ^ 2 / (4 * (1 + a))) := by
          have : a * u1 ^ 2 / (4 * (1 + a)) ≤ a * u1 ^ 2 / 4 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          linarith
        exact le_trans (one_sub_le_exp_neg (a * u1 ^ 2 / 4)) (Real.exp_le_exp.mpr h2)
      have hu1_sq4 : u1 ^ 2 ≤ 4 := by nlinarith only [hu1_pos, hu1_le2]
      have hprod := mul_le_mul hinv he_ge
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (by nlinarith only [hu1_sq4, ha_pos, ha_le120]))
        (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hprod hpos
      linarith
    · push Not at hpos
      have h1 : ((1 + a) * Real.sqrt (1 + a))⁻¹ ≤ 1 := by
        have hinv := inv_one_add_three_halves_le (le_of_lt ha_pos) (by linarith)
        nlinarith only [hinv, ha_pos, ha_le120]
      have hprod : ((1 + a) * Real.sqrt (1 + a))⁻¹ * Real.exp (u1 ^ 2 / (4 * (1 + a))) ≤
          Real.exp (u1 ^ 2 / 4) := by
        have := mul_le_mul h1 he1_le (le_of_lt (Real.exp_pos _)) (by norm_num)
        linarith
      have hmul := mul_le_mul_of_nonpos_right hprod (le_of_lt hpos)
      linarith
  have hR1_plus_R2_ge : (0 : ℝ) ≤ R1 + R2 := by
    by_cases hpos : 0 ≤ X - r2 - 1 / 4 + a
    · have h1 : 0 ≤ R1 := by dsimp only [R1]; positivity
      have h2 : 0 ≤ R2 := by dsimp only [R2]; positivity
      linarith
    · rw [if_neg hpos] at hR1_lb_gen
      have he_lin : 1 - X + (11 / 10) * r2 ≤ Real.exp (-X + (11 / 10) * r2) := by
        linarith [Real.add_one_le_exp (-X + (11 / 10) * r2)]
      have hR2_l := le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_lin (by norm_num))
          (by linarith : 0 ≤ 1 - a)) (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))) hR2_lb_gen
      have hsum_nn : 0 ≤ (X - r2 - 1 / 4 + a) + (1 / 4) * (1 - X + (11 / 10) * r2) * (1 - a) := by
        nlinarith only [hX_lo, hX1, hr2_pos, hr2_le, ha_pos, ha_le]
      have hmul := mul_le_mul_of_nonneg_right hsum_nn (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
      linarith
  have hlam_poly : (35 / 1000 : ℝ) ≤
      lam1 ^ 3 / 16 * (7 / 9) - (1 / 4) * (45 / 41) * ((lam1 + 1) ^ 4 / 64 + 1 / 100) := by
    have hcub : (63 / 32 : ℝ) ^ 3 + 3 * (63 / 32) ^ 2 * (lam1 - 63 / 32) ≤ lam1 ^ 3 := by
      have hid : lam1 ^ 3 - ((63 / 32) ^ 3 + 3 * (63 / 32) ^ 2 * (lam1 - 63 / 32)) =
          (lam1 - 63 / 32) ^ 2 * (lam1 + 63 / 16) := by ring
      have : 0 ≤ (lam1 - 63 / 32) ^ 2 * (lam1 + 63 / 16) := by positivity
      linarith
    have h4 : (lam1 + 1) ^ 4 ≤ 81 - 108 * (2 - lam1) + 54 * (2 - lam1) ^ 2 := by
      have hid : (81 - 108 * (2 - lam1) + 54 * (2 - lam1) ^ 2) - (lam1 + 1) ^ 4 =
          (2 - lam1) ^ 3 * (10 + lam1) := by ring
      have : 0 ≤ (2 - lam1) ^ 3 * (10 + lam1) := by
        have : 0 ≤ 2 - lam1 := by linarith
        positivity
      linarith
    nlinarith only [hcub, h4, hlam1_lo, hlam1_le2, sq_nonneg (2 - lam1)]
  have hexp5_drop : Real.exp (-(5 * r2 ^ 2)) * (R1 + R2) ≤
      (1 - (15 / 8) * r2 ^ 2) * (R1 + R2) :=
    mul_le_mul_of_nonneg_right
      (exp_neg_five_le (sq_nonneg r2) (by nlinarith only [hr2_pos, hr2_le])) hR1_plus_R2_ge
  by_cases hp2 : p = 2
  · have hr2_eq : r2 = 1 / 2 := by rw [hr2_def, hp2]; norm_num
    have hexp5_p2 : Real.exp (-(5 * r2 ^ 2)) ≤ 1 / 3 := by
      rw [hr2_eq, show -(5 * (1 / 2 : ℝ) ^ 2) = -(5 / 4) by ring, Real.exp_neg,
          inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h1 : (3 : ℝ) ≤ Real.exp (5 / 4) := by
        rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by ring, Real.exp_add]
        have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he4 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        nlinarith only [he1, he4]
      linarith
    have hexp_ratio_p2 : Real.exp (-X) * Real.exp (u2 ^ 2 / 4) ≤
        (15 / 13 : ℝ) * Real.exp (u1 ^ 2 / 4) := by
      rw [hexp_u2_u1]
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
      have harg : -X + (u2 ^ 2 / 4 - u1 ^ 2 / 4) ≤ 2 / 15 := by rw [hr2_eq] at hu_diff hX_lo; linarith
      have h2 : Real.exp (2 / 15 : ℝ) ≤ (1 - 2 / 15 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
      norm_num at h2; linarith [Real.exp_le_exp.mpr harg]
    have hT2_p2 : -(35 / 100 : ℝ) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) ≤
        (1 / 4 : ℝ) * Real.exp (-X) *
          ((1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64)) - R2 := by
      have hu2_lo : (30 / 100 : ℝ) ≤ u2 ^ 4 / 64 := by
        rw [hu2_4, hr2_eq]
        have h4 : (95 / 32 : ℝ) ^ 4 ≤ lam2 ^ 4 := pow_le_pow_left₀ (by norm_num) hlam2_lo 4
        norm_num at h4 ⊢; linarith
      have hcoef : (lam2 ^ 4 / 64 + 1 / 100) * r2 ^ 2 - (u2 ^ 4 / 64) ^ 2 / 5 ≤
          (121 / 100) * r2 ^ 2 := by
        have h4 : lam2 ^ 4 ≤ 81 := by
          have := pow_le_pow_left₀ (by linarith) hlam2_le3 4; norm_num at this; exact this
        rw [hr2_eq]; nlinarith only [h4, hu2_lo]
      have hnn : 0 ≤ (lam2 ^ 4 / 64 + 1 / 100) * r2 ^ 2 - (u2 ^ 4 / 64) ^ 2 / 5 := by
        have h4_lo : (95 / 32 : ℝ) ^ 4 ≤ lam2 ^ 4 := pow_le_pow_left₀ (by norm_num) hlam2_lo 4
        have hsq_ub : (u2 ^ 4 / 64) ^ 2 ≤ (81 / 64 * r2 ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hu2_4_le 2
        rw [hr2_eq] at hsq_ub ⊢; norm_num at h4_lo hsq_ub ⊢; linarith
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp_ratio_p2 (by norm_num : (0 : ℝ) ≤ 1 / 4))
        hcoef hnn (by positivity)
      have h2 : (1 / 4 : ℝ) * ((15 / 13 : ℝ) * Real.exp (u1 ^ 2 / 4)) * ((121 / 100) * r2 ^ 2) ≤
          (35 / 100 : ℝ) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by
        have hrew : (1 / 4 : ℝ) * ((15 / 13 : ℝ) * Real.exp (u1 ^ 2 / 4)) * ((121 / 100) * r2 ^ 2) =
            (1815 / 5200 : ℝ) * (r2 ^ 2 * Real.exp (u1 ^ 2 / 4)) := by ring
        rw [hrew]; have : 0 ≤ r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by positivity
        nlinarith only [this]
      linarith only [hT2_diff, h1, h2,
        show (1 / 4 : ℝ) * (Real.exp (-X) * Real.exp (u2 ^ 2 / 4)) *
            ((lam2 ^ 4 / 64 + 1 / 100) * r2 ^ 2 - (u2 ^ 4 / 64) ^ 2 / 5) =
          (1 / 4) * Real.exp (-X) * Real.exp (u2 ^ 2 / 4) *
            ((lam2 ^ 4 / 64 + 1 / 100) * r2 ^ 2 - (u2 ^ 4 / 64) ^ 2 / 5) by ring]
    have hgain_p2 : (285 / 1000 : ℝ) * r2 ^ 2 ≤
        lam1 ^ 3 * r2 ^ 2 / 16 - lam1 ^ 5 * r2 ^ 3 / 96 - (32 / 1000) * r2 ^ 2 := by
      have h1 : lam1 ^ 3 * r2 ^ 2 / 16 - lam1 ^ 5 * r2 ^ 3 / 96 =
          lam1 ^ 3 * r2 ^ 2 / 16 * (1 - lam1 ^ 2 * r2 / 6) := by ring
      rw [h1]
      have h2 : 2 / 3 ≤ 1 - lam1 ^ 2 * r2 / 6 := by nlinarith only [hlam1_sq_le, hr2_le, hr2_pos]
      have h3 : (476 / 1000 : ℝ) ≤ lam1 ^ 3 / 16 := by
        linarith [hlam1_cub, show (476 / 1000 : ℝ) ≤ (63 / 32 : ℝ) ^ 3 / 16 by norm_num]
      have h4 := mul_le_mul h3 h2 (by norm_num) (by linarith)
      nlinarith only [h4, sq_nonneg r2]
    have hu1_sq_p2 : u1 ^ 2 ≤ 2 := by rw [hu1_sq, hr2_eq]; nlinarith only [hlam1_sq_le]
    have hau1_s : a * (1 / 2 + u1 ^ 2 / 16) ≤ 1 / 100 := by
      nlinarith only [ha_pos, ha_le120, hu1_sq_p2]
    -- 64 - 12 λ³ + λ⁵ = (2 - λ)(32 + 16λ + 8λ² - 2λ³ - λ⁴) ≥ 0 for 0 ≤ λ ≤ 2
    have hLam : lam1 ^ 3 * (1 / 2 : ℝ) ^ 2 / 16 - lam1 ^ 5 * (1 / 2 : ℝ) ^ 3 / 96 ≤ 1 / 12 := by
      have hl0 : (0 : ℝ) ≤ lam1 := by linarith only [hlam1_lo]
      have hl2 : (0 : ℝ) ≤ 2 - lam1 := by linarith only [hlam1_le2]
      have hq2 : 0 ≤ 32 + 16 * lam1 + 8 * lam1 ^ 2 - 2 * lam1 ^ 3 - lam1 ^ 4 := by
        nlinarith only [hl0, mul_nonneg (mul_nonneg hl0 hl0) hl2,
          mul_nonneg (mul_nonneg (mul_nonneg hl0 hl0) hl0) hl2]
      nlinarith only [mul_nonneg hl2 hq2]
    by_cases hB0 : 0 ≤ B1
    · have hX_ge : 62 / 100 ≤ X := by
        dsimp only [B1, c1_q] at hB0; rw [hrc1, hr2_eq] at hB0
        have h1 : lam1 ^ 3 * (1 / 2 : ℝ) ^ 2 / 16 ≤ 1 / 8 := by
          have : lam1 ^ 3 ≤ 8 := by nlinarith only [hlam1_lo, hlam1_le2, hlam1_sq_le]
          linarith
        have h2 : 0 ≤ lam1 ^ 5 * (1 / 2 : ℝ) ^ 3 / 96 := by positivity
        split_ifs at hB0 with hq
        · have : (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) ≤ X - 1 / 4 :=
            mul_le_of_le_one_right (by linarith) (by nlinarith only [ha_pos, sq_nonneg u1])
          nlinarith only [hB0, this, hLam, ha_pos, ha_le120, hX1, hq, mul_nonneg ha_pos.le (by linarith : (0 : ℝ) ≤ X - 1 / 4)]
        · nlinarith only [hB0, hq, h1, h2, ha_pos, ha_le120, hX1]
      have hB1_le : B1 ≤ 1 / 2 := by
        dsimp only [B1, c1_q]; rw [hrc1, hr2_eq]
        have h1 : lam1 ^ 3 * (1 / 2 : ℝ) ^ 2 / 16 ≤ 1 / 8 := by
          have : lam1 ^ 3 ≤ 8 := by nlinarith only [hlam1_lo, hlam1_le2, hlam1_sq_le]
          linarith
        have h2 : 0 ≤ lam1 ^ 5 * (1 / 2 : ℝ) ^ 3 / 96 := by positivity
        split_ifs with hq
        · have : (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) ≤ X - 1 / 4 :=
            mul_le_of_le_one_right (by linarith) (by nlinarith only [ha_pos, sq_nonneg u1])
          nlinarith only [this, h1, h2, ha_pos, ha_le120, hX1, hX_ge]
        · linarith only [hq, hX_ge]
      have hB1_I0 : B1 * Real.exp (u1 ^ 2 / 4) - (1 / 8) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) ≤
          B1 * besselI0 u1 := by
        have h1 := mul_le_mul_of_nonneg_left hI0_1_lb hB0
        have he_fac : Real.exp (u1 ^ 2 / 4 - u1 ^ 4 / 64) =
            Real.exp (u1 ^ 2 / 4) * Real.exp (-(u1 ^ 4 / 64)) := by
          rw [← Real.exp_add]; ring_nf
        rw [he_fac] at h1
        have he_ge : 1 - (1 / 4) * r2 ^ 2 ≤ Real.exp (-(u1 ^ 4 / 64)) :=
          le_trans (one_sub_le_exp_neg ((1 / 4) * r2 ^ 2)) (Real.exp_le_exp.mpr (by linarith only [hu1_4_le]))
        have h2 := mul_le_mul_of_nonneg_left he_ge hB0
        have h3 : B1 - (1 / 8) * r2 ^ 2 ≤ B1 * (1 - (1 / 4) * r2 ^ 2) := by
          nlinarith only [hB1_le, sq_nonneg r2]
        have h4 := mul_le_mul_of_nonneg_right (le_trans h3 h2) (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
        linarith only [h1, h4, show (B1 - (1 / 8) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) =
            B1 * Real.exp (u1 ^ 2 / 4) - (1 / 8) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) by ring,
          show B1 * Real.exp (-(u1 ^ 4 / 64)) * Real.exp (u1 ^ 2 / 4) =
            B1 * (Real.exp (u1 ^ 2 / 4) * Real.exp (-(u1 ^ 4 / 64))) by ring]
      have hR_ge : (9 / 100 : ℝ) * Real.exp (u1 ^ 2 / 4) ≤ R1 + R2 := by
        have he_lin : 1 - X + (11 / 10) * r2 ≤ Real.exp (-X + (11 / 10) * r2) := by
          linarith only [Real.add_one_le_exp (-X + (11 / 10) * r2)]
        have hR2_l := le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_lin (by norm_num))
            (by linarith only [ha_le120] : 0 ≤ 1 - a)) (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))) hR2_lb_gen
        have hcoef_ge : (9 / 100 : ℝ) ≤
            (if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
              (X - r2 - 1 / 4 + a) + (1 / 4) * (1 - X + (11 / 10) * r2) * (1 - a) := by
          split_ifs with hp1
          · have h_au : a * u1 ^ 2 / 4 ≤ a := by nlinarith only [hu1_sq_p2, ha_pos]
            have : (9 / 10 : ℝ) ≤ (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) := by
              nlinarith only [h_au, ha_pos, ha_le120]
            rw [hr2_eq] at hp1 ⊢; nlinarith only [this, hp1, hX_ge, hX1, ha_pos, ha_le120]
          · rw [hr2_eq]; nlinarith only [hX_ge, hX1, ha_pos, ha_le120]
        have hmul := mul_le_mul_of_nonneg_right hcoef_ge (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
        linarith only [hmul, hR1_lb_gen, hR2_l,
          show ((if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
              (X - r2 - 1 / 4 + a) + (1 / 4) * (1 - X + (11 / 10) * r2) * (1 - a)) *
              Real.exp (u1 ^ 2 / 4) =
            (if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
              (X - r2 - 1 / 4 + a) * Real.exp (u1 ^ 2 / 4) +
            (1 / 4) * (1 - X + (11 / 10) * r2) * (1 - a) * Real.exp (u1 ^ 2 / 4) by ring]
      have hdrop : Real.exp (-(5 * r2 ^ 2)) * (R1 + R2) ≤
          (R1 + R2) - (24 / 100) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by
        have h1 := mul_le_mul_of_nonneg_right hexp5_p2 hR1_plus_R2_ge
        have h2 : (24 / 100 : ℝ) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) ≤ (2 / 3) * (R1 + R2) := by
          rw [hr2_eq]; linarith only [hR_ge]
        linarith only [h1, h2]
      have hT1_d := mul_le_mul_of_nonneg_right (le_trans hgain_p2 hB1_minus_R1c)
        (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
      have hcomm : (B1 - R1c) * Real.exp (u1 ^ 2 / 4) =
          B1 * Real.exp (u1 ^ 2 / 4) - Real.exp (u1 ^ 2 / 4) * R1c := by ring
      have h18_lt : (35 / 100 : ℝ) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) ≤
          (285 / 1000) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) +
            (24 / 100) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) -
            (1 / 8) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by
        have : 0 ≤ r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by positivity
        nlinarith only [this]
      linarith only [hB1_I0, hT1_d, hcomm, hR1_le, hT2_p2, hdrop, h18_lt]
    · push Not at hB0
      have hT1_d := mul_le_mul_of_nonneg_right (le_trans hgain_p2 hB1_minus_R1c)
        (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
      have hcomm : (B1 - R1c) * Real.exp (u1 ^ 2 / 4) =
          B1 * Real.exp (u1 ^ 2 / 4) - Real.exp (u1 ^ 2 / 4) * R1c := by ring
      have hu2_gap3 : u1 ^ 2 / 4 + (12 / 10) * r2 ≤ u2 ^ 2 / (4 * (1 + a)) := by
        rw [hu1_sq, hu2_sq, hlam2_eq, le_div_iff₀ (by linarith : 0 < 4 * (1 + a))]
        have hdiff : (lam1 + 1) ^ 2 * r2 - (lam1 ^ 2 * r2 / 4 + (12 / 10) * r2) * (4 * (1 + a)) =
            r2 * (2 * lam1 - 19 / 5 - a * (lam1 ^ 2 + 24 / 5)) := by ring
        have hpos : 0 ≤ 2 * lam1 - 19 / 5 - a * (lam1 ^ 2 + 24 / 5) := by
          nlinarith only [hlam1_lo, hlam1_sq_le, ha_pos, ha_le120]
        nlinarith only [hdiff, hpos, hr2_pos]
      have hR2_l3 : (1 / 4 : ℝ) * (1 - X + (12 / 10) * r2) * (1 - a) *
            Real.exp (u1 ^ 2 / 4) ≤ R2 := by
        dsimp only [R2]
        have he3 : Real.exp ((12 / 10) * r2) * Real.exp (u1 ^ 2 / 4) ≤
            Real.exp (u2 ^ 2 / (4 * (1 + a))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hcomb : 1 - X + (12 / 10) * r2 ≤ Real.exp (-X) * Real.exp ((12 / 10) * r2) := by
          rw [← Real.exp_add]; linarith [Real.add_one_le_exp (-X + (12 / 10) * r2)]
        have h1 : (1 - X + (12 / 10) * r2) * Real.exp (u1 ^ 2 / 4) ≤
            Real.exp (-X) * Real.exp (u2 ^ 2 / (4 * (1 + a))) := by
          calc (1 - X + (12 / 10) * r2) * Real.exp (u1 ^ 2 / 4)
              ≤ (Real.exp (-X) * Real.exp ((12 / 10) * r2)) * Real.exp (u1 ^ 2 / 4) :=
                mul_le_mul_of_nonneg_right hcomb (le_of_lt (Real.exp_pos _))
            _ = Real.exp (-X) * (Real.exp ((12 / 10) * r2) * Real.exp (u1 ^ 2 / 4)) := by ring
            _ ≤ Real.exp (-X) * Real.exp (u2 ^ 2 / (4 * (1 + a))) :=
                mul_le_mul_of_nonneg_left he3 (le_of_lt (Real.exp_pos _))
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
          hinv_ge (by linarith only [ha_le120]) (by positivity)
        linarith only [h2, show (1 / 4 : ℝ) * ((1 - X + (12 / 10) * r2) * Real.exp (u1 ^ 2 / 4)) * (1 - a) =
            (1 / 4) * (1 - X + (12 / 10) * r2) * (1 - a) * Real.exp (u1 ^ 2 / 4) by ring,
          show (1 / 4 : ℝ) * (Real.exp (-X) * Real.exp (u2 ^ 2 / (4 * (1 + a)))) * (Real.sqrt (1 + a))⁻¹ =
            (1 / 4) * (Real.sqrt (1 + a))⁻¹ * Real.exp (-X) * Real.exp (u2 ^ 2 / (4 * (1 + a))) by ring]
      by_cases hB_small : B1 ≤ -(12 / 100)
      · -- B1 ≤ -0.12 ⇒ besselI0_le_exp_sextic gives +|B1| * (1/6) * r2^2 ≥ +20/1000 * r2^2 bonus!
        have hI0_ub := besselI0_le_exp_sextic (le_of_lt hu1_pos) hu1_le2
        have hu1_4_lo : (23 / 100 : ℝ) * r2 ^ 2 ≤ u1 ^ 4 / 64 := by
          rw [hu1_4]
          have h4 : (63 / 32 : ℝ) ^ 4 ≤ lam1 ^ 4 := pow_le_pow_left₀ (by norm_num) hlam1_lo 4
          have : (23 / 100 : ℝ) ≤ (63 / 32 : ℝ) ^ 4 / 64 := by norm_num
          nlinarith only [h4, this, sq_nonneg r2]
        have hu1_6_le : u1 ^ 6 / 576 ≤ (2 / 9) * (u1 ^ 4 / 64) := by
          have : u1 ^ 6 = u1 ^ 4 * u1 ^ 2 := by ring
          rw [this]; nlinarith only [hu1_sq_p2, sq_nonneg (u1 ^ 2)]
        have he_sextic : Real.exp (u1 ^ 2 / 4 - u1 ^ 4 / 64 + u1 ^ 6 / 576) ≤
            (1 - (17 / 100) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) := by
          have hrew : Real.exp (u1 ^ 2 / 4 - u1 ^ 4 / 64 + u1 ^ 6 / 576) =
              Real.exp (-(u1 ^ 4 / 64 - u1 ^ 6 / 576)) * Real.exp (u1 ^ 2 / 4) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          have harg : (175 / 1000 : ℝ) * r2 ^ 2 ≤ u1 ^ 4 / 64 - u1 ^ 6 / 576 := by
            nlinarith only [hu1_4_lo, hu1_6_le]
          have h1 : Real.exp (-(u1 ^ 4 / 64 - u1 ^ 6 / 576)) ≤
              Real.exp (-((175 / 1000 : ℝ) * r2 ^ 2)) := Real.exp_le_exp.mpr (by linarith)
          have h2 := exp_neg_le_quad (by positivity : 0 ≤ (175 / 1000 : ℝ) * r2 ^ 2)
          rw [hr2_eq] at h1 h2 ⊢; nlinarith only [h1, h2]
        have hB1_I0 : B1 * Real.exp (u1 ^ 2 / 4) + (20 / 1000) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) ≤
            B1 * besselI0 u1 := by
          have h1 := mul_le_mul_of_nonpos_left (le_trans hI0_ub he_sextic) (le_of_lt hB0)
          have h2 : (20 / 1000 : ℝ) * r2 ^ 2 ≤ (-B1) * ((17 / 100) * r2 ^ 2) := by
            nlinarith only [hB_small, sq_nonneg r2]
          have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
          linarith only [h1, h3, show B1 * ((1 - (17 / 100) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4)) =
              B1 * Real.exp (u1 ^ 2 / 4) + (-B1) * ((17 / 100) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) by ring]
        have hR_ge : (17 / 1000 : ℝ) * Real.exp (u1 ^ 2 / 4) ≤ R1 + R2 := by
          have hcoef_ge : (17 / 1000 : ℝ) ≤
              (if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
                (X - r2 - 1 / 4 + a) + (1 / 4) * (1 - X + (12 / 10) * r2) * (1 - a) := by
            split_ifs with hp1
            · have h_au : a * u1 ^ 2 / 4 ≤ a := by nlinarith only [hu1_sq_p2, ha_pos]
              have : (9 / 10 : ℝ) ≤ (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) := by
                nlinarith only [h_au, ha_pos, ha_le120]
              rw [hr2_eq] at hp1 hX_lo ⊢; nlinarith only [this, hp1, hX_lo, hX1, ha_pos, ha_le120]
            · rw [hr2_eq] at hX_lo ⊢; nlinarith only [hX_lo, hX1, ha_pos, ha_le, hr2_eq]
          have hmul := mul_le_mul_of_nonneg_right hcoef_ge (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
          linarith only [hmul, hR1_lb_gen, hR2_l3,
            show ((if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
                (X - r2 - 1 / 4 + a) + (1 / 4) * (1 - X + (12 / 10) * r2) * (1 - a)) *
                Real.exp (u1 ^ 2 / 4) =
              (if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
                (X - r2 - 1 / 4 + a) * Real.exp (u1 ^ 2 / 4) +
              (1 / 4) * (1 - X + (12 / 10) * r2) * (1 - a) * Real.exp (u1 ^ 2 / 4) by ring]
        have hdrop : Real.exp (-(5 * r2 ^ 2)) * (R1 + R2) ≤
            (R1 + R2) - (45 / 1000) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by
          have h1 := mul_le_mul_of_nonneg_right hexp5_p2 hR1_plus_R2_ge
          have h2 : (45 / 1000 : ℝ) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) ≤ (2 / 3) * (R1 + R2) := by
            rw [hr2_eq]; linarith only [hR_ge, Real.exp_pos (u1 ^ 2 / 4)]
          linarith only [h1, h2]
        have hsum_pos : (35 / 100 : ℝ) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) ≤
            (285 / 1000) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) +
              (20 / 1000) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) +
              (45 / 1000) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by
          have : 0 ≤ r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by positivity
          nlinarith only [this]
        linarith only [hB1_I0, hT1_d, hcomm, hR1_le, hT2_p2, hdrop, hsum_pos]
      · -- -0.12 < B1 < 0 ⇒ X ≥ 54/100 ⇒ R1 + R2 ≥ 0.05 * exp(u1^2/4) ⇒ drop ≥ 0.13*r2^2!
        push Not at hB_small
        have hX_ge : 54 / 100 ≤ X := by
          dsimp only [B1, c1_q] at hB_small; rw [hrc1, hr2_eq] at hB_small
          have h1 : lam1 ^ 3 * (1 / 2 : ℝ) ^ 2 / 16 ≤ 1 / 8 := by
            have : lam1 ^ 3 ≤ 8 := by nlinarith only [hlam1_lo, hlam1_le2, hlam1_sq_le]
            linarith
          have h2 : 0 ≤ lam1 ^ 5 * (1 / 2 : ℝ) ^ 3 / 96 := by positivity
          split_ifs at hB_small with hq
          · have : (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) ≤ X - 1 / 4 :=
              mul_le_of_le_one_right (by linarith) (by nlinarith only [ha_pos, sq_nonneg u1])
            nlinarith only [hB_small, this, hLam, ha_pos, ha_le120, hX1, hq, mul_nonneg ha_pos.le (by linarith : (0 : ℝ) ≤ X - 1 / 4),
              (by linarith only [ha_le120] : (0 : ℝ) < 1 - a)]
          · nlinarith only [hB_small, hq, h1, h2, ha_pos, ha_le120, hX1]
        have hB1_I0 : B1 * Real.exp (u1 ^ 2 / 4) ≤ B1 * besselI0 u1 :=
          mul_le_mul_of_nonpos_left (besselI0_le_exp_sq (le_of_lt hu1_pos)) (le_of_lt hB0)
        have hR_ge : (5 / 100 : ℝ) * Real.exp (u1 ^ 2 / 4) ≤ R1 + R2 := by
          have hcoef_ge : (5 / 100 : ℝ) ≤
              (if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
                (X - r2 - 1 / 4 + a) + (1 / 4) * (1 - X + (12 / 10) * r2) * (1 - a) := by
            split_ifs with hp1
            · have h_au : a * u1 ^ 2 / 4 ≤ a := by nlinarith only [hu1_sq_p2, ha_pos]
              have : (9 / 10 : ℝ) ≤ (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) := by
                nlinarith only [h_au, ha_pos, ha_le120]
              rw [hr2_eq] at hp1 ⊢; nlinarith only [this, hp1, hX_ge, hX1, ha_pos, ha_le120]
            · rw [hr2_eq]; nlinarith only [hX_ge, hX1, ha_pos, ha_le120]
          have hmul := mul_le_mul_of_nonneg_right hcoef_ge (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
          linarith only [hmul, hR1_lb_gen, hR2_l3,
            show ((if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
                (X - r2 - 1 / 4 + a) + (1 / 4) * (1 - X + (12 / 10) * r2) * (1 - a)) *
                Real.exp (u1 ^ 2 / 4) =
              (if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
                (X - r2 - 1 / 4 + a) * Real.exp (u1 ^ 2 / 4) +
              (1 / 4) * (1 - X + (12 / 10) * r2) * (1 - a) * Real.exp (u1 ^ 2 / 4) by ring]
        have hdrop : Real.exp (-(5 * r2 ^ 2)) * (R1 + R2) ≤
            (R1 + R2) - (13 / 100) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by
          have h1 := mul_le_mul_of_nonneg_right hexp5_p2 hR1_plus_R2_ge
          have h2 : (13 / 100 : ℝ) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) ≤ (2 / 3) * (R1 + R2) := by
            rw [hr2_eq]; linarith only [hR_ge, Real.exp_pos (u1 ^ 2 / 4)]
          linarith only [h1, h2]
        have hsum_pos : (35 / 100 : ℝ) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) ≤
            (285 / 1000) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) +
              (13 / 100) * r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by
          have : 0 ≤ r2 ^ 2 * Real.exp (u1 ^ 2 / 4) := by positivity
          nlinarith only [this]
        linarith only [hB1_I0, hT1_d, hcomm, hR1_le, hT2_p2, hdrop, hsum_pos]
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have hr2_le3 : r2 ≤ 1 / 3 := by
      rw [hr2_def, div_le_div_iff₀ hp_pos (by norm_num)]; linarith
    have hT1_gain : lam1 ^ 3 * r2 ^ 2 / 16 * (7 / 9) - (32 / 1000) * r2 ^ 2 ≤ B1 - R1c := by
      have h1 : lam1 ^ 3 * r2 ^ 2 / 16 - lam1 ^ 5 * r2 ^ 3 / 96 =
          lam1 ^ 3 * r2 ^ 2 / 16 * (1 - lam1 ^ 2 * r2 / 6) := by ring
      have h2 : 7 / 9 ≤ 1 - lam1 ^ 2 * r2 / 6 := by nlinarith only [hlam1_sq_le, hr2_le3, hr2_pos]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ lam1 ^ 3 * r2 ^ 2 / 16)
      linarith
    have hnet : 0 ≤ (lam1 ^ 3 * r2 ^ 2 / 16 * (7 / 9) - (32 / 1000) * r2 ^ 2) -
        (1 / 4) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) := by
      have hid : (lam1 ^ 3 * r2 ^ 2 / 16 * (7 / 9) - (32 / 1000) * r2 ^ 2) -
          (1 / 4) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) =
          (lam1 ^ 3 / 16 * (7 / 9) - (1 / 4) * (45 / 41) * ((lam1 + 1) ^ 4 / 64 + 1 / 100) -
            32 / 1000) * r2 ^ 2 := by ring
      rw [hid]; nlinarith only [hlam_poly, sq_nonneg r2]
    have hnet_e := mul_le_mul_of_nonneg_right hnet (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
    have hT1_d := mul_le_mul_of_nonneg_right hT1_gain (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
    have hcomm : (B1 - R1c) * Real.exp (u1 ^ 2 / 4) =
        B1 * Real.exp (u1 ^ 2 / 4) - Real.exp (u1 ^ 2 / 4) * R1c := by ring
    by_cases hB0 : 0 ≤ B1
    · have hB1_I0 : (B1 - B1 * ((1 / 4) * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4) ≤ B1 * besselI0 u1 := by
        have h1 := mul_le_mul_of_nonneg_left hI0_1_lb hB0
        have he_fac : Real.exp (u1 ^ 2 / 4 - u1 ^ 4 / 64) =
            Real.exp (u1 ^ 2 / 4) * Real.exp (-(u1 ^ 4 / 64)) := by
          rw [← Real.exp_add]; ring_nf
        rw [he_fac] at h1
        have he_ge : 1 - (1 / 4) * r2 ^ 2 ≤ Real.exp (-(u1 ^ 4 / 64)) :=
          le_trans (one_sub_le_exp_neg ((1 / 4) * r2 ^ 2)) (Real.exp_le_exp.mpr (by linarith only [hu1_4_le]))
        have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_ge hB0)
          (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
        linarith only [h1, h4, show B1 * (1 - (1 / 4) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) =
            (B1 - B1 * ((1 / 4) * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4) by ring,
          show B1 * Real.exp (-(u1 ^ 4 / 64)) * Real.exp (u1 ^ 2 / 4) =
            B1 * (Real.exp (u1 ^ 2 / 4) * Real.exp (-(u1 ^ 4 / 64))) by ring]
      have hB1_le_X : B1 ≤ X - 1 / 4 := by
        dsimp only [B1, c1_q]; rw [hrc1]
        have h1 : lam1 ^ 3 * r2 ^ 2 / 16 ≤ r2 / 6 := by
          have : lam1 ^ 3 ≤ 8 := by nlinarith only [hlam1_lo, hlam1_le2, hlam1_sq_le]
          nlinarith only [this, hr2_pos, hr2_le3]
        have h2 : 0 ≤ lam1 ^ 5 * r2 ^ 3 / 96 := by positivity
        split_ifs with hq
        · have : (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) ≤ X - 1 / 4 :=
            mul_le_of_le_one_right (by linarith) (by nlinarith only [ha_pos, sq_nonneg u1])
          nlinarith only [this, h1, h2, ha_pos, ha_le, hr2_pos, hr2_le3, hX1]
        · have : (X - 1 / 4) * (1 - a / 2 + a ^ 2 / 2) ≤ (X - 1 / 4) * (1 - a / 2) := by
            have : 0 ≤ a ^ 2 / 2 := by positivity
            nlinarith only [hq, this]
          nlinarith only [this, hq, h1, h2, hX_lo, ha_pos, ha_le, hr2_pos, hr2_le3, hX1]
      have hX_sub_r2 : 1 / 6 ≤ X - r2 := by
        dsimp only [B1, c1_q] at hB0; rw [hrc1] at hB0
        have h1 : lam1 ^ 3 * r2 ^ 2 / 16 ≤ 1 / 18 := by
          have : lam1 ^ 3 ≤ 8 := by nlinarith only [hlam1_lo, hlam1_le2, hlam1_sq_le]
          nlinarith only [this, hr2_pos, hr2_le3]
        have h2 : 0 ≤ lam1 ^ 5 * r2 ^ 3 / 96 := by positivity
        split_ifs at hB0 with hq
        · have : (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) ≤ X - 1 / 4 :=
            mul_le_of_le_one_right (by linarith) (by nlinarith only [ha_pos, sq_nonneg u1])
          nlinarith only [hB0, this, h1, h2, ha_pos, ha_le120, hr2_le3, hX1]
        · have : (X - 1 / 4) * (1 - a / 2 + a ^ 2 / 2) ≤ (X - 1 / 4) * (1 - a / 2) := by
            have : 0 ≤ a ^ 2 / 2 := by positivity
            nlinarith only [hq, this]
          nlinarith only [hB0, this, hq, h1, h2, hX_lo, ha_pos, ha_le, hr2_pos, hr2_le3, hX1]
      have hR_ge3 : (1 / 2 : ℝ) * (X - r2) * Real.exp (u1 ^ 2 / 4) ≤ R1 + R2 := by
        have he_lin : 1 - X + (11 / 10) * r2 ≤ Real.exp (-X + (11 / 10) * r2) := by
          linarith [Real.add_one_le_exp (-X + (11 / 10) * r2)]
        have hR2_l := le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_lin (by norm_num))
            (by linarith : 0 ≤ 1 - a)) (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))) hR2_lb_gen
        have hcoef_ge : (1 / 2 : ℝ) * (X - r2) ≤
            (if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
              (X - r2 - 1 / 4 + a) + (1 / 4) * (1 - X + (11 / 10) * r2) * (1 - a) := by
          split_ifs with hp1
          · have hu1_4' : u1 ^ 2 ≤ 4 := by nlinarith only [hu1_pos, hu1_le2]
            have h_au : a * u1 ^ 2 / 4 ≤ a := by nlinarith only [hu1_4', ha_pos]
            have h1 : (9 / 10 : ℝ) ≤ (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) := by
              nlinarith only [h_au, ha_pos, ha_le120]
            nlinarith only [h1, hp1, hX_sub_r2, hX1, hr2_pos, hr2_le3, ha_pos, ha_le120]
          · nlinarith only [hX_sub_r2, hX1, hr2_pos, hr2_le3, ha_pos, ha_le120]
        have hmul := mul_le_mul_of_nonneg_right hcoef_ge (le_of_lt (Real.exp_pos (u1 ^ 2 / 4)))
        linarith only [hmul, hR1_lb_gen, hR2_l,
          show ((if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
              (X - r2 - 1 / 4 + a) + (1 / 4) * (1 - X + (11 / 10) * r2) * (1 - a)) *
              Real.exp (u1 ^ 2 / 4) =
            (if 0 ≤ X - r2 - 1 / 4 + a then (1 - (3 / 2) * a) * (1 - a * u1 ^ 2 / 4) else 1) *
              (X - r2 - 1 / 4 + a) * Real.exp (u1 ^ 2 / 4) +
            (1 / 4) * (1 - X + (11 / 10) * r2) * (1 - a) * Real.exp (u1 ^ 2 / 4) by ring]
      have hdrop_beats_B1 : B1 * ((1 / 4) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) ≤
          (15 / 8) * r2 ^ 2 * (R1 + R2) := by
        have h1 : B1 * (1 / 4) ≤ (15 / 16) * (X - r2) := by
          linarith only [hB1_le_X, hX_sub_r2, hr2_le3]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r2 ^ 2 * Real.exp (u1 ^ 2 / 4))
        have h3 := mul_le_mul_of_nonneg_left hR_ge3 (by positivity : 0 ≤ (15 / 8 : ℝ) * r2 ^ 2)
        linarith only [h2, h3,
          show B1 * (1 / 4) * (r2 ^ 2 * Real.exp (u1 ^ 2 / 4)) =
            B1 * ((1 / 4) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) by ring,
          show (15 / 16 : ℝ) * (X - r2) * (r2 ^ 2 * Real.exp (u1 ^ 2 / 4)) =
            (15 / 8) * r2 ^ 2 * ((1 / 2) * (X - r2) * Real.exp (u1 ^ 2 / 4)) by ring]
      have hexp_ratio_3b : Real.exp (-X) * Real.exp (u2 ^ 2 / 4) ≤
          (45 / 41 : ℝ) * Real.exp (u1 ^ 2 / 4) := by
        rw [hexp_u2_u1]
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
        have h1 : Real.exp (-X + (u2 ^ 2 / 4 - u1 ^ 2 / 4)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [hu_diff, hX_sub_r2, hr2_le3])
        linarith only [h1]
      have hT2_3b : -(1 / 4 : ℝ) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) *
            Real.exp (u1 ^ 2 / 4) ≤
          (1 / 4 : ℝ) * Real.exp (-X) *
            ((1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64)) - R2 := by
        rw [hlam2_eq] at hT2_diff
        have h1 : (1 / 4 : ℝ) * Real.exp (-X) * Real.exp (u2 ^ 2 / 4) *
              (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2 - (u2 ^ 4 / 64) ^ 2 / 5) ≤
            (1 / 4 : ℝ) * Real.exp (-X) * Real.exp (u2 ^ 2 / 4) *
              (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 0 ≤ (u2 ^ 4 / 64) ^ 2 / 5 := by positivity
          linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_ratio_3b (by norm_num : (0 : ℝ) ≤ 1 / 4))
          (by positivity : 0 ≤ ((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2)
        linarith only [hT2_diff, h1, h2,
          show (1 / 4 : ℝ) * (Real.exp (-X) * Real.exp (u2 ^ 2 / 4)) *
              (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) =
            (1 / 4) * Real.exp (-X) * Real.exp (u2 ^ 2 / 4) *
              (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) by ring,
          show (1 / 4 : ℝ) * ((45 / 41) * Real.exp (u1 ^ 2 / 4)) *
              (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) =
            (1 / 4) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) *
              Real.exp (u1 ^ 2 / 4) by ring]
      have hdrop_3b : Real.exp (-(5 * r2 ^ 2)) * (R1 + R2) ≤
          (R1 + R2) - (15 / 8) * r2 ^ 2 * (R1 + R2) := by
        have h5 : Real.exp (-(5 * r2 ^ 2)) ≤ 1 - (15 / 8) * r2 ^ 2 := by
          have hq := exp_neg_le_quad (by positivity : 0 ≤ 5 * r2 ^ 2)
          have hr2_sq : r2 ^ 2 ≤ 1 / 9 := by nlinarith only [hr2_pos, hr2_le3]
          nlinarith only [hq, hr2_sq, sq_nonneg r2]
        have hm := mul_le_mul_of_nonneg_right h5 hR1_plus_R2_ge
        linarith only [hm, show (1 - (15 / 8) * r2 ^ 2) * (R1 + R2) =
            (R1 + R2) - (15 / 8) * r2 ^ 2 * (R1 + R2) by ring]
      have hnet_e' : (1 / 4 : ℝ) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) *
            Real.exp (u1 ^ 2 / 4) ≤
          (lam1 ^ 3 * r2 ^ 2 / 16 * (7 / 9) - (32 / 1000) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) := by
        linarith only [hnet_e, show (0 : ℝ) * Real.exp (u1 ^ 2 / 4) = 0 by ring,
          show (lam1 ^ 3 * r2 ^ 2 / 16 * (7 / 9) - (32 / 1000) * r2 ^ 2 -
              (1 / 4) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2)) *
              Real.exp (u1 ^ 2 / 4) =
            (lam1 ^ 3 * r2 ^ 2 / 16 * (7 / 9) - (32 / 1000) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) -
            (1 / 4) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) *
              Real.exp (u1 ^ 2 / 4) by ring]
      linarith only [hB1_I0, hT1_d, hcomm, hR1_le, hT2_3b, hnet_e', hdrop_3b, hdrop_beats_B1,
        show (B1 - B1 * ((1 / 4) * r2 ^ 2)) * Real.exp (u1 ^ 2 / 4) =
          B1 * Real.exp (u1 ^ 2 / 4) - B1 * ((1 / 4) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) by ring]
    · push Not at hB0
      have hB1_I0 : B1 * Real.exp (u1 ^ 2 / 4) ≤ B1 * besselI0 u1 :=
        mul_le_mul_of_nonpos_left (besselI0_le_exp_sq (le_of_lt hu1_pos)) (le_of_lt hB0)
      have hexp_ratio_3c : Real.exp (-X) * Real.exp (u2 ^ 2 / 4) ≤
          (45 / 41 : ℝ) * Real.exp (u1 ^ 2 / 4) := by
        rw [hexp_u2_u1]
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
        have h2 : Real.exp (4 / 45 : ℝ) ≤ (1 - 4 / 45 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
        norm_num at h2
        linarith only [h2, Real.exp_le_exp.mpr (by linarith only [hX_lo, hu_diff, hr2_le3] :
          -X + (u2 ^ 2 / 4 - u1 ^ 2 / 4) ≤ 4 / 45)]
      have hT2_3c : -(1 / 4 : ℝ) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) *
            Real.exp (u1 ^ 2 / 4) ≤
          (1 / 4 : ℝ) * Real.exp (-X) *
            ((1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64)) - R2 := by
        rw [hlam2_eq] at hT2_diff
        have h1 : (1 / 4 : ℝ) * Real.exp (-X) * Real.exp (u2 ^ 2 / 4) *
              (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2 - (u2 ^ 4 / 64) ^ 2 / 5) ≤
            (1 / 4 : ℝ) * Real.exp (-X) * Real.exp (u2 ^ 2 / 4) *
              (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 0 ≤ (u2 ^ 4 / 64) ^ 2 / 5 := by positivity
          linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_ratio_3c (by norm_num : (0 : ℝ) ≤ 1 / 4))
          (by positivity : 0 ≤ ((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2)
        linarith only [hT2_diff, h1, h2,
          show (1 / 4 : ℝ) * (Real.exp (-X) * Real.exp (u2 ^ 2 / 4)) *
              (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) =
            (1 / 4) * Real.exp (-X) * Real.exp (u2 ^ 2 / 4) *
              (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) by ring,
          show (1 / 4 : ℝ) * ((45 / 41) * Real.exp (u1 ^ 2 / 4)) *
              (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) =
            (1 / 4) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) *
              Real.exp (u1 ^ 2 / 4) by ring]
      have hR_le : Real.exp (-(5 * r2 ^ 2)) * (R1 + R2) ≤ R1 + R2 :=
        mul_le_of_le_one_left hR1_plus_R2_ge
          (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg r2]))
      have hnet_e' : (1 / 4 : ℝ) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) *
            Real.exp (u1 ^ 2 / 4) ≤
          (lam1 ^ 3 * r2 ^ 2 / 16 * (7 / 9) - (32 / 1000) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) := by
        linarith only [hnet_e, show (0 : ℝ) * Real.exp (u1 ^ 2 / 4) = 0 by ring,
          show (lam1 ^ 3 * r2 ^ 2 / 16 * (7 / 9) - (32 / 1000) * r2 ^ 2 -
              (1 / 4) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2)) *
              Real.exp (u1 ^ 2 / 4) =
            (lam1 ^ 3 * r2 ^ 2 / 16 * (7 / 9) - (32 / 1000) * r2 ^ 2) * Real.exp (u1 ^ 2 / 4) -
            (1 / 4) * (45 / 41) * (((lam1 + 1) ^ 4 / 64 + 1 / 100) * r2 ^ 2) *
              Real.exp (u1 ^ 2 / 4) by ring]
      linarith only [hB1_I0, hT1_d, hcomm, hR1_le, hT2_3c, hnet_e', hR_le]

/-- **Theorem 30 (Exact Single-Prime Steinhaus Lower Comparison on the Subsolution Kernel):**
For EVERY `p ≥ 2`, EVERY `v ≥ 40`, EVERY shift `c : ℝ`, and EVERY `x : ℝ` with
`(59 / 60) / p ≤ x + c ≤ 2 * v + 1`:
  `exp(-5 / p^2) * convVar (1 / (2 * p)) (subKernel v c) x ≤ primeConv p (subKernel v c) x`. -/
theorem steinhaus_single_prime_subsol_ge {p : ℕ} (hp : 2 ≤ p) {v : ℝ} (hv : 40 ≤ v)
    (c x : ℝ) (hX_lo : (59 / 60 : ℝ) / (p : ℝ) ≤ x + c) (hX_hi : x + c ≤ 2 * v + 1) :
    Real.exp (-(5 / ((p : ℝ) ^ 2))) * convVar (1 / (2 * (p : ℝ))) (subKernel v c) x ≤
      primeConv p (subKernel v c) x := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hv_pos : 0 < v := by linarith
  set r : ℝ := 1 / Real.sqrt (p : ℝ)
  set r2 : ℝ := 1 / (p : ℝ)
  set a : ℝ := 1 / (2 * (p : ℝ) * v)
  set X : ℝ := x + c
  set W : ℝ := X - 5 / 4
  set lam1 : ℝ := 2 + W / v
  set lam2 : ℝ := 3 + W / v
  set u1 : ℝ := lam1 * r
  set u2 : ℝ := lam2 * r
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr2_pos : 0 < r2 := by dsimp only [r2]; positivity
  have hr2_le : r2 ≤ 1 / 2 := by
    dsimp only [r2]; rw [div_le_div_iff₀ hp_pos two_pos]; linarith
  have hr_sq : r ^ 2 = r2 := by
    dsimp only [r, r2]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hp_pos)]
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_eq : a = r2 / (2 * v) := by
    dsimp only [a, r2]; field_simp [ne_of_gt hp_pos, ne_of_gt hv_pos]
  have ha_le : a ≤ r2 / 80 := by
    rw [ha_eq]; exact div_le_div_of_nonneg_left (le_of_lt hr2_pos) (by norm_num) (by linarith)
  have hX_pos : 0 < X := by
    have : 0 < (59 / 60 : ℝ) / (p : ℝ) := by positivity
    dsimp only [X]; linarith
  have hWv_lo : -(1 / 32 : ℝ) ≤ W / v := by rw [le_div_iff₀ hv_pos]; dsimp only [W]; linarith
  have hWv_hi : W / v ≤ 2 := by rw [div_le_iff₀ hv_pos]; dsimp only [W]; linarith
  have hlam1_lo : (63 / 32 : ℝ) ≤ lam1 := by dsimp only [lam1]; linarith
  have hlam1_hi : lam1 ≤ 4 := by dsimp only [lam1]; linarith
  have hlam2_hi : lam2 ≤ 5 := by dsimp only [lam2]; linarith
  have hlam2_eq : lam2 = lam1 + 1 := by dsimp only [lam1, lam2]; ring
  have hu1_pos : 0 < u1 := mul_pos (by linarith) hr_pos
  have hu2_pos : 0 < u2 := mul_pos (by linarith) hr_pos
  have hu1_sq : u1 ^ 2 = lam1 ^ 2 * r2 := by dsimp only [u1]; rw [mul_pow, hr_sq]
  have hu2_sq : u2 ^ 2 = lam2 ^ 2 * r2 := by dsimp only [u2]; rw [mul_pow, hr_sq]
  have hu1_le4 : u1 ≤ 4 := by
    have hsq : u1 ^ 2 ≤ 16 := by rw [hu1_sq]; nlinarith only [hlam1_lo, hlam1_hi, hr2_pos, hr2_le]
    nlinarith only [hsq, hu1_pos]
  have hu2_le4 : u2 ≤ 4 := by
    have hsq : u2 ^ 2 ≤ 16 := by rw [hu2_sq]; nlinarith only [hlam1_lo, hlam2_eq, hlam2_hi, hr2_pos, hr2_le]
    nlinarith only [hsq, hu2_pos]
  have h5r2 : 5 / ((p : ℝ) ^ 2) = 5 * r2 ^ 2 := by dsimp only [r2]; field_simp [ne_of_gt hp_pos]
  rw [convVar_subKernel_eq hp hv_pos c x, primeConv_subKernel_sym hp hv_pos c x, h5r2]
  have hcomm_pos : 0 < Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) := by positivity
  rw [show Real.exp (-(5 * r2 ^ 2)) *
        (Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) *
          (((1 + a) * Real.sqrt (1 + a))⁻¹ * ((X - r2 - 1 / 4) + a) *
              Real.exp (lam1 ^ 2 * r2 / (4 * (1 + a))) +
            (1 / 4 : ℝ) * Real.exp (-X) * (Real.sqrt (1 + a))⁻¹ *
              Real.exp (lam2 ^ 2 * r2 / (4 * (1 + a))))) =
      Real.exp (-(2 * x)) * Real.exp (-(W ^ 2) / (2 * v)) *
        (Real.exp (-(5 * r2 ^ 2)) *
          (((1 + a) * Real.sqrt (1 + a))⁻¹ * ((X - r2 - 1 / 4) + a) *
              Real.exp (u1 ^ 2 / (4 * (1 + a))) +
            (1 / 4 : ℝ) * Real.exp (-X) * (Real.sqrt (1 + a))⁻¹ *
              Real.exp (u2 ^ 2 / (4 * (1 + a))))) by rw [hu1_sq, hu2_sq]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hcomm_pos)
  have hint_split : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * (Real.cos θ) ^ 2) *
          ((X - 1 / 4) * Real.cosh (u1 * Real.cos θ) -
            r * Real.cos θ * Real.sinh (u1 * Real.cos θ) +
            (1 / 4 : ℝ) * Real.exp (-X) * Real.cosh (u2 * Real.cos θ)) =
      (X - 1 / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u1 * Real.cos θ)) -
        r * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-a * (Real.cos θ) ^ 2) * (Real.cos θ * Real.sinh (u1 * Real.cos θ))) +
        (1 / 4 : ℝ) * Real.exp (-X) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u2 * Real.cos θ)) := by
    have hrew : (fun θ : ℝ => Real.exp (-a * (Real.cos θ) ^ 2) *
          ((X - 1 / 4) * Real.cosh (u1 * Real.cos θ) -
            r * Real.cos θ * Real.sinh (u1 * Real.cos θ) +
            (1 / 4 : ℝ) * Real.exp (-X) * Real.cosh (u2 * Real.cos θ))) =
        fun θ : ℝ =>
          ((X - 1 / 4) * (Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u1 * Real.cos θ)) -
            r * (Real.exp (-a * (Real.cos θ) ^ 2) * (Real.cos θ * Real.sinh (u1 * Real.cos θ)))) +
          ((1 / 4 : ℝ) * Real.exp (-X)) *
            (Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u2 * Real.cos θ)) := by
      ext θ; ring
    rw [hrew, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]; ring
  change _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (-a * (Real.cos θ) ^ 2) *
        ((X - 1 / 4) * Real.cosh (u1 * Real.cos θ) -
          r * Real.cos θ * Real.sinh (u1 * Real.cos θ) +
          (1 / 4 : ℝ) * Real.exp (-X) * Real.cosh (u2 * Real.cos θ))
  rw [hint_split]
  have hT2_lb : (1 / 4 : ℝ) * Real.exp (-X) *
        ((1 - a * (1 / 2 + u2 ^ 2 / 16)) * Real.exp (u2 ^ 2 / 4 - u2 ^ 4 / 64)) ≤
      (1 / 4 : ℝ) * Real.exp (-X) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u2 * Real.cos θ)) := by
    have h1 := avg_exp_neg_cos_sq_cosh_ge (le_of_lt ha_pos) hu2_pos hu2_le4
    have h2 := besselI0_ge_exp_quartic (le_of_lt hu2_pos) hu2_le4
    have hc_nn : 0 ≤ 1 - a * (1 / 2 + u2 ^ 2 / 16) := by
      have : u2 ^ 2 ≤ 16 := by nlinarith only [hu2_pos, hu2_le4]
      nlinarith only [this, ha_pos, ha_le, hr2_le]
    exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left h2 hc_nn) h1) (by positivity)
  have hT1b_le : r * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * (Real.cos θ) ^ 2) * (Real.cos θ * Real.sinh (u1 * Real.cos θ))) ≤
      r * (besselRatio u1 * besselI0 u1) :=
    mul_le_mul_of_nonneg_left
      (avg_exp_neg_cos_sq_sinh_le (le_of_lt ha_pos) (le_of_lt hu1_pos)) (le_of_lt hr_pos)
  have hru1 : r * (u1 / 2) = r2 + a * (X - 1 / 4) - a := by
    dsimp only [u1, lam1, W]
    have h1 : r * (2 * r / 2) = r2 := by rw [show r * (2 * r / 2) = r ^ 2 by ring, hr_sq]
    have h2 : r * ((X - 5 / 4) / v * r / 2) = a * (X - 5 / 4) := by
      rw [ha_eq]
      calc r * ((X - 5 / 4) / v * r / 2) = r ^ 2 / (2 * v) * (X - 5 / 4) := by ring
        _ = r2 / (2 * v) * (X - 5 / 4) := by rw [hr_sq]
    have h3 : r * ((2 + (X - 5 / 4) / v) * r / 2) =
        r * (2 * r / 2) + r * ((X - 5 / 4) / v * r / 2) := by ring
    rw [h3, h1, h2]; ring
  by_cases hX1 : 1 ≤ X
  · have hT1a_lb := mul_le_mul_of_nonneg_left
      (avg_exp_neg_cos_sq_cosh_ge (le_of_lt ha_pos) hu1_pos hu1_le4) (by linarith : 0 ≤ X - 1 / 4)
    have hT1b_le2 : r * (besselRatio u1 * besselI0 u1) ≤ (r * (u1 / 2)) * besselI0 u1 := by
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (besselRatio_le_half (le_of_lt hu1_pos))
          (le_of_lt (besselI0_pos u1))) (le_of_lt hr_pos)
      linarith
    have hB1_nn : 0 ≤ (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) - r * (u1 / 2) := by
      rw [hru1]
      have haX : a * (X - 1 / 4) ≤ r2 + a := by
        rw [ha_eq]
        have h1 : r2 / (2 * v) * (X - 1 / 4) ≤ r2 / (2 * v) * (2 * v + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : r2 / (2 * v) * (2 * v + 1) = r2 + r2 / (2 * v) := by field_simp [ne_of_gt hv_pos]
        linarith
      have hu1_16 : u1 ^ 2 / 16 ≤ r2 := by
        rw [hu1_sq]
        have hlsq : lam1 ^ 2 ≤ 16 := by nlinarith only [hlam1_lo, hlam1_hi]
        nlinarith only [hlsq, hr2_pos]
      by_cases hX2 : X ≤ 2
      · have haX2 : a * (X - 1 / 4) ≤ (7 / 4) * a := by nlinarith only [ha_pos, hX1, hX2]
        have := mul_le_mul haX2 (by linarith : 3 / 2 + u1 ^ 2 / 16 ≤ 2) (by positivity) (by linarith)
        nlinarith only [this, hX1, hr2_le, ha_pos, ha_le]
      · push Not at hX2
        have := mul_le_mul haX (by linarith : 3 / 2 + u1 ^ 2 / 16 ≤ 3 / 2 + r2) (by positivity) (by linarith)
        nlinarith only [this, hX2, hr2_le, ha_pos, ha_le]
    have hT1_lb : ((X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16)) - r * (u1 / 2)) *
          Real.exp (u1 ^ 2 / 4 - u1 ^ 4 / 64) ≤
        (X - 1 / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u1 * Real.cos θ)) -
          r * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (-a * (Real.cos θ) ^ 2) * (Real.cos θ * Real.sinh (u1 * Real.cos θ))) := by
      have h1 := mul_le_mul_of_nonneg_left
        (besselI0_ge_exp_quartic (le_of_lt hu1_pos) hu1_le4) hB1_nn
      linarith
    have halg := subsol_alg_ge1 hv hr_pos hr2_pos hr2_le ha_pos ha_eq ha_le hX1 hX_hi
      rfl hlam2_eq hlam1_lo hlam1_hi hlam2_hi hu1_pos hu2_pos hu1_le4 hu2_le4 hu1_sq hu2_sq hru1
    linarith
  · push Not at hX1
    have hlam1_le2 : lam1 ≤ 2 := by
      dsimp only [lam1, W]
      have : (X - 5 / 4) / v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hv_pos)
      linarith
    have hu1_le2 : u1 ≤ 2 := by
      have hsq : u1 ^ 2 ≤ 4 := by rw [hu1_sq]; nlinarith only [hlam1_lo, hlam1_le2, hr2_pos, hr2_le]
      nlinarith only [hsq, hu1_pos]
    have hT1b_le2 : r * (besselRatio u1 * besselI0 u1) ≤
        (r * (u1 / 2 - u1 ^ 3 / 16 + u1 ^ 5 / 96)) * besselI0 u1 := by
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (besselRatio_le_quintic (le_of_lt hu1_pos) hu1_le2)
          (le_of_lt (besselI0_pos u1))) (le_of_lt hr_pos)
      linarith
    have h1a : (if 1 / 4 ≤ X then (X - 1 / 4) * (1 - a * (1 / 2 + u1 ^ 2 / 16))
          else (X - 1 / 4) * (1 - a / 2 + a ^ 2 / 2)) * besselI0 u1 ≤
        (X - 1 / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-a * (Real.cos θ) ^ 2) * Real.cosh (u1 * Real.cos θ)) := by
      split_ifs with hq
      · have := mul_le_mul_of_nonneg_left
          (avg_exp_neg_cos_sq_cosh_ge (le_of_lt ha_pos) hu1_pos hu1_le4) (by linarith : 0 ≤ X - 1 / 4)
        linarith
      · push Not at hq
        have := mul_le_mul_of_nonpos_left
          (avg_exp_neg_cos_sq_cosh_le (le_of_lt ha_pos) hu1_pos) (by linarith : X - 1 / 4 ≤ 0)
        linarith
    have hrc1 : r * (u1 / 2 - u1 ^ 3 / 16 + u1 ^ 5 / 96) =
        (r2 + a * (X - 1 / 4) - a) - lam1 ^ 3 * r2 ^ 2 / 16 + lam1 ^ 5 * r2 ^ 3 / 96 := by
      have h1 : r * (u1 / 2 - u1 ^ 3 / 16 + u1 ^ 5 / 96) =
          r * (u1 / 2) - r * u1 ^ 3 / 16 + r * u1 ^ 5 / 96 := by ring
      have h3 : r * u1 ^ 3 = lam1 ^ 3 * r2 ^ 2 := by
        dsimp only [u1]
        calc r * (lam1 * r) ^ 3 = lam1 ^ 3 * (r ^ 2) ^ 2 := by ring
          _ = lam1 ^ 3 * r2 ^ 2 := by rw [hr_sq]
      have h5 : r * u1 ^ 5 = lam1 ^ 5 * r2 ^ 3 := by
        dsimp only [u1]
        calc r * (lam1 * r) ^ 5 = lam1 ^ 5 * (r ^ 2) ^ 3 := by ring
          _ = lam1 ^ 5 * r2 ^ 3 := by rw [hr_sq]
      rw [h1, hru1, h3, h5]
    have hX_lo' : (59 / 60) * r2 ≤ X := by
      dsimp only [r2, X]
      rw [show (59 / 60 : ℝ) * (1 / (p : ℝ)) = (59 / 60) / (p : ℝ) by ring]
      exact hX_lo
    have halg := subsol_alg_lt1 hp rfl hr_pos hr2_pos hr2_le ha_pos ha_le hX_lo' hX1
      hlam1_lo hlam1_le2 hlam2_eq hu1_pos hu2_pos hu1_le2 hu2_le4 hu1_sq hu2_sq hrc1
    linarith

end

end ZetaZeroCertificates.SteinhausPrimeLowerTail
