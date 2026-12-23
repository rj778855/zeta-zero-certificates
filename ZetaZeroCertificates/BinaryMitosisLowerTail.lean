/-
Binary Mitosis Branching Random Walk: Explicit Non-Asymptotic Bramson Lower Tail (Lean 4)

Formalizes with zero `sorry` and standard Mathlib axioms:
  For the exact binary mitosis Gaussian branching random walk `uSeq` defined in
  `ZetaZeroCertificates.BinaryMitosisBramson` (`sigma2 = (1/2) * ln 2`):
      `u_0(x) = 1_{x < 0}`,
      `u_{n+1}(x) = 1 - (1 - (u_n * phi_sigma)(x))^2`,
  we construct an explicit global shifted-Gaussian subsolution `vSub` with rational parameters
  `(n0, B, A, c_nl, gamma, eps) = (16, 1, 5, 1/4, 1, 10^{-7})` and prove end-to-end:

  - Theorem 23 (`binary_mitosis_bramson_lower_tail_diffusive`):
      `∀ n ≥ 16, ∀ y ≥ 1,`
        `u_n(n * ln 2 - (3/4) * ln n + y) ≥`
          `(1 / 20000000) * y * exp(-2 * y) * exp(-y^2 / (2 * sigma2 * (n - sqrt n)))`.

  - Theorem 24 (`binary_mitosis_bramson_front_lower_bound`):
      `∀ n ≥ 1, ∀ y ≤ 0, u_n(n * ln 2 - (3/4) * ln n + y) ≥ 1 / 200000000`.

  - Corollary 24b (`binary_mitosis_bramson_two_sided_front`):
      Combines Theorem 19 (upper tail) with Theorems 23 and 24 to pin the exact
      `-(3/4) * ln n` Bramson logarithmic shift from both above and below for all `n ≥ 1`.

Proof architecture (zero finite-step precomputation, zero numerical axioms):
  1. Monotonicity (`uSeq_antitone`) and Gaussian-semigroup linear lower bound
     `gaussTail (n * sigma2) x ≤ uSeq n x` for all `n ≥ 1` via Fubini and `T[u] ≥ u * phi`.
  2. Exact full-line shifted-Gaussian and exponential-Gaussian convolution identities.
  3. Uniform boundary integral bound (`≤ 0` on `(-∞, 0]`) via piecewise convex upper bound
     with rational sign-change at `t = -2`, one rectangle `[-1, -1/4]`, and exponential tail.
  4. Closed-form two-term subsolution step: constant shift `gamma = 1` cancels the `O(1/s)`
     drift error identically; `+ (1/4) * exp(-X)` supplies a uniform `+4%` surplus that absorbs
     the quadratic nonlinearity `-(1/2) * p^2` globally via a `3/2`-exponential decay bound.
  5. Width-`1/4` rectangle base-case verification at `n = 16` (negative quadratic completion)
     and uniform `1 ≤ n ≤ 15` front bound.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic
public import ZetaZeroCertificates.BinaryMitosisBramson

@[expose] public section

namespace ZetaZeroCertificates.BinaryMitosisLowerTail

noncomputable section

open MeasureTheory Set Filter
open ZetaZeroCertificates.BinaryMitosisBramson

/-! ## Section 1: Elementary Numerical & Gaussian Helpers -/

lemma exp_1_gt_lt : (27182818283 / 10000000000 : ℝ) < Real.exp 1 ∧
    Real.exp 1 < 27182818286 / 10000000000 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

lemma exp_2_lt : Real.exp 2 < 74 / 10 := by
  have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsq]
  have hp := pow_lt_pow_left₀ exp_1_gt_lt.2 (le_of_lt (Real.exp_pos 1)) (by norm_num : 2 ≠ 0)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 2 < 74 / 10 := by norm_num
  linarith

lemma exp_24_gt : (10 : ℝ) < Real.exp (24 / 10) := by
  have h2 : (27182818283 / 10000000000 : ℝ) ^ 2 < Real.exp 2 := by
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ exp_1_gt_lt.1 (by norm_num) (by norm_num)
  have hf : (14 / 10 : ℝ) ≤ Real.exp (4 / 10) := by linarith [Real.add_one_le_exp (4 / 10 : ℝ)]
  have hsp : Real.exp (24 / 10 : ℝ) = Real.exp 2 * Real.exp (4 / 10) := by
    rw [← Real.exp_add]; norm_num
  rw [hsp]
  have h1 := mul_lt_mul_of_pos_right h2 (by norm_num : (0 : ℝ) < 14 / 10)
  have h2' := mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 2))
  have hnum : (10 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 2 * (14 / 10) := by norm_num
  linarith

lemma exp_11_lt : Real.exp 11 < 65000 := by
  have h11 : Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h11]
  have hp := pow_lt_pow_left₀ exp_1_gt_lt.2 (le_of_lt (Real.exp_pos 1)) (by norm_num : 11 ≠ 0)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 11 < 65000 := by norm_num
  linarith

lemma exp_half_lt_53 : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp 1 < (5 / 3 : ℝ) ^ 2 := by
    have := exp_1_gt_lt.2; norm_num at this ⊢; linarith
  have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

lemma exp_23_2_lt : Real.exp (23 / 2 : ℝ) < 105000 := by
  have hsp : Real.exp (23 / 2 : ℝ) = Real.exp 11 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  rw [hsp]
  have h11 : Real.exp 11 < 60000 := by
    have heq : Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    have hp := pow_lt_pow_left₀ exp_1_gt_lt.2 (le_of_lt (Real.exp_pos 1)) (by norm_num : 11 ≠ 0)
    have hnum : (27182818286 / 10000000000 : ℝ) ^ 11 < 60000 := by norm_num
    linarith
  have ha := mul_lt_mul_of_pos_right h11 (Real.exp_pos (1 / 2 : ℝ))
  have hb := mul_lt_mul_of_pos_left exp_half_lt_53 (by norm_num : (0 : ℝ) < 60000)
  linarith

lemma log_twelve_gt : (246 / 100 : ℝ) < Real.log 12 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 12)]
  have h2 : Real.exp 2 < (27182818286 / 10000000000 : ℝ) ^ 2 := by
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ exp_1_gt_lt.2 (le_of_lt (Real.exp_pos 1)) (by norm_num)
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

lemma log_three_quarters_gt : -(1 / 3 : ℝ) < Real.log (3 / 4) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3 / 4)]
  rw [Real.exp_neg]
  have h1 : (4 / 3 : ℝ) < Real.exp (1 / 3) := by
    have hsq : Real.exp (1 / 3 : ℝ) = (Real.exp (1 / 6)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]
    have ha : (7 / 6 : ℝ) ≤ Real.exp (1 / 6) := by linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
    nlinarith
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 4 / 3) h1
  norm_num at hinv ⊢
  exact hinv

lemma log_n_le_two_thirds_n {n : ℕ} (hn : 1 ≤ n) : Real.log (n : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 / 3) * (n : ℝ))
  have hsplit : Real.log ((2 / 3 : ℝ) * (n : ℝ)) = Real.log (2 / 3) + Real.log (n : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hn_pos)
  have h23 : -(1 : ℝ) < Real.log (2 / 3) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2 / 3), Real.exp_neg]
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2)
      (by linarith [exp_1_gt_lt.1] : (2 : ℝ) < Real.exp 1)
    norm_num at hinv ⊢; linarith
  linarith

/-- Centered Gaussian density `phiG v t = (sqrt(2*pi) * sqrt v)^{-1} * exp(-t^2 / (2*v))`. -/
def phiG (v t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹ * Real.exp (-(t ^ 2) / (2 * v))

lemma phiG_nonneg {v : ℝ} (_hv : 0 < v) (t : ℝ) : 0 ≤ phiG v t := by
  unfold phiG
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (le_of_lt (Real.exp_pos _))

lemma phiG_sigma2 (t : ℝ) : phiG sigma2 t = phiSigma t := rfl

lemma integrable_phiG {v : ℝ} (hv : 0 < v) : Integrable (phiG v) volume := by
  have hb : 0 < (2 * v)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
  have h := (integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹
  refine h.congr (ae_of_all _ fun t => ?_)
  dsimp only; unfold phiG; rw [show -(2 * v)⁻¹ * t ^ 2 = -(t ^ 2) / (2 * v) by ring]

/-- **Exact Plain Gaussian Convolution Identity:**
`∫ s, exp(-(x - s)^2 / (2*v)) * phiSigma s`
`= sqrt(v / (v + sigma2)) * exp(-x^2 / (2*(v + sigma2)))`. -/
lemma gaussian_plain_conv {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ∫ s : ℝ, Real.exp (-((x - s) ^ 2) / (2 * v)) * phiSigma s =
      Real.sqrt (v / (v + sigma2)) * Real.exp (-(x ^ 2) / (2 * (v + sigma2))) := by
  have hs2 : 0 < sigma2 := sigma2_pos
  have hvs : 0 < v + sigma2 := by linarith
  set r : ℝ := v / (v + sigma2)
  set c : ℝ := (1 - r) * x
  set a : ℝ := (v + sigma2) / (2 * v * sigma2)
  have ha : 0 < a := by positivity
  have hsq : ∀ s : ℝ, -((x - s) ^ 2) / (2 * v) + (-(s ^ 2) / (2 * sigma2)) =
      -(x ^ 2) / (2 * (v + sigma2)) + (-a * (s - c) ^ 2) := by
    intro s
    have h1r : 1 - r = sigma2 / (v + sigma2) := by
      dsimp only [r]; field_simp [ne_of_gt hvs]; ring
    dsimp only [c, a]; rw [h1r]
    field_simp [ne_of_gt hv, ne_of_gt hs2, ne_of_gt hvs]; ring
  have hrew : (fun s : ℝ => Real.exp (-((x - s) ^ 2) / (2 * v)) * phiSigma s) =
      fun s : ℝ =>
        ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(x ^ 2) / (2 * (v + sigma2)))) *
          Real.exp (-a * (s - c) ^ 2) := by
    ext s; unfold phiSigma
    calc Real.exp (-((x - s) ^ 2) / (2 * v)) *
            ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(s ^ 2) / (2 * sigma2)))
        = (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            (Real.exp (-((x - s) ^ 2) / (2 * v)) * Real.exp (-(s ^ 2) / (2 * sigma2))) := by ring
      _ = (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            Real.exp (-((x - s) ^ 2) / (2 * v) + (-(s ^ 2) / (2 * sigma2))) := by
          rw [Real.exp_add]
      _ = _ := by rw [hsq s, Real.exp_add]; ring
  rw [hrew, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => Real.exp (-a * u ^ 2)) c,
      integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / a = (2 * Real.pi) * sigma2 * (v / (v + sigma2)) := by
    dsimp only [a]; field_simp [ne_of_gt hv, ne_of_gt hs2, ne_of_gt hvs]
  rw [hdiv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * sigma2),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  change (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(x ^ 2) / (2 * (v + sigma2))) *
      (Real.sqrt (2 * Real.pi) * sigma * Real.sqrt (v / (v + sigma2))) = _
  have hne : Real.sqrt (2 * Real.pi) * sigma ≠ 0 := by have := sigma_pos; positivity
  calc (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(x ^ 2) / (2 * (v + sigma2))) *
          (Real.sqrt (2 * Real.pi) * sigma * Real.sqrt (v / (v + sigma2)))
      = ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * (Real.sqrt (2 * Real.pi) * sigma)) *
          (Real.sqrt (v / (v + sigma2)) * Real.exp (-(x ^ 2) / (2 * (v + sigma2)))) := by ring
    _ = Real.sqrt (v / (v + sigma2)) * Real.exp (-(x ^ 2) / (2 * (v + sigma2))) := by
        rw [inv_mul_cancel₀ hne, one_mul]

/-- Exact Gaussian density semigroup identity `(phiG v * phiSigma)(x) = phiG (v + sigma2) x`. -/
lemma phiG_conv_phiSigma {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ∫ s : ℝ, phiG v (x - s) * phiSigma s = phiG (v + sigma2) x := by
  have hvs : 0 < v + sigma2 := by linarith [sigma2_pos]
  have hrew : (fun s : ℝ => phiG v (x - s) * phiSigma s) =
      fun s : ℝ => (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹ *
        (Real.exp (-((x - s) ^ 2) / (2 * v)) * phiSigma s) := by
    ext s; unfold phiG; ring
  rw [hrew, MeasureTheory.integral_const_mul, gaussian_plain_conv hv x]
  unfold phiG
  rw [Real.sqrt_div (le_of_lt hv)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsvs : 0 < Real.sqrt (v + sigma2) := Real.sqrt_pos.mpr hvs
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp [ne_of_gt hsv, ne_of_gt hsvs, ne_of_gt h2pi]

/-- Exact exponential-Gaussian convolution:
`∫ s, exp(-a * (x - s)) * phiSigma s = exp(-a*x + a^2*sigma2/2)`. -/
lemma exp_conv_phiSigma (a x : ℝ) :
    ∫ s : ℝ, Real.exp (-(a * (x - s))) * phiSigma s =
      Real.exp (-(a * x) + a ^ 2 * sigma2 / 2) := by
  have hs2 : 0 < sigma2 := sigma2_pos
  have hb : 0 < (2 * sigma2)⁻¹ := inv_pos.mpr (mul_pos two_pos hs2)
  have hrew : (fun s : ℝ => Real.exp (-(a * (x - s))) * phiSigma s) =
      fun s : ℝ =>
        (Real.exp (-(a * x) + a ^ 2 * sigma2 / 2) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹) *
          Real.exp (-((2 * sigma2)⁻¹) * (s - a * sigma2) ^ 2) := by
    ext s; unfold phiSigma
    have hexp : -(a * (x - s)) + (-(s ^ 2) / (2 * sigma2)) =
        (-(a * x) + a ^ 2 * sigma2 / 2) + (-((2 * sigma2)⁻¹) * (s - a * sigma2) ^ 2) := by
      field_simp [ne_of_gt hs2]; ring
    calc Real.exp (-(a * (x - s))) *
            ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(s ^ 2) / (2 * sigma2)))
        = (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            (Real.exp (-(a * (x - s))) * Real.exp (-(s ^ 2) / (2 * sigma2))) := by ring
      _ = (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            Real.exp (-(a * (x - s)) + (-(s ^ 2) / (2 * sigma2))) := by rw [Real.exp_add]
      _ = _ := by rw [hexp, Real.exp_add]; ring
  rw [hrew, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ => Real.exp (-((2 * sigma2)⁻¹) * u ^ 2)) (a * sigma2),
      integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / (2 * sigma2)⁻¹ = (2 * Real.pi) * sigma2 := by field_simp
  rw [hdiv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  change Real.exp (-(a * x) + a ^ 2 * sigma2 / 2) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
      (Real.sqrt (2 * Real.pi) * sigma) = _
  have hne : Real.sqrt (2 * Real.pi) * sigma ≠ 0 := by have := sigma_pos; positivity
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-! ## Section 2: Antitonicity & Gaussian-Semigroup Lower Bound on `uSeq` -/

/-- `uSeq n` is antitone (monotone decreasing) in `x` for all `n`. -/
lemma uSeq_antitone (n : ℕ) : Antitone (uSeq n) := by
  induction n with
  | zero =>
    intro x y hxy; unfold uSeq
    split_ifs with h1 h2 <;> linarith
  | succ n ih =>
    intro x y hxy
    unfold uSeq mitosisStep
    have ⟨hm, h0, h1⟩ := uSeq_props n
    have ⟨hpx0, hpx1⟩ := convPhi_bounds hm h0 h1 x
    have ⟨hpy0, hpy1⟩ := convPhi_bounds hm h0 h1 y
    have hconv : convPhi (uSeq n) y ≤ convPhi (uSeq n) x :=
      integral_mono (integrable_conv_integrand hm h0 h1 y)
        (integrable_conv_integrand hm h0 h1 x)
        (fun w => mul_le_mul_of_nonneg_right (ih (by linarith)) (phiSigma_nonneg w))
    dsimp only; nlinarith

/-- Linear lower bound `convPhi u x ≤ mitosisStep u x` for `[0, 1]`-valued functions. -/
lemma convPhi_le_mitosisStep {u : ℝ → ℝ} (hm : Measurable u)
    (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) (x : ℝ) :
    convPhi u x ≤ mitosisStep u x := by
  unfold mitosisStep
  have ⟨hp0, hp1⟩ := convPhi_bounds hm h0 h1 x
  dsimp only; nlinarith

/-- Gaussian upper tail `gaussTail v x = ∫ t in Ioi x, phiG v t`. -/
def gaussTail (v x : ℝ) : ℝ := ∫ t in Ioi x, phiG v t

lemma integral_phiG {v : ℝ} (hv : 0 < v) : ∫ t : ℝ, phiG v t = 1 := by
  unfold phiG
  rw [MeasureTheory.integral_const_mul]
  have heq : (fun t : ℝ => Real.exp (-(t ^ 2) / (2 * v))) =
      fun t : ℝ => Real.exp (-((2 * v)⁻¹) * t ^ 2) := by ext t; congr 1; ring
  rw [heq, integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / (2 * v)⁻¹ = (2 * Real.pi) * v := by field_simp
  rw [hdiv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hne : Real.sqrt (2 * Real.pi) * Real.sqrt v ≠ 0 := by
    have := Real.sqrt_pos.mpr hv; positivity
  exact inv_mul_cancel₀ hne

lemma gaussTail_bounds {v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 ≤ gaussTail v x ∧ gaussTail v x ≤ 1 := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun t _ => phiG_nonneg hv t
  · calc gaussTail v x = ∫ t in Ioi x, phiG v t := rfl
      _ ≤ ∫ t : ℝ, phiG v t :=
          setIntegral_le_integral (integrable_phiG hv) (ae_of_all _ fun t => phiG_nonneg hv t)
      _ = 1 := integral_phiG hv

lemma gaussTail_measurable {v : ℝ} (hv : 0 < v) : Measurable (gaussTail v) := by
  have hanti : Antitone (gaussTail v) := fun x y hxy =>
    setIntegral_mono_set (integrable_phiG hv).integrableOn
      (ae_of_all _ fun t => phiG_nonneg hv t)
      (Eventually.of_forall fun t ht => lt_of_le_of_lt hxy ht)
  exact hanti.measurable

/-- Gaussian tail semigroup identity `(gaussTail v * phiSigma)(x) = gaussTail (v + sigma2) x`. -/
lemma convPhi_gaussTail {v : ℝ} (hv : 0 < v) (x : ℝ) :
    convPhi (gaussTail v) x = gaussTail (v + sigma2) x := by
  unfold convPhi gaussTail
  -- Write as a double integral over ℝ × ℝ and apply Fubini!
  have hstep1 : (∫ s : ℝ, (∫ t in Ioi (x - s), phiG v t) * phiSigma s) =
      ∫ s : ℝ, ∫ t : ℝ, (Ioi (x - s)).indicator (phiG v) t * phiSigma s := by
    congr 1; ext s
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_mul_const]
  rw [hstep1]
  -- Shift inner variable t = u - s!
  have hshift : (∫ s : ℝ, ∫ t : ℝ, (Ioi (x - s)).indicator (phiG v) t * phiSigma s) =
      ∫ s : ℝ, ∫ u : ℝ, (Ioi x).indicator (fun u => phiG v (u - s) * phiSigma s) u := by
    congr 1; ext s
    have h := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun t : ℝ => (Ioi (x - s)).indicator (phiG v) t * phiSigma s) s
    rw [← h]
    congr 1; ext u
    by_cases hu : x < u
    · have h1 : u - s ∈ Ioi (x - s) := by simp only [Set.mem_Ioi]; linarith
      have h2 : u ∈ Ioi x := hu
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : u - s ∉ Ioi (x - s) := by simp only [Set.mem_Ioi]; linarith
      have h2 : u ∉ Ioi x := hu
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hshift]
  have hint_prod : Integrable
      (Function.uncurry fun s u : ℝ =>
        (Ioi x).indicator (fun u => phiG v (u - s) * phiSigma s) u)
      (volume.prod volume) := by
    have hbase : Integrable (fun p : ℝ × ℝ => phiG v (p.2 - p.1) * phiSigma p.1)
        (volume.prod volume) := by
      rw [MeasureTheory.integrable_prod_iff
        (by unfold phiG phiSigma; exact (Continuous.measurable (by fun_prop)).aestronglyMeasurable)]
      refine ⟨ae_of_all _ fun s => ((integrable_phiG hv).comp_sub_right s).mul_const (phiSigma s),
        ?_⟩
      refine integrable_phiSigma.congr (ae_of_all _ fun s => ?_)
      dsimp only
      have hnorm : (fun u : ℝ => ‖phiG v (u - s) * phiSigma s‖) =
          fun u : ℝ => phiG v (u - s) * phiSigma s := by
        ext u
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phiG_nonneg hv _) (phiSigma_nonneg _))]
      rw [hnorm, MeasureTheory.integral_mul_const,
          MeasureTheory.integral_sub_right_eq_self (μ := volume) (phiG v) s,
          integral_phiG hv, one_mul]
    refine hbase.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hm : Measurable (fun p : ℝ × ℝ =>
          (Ioi x).indicator (fun u => phiG v (u - p.1) * phiSigma p.1) p.2) := by
        have hs : MeasurableSet {p : ℝ × ℝ | x < p.2} :=
          measurableSet_lt measurable_const measurable_snd
        have heq : (fun p : ℝ × ℝ =>
              (Ioi x).indicator (fun u => phiG v (u - p.1) * phiSigma p.1) p.2) =
            fun p : ℝ × ℝ => if x < p.2 then phiG v (p.2 - p.1) * phiSigma p.1 else 0 := by
          ext p; by_cases h : x < p.2
          · simp [h]
          · simp [h]
        rw [heq]
        refine Measurable.ite hs ?_ measurable_const
        unfold phiG phiSigma; exact Continuous.measurable (by fun_prop)
      exact hm.aestronglyMeasurable
    · dsimp only [Function.uncurry]
      by_cases h : p.2 ∈ Ioi x
      · rw [Set.indicator_of_mem h, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (phiG_nonneg hv _) (phiSigma_nonneg _))]
      · rw [Set.indicator_of_notMem h, norm_zero]
        exact mul_nonneg (phiG_nonneg hv _) (phiSigma_nonneg _)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have hinner : ∀ u : ℝ,
      (∫ s : ℝ, (Ioi x).indicator (fun u => phiG v (u - s) * phiSigma s) u) =
        (Ioi x).indicator (phiG (v + sigma2)) u := by
    intro u
    by_cases hu : u ∈ Ioi x
    · simp only [Set.indicator_of_mem hu]
      exact phiG_conv_phiSigma hv u
    · simp [Set.indicator_of_notMem hu]
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Ioi]

/-- **Global Gaussian-Semigroup Lower Bound:**
For every `n ≥ 1` and every `x : ℝ`, `gaussTail (n * sigma2) x ≤ uSeq n x`. -/
lemma gaussTail_le_uSeq : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, gaussTail ((n : ℝ) * sigma2) x ≤ uSeq n x := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro x
      simp only [Nat.zero_add, Nat.cast_one, one_mul]
      unfold uSeq
      have ⟨hm0, h00, h10⟩ := uSeq_props 0
      refine le_trans ?_ (convPhi_le_mitosisStep hm0 h00 h10 x)
      unfold gaussTail convPhi
      have hrew : (fun w : ℝ => uSeq 0 (x - w) * phiSigma w) =
          (Ioi x).indicator (phiG sigma2) := by
        ext w; unfold uSeq
        by_cases hw : x < w
        · have hlt : x - w < 0 := by linarith
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hw), phiG_sigma2]
          simp [hlt]
        · have hge : ¬ x - w < 0 := by linarith
          rw [Set.indicator_of_notMem (show w ∉ Ioi x from hw)]
          simp [hge]
      rw [hrew, MeasureTheory.integral_indicator measurableSet_Ioi]
    | succ m =>
      intro x
      have hm1 : 1 ≤ m + 1 := by omega
      have ih_m := ih hm1
      have hv_pos : 0 < ((m + 1 : ℕ) : ℝ) * sigma2 := by positivity [sigma2_pos]
      have hv_eq : ((m + 2 : ℕ) : ℝ) * sigma2 = ((m + 1 : ℕ) : ℝ) * sigma2 + sigma2 := by
        push_cast; ring
      rw [hv_eq, ← convPhi_gaussTail hv_pos x]
      unfold uSeq
      have ⟨hmu, hu0, hu1⟩ := uSeq_props (m + 1)
      have hconv_le : convPhi (gaussTail (((m + 1 : ℕ) : ℝ) * sigma2)) x ≤
          convPhi (uSeq (m + 1)) x :=
        integral_mono
          (integrable_conv_integrand (gaussTail_measurable hv_pos)
            (fun t => (gaussTail_bounds hv_pos t).1) (fun t => (gaussTail_bounds hv_pos t).2) x)
          (integrable_conv_integrand hmu hu0 hu1 x)
          (fun w => mul_le_mul_of_nonneg_right (ih_m (x - w)) (phiSigma_nonneg w))
      exact le_trans hconv_le (convPhi_le_mitosisStep hmu hu0 hu1 x)

/-- Elementary width-`1/4` rectangle lower bound on `gaussTail v x` for `x ≥ 0`. -/
lemma gaussTail_ge_quarter_rect {v x : ℝ} (hv : 0 < v) (hx : 0 ≤ x) :
    (1 / 4 : ℝ) * phiG v (x + 1 / 4) ≤ gaussTail v x := by
  unfold gaussTail
  have hsub : Ioc x (x + 1 / 4) ⊆ Ioi x := fun t ht => ht.1
  have hset : ∫ t in Ioc x (x + 1 / 4), phiG v t ≤ ∫ t in Ioi x, phiG v t :=
    setIntegral_mono_set (integrable_phiG hv).integrableOn
      (ae_of_all _ fun t => phiG_nonneg hv t) (Eventually.of_forall hsub)
  have hpt : ∀ t ∈ Ioc x (x + 1 / 4), phiG v (x + 1 / 4) ≤ phiG v t := by
    intro t ht
    unfold phiG
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hsq : t ^ 2 ≤ (x + 1 / 4) ^ 2 := by
      have : 0 ≤ t := by linarith [ht.1]
      nlinarith [ht.2]
    have hdiv := div_le_div_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ 2 * v)
    rw [neg_div, neg_div]; linarith
  have hconst : ∫ _t in Ioc x (x + 1 / 4), phiG v (x + 1 / 4) =
      (1 / 4 : ℝ) * phiG v (x + 1 / 4) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc]
    simp only [smul_eq_mul, show x + 1 / 4 - x = 1 / 4 by ring,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hmono := setIntegral_mono_on (integrableOn_const (by simp))
    (integrable_phiG hv).integrableOn measurableSet_Ioc hpt
  linarith

/-! ## Section 3: Shifted-Gaussian Subsolution Family & Exact Convolutions -/

/-- Effective subsolution clock `sL(τ) = τ - √τ` (`sL 16 = 12`). -/
def sL (τ : ℝ) : ℝ := τ - Real.sqrt τ

/-- Effective subsolution variance `vL(τ) = sigma2 * sL(τ)`. -/
def vL (τ : ℝ) : ℝ := sigma2 * sL τ

/-- Bramson front shift `bL(τ) = (3 / 4) * log (sL τ)`. -/
def bL (τ : ℝ) : ℝ := (3 / 4) * Real.log (sL τ)

/-- Nonlinear-killer profile `hSub(x) = (x - 1/4) + (1/4) * exp(-x)`. -/
def hSub (x : ℝ) : ℝ := (x - 1 / 4) + (1 / 4) * Real.exp (-x)

/-- Subsolution scale parameter `epsL = 10^{-7}`. -/
def epsL : ℝ := 1 / 10000000

/-- Full-line tilted subsolution profile `psiL τ z` (evaluated at `X = z + bL τ`). -/
def psiL (τ z : ℝ) : ℝ :=
  epsL * (sL τ * Real.sqrt (sL τ))⁻¹ * Real.exp (5 / Real.sqrt τ) *
    hSub (z + bL τ) * Real.exp (-((z + bL τ - 5 / 4) ^ 2) / (2 * vL τ))

/-- Truncated tilted subsolution `subG τ z = if 0 < z + bL τ then psiL τ z else 0`. -/
def subG (τ z : ℝ) : ℝ :=
  if 0 < z + bL τ then psiL τ z else 0

/-- Physical-frame subsolution `vSub τ z = exp(-2 * z) * subG τ z`. -/
def vSub (τ z : ℝ) : ℝ := Real.exp (-(2 * z)) * subG τ z

lemma sL_sixteen : sL 16 = 12 := by
  unfold sL
  have h : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]; norm_num

lemma sL_ge_twelve {τ : ℝ} (hτ : 16 ≤ τ) : 12 ≤ sL τ := by
  unfold sL
  set u := Real.sqrt τ
  have hu : 4 ≤ u := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt hτ
  have hu_sq : u ^ 2 = τ := Real.sq_sqrt (by linarith)
  nlinarith

lemma sL_pos {τ : ℝ} (hτ : 16 ≤ τ) : 0 < sL τ := by linarith [sL_ge_twelve hτ]
lemma vL_pos {τ : ℝ} (hτ : 16 ≤ τ) : 0 < vL τ := mul_pos sigma2_pos (sL_pos hτ)

lemma hSub_pos {x : ℝ} (hx : 0 < x) : 0 < hSub x := by
  unfold hSub
  have he : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  linarith

lemma hSub_le_self {x : ℝ} (hx : 0 ≤ x) : hSub x ≤ x := by
  unfold hSub
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

lemma hSub_ge_three_quarters_x {x : ℝ} (_hx : 0 ≤ x) : (3 / 4 : ℝ) * x ≤ hSub x := by
  unfold hSub
  have he : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  linarith

lemma hSub_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hSub x := by
  linarith [hSub_ge_three_quarters_x hx]

lemma subG_nonneg {τ : ℝ} (hτ : 16 ≤ τ) (z : ℝ) : 0 ≤ subG τ z := by
  unfold subG
  split_ifs with h
  · unfold psiL epsL
    have hs := sL_pos hτ
    have hh := hSub_pos h
    positivity
  · exact le_rfl

lemma vSub_nonneg {τ : ℝ} (hτ : 16 ≤ τ) (z : ℝ) : 0 ≤ vSub τ z :=
  mul_nonneg (le_of_lt (Real.exp_pos _)) (subG_nonneg hτ z)

/-- Pointwise `3/2`-exponential decay bound on `vSub`:
`vSub τ z ≤ 2 * epsL * exp(5/4) * exp(-(3/2) * (z + bL τ))` for ALL `τ ≥ 16, z : ℝ`. -/
lemma vSub_le_exp_three_halves {τ : ℝ} (hτ : 16 ≤ τ) (z : ℝ) :
    vSub τ z ≤ 2 * epsL * Real.exp (5 / 4) * Real.exp (-((3 / 2) * (z + bL τ))) := by
  unfold vSub subG
  split_ifs with hX
  · unfold psiL
    have hs_pos : 0 < sL τ := sL_pos hτ
    have hv_pos : 0 < vL τ := vL_pos hτ
    have hu4 : 4 ≤ Real.sqrt τ := by
      calc (4 : ℝ) = Real.sqrt 16 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ
    have hamp : Real.exp (5 / Real.sqrt τ) ≤ Real.exp (5 / 4) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu4)
    have hgauss : Real.exp (-((z + bL τ - 5 / 4) ^ 2) / (2 * vL τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have hcancel : Real.exp (-(2 * z)) * (sL τ * Real.sqrt (sL τ))⁻¹ =
        Real.exp (-(2 * (z + bL τ))) := by
      have hb : (sL τ * Real.sqrt (sL τ))⁻¹ = Real.exp (-(2 * bL τ)) := by
        unfold bL
        have h1 : -(2 * ((3 / 4) * Real.log (sL τ))) =
            -(Real.log (sL τ) + (1 / 2) * Real.log (sL τ)) := by ring
        rw [h1, Real.exp_neg, Real.exp_add, Real.exp_log hs_pos]
        congr 1; congr 1
        have hsq : (Real.exp ((1 / 2) * Real.log (sL τ))) ^ 2 = sL τ := by
          rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hs_pos
        exact (by rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq] :
          Real.exp ((1 / 2) * Real.log (sL τ)) = Real.sqrt (sL τ)).symm
      rw [hb, ← Real.exp_add]; congr 1; ring
    have hh_le : hSub (z + bL τ) ≤ 2 * Real.exp ((1 / 2) * (z + bL τ)) := by
      have h1 := hSub_le_self (le_of_lt hX)
      have h2 := Real.add_one_le_exp ((1 / 2) * (z + bL τ))
      linarith
    have hsplit_exp : Real.exp (-(2 * (z + bL τ))) * (2 * Real.exp ((1 / 2) * (z + bL τ))) =
        2 * Real.exp (-((3 / 2) * (z + bL τ))) := by
      calc Real.exp (-(2 * (z + bL τ))) * (2 * Real.exp ((1 / 2) * (z + bL τ)))
          = 2 * (Real.exp (-(2 * (z + bL τ))) * Real.exp ((1 / 2) * (z + bL τ))) := by ring
        _ = 2 * Real.exp (-((3 / 2) * (z + bL τ))) := by rw [← Real.exp_add]; congr 2; ring
    have heps : 0 < epsL := by unfold epsL; norm_num
    have hrew : Real.exp (-(2 * z)) *
        (epsL * (sL τ * Real.sqrt (sL τ))⁻¹ * Real.exp (5 / Real.sqrt τ) *
          hSub (z + bL τ) * Real.exp (-((z + bL τ - 5 / 4) ^ 2) / (2 * vL τ))) =
        epsL * (Real.exp (-(2 * z)) * (sL τ * Real.sqrt (sL τ))⁻¹) * hSub (z + bL τ) *
          (Real.exp (5 / Real.sqrt τ) * Real.exp (-((z + bL τ - 5 / 4) ^ 2) / (2 * vL τ))) := by
      ring
    rw [hrew, hcancel]
    have h1 : Real.exp (5 / Real.sqrt τ) * Real.exp (-((z + bL τ - 5 / 4) ^ 2) / (2 * vL τ)) ≤
        Real.exp (5 / 4) := by
      have := mul_le_of_le_one_right (le_of_lt (Real.exp_pos (5 / Real.sqrt τ))) hgauss
      linarith
    have h2 : epsL * Real.exp (-(2 * (z + bL τ))) * hSub (z + bL τ) ≤
        epsL * (2 * Real.exp (-((3 / 2) * (z + bL τ)))) := by
      rw [← hsplit_exp, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hh_le (le_of_lt (Real.exp_pos _))) (le_of_lt heps)
    have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
    linarith
  · rw [mul_zero]; unfold epsL; positivity

lemma vSub_le_one {τ : ℝ} (hτ : 16 ≤ τ) (z : ℝ) : vSub τ z ≤ 1 := by
  by_cases hX : 0 < z + bL τ
  · have h1 := vSub_le_exp_three_halves hτ z
    have he1 : Real.exp (-((3 / 2) * (z + bL τ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have he2 : Real.exp (5 / 4 : ℝ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    have he3 : Real.exp (5 / 4 : ℝ) < 8 := by linarith [exp_2_lt]
    have heps : 2 * epsL * Real.exp (5 / 4) < 1 := by unfold epsL; linarith
    have h2 := mul_le_of_le_one_right (by unfold epsL; positivity :
      0 ≤ 2 * epsL * Real.exp (5 / 4)) he1
    linarith
  · unfold vSub subG; split_ifs; norm_num

lemma vSub_measurable (τ : ℝ) : Measurable (vSub τ) := by
  unfold vSub subG psiL hSub
  refine (Continuous.measurable (by fun_prop)).mul ?_
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_id.add measurable_const))
    (Continuous.measurable (by fun_prop)) measurable_const

/-- Exact full-line convolution of Term 1: `(x - 1/4) * exp(-(x - 5/4)^2 / (2*v))`. -/
lemma term1_full_conv {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ∫ s : ℝ, (x - s - 1 / 4) * Real.exp (-((x - s - 5 / 4) ^ 2) / (2 * v)) * phiSigma s =
      (v / (v + sigma2)) * Real.sqrt (v / (v + sigma2)) *
        ((x - 1 / 4) + sigma2 / v) * Real.exp (-((x - 5 / 4) ^ 2) / (2 * (v + sigma2))) := by
  set w : ℝ := x - 5 / 4
  have hrew : (fun s : ℝ =>
      (x - s - 1 / 4) * Real.exp (-((x - s - 5 / 4) ^ 2) / (2 * v)) * phiSigma s) =
      fun s : ℝ =>
        (w - s) * Real.exp (-((w - s) ^ 2) / (2 * v)) * phiSigma s +
          Real.exp (-((w - s) ^ 2) / (2 * v)) * phiSigma s := by
    ext s; dsimp only [w]; rw [show x - s - 5 / 4 = x - 5 / 4 - s by ring]; ring
  have hi1 : Integrable (fun s : ℝ =>
      (w - s) * Real.exp (-((w - s) ^ 2) / (2 * v)) * phiSigma s) volume := by
    have hb : 0 < (2 * v)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
    have h1 := ((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_left w)
    refine (h1.const_mul (Real.sqrt (2 * Real.pi) * sigma)⁻¹).mono'
      (Continuous.aestronglyMeasurable (by unfold phiSigma; fun_prop)) (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _)),
        abs_of_nonneg (phiSigma_nonneg _)]
    unfold phiSigma
    have he1 : Real.exp (-(s ^ 2) / (2 * sigma2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (by linarith [sigma2_pos]))
    have heq : Real.exp (-(2 * v)⁻¹ * (w - s) ^ 2) =
        Real.exp (-((w - s) ^ 2) / (2 * v)) := by congr 1; ring
    simp only [Real.norm_eq_abs, norm_mul,
      abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    rw [heq]
    have hbase : 0 ≤ (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
        (|w - s| * Real.exp (-((w - s) ^ 2) / (2 * v))) := by
      have := sigma_pos; positivity
    have hmul := mul_le_of_le_one_right hbase he1
    linarith [show |w - s| * Real.exp (-((w - s) ^ 2) / (2 * v)) *
        ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(s ^ 2) / (2 * sigma2))) =
        (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * (|w - s| * Real.exp (-((w - s) ^ 2) / (2 * v))) *
          Real.exp (-(s ^ 2) / (2 * sigma2)) by ring]
  have hi2 : Integrable (fun s : ℝ =>
      Real.exp (-((w - s) ^ 2) / (2 * v)) * phiSigma s) volume := by
    refine integrable_phiSigma.mono'
      (Continuous.aestronglyMeasurable (by unfold phiSigma; fun_prop))
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (phiSigma_nonneg _))]
    exact mul_le_of_le_one_left (phiSigma_nonneg _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)))
  rw [hrew, MeasureTheory.integral_add hi1 hi2, gaussian_deriv_conv hv w, gaussian_plain_conv hv w]
  have hvs : 0 < v + sigma2 := by linarith [sigma2_pos]
  have halg : (v / (v + sigma2)) * Real.sqrt (v / (v + sigma2)) * w +
      Real.sqrt (v / (v + sigma2)) =
      (v / (v + sigma2)) * Real.sqrt (v / (v + sigma2)) * ((x - 1 / 4) + sigma2 / v) := by
    dsimp only [w]; field_simp [ne_of_gt hv, ne_of_gt hvs]; ring
  calc (v / (v + sigma2)) * Real.sqrt (v / (v + sigma2)) * w *
          Real.exp (-(w ^ 2) / (2 * (v + sigma2))) +
        Real.sqrt (v / (v + sigma2)) * Real.exp (-(w ^ 2) / (2 * (v + sigma2)))
      = ((v / (v + sigma2)) * Real.sqrt (v / (v + sigma2)) * w +
          Real.sqrt (v / (v + sigma2))) * Real.exp (-(w ^ 2) / (2 * (v + sigma2))) := by ring
    _ = _ := by rw [halg]

/-- Exact full-line convolution of Term 2: `(1/4) * exp(-x) * exp(-(x - 5/4)^2 / (2*v))`. -/
lemma term2_full_conv {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ∫ s : ℝ, (1 / 4 : ℝ) * Real.exp (-(x - s)) *
        Real.exp (-((x - s - 5 / 4) ^ 2) / (2 * v)) * phiSigma s =
      (1 / 4 : ℝ) * Real.sqrt (v / (v + sigma2)) *
        Real.exp (-x + (sigma2 / (v + sigma2)) * (x - 5 / 4) +
          (sigma2 / 2) * (v / (v + sigma2))) *
        Real.exp (-((x - 5 / 4) ^ 2) / (2 * (v + sigma2))) := by
  have hvs : 0 < v + sigma2 := by linarith [sigma2_pos]
  set w : ℝ := x - 5 / 4
  have hrew : (fun s : ℝ => (1 / 4 : ℝ) * Real.exp (-(x - s)) *
        Real.exp (-((x - s - 5 / 4) ^ 2) / (2 * v)) * phiSigma s) =
      fun s : ℝ =>
        ((1 / 4 : ℝ) * Real.exp (-(5 / 4) + v / 2)) *
          (Real.exp (-(((w + v) - s) ^ 2) / (2 * v)) * phiSigma s) := by
    ext s
    have hexp : -(x - s) + (-((x - s - 5 / 4) ^ 2) / (2 * v)) =
        (-(5 / 4) + v / 2) + (-(((w + v) - s) ^ 2) / (2 * v)) := by
      dsimp only [w]; field_simp [ne_of_gt hv]; ring
    calc (1 / 4 : ℝ) * Real.exp (-(x - s)) *
            Real.exp (-((x - s - 5 / 4) ^ 2) / (2 * v)) * phiSigma s
        = (1 / 4 : ℝ) * (Real.exp (-(x - s)) * Real.exp (-((x - s - 5 / 4) ^ 2) / (2 * v))) *
            phiSigma s := by ring
      _ = (1 / 4 : ℝ) * Real.exp (-(x - s) + (-((x - s - 5 / 4) ^ 2) / (2 * v))) *
            phiSigma s := by rw [Real.exp_add]
      _ = _ := by rw [hexp, Real.exp_add]; ring
  rw [hrew, MeasureTheory.integral_const_mul, gaussian_plain_conv hv (w + v)]
  have hexp2 : (-(5 / 4) + v / 2) + (-((w + v) ^ 2) / (2 * (v + sigma2))) =
      (-x + (sigma2 / (v + sigma2)) * w + (sigma2 / 2) * (v / (v + sigma2))) +
        (-(w ^ 2) / (2 * (v + sigma2))) := by
    dsimp only [w]; field_simp [ne_of_gt hvs]; ring
  calc (1 / 4 : ℝ) * Real.exp (-(5 / 4) + v / 2) *
          (Real.sqrt (v / (v + sigma2)) * Real.exp (-((w + v) ^ 2) / (2 * (v + sigma2))))
      = (1 / 4 : ℝ) * Real.sqrt (v / (v + sigma2)) *
          (Real.exp (-(5 / 4) + v / 2) * Real.exp (-((w + v) ^ 2) / (2 * (v + sigma2)))) := by ring
    _ = (1 / 4 : ℝ) * Real.sqrt (v / (v + sigma2)) *
          Real.exp ((-(5 / 4) + v / 2) + (-((w + v) ^ 2) / (2 * (v + sigma2)))) := by
        rw [← Real.exp_add]
    _ = _ := by rw [hexp2, Real.exp_add]; ring

/-! ## Section 4: Uniform Negative-Halfline Boundary Integral Bound (`≤ 0`) -/

/-- Piecewise convex upper bound on `hSub(t)` for `t ≤ 0`, changing sign at exact `t = -2`. -/
def hSubUb (t : ℝ) : ℝ :=
  if -2 ≤ t then hSub t else (1 / 4) * Real.exp (-t)

lemma hSub_convex : ConvexOn ℝ Set.univ hSub := by
  have hlin : ConvexOn ℝ Set.univ (fun t : ℝ => t - 1 / 4) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]; nlinarith
  have hexp : ConvexOn ℝ Set.univ (fun t : ℝ => (1 / 4 : ℝ) * Real.exp (-t)) := by
    have h1 : ConvexOn ℝ Set.univ (fun t : ℝ => Real.exp (-t)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have hc := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
      simp only [smul_eq_mul] at hc ⊢
      have heq : -(a * x + b * y) = a * (-x) + b * (-y) := by ring
      rw [heq]; exact hc
    exact h1.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  exact (hlin.add hexp).congr fun _ _ => rfl

lemma hSub_le_of_Icc {a b c t : ℝ} (hab : a < b) (hat : a ≤ t) (htb : t ≤ b)
    (ha : hSub a ≤ c) (hb : hSub b ≤ c) : hSub t ≤ c := by
  set lam : ℝ := (b - t) / (b - a)
  set mu : ℝ := (t - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hlam : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hba)
  have hmu : 0 ≤ mu := div_nonneg (by linarith) (le_of_lt hba)
  have hsum : lam + mu = 1 := by dsimp only [lam, mu]; field_simp [ne_of_gt hba]; ring
  have hcomb : lam * a + mu * b = t := by dsimp only [lam, mu]; field_simp [ne_of_gt hba]; ring
  have hc := hSub_convex.2 (Set.mem_univ a) (Set.mem_univ b) hlam hmu hsum
  simp only [smul_eq_mul] at hc; rw [hcomb] at hc
  have h1 := mul_le_mul_of_nonneg_left ha hlam
  have h2 := mul_le_mul_of_nonneg_left hb hmu
  have h3 : lam * c + mu * c = c := by rw [← add_mul, hsum, one_mul]
  linarith

lemma hSub_at_neg_two : hSub (-2) ≤ 0 := by
  unfold hSub; norm_num; linarith [exp_2_lt]

lemma hSub_at_neg_one : hSub (-1) ≤ -(1 / 6) := by
  unfold hSub; norm_num; linarith [exp_1_gt_lt.2]

lemma hSub_at_neg_quarter : hSub (-(1 / 4)) ≤ -(1 / 6) := by
  unfold hSub
  have he : Real.exp (1 / 4 : ℝ) ≤ (1 - 1 / 4 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
  norm_num at he ⊢; linarith

lemma hSub_le_hSubUb {t : ℝ} (_ht : t ≤ 0) : hSub t ≤ hSubUb t := by
  unfold hSubUb
  split_ifs with h
  · exact le_rfl
  · unfold hSub; linarith

lemma hSubUb_nonpos {t : ℝ} (hlo : -2 ≤ t) (hhi : t ≤ 0) : hSubUb t ≤ 0 := by
  unfold hSubUb; rw [ite_eq_left_iff.mpr (fun hn => absurd hlo hn)]
  have h0 : hSub 0 = 0 := by unfold hSub; norm_num
  exact hSub_le_of_Icc (by norm_num) hlo hhi hSub_at_neg_two (by linarith)

lemma hSubUb_pos_left {t : ℝ} (ht : t < -2) : 0 ≤ hSubUb t := by
  unfold hSubUb; split_ifs with h
  · linarith
  · positivity

lemma integrableOn_hSubUb_gauss (X0 : ℝ) :
    IntegrableOn (fun t : ℝ => hSubUb t * Real.exp (-((X0 - t) ^ 2) / (2 * sigma2)))
      (Iic 0) volume := by
  have hs2 := sigma2_pos
  have hdom : Integrable (fun t : ℝ =>
      ((1 / 4) * Real.exp (-t) + (|t| + 1 / 4)) *
        Real.exp (-((X0 - t) ^ 2) / (2 * sigma2))) volume := by
    have hb : 0 < (2 * sigma2)⁻¹ := inv_pos.mpr (mul_pos two_pos hs2)
    have hg : Integrable (fun t : ℝ => Real.exp (-((X0 - t) ^ 2) / (2 * sigma2))) volume := by
      refine ((integrable_exp_neg_mul_sq hb).comp_sub_right X0).congr (ae_of_all _ fun t => ?_)
      dsimp only; congr 1; ring
    have he : Integrable (fun t : ℝ =>
        Real.exp (-t) * Real.exp (-((X0 - t) ^ 2) / (2 * sigma2))) volume := by
      have h1 := ((integrable_exp_neg_mul_sq hb).comp_sub_right (X0 - sigma2)).const_mul
        (Real.exp (-X0 + sigma2 / 2))
      refine h1.congr (ae_of_all _ fun t => ?_)
      dsimp only
      have hexp : -t + (-((X0 - t) ^ 2) / (2 * sigma2)) =
          (-X0 + sigma2 / 2) + (-((2 * sigma2)⁻¹) * (t - (X0 - sigma2)) ^ 2) := by
        field_simp [ne_of_gt hs2]; ring
      rw [← Real.exp_add, ← Real.exp_add, hexp]
    have hm : Integrable (fun t : ℝ =>
        |t| * Real.exp (-((X0 - t) ^ 2) / (2 * sigma2))) volume := by
      have h1 := ((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_right X0)
      have h2 := hg.const_mul |X0|
      refine (h1.add h2).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_of_lt (Real.exp_pos _)))]
      simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      have htri : |t| ≤ |t - X0| + |X0| := by simpa using abs_add_le (t - X0) X0
      have heq : Real.exp (-(2 * sigma2)⁻¹ * (t - X0) ^ 2) =
          Real.exp (-((X0 - t) ^ 2) / (2 * sigma2)) := by congr 1; ring
      rw [heq]; nlinarith [Real.exp_pos (-((X0 - t) ^ 2) / (2 * sigma2))]
    refine ((he.const_mul (1 / 4)).add (hm.add (hg.const_mul (1 / 4)))).congr
      (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply]; ring
  refine hdom.integrableOn.mono' ?_
    ((ae_restrict_iff' measurableSet_Iic).mpr (ae_of_all _ fun t _ht => ?_))
  · unfold hSubUb hSub
    refine (Measurable.ite measurableSet_Ici (Continuous.measurable (by fun_prop))
      (Continuous.measurable (by fun_prop))).mul (Continuous.measurable (by fun_prop))
      |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
    unfold hSubUb
    split_ifs with h
    · unfold hSub
      have h1 : |(t - 1 / 4) + (1 / 4) * Real.exp (-t)| ≤
          |t - 1 / 4| + |(1 / 4) * Real.exp (-t)| := abs_add_le _ _
      have h2 : |t - 1 / 4| ≤ |t| + 1 / 4 := by
        have := abs_sub t (1 / 4 : ℝ); norm_num at this; exact this
      have h3 : |(1 / 4 : ℝ) * Real.exp (-t)| = (1 / 4) * Real.exp (-t) :=
        abs_of_nonneg (by positivity)
      linarith
    · rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg t]

/-- **Core Negative-Halfline Boundary Integral Bound at `X0 = -1/4`:**
`∫ t in Iic 0, hSubUb t * exp(-(-1/4 - t)^2 / (2*sigma2)) ≤ 0` (`-1/24 + 1/160 < 0`). -/
lemma hSubUb_bdry_integral_nonpos :
    ∫ t in Iic (0 : ℝ), hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) ≤ 0 := by
  have hint := integrableOn_hSubUb_gauss (-(1 / 4))
  -- Split Iic 0 into Iic (-2) and Ioc (-2) 0
  have hunion : Iic (0 : ℝ) = Iic (-2 : ℝ) ∪ Ioc (-2 : ℝ) 0 := by
    ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h
      by_cases h2 : t ≤ -2
      · exact Or.inl h2
      · exact Or.inr ⟨not_le.mp h2, h⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  have hdisj : Disjoint (Iic (-2 : ℝ)) (Ioc (-2 : ℝ) 0) :=
    Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1 h2.1
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set (fun t ht => by simp only [Set.mem_Iic] at ht ⊢; linarith))
      (hint.mono_set (fun t ht => ht.2))]
  -- Part 1: Upper bound on negative region Ioc (-2) 0 by single rectangle Ioc (-1) (-1/4)
  have hneg_ub : ∫ t in Ioc (-2 : ℝ) 0,
      hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) ≤ -(1 / 24) := by
    have hsub : Ioc (-1 : ℝ) (-(1 / 4)) ⊆ Ioc (-2 : ℝ) 0 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hge_neg : ∫ t in Ioc (-1 : ℝ) (-(1 / 4)),
          -(hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2))) ≤
        ∫ t in Ioc (-2 : ℝ) 0,
          -(hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2))) :=
      setIntegral_mono_set (hint.mono_set (fun t ht => ht.2)).neg
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => by
          change 0 ≤ -(hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)))
          have := hSubUb_nonpos (le_of_lt ht.1) ht.2
          have := Real.exp_pos (-((-(1 / 4) - t) ^ 2) / (2 * sigma2))
          nlinarith))
        (Eventually.of_forall hsub)
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg] at hge_neg
    have hpt : ∀ t ∈ Ioc (-1 : ℝ) (-(1 / 4)),
        hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) ≤ -(1 / 18) := by
      intro t ht
      have hlo : -2 ≤ t := by linarith [ht.1]
      have hh : hSubUb t ≤ -(1 / 6) := by
        unfold hSubUb; rw [ite_eq_left_iff.mpr (fun hn => absurd hlo hn)]
        exact hSub_le_of_Icc (by norm_num) (le_of_lt ht.1) ht.2 hSub_at_neg_one hSub_at_neg_quarter
      have he : (1 / 3 : ℝ) ≤ Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) := by
        have hsq : (-(1 / 4) - t) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
          have : 0 ≤ -(1 / 4) - t := by linarith [ht.2]
          have : -(1 / 4) - t ≤ 3 / 4 := by linarith [ht.1]
          nlinarith
        have hdiv : (-(1 / 4) - t) ^ 2 / (2 * sigma2) ≤ 1 := by
          have hs := sigma2_gt
          have h1 := div_le_div_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ 2 * sigma2)
          have h2 : (3 / 4 : ℝ) ^ 2 / (2 * sigma2) < 1 := by
            rw [div_lt_one (by linarith)]; linarith
          linarith
        have he1 : Real.exp (-1 : ℝ) ≤ Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) := by
          apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
        have h3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg]
          have := inv_strictAnti₀ (Real.exp_pos 1) (by linarith [exp_1_gt_lt.2] : Real.exp 1 < 3)
          linarith
        linarith
      nlinarith
    have hconst : ∫ _t in Ioc (-1 : ℝ) (-(1 / 4)), (-(1 / 18) : ℝ) = -(1 / 24) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc]
      simp only [smul_eq_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ -(1 / 4) - (-1 : ℝ))]
      norm_num
    have hmono := setIntegral_mono_on
      (hint.mono_set (fun t ht => by simp only [Set.mem_Iic, Set.mem_Ioc] at ht ⊢; linarith [ht.2]))
      (integrableOn_const (by simp)) measurableSet_Ioc hpt
    linarith
  -- Part 2: Upper bound on positive tail Iic (-2) by 1/160
  have hpos_ub : ∫ t in Iic (-2 : ℝ),
      hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) ≤ 1 / 160 := by
    have hpt : ∀ t ∈ Iic (-2 : ℝ),
        hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) ≤
          ((1 / 4) * Real.exp (-(24 / 10) + 8)) * Real.exp (4 * t) := by
      intro t ht
      have ht2 : t ≤ -2 := ht
      have hh_ub : hSubUb t ≤ (1 / 4) * Real.exp (-t) := by
        unfold hSubUb; split_ifs with h
        · unfold hSub; linarith
        · exact le_rfl
      have hsq : (49 / 16 : ℝ) + (7 / 2) * (-2 - t) ≤ (-(1 / 4) - t) ^ 2 := by
        have : -(1 / 4) - t = 7 / 4 + (-2 - t) := by ring
        nlinarith
      have hs_lt := sigma2_lt
      have hs_pos := sigma2_pos
      have hdiv := div_le_div_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ 2 * sigma2)
      have hc1 : (44 / 10 : ℝ) ≤ (49 / 16) / (2 * sigma2) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hc2 : (5 : ℝ) ≤ (7 / 2) / (2 * sigma2) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hexp_le : -t + (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) ≤ (-(24 / 10) + 8) + 4 * t := by
        have hstep : (44 / 10 : ℝ) + 5 * (-2 - t) ≤
            (49 / 16 + (7 / 2) * (-2 - t)) / (2 * sigma2) := by
          rw [add_div, mul_div_right_comm]
          have : 5 * (-2 - t) ≤ (7 / 2) / (2 * sigma2) * (-2 - t) :=
            mul_le_mul_of_nonneg_right hc2 (by linarith)
          linarith
        rw [neg_div]; linarith
      calc hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2))
          ≤ (1 / 4 : ℝ) * Real.exp (-t) * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) :=
            mul_le_mul_of_nonneg_right hh_ub (le_of_lt (Real.exp_pos _))
        _ = (1 / 4 : ℝ) * Real.exp (-t + (-((-(1 / 4) - t) ^ 2) / (2 * sigma2))) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ (1 / 4 : ℝ) * Real.exp ((-(24 / 10) + 8) + 4 * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        _ = _ := by rw [Real.exp_add]; ring
    have hint_dom : IntegrableOn (fun t : ℝ =>
        ((1 / 4) * Real.exp (-(24 / 10) + 8)) * Real.exp (4 * t)) (Iic (-2)) volume :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 4) (-2)).const_mul _
    have hmono := setIntegral_mono_on
      (hint.mono_set (fun t ht => by simp only [Set.mem_Iic] at ht ⊢; linarith))
      hint_dom measurableSet_Iic hpt
    have heval : ∫ t in Iic (-2 : ℝ),
        ((1 / 4) * Real.exp (-(24 / 10) + 8)) * Real.exp (4 * t) =
        (1 / 16 : ℝ) * Real.exp (-(24 / 10)) := by
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 4) (-2)]
      have heq : Real.exp (-(24 / 10) + 8) * Real.exp (4 * (-2)) = Real.exp (-(24 / 10)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 / 4 : ℝ) * Real.exp (-(24 / 10) + 8) * (Real.exp (4 * (-2)) / 4)
          = (1 / 16 : ℝ) * (Real.exp (-(24 / 10) + 8) * Real.exp (4 * (-2))) := by ring
        _ = _ := by rw [heq]
    have h24 : Real.exp (-(24 / 10 : ℝ)) < 1 / 10 := by
      rw [Real.exp_neg]
      have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 10) exp_24_gt
      linarith
    linarith
  linarith

/-- **Universal Truncated-to-Full-Line Convolution Lower Bound:**
For ANY `τ ≥ 16` and ANY `X_arg ≥ -(1 / 4)`, the truncated half-line convolution of `hSub`
is `≥` the full-line convolution with `phiSigma`. -/
lemma truncated_ge_full_conv {τ : ℝ} (hτ : 16 ≤ τ) {X_arg : ℝ} (hXa : -(1 / 4) ≤ X_arg) :
    ∫ s : ℝ, hSub (X_arg - s) * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s ≤
      ∫ s : ℝ, (if 0 < X_arg - s then
          hSub (X_arg - s) * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) else 0) *
        phiSigma s := by
  have hv : 0 < vL τ := vL_pos hτ
  have hs2 : 0 < sigma2 := sigma2_pos
  -- Rewrite both integrals via substitution t = X_arg - s!
  set f : ℝ → ℝ := fun t =>
    hSub t * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma (X_arg - t)
  have hsub_full : (∫ s : ℝ, hSub (X_arg - s) *
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s) = ∫ t : ℝ, f t := by
    have h := MeasureTheory.integral_sub_left_eq_self f volume X_arg
    rw [← h]; congr 1; ext s; dsimp only [f]; rw [show X_arg - (X_arg - s) = s by ring]
  have hsub_trunc : (∫ s : ℝ, (if 0 < X_arg - s then
        hSub (X_arg - s) * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) else 0) *
        phiSigma s) = ∫ t in Ioi (0 : ℝ), f t := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun t : ℝ => (Ioi (0 : ℝ)).indicator f t) volume X_arg
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← h]
    congr 1; ext s
    by_cases hs : 0 < X_arg - s
    · split_ifs
      simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hs), f,
        show X_arg - (X_arg - s) = s by ring]
    · split_ifs
      simp only [zero_mul, Set.indicator_of_notMem (show X_arg - s ∉ Ioi (0 : ℝ) from hs)]
  rw [hsub_full, hsub_trunc]
  -- Integrability of f on ℝ (sum of Term 1 + Term 2 shifted!)
  have hint_f : Integrable f volume := by
    have hdom : Integrable (fun t : ℝ =>
        ((|t - 5 / 4| + 1) * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) +
          (1 / 4) * Real.exp (-t) * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ))) *
          phiSigma (X_arg - t)) volume := by
      have hb : 0 < (2 * vL τ)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
      have h1 : Integrable (fun t : ℝ =>
          |t - 5 / 4| * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) *
            phiSigma (X_arg - t)) volume := by
        have ha := ((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_right (5 / 4)).const_mul
          (Real.sqrt (2 * Real.pi) * sigma)⁻¹
        refine ha.mono' (Continuous.aestronglyMeasurable (by unfold phiSigma; fun_prop))
          (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (abs_nonneg _),
            abs_of_nonneg (le_of_lt (Real.exp_pos _)), abs_of_nonneg (phiSigma_nonneg _)]
        unfold phiSigma
        have he1 : Real.exp (-((X_arg - t) ^ 2) / (2 * sigma2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
        simp only [norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (le_of_lt (Real.exp_pos _))]
        have heq : Real.exp (-(2 * vL τ)⁻¹ * (t - 5 / 4) ^ 2) =
            Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) := by congr 1; ring
        rw [heq]
        have hbase : 0 ≤ (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            (|t - 5 / 4| * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ))) := by
          have := sigma_pos; positivity
        linarith [mul_le_of_le_one_right hbase he1,
          show |t - 5 / 4| * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) *
              ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
                Real.exp (-((X_arg - t) ^ 2) / (2 * sigma2))) =
            (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
              (|t - 5 / 4| * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ))) *
              Real.exp (-((X_arg - t) ^ 2) / (2 * sigma2)) by ring]
      have h2 : Integrable (fun t : ℝ =>
          Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma (X_arg - t)) volume := by
        refine (integrable_phiSigma.comp_sub_left X_arg).mono'
          (Continuous.aestronglyMeasurable (by unfold phiSigma; fun_prop)) (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (phiSigma_nonneg _))]
        exact mul_le_of_le_one_left (phiSigma_nonneg _)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)))
      have h3 : Integrable (fun t : ℝ =>
          (1 / 4) * Real.exp (-t) * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) *
            phiSigma (X_arg - t)) volume := by
        have ha := ((integrable_exp_neg_mul_sq hb).comp_sub_right (5 / 4 - vL τ)).const_mul
          ((1 / 4) * Real.exp (-(5 / 4) + vL τ / 2) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹)
        refine ha.mono' (Continuous.aestronglyMeasurable (by unfold phiSigma; fun_prop))
          (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by have := phiSigma_nonneg (X_arg - t); positivity)]
        have hexp : -t + (-((t - 5 / 4) ^ 2) / (2 * vL τ)) =
            (-(5 / 4) + vL τ / 2) + (-(2 * vL τ)⁻¹ * (t - (5 / 4 - vL τ)) ^ 2) := by
          field_simp [ne_of_gt hv]; ring
        have hrew : (1 / 4) * Real.exp (-t) * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) =
            (1 / 4) * Real.exp (-(5 / 4) + vL τ / 2) *
              Real.exp (-(2 * vL τ)⁻¹ * (t - (5 / 4 - vL τ)) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add]; ring
        rw [hrew]; unfold phiSigma
        have he1 : Real.exp (-((X_arg - t) ^ 2) / (2 * sigma2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
        have hbase : 0 ≤ (1 / 4) * Real.exp (-(5 / 4) + vL τ / 2) *
            (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            Real.exp (-(2 * vL τ)⁻¹ * (t - (5 / 4 - vL τ)) ^ 2) := by
          have := sigma_pos; positivity
        linarith [mul_le_of_le_one_right hbase he1,
          show (1 / 4) * Real.exp (-(5 / 4) + vL τ / 2) *
              Real.exp (-(2 * vL τ)⁻¹ * (t - (5 / 4 - vL τ)) ^ 2) *
              ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
                Real.exp (-((X_arg - t) ^ 2) / (2 * sigma2))) =
            (1 / 4) * Real.exp (-(5 / 4) + vL τ / 2) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
              Real.exp (-(2 * vL τ)⁻¹ * (t - (5 / 4 - vL τ)) ^ 2) *
              Real.exp (-((X_arg - t) ^ 2) / (2 * sigma2)) by ring]
      refine ((h1.add h2).add h3).congr (ae_of_all _ fun t => ?_)
      simp only [Pi.add_apply]; ring
    refine hdom.mono'
      (Continuous.aestronglyMeasurable (by dsimp only [f]; unfold hSub phiSigma; fun_prop))
      (ae_of_all _ fun t => ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _)),
        abs_of_nonneg (phiSigma_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (phiSigma_nonneg _)
    have htri : |hSub t| ≤ |t - 5 / 4| + 1 + (1 / 4) * Real.exp (-t) := by
      unfold hSub
      have h1 : |(t - 1 / 4) + (1 / 4) * Real.exp (-t)| ≤
          |t - 1 / 4| + |(1 / 4) * Real.exp (-t)| := abs_add_le _ _
      have h2 : |t - 1 / 4| ≤ |t - 5 / 4| + 1 := by
        have := abs_add_le (t - 5 / 4) (1 : ℝ)
        norm_num at this
        rwa [show t - 5 / 4 + 1 = t - 1 / 4 by ring] at this
      have h3 : |(1 / 4 : ℝ) * Real.exp (-t)| = (1 / 4) * Real.exp (-t) :=
        abs_of_nonneg (by positivity)
      linarith
    have he := Real.exp_pos (-((t - 5 / 4) ^ 2) / (2 * vL τ))
    nlinarith
  -- Split ℝ = Iic 0 ∪ Ioi 0, so it suffices to show ∫_{Iic 0} f ≤ 0!
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint_f
  rw [Set.compl_Iic] at hsplit
  suffices hneg : ∫ t in Iic (0 : ℝ), f t ≤ 0 by linarith
  -- Pointwise dominate f(t) on Iic 0 by K_tot * hSubUb t * exp(-(-1/4 - t)^2 / (2*sigma2))!
  set cGauss : ℝ := Real.exp (-((-2 - 5 / 4) ^ 2) / (2 * vL τ))
  set Kshift : ℝ := Real.exp (((-(1 / 4) - (-2)) ^ 2 - (X_arg - (-2)) ^ 2) / (2 * sigma2))
  set Ktot : ℝ := (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * cGauss * Kshift
  have hK_pos : 0 < Ktot := by have := sigma_pos; positivity
  have hpt : ∀ t ∈ Iic (0 : ℝ),
      f t ≤ Ktot * (hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2))) := by
    intro t ht
    have ht0 : t ≤ 0 := ht
    -- Step A: hSub t ≤ hSubUb t
    have h1 : f t ≤ hSubUb t * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma (X_arg - t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hSub_le_hSubUb ht0) (le_of_lt (Real.exp_pos _)))
        (phiSigma_nonneg _)
    -- Step B: exp(-(t - 5/4)^2 / (2*vL)) vs cGauss (sign-change at t = -2!)
    have h2 : hSubUb t * Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) ≤ cGauss * hSubUb t := by
      by_cases h2t : -2 ≤ t
      · have hnp := hSubUb_nonpos h2t ht0
        have he : cGauss ≤ Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) := by
          dsimp only [cGauss]; apply Real.exp_le_exp.mpr
          have hsq : (t - 5 / 4) ^ 2 ≤ (-2 - 5 / 4 : ℝ) ^ 2 := by nlinarith
          have := div_le_div_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ 2 * vL τ)
          rw [neg_div, neg_div]; linarith
        nlinarith
      · have hnn := hSubUb_pos_left (not_le.mp h2t)
        have he : Real.exp (-((t - 5 / 4) ^ 2) / (2 * vL τ)) ≤ cGauss := by
          dsimp only [cGauss]; apply Real.exp_le_exp.mpr
          have hsq : (-2 - 5 / 4 : ℝ) ^ 2 ≤ (t - 5 / 4) ^ 2 := by nlinarith
          have := div_le_div_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ 2 * vL τ)
          rw [neg_div, neg_div]; linarith
        nlinarith
    -- Step C: Compare shifted Gaussians with sign-change at t = -2
    have hratio : Real.exp (-((X_arg - t) ^ 2) / (2 * sigma2)) =
        Kshift * Real.exp ((X_arg + 1 / 4) * (t + 2) / sigma2) *
          Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) := by
      dsimp only [Kshift]; rw [← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [ne_of_gt hs2]; ring
    have h3 : hSubUb t * Real.exp (-((X_arg - t) ^ 2) / (2 * sigma2)) ≤
        Kshift * (hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2))) := by
      rw [hratio]
      by_cases h2t : -2 ≤ t
      · have hnp := hSubUb_nonpos h2t ht0
        have he : 1 ≤ Real.exp ((X_arg + 1 / 4) * (t + 2) / sigma2) :=
          Real.one_le_exp (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hs2))
        have hbase : 0 ≤ (-hSubUb t) * Kshift *
            Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) := by
          have : 0 ≤ -hSubUb t := by linarith
          positivity
        have hm := le_mul_of_one_le_right hbase he
        linarith
      · have hnn := hSubUb_pos_left (not_le.mp h2t)
        have he : Real.exp ((X_arg + 1 / 4) * (t + 2) / sigma2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (le_of_lt hs2))
        have hbase : 0 ≤ hSubUb t * Kshift *
            Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)) := by positivity
        have hm := mul_le_of_le_one_right hbase he
        linarith
    have h2' := mul_le_mul_of_nonneg_right h2 (phiSigma_nonneg (X_arg - t))
    have hpref_nn : 0 ≤ (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * cGauss := by
      have := sigma_pos; dsimp only [cGauss]; positivity
    have h3' := mul_le_mul_of_nonneg_left h3 hpref_nn
    have hrew_l : cGauss * hSubUb t * phiSigma (X_arg - t) =
        (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * cGauss *
          (hSubUb t * Real.exp (-((X_arg - t) ^ 2) / (2 * sigma2))) := by
      unfold phiSigma; ring
    have hrew_r : (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * cGauss *
          (Kshift * (hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2)))) =
        Ktot * (hSubUb t * Real.exp (-((-(1 / 4) - t) ^ 2) / (2 * sigma2))) := by
      dsimp only [Ktot]; ring
    linarith
  have hmono := setIntegral_mono_on hint_f.integrableOn
    ((integrableOn_hSubUb_gauss (-(1 / 4))).const_mul Ktot) measurableSet_Iic hpt
  rw [MeasureTheory.integral_const_mul] at hmono
  linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK_pos) hSubUb_bdry_integral_nonpos]

/-! ## Section 5: Closed-Form Two-Term Subsolution Step & Nonlinear Absorption -/

/-- Exact step-shift upper bound `delta = bL(τ+1) - bL(τ) < 3 / (4 * sL τ)` and `≤ 1 / 4`. -/
lemma deltaL_bounds {τ : ℝ} (hτ : 16 ≤ τ) :
    0 < bL (τ + 1) - bL τ ∧
    bL (τ + 1) - bL τ < (3 / 4) / sL τ ∧
    bL (τ + 1) - bL τ ≤ 1 / 16 := by
  set u := Real.sqrt τ
  set w := Real.sqrt (τ + 1)
  have hu4 : 4 ≤ u := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt hτ
  have hu_sq : u ^ 2 = τ := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = τ + 1 := Real.sq_sqrt (by linarith)
  have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
  have hwu_pos : 0 < w - u := by nlinarith only [hu_sq, hw_sq, hu4, hw_nn]
  have hwu_lt : w - u < 1 / 8 := by
    have : (w - u) * (w + u) = 1 := by nlinarith only [hu_sq, hw_sq]
    have : 8 < w + u := by nlinarith only [hu4, hwu_pos]
    nlinarith only [this, ‹(w - u) * (w + u) = 1›]
  have hs0_ge : 12 ≤ sL τ := sL_ge_twelve hτ
  have hs0_pos : 0 < sL τ := by linarith
  have hs_diff : sL (τ + 1) - sL τ = 1 - (w - u) := by unfold sL; dsimp only [u, w]; ring
  have hs1_gt : sL τ < sL (τ + 1) := by linarith
  have hs1_pos : 0 < sL (τ + 1) := by linarith
  have hpos : 0 < bL (τ + 1) - bL τ := by
    unfold bL; linarith [Real.log_lt_log hs0_pos hs1_gt]
  have hub : bL (τ + 1) - bL τ < (3 / 4) / sL τ := by
    unfold bL
    rw [← mul_sub, ← Real.log_div (ne_of_gt hs1_pos) (ne_of_gt hs0_pos)]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
    have hdiv : sL (τ + 1) / sL τ - 1 = (1 - (w - u)) / sL τ := by
      rw [← hs_diff]; field_simp [ne_of_gt hs0_pos]
    have hlt : (1 - (w - u)) / sL τ < 1 / sL τ :=
      div_lt_div_of_pos_right (by linarith) hs0_pos
    have : (3 / 4 : ℝ) * (1 / sL τ) = (3 / 4) / sL τ := by ring
    linarith
  have h16 : bL (τ + 1) - bL τ ≤ 1 / 16 := by
    have : (3 / 4 : ℝ) / sL τ ≤ (3 / 4) / 12 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs0_ge
    linarith
  exact ⟨hpos, hub, h16⟩

/-- Key Term 1 algebraic inequality for all `τ ≥ 16`:
prefactor+amplitude log gain beats the worst-case Gaussian loss over `W ≥ -1`. -/
lemma term1_log_margin_nonneg {τ : ℝ} (hτ : 16 ≤ τ) :
    (3 / 2 : ℝ) * Real.log ((sL τ + 1) / sL (τ + 1)) +
      (bL (τ + 1) - bL τ) / (vL τ + sigma2) +
      (bL (τ + 1) - bL τ) ^ 2 / (2 * (vL τ + sigma2)) ≤
    5 * (1 / Real.sqrt τ - 1 / Real.sqrt (τ + 1)) := by
  set u := Real.sqrt τ
  set w := Real.sqrt (τ + 1)
  have hu4 : 4 ≤ u := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt hτ
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = τ := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = τ + 1 := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = 1 := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos]
  have hw_le : w ≤ (33 / 32) * u := by
    have hsq : w ^ 2 ≤ ((33 / 32) * u) ^ 2 := by rw [hw_sq]; nlinarith only [hu_sq, hu4]
    nlinarith only [hsq, hu_pos, hw_pos]
  set s0 := sL τ
  set s1 := sL (τ + 1)
  set sp := s0 + 1
  set delta := bL (τ + 1) - bL τ
  have hs0_ge : 12 ≤ s0 := sL_ge_twelve hτ
  have hs0_pos : 0 < s0 := by linarith
  have hs1_pos : 0 < s1 := sL_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hs0_eq : s0 = u ^ 2 - u := by dsimp only [s0, sL, u]; rw [hu_sq]
  have hs1_eq : s1 = w ^ 2 - w := by dsimp only [s1, sL, w]; rw [hw_sq]
  have hsp_sub_s1 : sp - s1 = w - u := by dsimp only [sp, s0, s1, sL, u, w]; ring
  -- Step 1: Lower bound on 5*(1/u - 1/w) - (3/2)*log(sp/s1) ≥ 1 / u^3!
  have hlog_le : Real.log (sp / s1) ≤ (w - u) / s1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hsp_pos hs1_pos)
    have heq : sp / s1 - 1 = (w - u) / s1 := by rw [← hsp_sub_s1]; field_simp [ne_of_gt hs1_pos]
    linarith
  have hamp_diff : 1 / u - 1 / w = (w - u) / (u * w) := by
    field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
  have hgain_lb : 1 / u ^ 3 ≤ 5 * (1 / u - 1 / w) - (3 / 2) * Real.log (sp / s1) := by
    have h1 : 5 * (1 / u - 1 / w) - (3 / 2) * Real.log (sp / s1) ≥
        (w - u) * (5 / (u * w) - 3 / (2 * s1)) := by
      rw [hamp_diff]
      have : (w - u) * (5 / (u * w) - 3 / (2 * s1)) =
          5 * ((w - u) / (u * w)) - (3 / 2) * ((w - u) / s1) := by ring
      linarith
    have h2 : 9 / (4 * w ^ 2) ≤ 5 / (u * w) - 3 / (2 * s1) := by
      have hs1_fac : s1 = w * (w - 1) := by rw [hs1_eq]; ring
      rw [hs1_fac]
      have hw1_pos : 0 < w - 1 := by nlinarith only [hu4, hwu_pos]
      rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac : 5 * (4 * w ^ 2 * (2 * (w * (w - 1)))) -
          (9 * (2 * (w * (w - 1))) + 4 * w ^ 2 * 3) * (u * w) =
          2 * w ^ 2 * (w * (20 * (w - 1) - 15 * u) + 9 * u) := by ring
      have hpos_in : 0 ≤ 20 * (w - 1) - 15 * u := by linarith
      have hpos_tot : 0 ≤ 2 * w ^ 2 * (w * (20 * (w - 1) - 15 * u) + 9 * u) := by positivity
      linarith
    have h3 : 1 / (2 * w) ≤ w - u := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hwu_prod, hwu_pos]
    have h4 : 9 / (8 * w ^ 3) ≤ (w - u) * (5 / (u * w) - 3 / (2 * s1)) := by
      have hm := mul_le_mul h3 h2 (by positivity) (le_of_lt hwu_pos)
      have heq : 1 / (2 * w) * (9 / (4 * w ^ 2)) = 9 / (8 * w ^ 3) := by ring
      linarith
    have h5 : 1 / u ^ 3 ≤ 9 / (8 * w ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hw3 : w ^ 3 ≤ ((33 / 32) * u) ^ 3 := pow_le_pow_left₀ (le_of_lt hw_pos) hw_le 3
      have hnum : 8 * ((33 / 32 : ℝ) * u) ^ 3 ≤ 9 * u ^ 3 := by
        have : 0 ≤ u ^ 3 := by positivity
        nlinarith only [this]
      linarith
    linarith
  -- Step 2: Upper bound on delta / vp + delta^2 / (2 * vp) ≤ 1 / u^3!
  have ⟨hd_pos, hd_lt, _⟩ := deltaL_bounds hτ
  have hvp_eq : vL τ + sigma2 = sigma2 * (s0 + 1) := by unfold vL; dsimp only [s0]; ring
  have hvp_pos : 0 < vL τ + sigma2 := by rw [hvp_eq]; have := sigma2_pos; positivity
  have hnum_le : delta + delta ^ 2 / 2 ≤ (99 / 128) / s0 := by
    have hd2 : delta ^ 2 ≤ ((3 / 4) / s0) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hd_pos) (le_of_lt hd_lt) 2
    have hstep : ((3 / 4) / s0) ^ 2 / 2 ≤ (3 / 128) / s0 := by
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hs0_pos]
      nlinarith only [hs0_ge]
    have : (3 / 4 : ℝ) / s0 + (3 / 128) / s0 = (99 / 128) / s0 := by ring
    linarith
  have hrhs_le : delta / (vL τ + sigma2) + delta ^ 2 / (2 * (vL τ + sigma2)) ≤ 1 / u ^ 3 := by
    have hcomb : delta / (vL τ + sigma2) + delta ^ 2 / (2 * (vL τ + sigma2)) =
        (delta + delta ^ 2 / 2) / (vL τ + sigma2) := by field_simp [ne_of_gt hvp_pos]
    rw [hcomb, hvp_eq]
    have h1 := div_le_div_of_nonneg_right hnum_le (by have := sigma2_pos; positivity :
      0 ≤ sigma2 * (s0 + 1))
    have h2 : (99 / 128) / s0 / (sigma2 * (s0 + 1)) ≤ 1 / u ^ 3 := by
      rw [div_div, div_le_div_iff₀ (by have := sigma2_pos; positivity) (by positivity)]
      have hs0_prod : (39 / 64 : ℝ) * u ^ 4 ≤ s0 * (s0 + 1) := by
        rw [hs0_eq]
        have hdiff : (u ^ 2 - u) * (u ^ 2 - u + 1) - (39 / 64) * u ^ 4 =
            (1 / 64) * u * (u - 4) * (25 * u ^ 2 - 28 * u + 16) + 0 := by ring
        have hquad : 0 ≤ 25 * u ^ 2 - 28 * u + 16 := by nlinarith only [hu4]
        have hge : 0 ≤ (1 / 64) * u * (u - 4) * (25 * u ^ 2 - 28 * u + 16) := by
          have : 0 ≤ u - 4 := by linarith
          positivity
        linarith
      have hs2 := sigma2_gt
      have hmul : (34657 / 100000 : ℝ) * ((39 / 64) * u ^ 4) ≤ sigma2 * (s0 * (s0 + 1)) := by
        have ha : (34657 / 100000 : ℝ) ≤ sigma2 := le_of_lt hs2
        exact mul_le_mul ha hs0_prod (by positivity) (by positivity)
      have hu4_ge : 4 * u ^ 3 ≤ u ^ 4 := by
        have : 0 ≤ u ^ 3 := by positivity
        nlinarith only [hu4, this]
      have hfinal : (99 / 128 : ℝ) * u ^ 3 ≤ (34657 / 100000) * ((39 / 64) * u ^ 4) := by
        have hu3_nn : 0 ≤ u ^ 3 := by positivity
        nlinarith only [hu4_ge, hu3_nn]
      linarith [show s0 * (sigma2 * (s0 + 1)) = sigma2 * (s0 * (s0 + 1)) by ring]
    linarith
  linarith

/-- Key Term 1 algebraic inequality on `X ∈ (0, 1/4]` (`Y ∈ (-1/4, 0]`):
`exp(5*(1/u - 1/w) + (25/16)*(1/(2*v1) - 1/(2*vp))) - 1 ≤ 4 * (1/s0 - delta)`. -/
lemma term1_smallX_ratio_le {τ : ℝ} (hτ : 16 ≤ τ) :
    Real.exp (5 * (1 / Real.sqrt τ - 1 / Real.sqrt (τ + 1)) +
      (25 / 16) * (1 / (2 * vL (τ + 1)) - 1 / (2 * (vL τ + sigma2)))) - 1 ≤
    4 * (1 / sL τ - (bL (τ + 1) - bL τ)) := by
  set u := Real.sqrt τ
  set w := Real.sqrt (τ + 1)
  have hu4 : 4 ≤ u := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt hτ
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = τ := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = τ + 1 := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = 1 := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos]
  have hwu_le : w - u ≤ 1 / (2 * u) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hwu_prod, hwu_pos]
  set s0 := sL τ
  set s1 := sL (τ + 1)
  set sp := s0 + 1
  have hs0_ge : 12 ≤ s0 := sL_ge_twelve hτ
  have hs0_pos : 0 < s0 := by linarith
  have hs1_pos : 0 < s1 := sL_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hs0_eq : s0 = u ^ 2 - u := by dsimp only [s0, sL, u]; rw [hu_sq]
  have hs1_gt : s0 < s1 := by
    have : s1 - s0 = 1 - (w - u) := by dsimp only [s1, s0, sL, u, w]; ring
    have : w - u < 1 := by
      have : 1 / (2 * u) ≤ 1 / 8 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    linarith
  have hsp_sub : sp - s1 = w - u := by dsimp only [sp, s0, s1, sL, u, w]; ring
  -- Bound exponent E ≤ 3 / u^3 ≤ 3 / 64 < 1 / 20
  have h1 : 5 * (1 / u - 1 / w) ≤ 5 / (2 * u ^ 3) := by
    have heq : 1 / u - 1 / w = (w - u) / (u * w) := by
      field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
    rw [heq]
    have ha : (w - u) / (u * w) ≤ (1 / (2 * u)) / (u * w) :=
      div_le_div_of_nonneg_right hwu_le (by positivity)
    have hb : (1 / (2 * u)) / (u * w) ≤ 1 / (2 * u ^ 3) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : u ^ 2 ≤ u * w := by nlinarith only [hu_pos, hwu_pos]
      nlinarith only [this, hu_pos]
    have h5eq : 5 * (1 / (2 * u ^ 3)) = 5 / (2 * u ^ 3) := by ring
    linarith
  have h2 : (25 / 16 : ℝ) * (1 / (2 * vL (τ + 1)) - 1 / (2 * (vL τ + sigma2))) ≤
      1 / (2 * u ^ 3) := by
    have hvp_eq : vL τ + sigma2 = sigma2 * sp := by unfold vL; dsimp only [sp, s0]; ring
    have hv1_eq : vL (τ + 1) = sigma2 * s1 := rfl
    rw [hvp_eq, hv1_eq]
    have hs2 := sigma2_pos
    have hdiff : 1 / (2 * (sigma2 * s1)) - 1 / (2 * (sigma2 * sp)) =
        (w - u) / (2 * sigma2 * s1 * sp) := by
      rw [← hsp_sub]; field_simp [ne_of_gt hs2, ne_of_gt hs1_pos, ne_of_gt hsp_pos]
    rw [hdiff]
    have ha : (w - u) / (2 * sigma2 * s1 * sp) ≤ (1 / (2 * u)) / (2 * sigma2 * s0 * s0) := by
      have hden : 2 * sigma2 * s0 * s0 ≤ 2 * sigma2 * s1 * sp := by
        have h1' : s0 ≤ s1 := le_of_lt hs1_gt
        have h2' : s0 ≤ sp := by dsimp only [sp]; linarith
        have := mul_le_mul h1' h2' (le_of_lt hs0_pos) (le_of_lt hs1_pos)
        nlinarith only [this, hs2]
      calc (w - u) / (2 * sigma2 * s1 * sp)
          ≤ (1 / (2 * u)) / (2 * sigma2 * s1 * sp) :=
            div_le_div_of_nonneg_right hwu_le (by positivity)
        _ ≤ (1 / (2 * u)) / (2 * sigma2 * s0 * s0) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hb : (25 / 16 : ℝ) * ((1 / (2 * u)) / (2 * sigma2 * s0 * s0)) ≤ 1 / (2 * u ^ 3) := by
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
      have halg : 2 * u * (2 * sigma2 * s0 * s0) = 4 * u * (sigma2 * (s0 * s0)) := by ring
      rw [halg]
      nlinarith only [hmul, hu_pos, hstep]
    linarith
  set E : ℝ := 5 * (1 / u - 1 / w) + (25 / 16) * (1 / (2 * vL (τ + 1)) - 1 / (2 * (vL τ + sigma2)))
  have hE_le : E ≤ 3 / u ^ 3 := by
    have hsum3 : 5 / (2 * u ^ 3) + 1 / (2 * u ^ 3) = 3 / u ^ 3 := by ring
    dsimp only [E]; linarith
  have hE_lt : E ≤ 3 / 64 := by
    have hu2 : 16 ≤ u ^ 2 := by nlinarith only [hu4]
    have hu3 : (64 : ℝ) ≤ u ^ 3 := by nlinarith only [hu4, hu2]
    have : 3 / u ^ 3 ≤ 3 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu3
    linarith
  have hexp_sub : Real.exp E - 1 ≤ (64 / 61) * E := by
    have h1' : Real.exp E ≤ (1 - E)⁻¹ := exp_le_inv_one_sub (by linarith)
    have hpos : 0 < 1 - E := by linarith
    have h2' : (1 - E)⁻¹ - 1 = E / (1 - E) := by field_simp [ne_of_gt hpos]; ring
    have h3' : E / (1 - E) ≤ (64 / 61) * E := by
      have hE_nn : 0 ≤ E := by
        have ha : 0 ≤ 1 / u - 1 / w := by
          rw [sub_nonneg]; exact one_div_le_one_div_of_le hu_pos (by linarith)
        have hb : 0 ≤ 1 / (2 * vL (τ + 1)) - 1 / (2 * (vL τ + sigma2)) := by
          rw [sub_nonneg]
          apply one_div_le_one_div_of_le (by linarith [vL_pos (by linarith : (16 : ℝ) ≤ τ + 1)])
          have : vL (τ + 1) ≤ vL τ + sigma2 := by
            unfold vL; have : sL (τ + 1) ≤ sL τ + 1 := by dsimp only [s1, s0] at hsp_sub; linarith
            nlinarith only [this, sigma2_pos]
          linarith
        dsimp only [E]; positivity
      rw [div_le_iff₀ hpos]; nlinarith only [hE_lt, hE_nn]
    linarith
  have h4d : 1 / s0 ≤ 4 * (1 / s0 - (bL (τ + 1) - bL τ)) := by
    have ⟨_, hd_lt, _⟩ := deltaL_bounds hτ
    change bL (τ + 1) - bL τ < (3 / 4) / s0 at hd_lt
    have h4eq : 4 * ((3 / 4 : ℝ) / s0) = 3 * (1 / s0) := by ring
    linarith
  have hs0_le : s0 ≤ u ^ 2 := by rw [hs0_eq]; linarith
  have hu_comp : (64 / 61 : ℝ) * (3 / u ^ 3) ≤ 1 / s0 := by
    have h1' : 1 / u ^ 2 ≤ 1 / s0 := one_div_le_one_div_of_le hs0_pos hs0_le
    have h2' : (64 / 61 : ℝ) * (3 / u ^ 3) ≤ 1 / u ^ 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ u ^ 2 := by positivity
      nlinarith only [hu4, this]
    linarith
  linarith

/-- Key Term 2 uniform `+4%` surplus for ALL `τ ≥ 16` and ALL `X > 0`. -/
lemma term2_surplus_ge {τ : ℝ} (hτ : 16 ≤ τ) {X : ℝ} (hX : 0 < X) :
    (104 / 100 : ℝ) * ((sL (τ + 1) * Real.sqrt (sL (τ + 1)))⁻¹ *
        Real.exp (5 / Real.sqrt (τ + 1)) * (1 / 4) * Real.exp (-X) *
        Real.exp (-((X - 5 / 4) ^ 2) / (2 * vL (τ + 1)))) ≤
      (sL τ * Real.sqrt (sL τ))⁻¹ * Real.exp (5 / Real.sqrt τ) *
        ((1 / 4 : ℝ) * Real.sqrt (vL τ / (vL τ + sigma2)) *
          Real.exp (-(X - (bL (τ + 1) - bL τ)) +
            (sigma2 / (vL τ + sigma2)) * (X - (bL (τ + 1) - bL τ) - 5 / 4) +
            (sigma2 / 2) * (vL τ / (vL τ + sigma2))) *
          Real.exp (-((X - (bL (τ + 1) - bL τ) - 5 / 4) ^ 2) / (2 * (vL τ + sigma2)))) := by
  set u := Real.sqrt τ
  set w := Real.sqrt (τ + 1)
  have hu4 : 4 ≤ u := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt hτ
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = τ := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = τ + 1 := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = 1 := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos]
  have hwu_lt : w - u < 1 / 8 := by
    have : 8 < w + u := by nlinarith only [hu4, hwu_pos]
    nlinarith only [hwu_prod, this]
  set s0 := sL τ
  set s1 := sL (τ + 1)
  set sp := s0 + 1
  set v0 := vL τ
  set v1 := vL (τ + 1)
  set vp := v0 + sigma2
  set delta := bL (τ + 1) - bL τ
  set W := X - 5 / 4
  have hs0_ge : 12 ≤ s0 := sL_ge_twelve hτ
  have hs0_pos : 0 < s0 := by linarith
  have hs1_pos : 0 < s1 := sL_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hv0_pos : 0 < v0 := vL_pos hτ
  have hv1_pos : 0 < v1 := vL_pos (by linarith)
  have hvp_pos : 0 < vp := by linarith [sigma2_pos]
  have hs1_eq_diff : s1 = s0 + (1 - (w - u)) := by dsimp only [s1, s0, sL, u, w]; ring
  have hvp_eq : vp = sigma2 * sp := by dsimp only [vp, v0, vL, sp, s0]; ring
  have hv1_lt_vp : v1 < vp := by
    rw [hvp_eq]; change sigma2 * s1 < sigma2 * sp
    have : s1 < sp := by dsimp only [sp]; linarith
    nlinarith only [this, sigma2_pos]
  -- Step 1: Prefactor ratio (s1*√s1)/(s0*√s0) * √(v0/vp) ≥ 1! (Since s1^3 ≥ s0^2 * sp!)
  have hpref_ge1 : (s1 * Real.sqrt s1)⁻¹ ≤ (s0 * Real.sqrt s0)⁻¹ * Real.sqrt (v0 / vp) := by
    have hrat : v0 / vp = s0 / sp := by
      rw [hvp_eq]; dsimp only [v0, vL, s0]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
    rw [hrat, Real.sqrt_div (le_of_lt hs0_pos)]
    have hsq_ge : s0 ^ 2 * sp ≤ s1 ^ 3 := by
      have hs1_lb : s0 + 7 / 8 ≤ s1 := by linarith
      have h1 : (s0 + 7 / 8) ^ 3 ≤ s1 ^ 3 := pow_le_pow_left₀ (by linarith) hs1_lb 3
      have h2 : s0 ^ 2 * (s0 + 1) ≤ (s0 + 7 / 8) ^ 3 := by nlinarith only [hs0_ge]
      dsimp only [sp]; linarith
    have hrt : s0 * Real.sqrt sp ≤ s1 * Real.sqrt s1 := by
      have hsq : (s0 * Real.sqrt sp) ^ 2 ≤ (s1 * Real.sqrt s1) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hsp_pos), Real.sq_sqrt (le_of_lt hs1_pos)]
        nlinarith only [hsq_ge]
      have hl : 0 ≤ s0 * Real.sqrt sp := by positivity
      have hr : 0 ≤ s1 * Real.sqrt s1 := by positivity
      nlinarith only [hsq, hl, hr]
    have hne1 : s1 * Real.sqrt s1 ≠ 0 := by positivity
    have hne0 : s0 * Real.sqrt s0 ≠ 0 := by positivity
    have hsp_ne : Real.sqrt sp ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsp_pos)
    have hrew : (s0 * Real.sqrt s0)⁻¹ * (Real.sqrt s0 / Real.sqrt sp) = (s0 * Real.sqrt sp)⁻¹ := by
      field_simp [ne_of_gt hs0_pos, ne_of_gt (Real.sqrt_pos.mpr hs0_pos), hsp_ne]
    rw [hrew]
    exact inv_anti₀ (by positivity) hrt
  -- Step 2: Amplitude ratio exp(5/u) ≥ exp(5/w)
  have hamp_ge : Real.exp (5 / w) ≤ Real.exp (5 / u) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) hu_pos (by linarith))
  -- Step 3: Exponential gain ≥ 4/100 (and exp(4/100) ≥ 104/100 by 1 + x ≤ exp x!)
  have ⟨hd_pos, hd_lt, hd_16⟩ := deltaL_bounds hτ
  have hexp_gain : 4 / 100 ≤
      (-(X - delta) + (sigma2 / vp) * (W - delta) + (sigma2 / 2) * (v0 / vp) -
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
    have hlinW : -(5 / 4) * (sigma2 / vp) - (sigma2 / vp) * delta ≤
        (sigma2 / vp) * (W - delta) := by
      have hW_lb : -(5 / 4 : ℝ) - delta ≤ W - delta := by dsimp only [W]; linarith
      have := mul_le_mul_of_nonneg_left hW_lb (div_nonneg (le_of_lt sigma2_pos) (le_of_lt hvp_pos))
      linarith
    have hrat_lb : (12 / 13 : ℝ) ≤ v0 / vp := by
      rw [hvp_eq]; dsimp only [v0, vL, sp, s0]
      rw [show sigma2 * sL τ / (sigma2 * (sL τ + 1)) = sL τ / (sL τ + 1) by
        field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hterm1 : (159 / 1000 : ℝ) ≤ (sigma2 / 2) * (v0 / vp) := by
      have hs := sigma2_gt
      nlinarith only [hs, hrat_lb]
    have hsp_ge : 13 ≤ sp := by dsimp only [sp]; linarith
    have hs2_vp : sigma2 / vp ≤ 1 / 13 := by
      rw [hvp_eq, show sigma2 / (sigma2 * sp) = 1 / sp by field_simp [ne_of_gt sigma2_pos]]
      exact one_div_le_one_div_of_le (by norm_num) hsp_ge
    have hvp_ge : 45 / 10 ≤ vp := by
      rw [hvp_eq]; have hs := sigma2_gt; nlinarith only [hs, hsp_ge]
    have hd_vp : delta / vp ≤ 1 / 72 := by
      calc delta / vp ≤ (1 / 16) / vp := div_le_div_of_nonneg_right hd_16 (le_of_lt hvp_pos)
        _ ≤ (1 / 16) / (45 / 10) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hvp_ge
        _ = 1 / 72 := by norm_num
    have hd2_vp : delta ^ 2 / (2 * vp) ≤ 1 / 2000 := by
      have hd2 : delta ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hd_pos) hd_16 2
      calc delta ^ 2 / (2 * vp) ≤ (1 / 16 : ℝ) ^ 2 / (2 * vp) :=
            div_le_div_of_nonneg_right hd2 (by positivity)
        _ ≤ (1 / 16 : ℝ) ^ 2 / (2 * (45 / 10)) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        _ ≤ 1 / 2000 := by norm_num
    have hsd_le : (sigma2 / vp) * delta ≤ delta := by
      have : sigma2 / vp ≤ 1 := by linarith
      nlinarith only [this, hd_pos]
    have h54_eq : (5 / 4 : ℝ) * delta / vp = (5 / 4) * (delta / vp) := by ring
    linarith
  have hexp_104 : (104 / 100 : ℝ) * (Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1))) ≤
      Real.exp (-(X - delta) + (sigma2 / vp) * (W - delta) + (sigma2 / 2) * (v0 / vp)) *
        Real.exp (-((W - delta) ^ 2) / (2 * vp)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h1 : (104 / 100 : ℝ) ≤ Real.exp (4 / 100) := by
      linarith [Real.add_one_le_exp (4 / 100 : ℝ)]
    have h2 : Real.exp (4 / 100) * Real.exp (-X + -(W ^ 2) / (2 * v1)) ≤
        Real.exp ((-(X - delta) + (sigma2 / vp) * (W - delta) + (sigma2 / 2) * (v0 / vp)) +
          -((W - delta) ^ 2) / (2 * vp)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]; linarith
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-X + -(W ^ 2) / (2 * v1))))
    linarith
  -- Combine prefactor, amplitude, and exponential!
  have hcomb1 : (s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) ≤
      (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) := by
    have hm := mul_le_mul hpref_ge1 hamp_ge (le_of_lt (Real.exp_pos _)) (by positivity)
    linarith [show (s0 * Real.sqrt s0)⁻¹ * Real.sqrt (v0 / vp) * Real.exp (5 / u) =
      (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) by ring]
  have hfinal := mul_le_mul hcomb1 hexp_104 (by positivity) (by positivity)
  have hquarter := mul_le_mul_of_nonneg_left hfinal (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hW_arg : X - (bL (τ + 1) - bL τ) - 5 / 4 = W - delta := by dsimp only [W, delta]; ring
  rw [hW_arg]
  calc (104 / 100 : ℝ) * ((s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) * (1 / 4) *
          Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1)))
      = (1 / 4 : ℝ) * ((s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) *
          ((104 / 100) * (Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1))))) := by ring
    _ ≤ (1 / 4 : ℝ) * ((s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) *
          (Real.exp (-(X - delta) + (sigma2 / vp) * (W - delta) + (sigma2 / 2) * (v0 / vp)) *
            Real.exp (-((W - delta) ^ 2) / (2 * vp)))) := hquarter
    _ = _ := by ring

/-- Pointwise Term 1 domination: `pref0 * C1(X) ≥ pref1 * (X - 1/4) * exp(-(X - 5/4)^2 / (2*v1))`
for ALL `τ ≥ 16` and ALL `X > 0` (covering both `X > 1/4` and `X ∈ (0, 1/4]`). -/
lemma term1_pointwise_ge {τ : ℝ} (hτ : 16 ≤ τ) {X : ℝ} (hX : 0 < X) :
    (sL (τ + 1) * Real.sqrt (sL (τ + 1)))⁻¹ * Real.exp (5 / Real.sqrt (τ + 1)) *
        (X - 1 / 4) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vL (τ + 1))) ≤
      (sL τ * Real.sqrt (sL τ))⁻¹ * Real.exp (5 / Real.sqrt τ) *
        ((vL τ / (vL τ + sigma2)) * Real.sqrt (vL τ / (vL τ + sigma2)) *
          ((X - (bL (τ + 1) - bL τ) - 1 / 4) + sigma2 / vL τ) *
          Real.exp (-((X - (bL (τ + 1) - bL τ) - 5 / 4) ^ 2) / (2 * (vL τ + sigma2)))) := by
  set u := Real.sqrt τ
  set w := Real.sqrt (τ + 1)
  set s0 := sL τ
  set s1 := sL (τ + 1)
  set sp := s0 + 1
  set v0 := vL τ
  set v1 := vL (τ + 1)
  set vp := v0 + sigma2
  set delta := bL (τ + 1) - bL τ
  set Y := X - 1 / 4
  set W := X - 5 / 4
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hs0_pos : 0 < s0 := sL_pos hτ
  have hs1_pos : 0 < s1 := sL_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hv0_pos : 0 < v0 := vL_pos hτ
  have hv1_pos : 0 < v1 := vL_pos (by linarith)
  have hvp_pos : 0 < vp := by linarith [sigma2_pos]
  have hvp_eq : vp = sigma2 * sp := by dsimp only [vp, v0, vL, sp, s0]; ring
  have hv_rat : v0 / vp = s0 / sp := by
    rw [hvp_eq]; dsimp only [v0, vL, s0]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
  have hcancel : (s0 * Real.sqrt s0)⁻¹ * ((v0 / vp) * Real.sqrt (v0 / vp)) =
      (sp * Real.sqrt sp)⁻¹ := by
    rw [hv_rat, Real.sqrt_div (le_of_lt hs0_pos)]
    field_simp [ne_of_gt hs0_pos, ne_of_gt (Real.sqrt_pos.mpr hs0_pos),
      ne_of_gt hsp_pos, ne_of_gt (Real.sqrt_pos.mpr hsp_pos)]
  have hs2_v0 : sigma2 / v0 = 1 / s0 := by
    dsimp only [v0, vL, s0]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hs0_pos]
  have ⟨hd_pos, hd_lt, _⟩ := deltaL_bounds hτ
  have hd0_pos : 0 < 1 / s0 - delta := by
    have : (3 / 4 : ℝ) / s0 < 1 / s0 := div_lt_div_of_pos_right (by norm_num) hs0_pos
    linarith
  have hrew_rhs : (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) *
        ((v0 / vp) * Real.sqrt (v0 / vp) * ((X - delta - 1 / 4) + sigma2 / v0) *
          Real.exp (-((W - delta) ^ 2) / (2 * vp))) =
      (sp * Real.sqrt sp)⁻¹ * Real.exp (5 / u) * (Y + (1 / s0 - delta)) *
        Real.exp (-((W - delta) ^ 2) / (2 * vp)) := by
    rw [hs2_v0]
    have hY_eq : X - delta - 1 / 4 + 1 / s0 = Y + (1 / s0 - delta) := by dsimp only [Y]; ring
    rw [hY_eq]
    calc (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) *
            ((v0 / vp) * Real.sqrt (v0 / vp) * (Y + (1 / s0 - delta)) *
              Real.exp (-((W - delta) ^ 2) / (2 * vp)))
        = ((s0 * Real.sqrt s0)⁻¹ * ((v0 / vp) * Real.sqrt (v0 / vp))) * Real.exp (5 / u) *
            (Y + (1 / s0 - delta)) * Real.exp (-((W - delta) ^ 2) / (2 * vp)) := by ring
      _ = _ := by rw [hcancel]
  have hW_arg : X - (bL (τ + 1) - bL τ) - 5 / 4 = W - delta := by dsimp only [W, delta]; ring
  rw [hW_arg, hrew_rhs]
  have hv1_lt_vp : v1 < vp := by
    rw [hvp_eq]; change sigma2 * s1 < sigma2 * sp
    have hwu : 0 < w - u := by
      have h1 : u ^ 2 = τ := Real.sq_sqrt (by linarith)
      have h2 : w ^ 2 = τ + 1 := Real.sq_sqrt (by linarith)
      nlinarith only [h1, h2, hu_pos, hw_pos]
    have : s1 < sp := by dsimp only [s1, sp, s0, sL, u, w]; linarith
    nlinarith only [this, sigma2_pos]
  -- Ratio of prefactor * amplitude * Gaussian:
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
  have hrhs_rew : (sp * Real.sqrt sp)⁻¹ * Real.exp (5 / u) * (Y + (1 / s0 - delta)) *
        Real.exp (-((W - delta) ^ 2) / (2 * vp)) =
      Bbase * (Rtot * (Y + (1 / s0 - delta))) := by
    have : (sp * Real.sqrt sp)⁻¹ * Real.exp (5 / u) * (Y + (1 / s0 - delta)) *
          Real.exp (-((W - delta) ^ 2) / (2 * vp)) =
        ((sp * Real.sqrt sp)⁻¹ * Real.exp (5 / u) * Real.exp (-((W - delta) ^ 2) / (2 * vp))) *
          (Y + (1 / s0 - delta)) := by ring
    rw [this, hrat_id]; dsimp only [Bbase, Rtot]; ring
  rw [hgoal_rew, hrhs_rew]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hB_pos)
  -- Split into Y ≥ 0 vs Y < 0 (i.e. X ∈ (0, 1/4))!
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
    have hm := term1_log_margin_nonneg hτ
    have hR_ge1 : 1 ≤ Rtot :=
      Real.one_le_exp (by dsimp only [s0, s1, vp, v0, delta, u, w] at *; linarith)
    have hY_le : Y ≤ Y + (1 / s0 - delta) := by linarith
    calc Y ≤ Y + (1 / s0 - delta) := hY_le
      _ ≤ Rtot * (Y + (1 / s0 - delta)) := le_mul_of_one_le_left (by linarith) hR_ge1
  · -- Case Y < 0 (so X ∈ (0, 1/4), -1/4 < Y < 0, -5/4 < W < -1 < 0)
    by_cases hYsum : 0 ≤ Y + (1 / s0 - delta)
    · have : 0 ≤ Rtot * (Y + (1 / s0 - delta)) := mul_nonneg (le_of_lt (Real.exp_pos _)) hYsum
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
      have hsm := term1_smallX_ratio_le hτ
      have hR_sub : Rtot - 1 ≤ 4 * (1 / s0 - delta) := by
        dsimp only [s0, v1, vp, v0, delta, u, w] at *; linarith
      -- Need Y ≤ Rtot * (Y + d0), i.e., (Rtot - 1) * (-Y) ≤ Rtot * d0!
      have hnegY_le : -Y ≤ 1 / 4 := by dsimp only [Y]; linarith
      have hnegY_pos : 0 < -Y := by linarith
      have hR_ge_one_or : Rtot * (1 / s0 - delta) ≥ (Rtot - 1) * (-Y) := by
        by_cases hR1 : Rtot ≤ 1
        · have : (Rtot - 1) * (-Y) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hnegY_pos)
          have : 0 ≤ Rtot * (1 / s0 - delta) :=
            mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hd0_pos)
          linarith
        · have h1 : (Rtot - 1) * (-Y) ≤ (4 * (1 / s0 - delta)) * (1 / 4) :=
            mul_le_mul hR_sub hnegY_le (le_of_lt hnegY_pos) (by linarith)
          have h2 : (4 * (1 / s0 - delta)) * (1 / 4) = 1 / s0 - delta := by ring
          have h3 : 1 / s0 - delta ≤ Rtot * (1 / s0 - delta) :=
            le_mul_of_one_le_left (le_of_lt hd0_pos) (by linarith)
          linarith
      linarith

/-- Helper Step 1: Exponential `3/2`-decay upper bound on `convPhi (vSub τ) (z + ln 2)`. -/
lemma subsol_p_ub {τ : ℝ} (hτ : 16 ≤ τ) (z : ℝ) :
    convPhi (vSub τ) (z + Real.log 2) ≤
      (2 / 1000000) * Real.exp (-((3 / 2) * (z + bL (τ + 1)))) := by
  set X : ℝ := z + bL (τ + 1)
  set delta : ℝ := bL (τ + 1) - bL τ
  have ⟨_, _, hd_16⟩ := deltaL_bounds hτ
  unfold convPhi
  have hpt : ∀ s : ℝ, vSub τ (z + Real.log 2 - s) * phiSigma s ≤
      (2 * epsL * Real.exp (5 / 4)) *
        (Real.exp (-((3 / 2) * (z + Real.log 2 + bL τ - s))) * phiSigma s) := by
    intro s
    have h1 := vSub_le_exp_three_halves hτ (z + Real.log 2 - s)
    have h2 : z + Real.log 2 - s + bL τ = z + Real.log 2 + bL τ - s := by ring
    rw [h2] at h1
    have hm := mul_le_mul_of_nonneg_right h1 (phiSigma_nonneg s)
    linarith [show 2 * epsL * Real.exp (5 / 4) *
          Real.exp (-((3 / 2) * (z + Real.log 2 + bL τ - s))) * phiSigma s =
        (2 * epsL * Real.exp (5 / 4)) *
          (Real.exp (-((3 / 2) * (z + Real.log 2 + bL τ - s))) * phiSigma s) by ring]
  have hint_r : Integrable (fun s : ℝ =>
      (2 * epsL * Real.exp (5 / 4)) *
        (Real.exp (-((3 / 2) * (z + Real.log 2 + bL τ - s))) * phiSigma s)) volume := by
    have hb : 0 < (2 * sigma2)⁻¹ := inv_pos.mpr (mul_pos two_pos sigma2_pos)
    refine (((integrable_exp_neg_mul_sq hb).comp_sub_right ((3 / 2) * sigma2)).const_mul
      ((2 * epsL * Real.exp (5 / 4)) *
        Real.exp (-((3 / 2) * (z + Real.log 2 + bL τ)) + (3 / 2) ^ 2 * sigma2 / 2) *
        (Real.sqrt (2 * Real.pi) * sigma)⁻¹)).congr (ae_of_all _ fun s => ?_)
    dsimp only; unfold phiSigma
    have hexp : -((3 / 2) * (z + Real.log 2 + bL τ - s)) + (-(s ^ 2) / (2 * sigma2)) =
        (-((3 / 2) * (z + Real.log 2 + bL τ)) + (3 / 2) ^ 2 * sigma2 / 2) +
          (-((2 * sigma2)⁻¹) * (s - (3 / 2) * sigma2) ^ 2) := by
      field_simp [ne_of_gt sigma2_pos]; ring
    calc (2 * epsL * Real.exp (5 / 4)) *
          Real.exp (-((3 / 2) * (z + Real.log 2 + bL τ)) + (3 / 2) ^ 2 * sigma2 / 2) *
          (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
          Real.exp (-((2 * sigma2)⁻¹) * (s - (3 / 2) * sigma2) ^ 2)
        = (2 * epsL * Real.exp (5 / 4)) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            (Real.exp (-((3 / 2) * (z + Real.log 2 + bL τ)) + (3 / 2) ^ 2 * sigma2 / 2) *
              Real.exp (-((2 * sigma2)⁻¹) * (s - (3 / 2) * sigma2) ^ 2)) := by ring
      _ = (2 * epsL * Real.exp (5 / 4)) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            Real.exp ((-((3 / 2) * (z + Real.log 2 + bL τ)) + (3 / 2) ^ 2 * sigma2 / 2) +
              (-((2 * sigma2)⁻¹) * (s - (3 / 2) * sigma2) ^ 2)) := by rw [← Real.exp_add]
      _ = (2 * epsL * Real.exp (5 / 4)) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            (Real.exp (-((3 / 2) * (z + Real.log 2 + bL τ - s))) *
              Real.exp (-(s ^ 2) / (2 * sigma2))) := by rw [← hexp, Real.exp_add]
      _ = _ := by ring
  have hmono := integral_mono
    (integrable_conv_integrand (vSub_measurable τ) (vSub_nonneg hτ) (vSub_le_one hτ) _)
    hint_r hpt
  rw [MeasureTheory.integral_const_mul,
      exp_conv_phiSigma (3 / 2) (z + Real.log 2 + bL τ)] at hmono
  have harg : -((3 / 2) * (z + Real.log 2 + bL τ)) + (3 / 2) ^ 2 * sigma2 / 2 =
      -((3 / 2) * X) + ((3 / 2) * (delta - Real.log 2) + (9 / 8) * sigma2) := by
    dsimp only [X, delta]; ring
  rw [harg, Real.exp_add] at hmono
  have hexp_le : Real.exp (5 / 4) *
      Real.exp ((3 / 2) * (delta - Real.log 2) + (9 / 8) * sigma2) ≤ 10 := by
    rw [← Real.exp_add]
    have hs := sigma2_lt
    have hln : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have he : 5 / 4 + ((3 / 2) * (delta - Real.log 2) + (9 / 8) * sigma2) ≤ 2 := by linarith
    linarith [Real.exp_le_exp.mpr he, exp_2_lt]
  have heps_eq : 2 * epsL * 10 = 2 / 1000000 := by unfold epsL; norm_num
  have hmul := mul_le_mul_of_nonneg_left hexp_le
    (by unfold epsL; positivity : 0 ≤ 2 * epsL * Real.exp (-((3 / 2) * X)))
  have hmul_rhs : 2 * epsL * Real.exp (-((3 / 2) * X)) * 10 =
      (2 / 1000000) * Real.exp (-((3 / 2) * X)) := by rw [← heps_eq]; ring
  rw [hmul_rhs] at hmul
  have hrearr : 2 * epsL * Real.exp (5 / 4) *
        (Real.exp (-((3 / 2) * X)) *
          Real.exp ((3 / 2) * (delta - Real.log 2) + (9 / 8) * sigma2)) =
      2 * epsL * Real.exp (-((3 / 2) * X)) *
        (Real.exp (5 / 4) *
          Real.exp ((3 / 2) * (delta - Real.log 2) + (9 / 8) * sigma2)) := by ring
  linarith

/-- Helper Step 2: Exact full-line convolution identity for `hSub`. -/
lemma subsol_full_conv_eq {τ : ℝ} (hτ : 16 ≤ τ) (X_arg : ℝ) :
    ∫ s : ℝ, hSub (X_arg - s) *
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s =
      (vL τ / (vL τ + sigma2)) * Real.sqrt (vL τ / (vL τ + sigma2)) *
        ((X_arg - 1 / 4) + sigma2 / vL τ) *
        Real.exp (-((X_arg - 5 / 4) ^ 2) / (2 * (vL τ + sigma2))) +
      (1 / 4 : ℝ) * Real.sqrt (vL τ / (vL τ + sigma2)) *
        Real.exp (-X_arg + (sigma2 / (vL τ + sigma2)) * (X_arg - 5 / 4) +
          (sigma2 / 2) * (vL τ / (vL τ + sigma2))) *
        Real.exp (-((X_arg - 5 / 4) ^ 2) / (2 * (vL τ + sigma2))) := by
  have hv := vL_pos hτ
  have hsplit : (fun s : ℝ => hSub (X_arg - s) *
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s) =
      fun s : ℝ =>
        (X_arg - s - 1 / 4) * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s +
        (1 / 4) * Real.exp (-(X_arg - s)) *
          Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s := by
    ext s; unfold hSub; ring
  have hi1 : Integrable (fun s : ℝ =>
      (X_arg - s - 1 / 4) * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) *
        phiSigma s) volume := by
    set w0 := X_arg - 5 / 4
    have hb : 0 < (2 * vL τ)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
    have ha := ((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_left w0).const_mul
      (Real.sqrt (2 * Real.pi) * sigma)⁻¹
    have hc := integrable_phiSigma
    refine (ha.add hc).mono' (Continuous.aestronglyMeasurable (by unfold phiSigma; fun_prop))
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _)),
        abs_of_nonneg (phiSigma_nonneg _)]
    have htri : |X_arg - s - 1 / 4| ≤ |w0 - s| + 1 := by
      have := abs_add_le (w0 - s) (1 : ℝ); norm_num at this
      rwa [show w0 - s + 1 = X_arg - s - 1 / 4 by dsimp only [w0]; ring] at this
    have he1 : Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have he2 : Real.exp (-(s ^ 2) / (2 * sigma2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (by linarith [sigma2_pos]))
    have heq : Real.exp (-(2 * vL τ)⁻¹ * (w0 - s) ^ 2) =
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) := by dsimp only [w0]; congr 1; ring
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    rw [heq]
    have hpart1 : |w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s ≤
        (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
          (|w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ))) := by
      unfold phiSigma
      have hbase : 0 ≤ (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
          (|w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ))) := by
        have := sigma_pos; positivity
      linarith [mul_le_of_le_one_right hbase he2,
        show |w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) *
            ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(s ^ 2) / (2 * sigma2))) =
          (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            (|w0 - s| * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ))) *
            Real.exp (-(s ^ 2) / (2 * sigma2)) by ring]
    have hpart2 : Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s ≤
        phiSigma s := mul_le_of_le_one_left (phiSigma_nonneg s) he1
    have hnn : 0 ≤ Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (phiSigma_nonneg s)
    nlinarith only [htri, hpart1, hpart2, hnn]
  have hi2 : Integrable (fun s : ℝ =>
      (1 / 4) * Real.exp (-(X_arg - s)) *
        Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s) volume := by
    set w0 := X_arg - 5 / 4
    have hb : 0 < (2 * vL τ)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
    have ha := ((integrable_exp_neg_mul_sq hb).comp_sub_left (w0 + vL τ)).const_mul
      ((1 / 4) * Real.exp (-(5 / 4) + vL τ / 2) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹)
    refine ha.mono' (Continuous.aestronglyMeasurable (by unfold phiSigma; fun_prop))
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := phiSigma_nonneg s; positivity)]
    have hexp : -(X_arg - s) + (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) =
        (-(5 / 4) + vL τ / 2) + (-(2 * vL τ)⁻¹ * ((w0 + vL τ) - s) ^ 2) := by
      dsimp only [w0]; field_simp [ne_of_gt hv]; ring
    have hrew : (1 / 4) * Real.exp (-(X_arg - s)) *
          Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) =
        (1 / 4) * Real.exp (-(5 / 4) + vL τ / 2) *
          Real.exp (-(2 * vL τ)⁻¹ * ((w0 + vL τ) - s) ^ 2) := by
      rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add]; ring
    rw [hrew]; unfold phiSigma
    have he2 : Real.exp (-(s ^ 2) / (2 * sigma2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (by linarith [sigma2_pos]))
    have hbase : 0 ≤ (1 / 4) * Real.exp (-(5 / 4) + vL τ / 2) *
        (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
        Real.exp (-(2 * vL τ)⁻¹ * ((w0 + vL τ) - s) ^ 2) := by
      have := sigma_pos; positivity
    linarith [mul_le_of_le_one_right hbase he2,
      show (1 / 4) * Real.exp (-(5 / 4) + vL τ / 2) *
          Real.exp (-(2 * vL τ)⁻¹ * ((w0 + vL τ) - s) ^ 2) *
          ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(s ^ 2) / (2 * sigma2))) =
        (1 / 4) * Real.exp (-(5 / 4) + vL τ / 2) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
          Real.exp (-(2 * vL τ)⁻¹ * ((w0 + vL τ) - s) ^ 2) *
          Real.exp (-(s ^ 2) / (2 * sigma2)) by ring]
  rw [hsplit, MeasureTheory.integral_add hi1 hi2,
      term1_full_conv hv X_arg, term2_full_conv hv X_arg]

/-- **Full Inductive Subsolution Step:**
For ANY `τ ≥ 16` and ANY `z : ℝ`, `vSub (τ + 1) z ≤ mitosisStep (vSub τ) (z + Real.log 2)`. -/
lemma subsol_step_le {τ : ℝ} (hτ : 16 ≤ τ) (z : ℝ) :
    vSub (τ + 1) z ≤ mitosisStep (vSub τ) (z + Real.log 2) := by
  by_cases hX : 0 < z + bL (τ + 1)
  · set X : ℝ := z + bL (τ + 1)
    set delta : ℝ := bL (τ + 1) - bL τ
    set X_arg : ℝ := X - delta
    have hXa_eq : X_arg = z + bL τ := by dsimp only [X_arg, X, delta]; ring
    have ⟨_, _, hd_16⟩ := deltaL_bounds hτ
    have hXa_ge : -(1 / 4) ≤ X_arg := by dsimp only [X_arg]; linarith
    set p : ℝ := convPhi (vSub τ) (z + Real.log 2)
    have hp_ub : p ≤ (2 / 1000000) * Real.exp (-((3 / 2) * X)) := subsol_p_ub hτ z
    have hp_nn : 0 ≤ p := (convPhi_bounds (vSub_measurable τ) (vSub_nonneg hτ) (vSub_le_one hτ) _).1
    have hmit_lb : (1 - (1 / 1000000) * Real.exp (-((3 / 2) * X))) * (2 * p) ≤
        mitosisStep (vSub τ) (z + Real.log 2) := by
      unfold mitosisStep; dsimp only
      have : 1 - (1 - p) ^ 2 = (1 - p / 2) * (2 * p) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have htilt := tilted_conv_eq (vSub τ) z
    have hF_eq : (fun s : ℝ => (Real.exp (2 * (z - s)) * vSub τ (z - s)) * phiSigma s) =
        fun s : ℝ => subG τ (z - s) * phiSigma s := by
      ext s; unfold vSub
      rw [← mul_assoc, ← Real.exp_add, show 2 * (z - s) + -(2 * (z - s)) = 0 by ring,
          Real.exp_zero, one_mul]
    rw [hF_eq] at htilt
    set P0 : ℝ := epsL * (sL τ * Real.sqrt (sL τ))⁻¹ * Real.exp (5 / Real.sqrt τ)
    have hP0_pos : 0 < P0 := by have := sL_pos hτ; dsimp only [P0]; unfold epsL; positivity
    have hGL_rew : (fun s : ℝ => subG τ (z - s) * phiSigma s) =
        fun s : ℝ => P0 * ((if 0 < X_arg - s then
            hSub (X_arg - s) * Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) else 0) *
          phiSigma s) := by
      ext s; unfold subG psiL
      rw [show z - s + bL τ = X_arg - s by rw [hXa_eq]; ring]
      split_ifs <;> dsimp only [P0] <;> ring
    rw [hGL_rew, MeasureTheory.integral_const_mul] at htilt
    have htrunc := truncated_ge_full_conv hτ hXa_ge
    set C1 : ℝ := (vL τ / (vL τ + sigma2)) * Real.sqrt (vL τ / (vL τ + sigma2)) *
      ((X_arg - 1 / 4) + sigma2 / vL τ) * Real.exp (-((X_arg - 5 / 4) ^ 2) / (2 * (vL τ + sigma2)))
    set C2 : ℝ := (1 / 4 : ℝ) * Real.sqrt (vL τ / (vL τ + sigma2)) *
      Real.exp (-X_arg + (sigma2 / (vL τ + sigma2)) * (X_arg - 5 / 4) +
        (sigma2 / 2) * (vL τ / (vL τ + sigma2))) *
      Real.exp (-((X_arg - 5 / 4) ^ 2) / (2 * (vL τ + sigma2)))
    have hfull_eq : ∫ s : ℝ, hSub (X_arg - s) *
          Real.exp (-((X_arg - s - 5 / 4) ^ 2) / (2 * vL τ)) * phiSigma s = C1 + C2 :=
      subsol_full_conv_eq hτ X_arg
    have h2p_ge : Real.exp (-(2 * z)) * (P0 * (C1 + C2)) ≤ 2 * p := by
      rw [htilt]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
      rw [← hfull_eq]
      exact mul_le_mul_of_nonneg_left htrunc (le_of_lt hP0_pos)
    set P1 : ℝ := epsL * (sL (τ + 1) * Real.sqrt (sL (τ + 1)))⁻¹ * Real.exp (5 / Real.sqrt (τ + 1))
    set Gexp1 : ℝ := Real.exp (-((X - 5 / 4) ^ 2) / (2 * vL (τ + 1)))
    set T1 : ℝ := P1 * (X - 1 / 4) * Gexp1
    set T2 : ℝ := P1 * ((1 / 4) * Real.exp (-X)) * Gexp1
    have hP1_pos : 0 < P1 := by
      have := sL_pos (by linarith : (16 : ℝ) ≤ τ + 1); dsimp only [P1]; unfold epsL; positivity
    have hT2_pos : 0 < T2 := by positivity
    have hpsi1 : psiL (τ + 1) z = T1 + T2 := by
      unfold psiL hSub; dsimp only [T1, T2, P1, Gexp1, X]; ring
    have hC1_ge : T1 ≤ P0 * C1 := by
      have h := mul_le_mul_of_nonneg_left (term1_pointwise_ge hτ hX)
        (by unfold epsL; positivity : 0 ≤ epsL)
      have hl : epsL * ((sL (τ + 1) * Real.sqrt (sL (τ + 1)))⁻¹ *
            Real.exp (5 / Real.sqrt (τ + 1)) * (X - 1 / 4) * Gexp1) = T1 := by
        dsimp only [T1, P1]; ring
      have hr : epsL * ((sL τ * Real.sqrt (sL τ))⁻¹ * Real.exp (5 / Real.sqrt τ) * C1) =
          P0 * C1 := by dsimp only [P0]; ring
      dsimp only [Gexp1, C1, X_arg, X, delta] at hl hr ⊢
      linarith
    have hC2_ge : (104 / 100 : ℝ) * T2 ≤ P0 * C2 := by
      have h := mul_le_mul_of_nonneg_left (term2_surplus_ge hτ hX)
        (by unfold epsL; positivity : 0 ≤ epsL)
      have hl : epsL * ((104 / 100) * ((sL (τ + 1) * Real.sqrt (sL (τ + 1)))⁻¹ *
            Real.exp (5 / Real.sqrt (τ + 1)) * (1 / 4) * Real.exp (-X) * Gexp1)) =
          (104 / 100) * T2 := by dsimp only [T2, P1]; ring
      have hr : epsL * ((sL τ * Real.sqrt (sL τ))⁻¹ * Real.exp (5 / Real.sqrt τ) * C2) =
          P0 * C2 := by dsimp only [P0]; ring
      dsimp only [Gexp1, C2, X_arg, X, delta] at hl hr ⊢
      linarith
    have hnl_fac_nn : 0 ≤ 1 - (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * X)) := by
      have : Real.exp (-((3 / 2) * X)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hcore : T1 + T2 ≤
        (1 - (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * X))) * (P0 * (C1 + C2)) := by
      set fac : ℝ := (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * X))
      have hfac_le : fac ≤ 1 / 1000000 := by
        dsimp only [fac]
        have : Real.exp (-((3 / 2) * X)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      by_cases hbig : 10 * (X + 2) * P1 * Gexp1 < P0 * C1
      · have h2T1 : 2 * T1 ≤ P0 * C1 := by
          dsimp only [T1]
          have : 2 * (X - 1 / 4) ≤ 10 * (X + 2) := by linarith
          have hnn : 0 ≤ P1 * Gexp1 := by positivity
          nlinarith only [hbig, this, hnn]
        have hC1_nn : 0 ≤ P0 * C1 := by
          have : 0 < 10 * (X + 2) * P1 * Gexp1 := by positivity
          linarith
        have h1 : T1 ≤ (1 - fac) * (P0 * C1) := by
          have : (1 / 2 : ℝ) * (P0 * C1) ≤ (1 - fac) * (P0 * C1) :=
            mul_le_mul_of_nonneg_right (by linarith) hC1_nn
          linarith
        have h2 : T2 ≤ (1 - fac) * (P0 * C2) := by
          have : (99 / 100 : ℝ) * ((104 / 100) * T2) ≤ (1 - fac) * (P0 * C2) :=
            mul_le_mul (by linarith) hC2_ge (by positivity) (by linarith)
          linarith
        linarith [show (1 - fac) * (P0 * (C1 + C2)) =
          (1 - fac) * (P0 * C1) + (1 - fac) * (P0 * C2) by ring]
      · have hC1_ub : fac * (P0 * C1) ≤ (1 / 100) * T2 := by
          have h1 : P0 * C1 ≤ 10 * (X + 2) * P1 * Gexp1 := not_lt.mp hbig
          have hfac_nn : 0 ≤ fac := by dsimp only [fac]; positivity
          have hm := mul_le_mul_of_nonneg_left h1 hfac_nn
          have hX2 : X + 2 ≤ 4 * Real.exp ((1 / 2) * X) := by
            have := Real.add_one_le_exp ((1 / 2) * X); linarith
          have he_split : Real.exp (-((3 / 2) * X)) * (4 * Real.exp ((1 / 2) * X)) =
              4 * Real.exp (-X) := by
            calc Real.exp (-((3 / 2) * X)) * (4 * Real.exp ((1 / 2) * X))
                = 4 * (Real.exp (-((3 / 2) * X)) * Real.exp ((1 / 2) * X)) := by ring
              _ = 4 * Real.exp (-X) := by rw [← Real.exp_add]; congr 2; ring
          have h2 : fac * (10 * (X + 2) * P1 * Gexp1) ≤
              (1 / 1000000) * 10 * (4 * Real.exp (-X)) * P1 * Gexp1 := by
            dsimp only [fac]
            have h3 : Real.exp (-((3 / 2) * X)) * (X + 2) ≤ 4 * Real.exp (-X) := by
              rw [← he_split]
              exact mul_le_mul_of_nonneg_left hX2 (le_of_lt (Real.exp_pos _))
            have hnn : 0 ≤ (1 / 1000000 : ℝ) * 10 * P1 * Gexp1 := by positivity
            have h4 := mul_le_mul_of_nonneg_right h3 hnn
            linarith [show (1 / 1000000 : ℝ) * Real.exp (-((3 / 2) * X)) *
                (10 * (X + 2) * P1 * Gexp1) =
              Real.exp (-((3 / 2) * X)) * (X + 2) * ((1 / 1000000) * 10 * P1 * Gexp1) by ring,
              show (1 / 1000000 : ℝ) * 10 * (4 * Real.exp (-X)) * P1 * Gexp1 =
              4 * Real.exp (-X) * ((1 / 1000000) * 10 * P1 * Gexp1) by ring]
          have h3 : (1 / 1000000 : ℝ) * 10 * (4 * Real.exp (-X)) * P1 * Gexp1 ≤ (1 / 100) * T2 := by
            dsimp only [T2]
            have hnn : 0 ≤ Real.exp (-X) * P1 * Gexp1 := by positivity
            linarith [show (1 / 1000000 : ℝ) * 10 * (4 * Real.exp (-X)) * P1 * Gexp1 =
              (4 / 100000) * (Real.exp (-X) * P1 * Gexp1) by ring,
              show (1 / 100 : ℝ) * (P1 * ((1 / 4) * Real.exp (-X)) * Gexp1) =
              (1 / 400) * (Real.exp (-X) * P1 * Gexp1) by ring]
          linarith
        have hC2_part : (103 / 100 : ℝ) * T2 ≤ (1 - fac) * (P0 * C2) := by
          have : (995 / 1000 : ℝ) * ((104 / 100) * T2) ≤ (1 - fac) * (P0 * C2) :=
            mul_le_mul (by linarith) hC2_ge (by positivity) (by linarith)
          linarith
        have hC1_part : T1 - (1 / 100) * T2 ≤ (1 - fac) * (P0 * C1) := by
          linarith [show (1 - fac) * (P0 * C1) = P0 * C1 - fac * (P0 * C1) by ring]
        linarith [show (1 - fac) * (P0 * (C1 + C2)) =
          (1 - fac) * (P0 * C1) + (1 - fac) * (P0 * C2) by ring]
    conv_lhs => unfold vSub subG
    rw [ite_eq_left_iff.mpr (fun hn => absurd hX hn), hpsi1]
    have hstepA : Real.exp (-(2 * z)) * (T1 + T2) ≤
        Real.exp (-(2 * z)) *
          ((1 - (1 / 1000000) * Real.exp (-((3 / 2) * X))) * (P0 * (C1 + C2))) :=
      mul_le_mul_of_nonneg_left hcore (le_of_lt (Real.exp_pos _))
    have hstepB : Real.exp (-(2 * z)) *
          ((1 - (1 / 1000000) * Real.exp (-((3 / 2) * X))) * (P0 * (C1 + C2))) =
        (1 - (1 / 1000000) * Real.exp (-((3 / 2) * X))) *
          (Real.exp (-(2 * z)) * (P0 * (C1 + C2))) := by
      ring
    have hstepC := mul_le_mul_of_nonneg_left h2p_ge hnl_fac_nn
    linarith
  · conv_lhs => unfold vSub subG
    rw [ite_eq_right_iff.mpr (fun h => absurd h hX), mul_zero]
    unfold mitosisStep
    have ⟨hp0, hp1⟩ := convPhi_bounds (vSub_measurable τ)
      (vSub_nonneg hτ) (vSub_le_one hτ) (z + Real.log 2)
    dsimp only; nlinarith

/-! ## Section 6: Base Case at `n = 16`, Induction & Theorems 23, 24, 24b -/

/-- **Base Case at `n = 16`:**
`vSub 16 z ≤ uSeq 16 (16 * ln 2 + z)` for ALL `z : ℝ` via width-`1/4` Gaussian rectangle
and 1-line negative quadratic completion (zero limits, zero precomputation). -/
lemma base_case_sixteen (z : ℝ) : vSub 16 z ≤ uSeq 16 (16 * Real.log 2 + z) := by
  by_cases hX : 0 < z + bL 16
  · set X : ℝ := z + bL 16
    have hv16_pos : (0 : ℝ) < 16 * sigma2 := by positivity [sigma2_pos]
    have hx_eq : 16 * Real.log 2 + z = (16 * Real.log 2 - bL 16) + X := by dsimp only [X]; ring
    have hb16 : bL 16 = (3 / 4) * Real.log 12 := by unfold bL; rw [sL_sixteen]
    have hx_pos : 0 ≤ 16 * Real.log 2 + z := by
      have hln2 := Real.log_two_gt_d9
      have hln12 : Real.log 12 < 3 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 12)]
        have h3 : (27182818283 / 10000000000 : ℝ) ^ 3 < Real.exp 3 := by
          have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]; exact pow_lt_pow_left₀ exp_1_gt_lt.1 (by norm_num) (by norm_num)
        have hnum : (12 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 3 := by norm_num
        linarith
      rw [hx_eq, hb16]; linarith
    have hu_ge : (1 / 4 : ℝ) * phiG (16 * sigma2) (16 * Real.log 2 + z + 1 / 4) ≤
        uSeq 16 (16 * Real.log 2 + z) := by
      have h1 := gaussTail_le_uSeq 16 (by norm_num) (16 * Real.log 2 + z)
      have h2 := gaussTail_ge_quarter_rect hv16_pos hx_pos
      norm_num at h1; linarith
    refine le_trans ?_ hu_ge
    -- Simplify vSub 16 z: 12^{3/2} cancels exp(-2 * bL 16) identically!
    have hvsub_le : vSub 16 z ≤
        2 * epsL * Real.exp (5 / 4) *
          Real.exp (-((3 / 2) * X) - (X - 5 / 4) ^ 2 / (24 * sigma2)) := by
      unfold vSub subG psiL
      rw [ite_eq_left_iff.mpr (fun hn => absurd hX hn)]
      have hrt16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hs16 : sL 16 = 12 := sL_sixteen
      have hv16 : vL 16 = 12 * sigma2 := by unfold vL; rw [hs16]; ring
      have hcancel : Real.exp (-(2 * z)) * (12 * Real.sqrt 12)⁻¹ = Real.exp (-(2 * X)) := by
        have hb : (12 * Real.sqrt 12)⁻¹ = Real.exp (-(2 * bL 16)) := by
          rw [hb16]
          have h1 : -(2 * ((3 / 4) * Real.log 12)) =
              -(Real.log 12 + (1 / 2) * Real.log 12) := by ring
          rw [h1, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 12)]
          congr 1; congr 1
          have hsq : (Real.exp ((1 / 2) * Real.log 12)) ^ 2 = 12 := by
            rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log (by norm_num : (0 : ℝ) < 12)
          exact (by rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq] :
            Real.exp ((1 / 2) * Real.log 12) = Real.sqrt 12).symm
        rw [hb, ← Real.exp_add]; congr 1; dsimp only [X]; ring
      have hh_le : hSub X ≤ 2 * Real.exp ((1 / 2) * X) := by
        have h1 := hSub_le_self (le_of_lt hX)
        have h2 := Real.add_one_le_exp ((1 / 2) * X)
        linarith
      rw [hs16, hrt16, hv16, show 2 * (12 * sigma2) = 24 * sigma2 by ring]
      have hrew : Real.exp (-(2 * z)) *
          (epsL * (12 * Real.sqrt 12)⁻¹ * Real.exp (5 / 4) * hSub X *
            Real.exp (-((X - 5 / 4) ^ 2) / (24 * sigma2))) =
          epsL * Real.exp (5 / 4) * (Real.exp (-(2 * z)) * (12 * Real.sqrt 12)⁻¹) * hSub X *
            Real.exp (-((X - 5 / 4) ^ 2) / (24 * sigma2)) := by ring
      change Real.exp (-(2 * z)) *
          (epsL * (12 * Real.sqrt 12)⁻¹ * Real.exp (5 / 4) * hSub X *
            Real.exp (-((X - 5 / 4) ^ 2) / (24 * sigma2))) ≤ _
      rw [hrew, hcancel]
      have hstep := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh_le (by unfold epsL; positivity :
          0 ≤ epsL * Real.exp (5 / 4) * Real.exp (-(2 * X))))
        (le_of_lt (Real.exp_pos (-((X - 5 / 4) ^ 2) / (24 * sigma2))))
      have heq : epsL * Real.exp (5 / 4) * Real.exp (-(2 * X)) * (2 * Real.exp ((1 / 2) * X)) *
            Real.exp (-((X - 5 / 4) ^ 2) / (24 * sigma2)) =
          2 * epsL * Real.exp (5 / 4) *
            Real.exp (-((3 / 2) * X) - (X - 5 / 4) ^ 2 / (24 * sigma2)) := by
        have ha : Real.exp (-(2 * X)) * Real.exp ((1 / 2) * X) *
              Real.exp (-((X - 5 / 4) ^ 2) / (24 * sigma2)) =
            Real.exp (-((3 / 2) * X) - (X - 5 / 4) ^ 2 / (24 * sigma2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc epsL * Real.exp (5 / 4) * Real.exp (-(2 * X)) * (2 * Real.exp ((1 / 2) * X)) *
                Real.exp (-((X - 5 / 4) ^ 2) / (24 * sigma2))
            = 2 * epsL * Real.exp (5 / 4) * (Real.exp (-(2 * X)) * Real.exp ((1 / 2) * X) *
                Real.exp (-((X - 5 / 4) ^ 2) / (24 * sigma2))) := by ring
          _ = _ := by rw [ha]
      linarith
    -- Bound 16*ln2 + z + 1/4 ≤ 19/2 + X, and complete the negative quadratic in X!
    have hx_ub : 16 * Real.log 2 + z + 1 / 4 ≤ 19 / 2 + X := by
      rw [hx_eq, hb16]
      linarith [Real.log_two_lt_d9, log_twelve_gt]
    have hphi_lb : (1 / 4 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt (16 * sigma2))⁻¹ *
        Real.exp (-((19 / 2 + X) ^ 2) / (32 * sigma2)) ≤
        (1 / 4 : ℝ) * phiG (16 * sigma2) (16 * Real.log 2 + z + 1 / 4) := by
      unfold phiG
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (by norm_num)
      have hsq : (16 * Real.log 2 + z + 1 / 4) ^ 2 ≤ (19 / 2 + X) ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hsq (by linarith [sigma2_pos] : (0 : ℝ) ≤ 32 * sigma2)
      rw [show 2 * (16 * sigma2) = 32 * sigma2 by ring, neg_div, neg_div]; linarith
    -- Quadratic exponent difference ≤ 41 / 4 (= 10.25)!
    have hquad : -((3 / 2) * X) - (X - 5 / 4) ^ 2 / (24 * sigma2) +
        (19 / 2 + X) ^ 2 / (32 * sigma2) ≤ 41 / 4 := by
      have hs_pos := sigma2_pos
      have hs_gt := sigma2_gt
      have hs_lt := sigma2_lt
      -- Multiply by 384 * sigma2 > 0!
      have hdiff : (-((3 / 2) * X) - (X - 5 / 4) ^ 2 / (24 * sigma2) +
            (19 / 2 + X) ^ 2 / (32 * sigma2)) * (384 * sigma2) =
          -(4 * X ^ 2) + (268 - 576 * sigma2) * X + 1058 := by
        field_simp [ne_of_gt hs_pos]; ring
      -- Complete the square: -(2*X - 17)^2 = -4*X^2 + 68*X - 289!
      -- Check: 268 - 576 * sigma2 ∈ (68.37, 68.38), so (268 - 576*sigma2)^2 / 16 + 1058 = 1350.25!
      -- Compare against (41/4) * 384 * sigma2 = 3936 * sigma2 > 3936 * 0.34657 = 1364.1!
      have hdisc : -(4 * X ^ 2) + (268 - 576 * sigma2) * X + 1058 ≤ (41 / 4) * (384 * sigma2) := by
        have hsq_nn : 0 ≤ (2 * X - (67 - 144 * sigma2)) ^ 2 := sq_nonneg _
        have hconst : (67 - 144 * sigma2) ^ 2 + 1058 ≤ (41 / 4) * (384 * sigma2) := by
          nlinarith only [hs_gt, hs_lt]
        nlinarith only [hsq_nn, hconst]
      exact (mul_le_mul_iff_left₀ (by positivity : 0 < 384 * sigma2)).mp (by linarith)
    -- Prefactor comparison: 2 * epsL * exp(23/2) ≤ 1 / (4 * sqrt(2*pi) * sqrt(16*sigma2))
    have hpref_le : 2 * epsL * Real.exp (23 / 2) ≤
        (1 / 4 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt (16 * sigma2))⁻¹ := by
      have hden_lt : Real.sqrt (2 * Real.pi) * Real.sqrt (16 * sigma2) < 7 := by
        have hpi := Real.pi_lt_four
        have hpi0 := Real.pi_pos
        have hs := sigma2_lt
        have hs0 := sigma2_pos
        have hsq : (Real.sqrt (2 * Real.pi) * Real.sqrt (16 * sigma2)) ^ 2 < 49 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          nlinarith only [hpi, hpi0, hs, hs0]
        have hnn : 0 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (16 * sigma2) := by positivity
        nlinarith only [hsq, hnn]
      have hinv : (1 / 7 : ℝ) < (Real.sqrt (2 * Real.pi) * Real.sqrt (16 * sigma2))⁻¹ := by
        have := inv_strictAnti₀ (by have := Real.pi_pos; have := sigma2_pos; positivity) hden_lt
        norm_num at this ⊢; exact this
      have he23 := exp_23_2_lt
      unfold epsL; linarith
    have hexp_cmp : 2 * epsL * Real.exp (5 / 4) *
          Real.exp (-((3 / 2) * X) - (X - 5 / 4) ^ 2 / (24 * sigma2)) ≤
        (2 * epsL * Real.exp (23 / 2)) * Real.exp (-((19 / 2 + X) ^ 2) / (32 * sigma2)) := by
      have h1 : Real.exp (5 / 4) * Real.exp (-((3 / 2) * X) - (X - 5 / 4) ^ 2 / (24 * sigma2)) ≤
          Real.exp (23 / 2) * Real.exp (-((19 / 2 + X) ^ 2) / (32 * sigma2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [neg_div]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by unfold epsL; positivity : 0 ≤ 2 * epsL)
      linarith
    have hstep := mul_le_mul_of_nonneg_right hpref_le
      (le_of_lt (Real.exp_pos (-((19 / 2 + X) ^ 2) / (32 * sigma2))))
    linarith
  · unfold vSub subG
    rw [ite_eq_right_iff.mpr (fun h => absurd h hX), mul_zero]
    exact (uSeq_props 16).2.1 _

/-- Global subsolution domination `vSub n z ≤ uSeq n (n * ln 2 + z)` for ALL `n ≥ 16, z : ℝ`. -/
lemma vSub_le_uSeq : ∀ n : ℕ, 16 ≤ n → ∀ z : ℝ,
    vSub (n : ℝ) z ≤ uSeq n ((n : ℝ) * Real.log 2 + z) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using base_case_sixteen
  | succ k hk ih =>
    intro z
    have hk_real : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hx_eq : ((k + 1 : ℕ) : ℝ) * Real.log 2 + z =
        (z + Real.log 2) + (k : ℝ) * Real.log 2 := by push_cast; ring
    rw [hx_eq]
    unfold uSeq
    have ⟨hmu, hu0, hu1⟩ := uSeq_props k
    have hmv_sh : Measurable (fun t : ℝ => vSub (k : ℝ) (t - (k : ℝ) * Real.log 2)) :=
      (vSub_measurable (k : ℝ)).comp (measurable_id.sub measurable_const)
    have hstep1 : mitosisStep (fun t : ℝ => vSub (k : ℝ) (t - (k : ℝ) * Real.log 2))
          ((z + Real.log 2) + (k : ℝ) * Real.log 2) ≤
        mitosisStep (uSeq k) ((z + Real.log 2) + (k : ℝ) * Real.log 2) := by
      refine mitosisStep_mono hmv_sh
        (fun t => vSub_nonneg hk_real _) (fun t => vSub_le_one hk_real _)
        hmu hu0 hu1 ?_ _
      intro t
      have ht_eq : t = (k : ℝ) * Real.log 2 + (t - (k : ℝ) * Real.log 2) := by ring
      conv_rhs => rw [ht_eq]
      exact ih (t - (k : ℝ) * Real.log 2)
    rw [mitosisStep_translate (vSub (k : ℝ)) ((k : ℝ) * Real.log 2) (z + Real.log 2)] at hstep1
    have hstep0 := subsol_step_le hk_real z
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact le_trans hstep0 hstep1

/-- **Theorem 23 (Matching Diffusive Bramson Lower Tail for Binary Mitosis BRW):**
For EVERY `n ≥ 16` and EVERY `y ≥ 1`, `u_n(n * ln 2 - (3/4) * ln n + y)` is at least
`(1 / 20000000) * y * exp(-2*y) * exp(-y^2 / (2*sigma2*(n - √n)))`. -/
theorem binary_mitosis_bramson_lower_tail_diffusive (n : ℕ) (hn : 16 ≤ n) (y : ℝ) (hy : 1 ≤ y) :
    (1 / 20000000 : ℝ) * y * Real.exp (-(2 * y)) *
        Real.exp (-(y ^ 2) / (2 * sigma2 * ((n : ℝ) - Real.sqrt (n : ℝ)))) ≤
      uSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y) := by
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set z : ℝ := -(3 / 4) * Real.log (n : ℝ) + y
  have hx_eq : (n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y =
      (n : ℝ) * Real.log 2 + z := by
    dsimp only [z]; ring
  rw [hx_eq]
  refine le_trans ?_ (vSub_le_uSeq n hn z)
  set X : ℝ := z + bL (n : ℝ)
  have hs_pos : 0 < sL (n : ℝ) := sL_pos hn_real
  have hs_le : sL (n : ℝ) ≤ (n : ℝ) := by unfold sL; linarith [Real.sqrt_nonneg (n : ℝ)]
  have hs_ge_34 : (3 / 4 : ℝ) * (n : ℝ) ≤ sL (n : ℝ) := by
    unfold sL
    have hu4 : 4 ≤ Real.sqrt (n : ℝ) := by
      calc (4 : ℝ) = Real.sqrt 16 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_real
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
    nlinarith
  have hdiff_lo : -(1 / 4 : ℝ) ≤ bL (n : ℝ) - (3 / 4) * Real.log (n : ℝ) := by
    unfold bL
    rw [← mul_sub, ← Real.log_div (ne_of_gt hs_pos) (ne_of_gt hn_pos)]
    have hrat : (3 / 4 : ℝ) ≤ sL (n : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hs_ge_34
    have hlog := Real.log_le_log (by norm_num) hrat
    linarith [log_three_quarters_gt]
  have hdiff_hi : bL (n : ℝ) - (3 / 4) * Real.log (n : ℝ) ≤ 0 := by
    unfold bL; linarith [Real.log_le_log hs_pos hs_le]
  have hX_lo : y - 1 / 4 ≤ X := by dsimp only [X, z]; linarith
  have hX_hi : X ≤ y := by dsimp only [X, z]; linarith
  have hX_pos : 0 < X := by linarith
  unfold vSub subG psiL; rw [ite_eq_left_iff.mpr (fun hn => absurd hX_pos hn)]
  -- Simplify exp(-2*z) * (sL * √sL)^{-1} = (n / sL)^{3/2} * exp(-2*y) ≥ exp(-2*y)!
  have hpref_ge : Real.exp (-(2 * y)) ≤
      Real.exp (-(2 * z)) * (sL (n : ℝ) * Real.sqrt (sL (n : ℝ)))⁻¹ := by
    have hb : (sL (n : ℝ) * Real.sqrt (sL (n : ℝ)))⁻¹ = Real.exp (-(2 * bL (n : ℝ))) := by
      unfold bL
      have h1 : -(2 * ((3 / 4) * Real.log (sL (n : ℝ)))) =
          -(Real.log (sL (n : ℝ)) + (1 / 2) * Real.log (sL (n : ℝ))) := by ring
      rw [h1, Real.exp_neg, Real.exp_add, Real.exp_log hs_pos]
      congr 1; congr 1
      have hsq : (Real.exp ((1 / 2) * Real.log (sL (n : ℝ)))) ^ 2 = sL (n : ℝ) := by
        rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hs_pos
      exact (by rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq] :
        Real.exp ((1 / 2) * Real.log (sL (n : ℝ))) = Real.sqrt (sL (n : ℝ))).symm
    rw [hb, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [z]; linarith
  have hamp_ge : 1 ≤ Real.exp (5 / Real.sqrt (n : ℝ)) :=
    Real.one_le_exp (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hh_ge : (1 / 2 : ℝ) * y ≤ hSub X := by
    unfold hSub; have : 0 < Real.exp (-X) := Real.exp_pos _; linarith
  have hgauss_ge : Real.exp (-(y ^ 2) / (2 * sigma2 * ((n : ℝ) - Real.sqrt (n : ℝ)))) ≤
      Real.exp (-((X - 5 / 4) ^ 2) / (2 * vL (n : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hsq : (X - 5 / 4) ^ 2 ≤ y ^ 2 := by
      have h1 : -y ≤ X - 5 / 4 := by linarith
      have h2 : X - 5 / 4 ≤ y := by linarith
      nlinarith
    have hden : 2 * vL (n : ℝ) = 2 * sigma2 * ((n : ℝ) - Real.sqrt (n : ℝ)) := by
      unfold vL sL; ring
    have hden_pos : 0 < 2 * sigma2 * ((n : ℝ) - Real.sqrt (n : ℝ)) := by
      rw [← hden]; linarith [vL_pos hn_real]
    rw [hden, neg_div, neg_div]
    have := div_le_div_of_nonneg_right hsq (le_of_lt hden_pos)
    linarith
  have heps_eq : (1 / 20000000 : ℝ) = epsL * (1 / 2) := by unfold epsL; norm_num
  have hh_pos : 0 < hSub X := hSub_pos hX_pos
  have h1 := mul_le_mul hpref_ge hamp_ge (by norm_num) (by positivity)
  have h2 := mul_le_mul h1 hh_ge (by positivity) (by positivity)
  have h3 := mul_le_mul h2 hgauss_ge (le_of_lt (Real.exp_pos _)) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (by unfold epsL; positivity : 0 ≤ epsL)
  calc (1 / 20000000 : ℝ) * y * Real.exp (-(2 * y)) *
          Real.exp (-(y ^ 2) / (2 * sigma2 * ((n : ℝ) - Real.sqrt (n : ℝ))))
      = epsL * (Real.exp (-(2 * y)) * 1 * ((1 / 2) * y) *
          Real.exp (-(y ^ 2) / (2 * sigma2 * ((n : ℝ) - Real.sqrt (n : ℝ))))) := by
        rw [heps_eq]; ring
    _ ≤ epsL * (Real.exp (-(2 * z)) * (sL (n : ℝ) * Real.sqrt (sL (n : ℝ)))⁻¹ *
          Real.exp (5 / Real.sqrt (n : ℝ)) * hSub X *
          Real.exp (-((X - 5 / 4) ^ 2) / (2 * vL (n : ℝ)))) := h4
    _ = _ := by ring

/-- **Theorem 24 (Uniform Non-Asymptotic Lower Bound at the Exact Bramson Front):**
For EVERY `n ≥ 1` and EVERY `y ≤ 0`:
`u_n(n * ln 2 - (3/4) * ln n + y) ≥ 1 / 200000000`. -/
theorem binary_mitosis_bramson_front_lower_bound (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : y ≤ 0) :
    (1 / 200000000 : ℝ) ≤ uSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y) := by
  by_cases h16 : 16 ≤ n
  · -- For n ≥ 16: use antitonicity from y ≤ 0 ≤ 1 and Theorem 23 at y = 1!
    have hanti : uSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + 1) ≤
        uSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y) :=
      uSeq_antitone n (by linarith)
    have h23 := binary_mitosis_bramson_lower_tail_diffusive n h16 1 le_rfl
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h16
    have hs_ge : 12 ≤ (n : ℝ) - Real.sqrt (n : ℝ) := sL_ge_twelve hn_real
    have hgauss : Real.exp (-(1 / 8)) ≤
        Real.exp (-((1 : ℝ) ^ 2) / (2 * sigma2 * ((n : ℝ) - Real.sqrt (n : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      have hs := sigma2_gt
      have hden : 8 ≤ 2 * sigma2 * ((n : ℝ) - Real.sqrt (n : ℝ)) := by nlinarith only [hs, hs_ge]
      have hdiv : (1 : ℝ) ^ 2 / (2 * sigma2 * ((n : ℝ) - Real.sqrt (n : ℝ))) ≤ 1 / 8 := by
        rw [one_pow]; exact one_div_le_one_div_of_le (by norm_num) hden
      rw [neg_div]; linarith
    have he_lb : (1 / 10 : ℝ) ≤ Real.exp (-(2 * 1)) * Real.exp (-(1 / 8)) := by
      rw [← Real.exp_add, show -(2 * (1 : ℝ)) + -(1 / 8) = -(17 / 8) by ring, Real.exp_neg]
      have h17 : Real.exp (17 / 8 : ℝ) < 10 := by
        have h1 : Real.exp (17 / 8 : ℝ) = Real.exp 2 * Real.exp (1 / 8) := by
          rw [← Real.exp_add]; norm_num
        rw [h1]
        have hf : Real.exp (1 / 8 : ℝ) ≤ (1 - 1 / 8 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
        have ha := mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 2))
        have hb := mul_lt_mul_of_pos_right exp_2_lt (by norm_num : (0 : ℝ) < (1 - 1 / 8 : ℝ)⁻¹)
        have hnum : (74 / 10 : ℝ) * (1 - 1 / 8 : ℝ)⁻¹ < 10 := by norm_num
        linarith
      have hinv := inv_strictAnti₀ (Real.exp_pos (17 / 8 : ℝ)) h17
      linarith
    have hstep := mul_le_mul_of_nonneg_left hgauss
      (by positivity : 0 ≤ (1 / 20000000 : ℝ) * 1 * Real.exp (-(2 * 1)))
    have hstep2 : (1 / 200000000 : ℝ) ≤ (1 / 20000000 : ℝ) * 1 * Real.exp (-(2 * 1)) *
        Real.exp (-(1 / 8)) := by
      have : (1 / 20000000 : ℝ) * 1 * Real.exp (-(2 * 1)) * Real.exp (-(1 / 8)) =
          (1 / 20000000 : ℝ) * (Real.exp (-(2 * 1)) * Real.exp (-(1 / 8))) := by ring
      rw [this]; linarith
    linarith
  · -- For 1 ≤ n ≤ 15: uniform width-1/4 Gaussian rectangle lower bound!
    have hn15 : n ≤ 15 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_le15 : (n : ℝ) ≤ 15 := by exact_mod_cast hn15
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hanti : uSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ)) ≤
        uSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y) :=
      uSeq_antitone n (by linarith)
    set x0 : ℝ := (n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ)
    have hx0_nn : 0 ≤ x0 := by
      dsimp only [x0]
      have hlog := log_n_le_two_thirds_n hn
      have hln2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [hlog, hln2, hn_ge1]
    have hx0_le : x0 ≤ (n : ℝ) * Real.log 2 := by
      dsimp only [x0]
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
      linarith
    have hv_pos : 0 < (n : ℝ) * sigma2 := mul_pos hn_pos sigma2_pos
    have hu_ge := le_trans (gaussTail_ge_quarter_rect hv_pos hx0_nn) (gaussTail_le_uSeq n hn x0)
    -- Bound phiG (n * sigma2) (x0 + 1/4) ≥ (1 / 25) * exp(-11) > 1 / 200000000!
    have hexp_le11 : (x0 + 1 / 4) ^ 2 / (2 * ((n : ℝ) * sigma2)) ≤ 11 := by
      have hden : 2 * ((n : ℝ) * sigma2) = (n : ℝ) * Real.log 2 := by unfold sigma2; ring
      rw [hden]
      have hln2_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hln2_hi : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
      have hnl_pos : 0 < (n : ℝ) * Real.log 2 := by nlinarith only [hn_ge1, hln2_lo]
      have hsq : (x0 + 1 / 4) ^ 2 ≤ ((n : ℝ) * Real.log 2 + 1 / 4) ^ 2 := by
        nlinarith only [hx0_nn, hx0_le]
      rw [div_le_iff₀ hnl_pos]
      have h1 : ((n : ℝ) * Real.log 2 + 1 / 4) ^ 2 ≤ 11 * ((n : ℝ) * Real.log 2) := by
        have hnl_lo : 69 / 100 ≤ (n : ℝ) * Real.log 2 := by nlinarith only [hn_ge1, hln2_lo]
        have hnl_hi : (n : ℝ) * Real.log 2 ≤ 1041 / 100 := by nlinarith only [hn_le15, hln2_hi]
        nlinarith only [hnl_lo, hnl_hi]
      linarith
    have hden_lt : Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) * sigma2) < 7 := by
      have hpi := Real.pi_lt_four
      have hpi0 := Real.pi_pos
      have hs := sigma2_lt
      have hs0 := sigma2_pos
      have hsq : (Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) * sigma2)) ^ 2 < 49 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hv_pos)]
        have hns : (n : ℝ) * sigma2 < 15 * (34658 / 100000) := by
          nlinarith only [hs, hs0, hn_le15, hn_pos]
        nlinarith only [hpi, hpi0, hns, hv_pos]
      have hnn : 0 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) * sigma2) := by positivity
      nlinarith only [hsq, hnn]
    have hinv_den : (1 / 7 : ℝ) < (Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) * sigma2))⁻¹ := by
      have := inv_strictAnti₀ (by have := Real.pi_pos; positivity) hden_lt
      norm_num at this ⊢; exact this
    have hexp_ge : (1 / 65000 : ℝ) < Real.exp (-((x0 + 1 / 4) ^ 2) / (2 * ((n : ℝ) * sigma2))) := by
      have h1 : Real.exp (-11 : ℝ) ≤ Real.exp (-((x0 + 1 / 4) ^ 2) / (2 * ((n : ℝ) * sigma2))) := by
        apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
      have h2 : (1 / 65000 : ℝ) < Real.exp (-11) := by
        rw [Real.exp_neg]
        have := inv_strictAnti₀ (Real.exp_pos 11) exp_11_lt
        linarith
      linarith
    have hphi_ge : (1 / 4 : ℝ) * ((1 / 7 : ℝ) * (1 / 65000)) ≤
        (1 / 4 : ℝ) * phiG ((n : ℝ) * sigma2) (x0 + 1 / 4) := by
      unfold phiG
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_of_lt (mul_lt_mul'' hinv_den hexp_ge (by norm_num) (by norm_num))
    linarith

/-- **Corollary 24b (Complete Two-Sided Non-Asymptotic Bramson Theorem for Binary Mitosis BRW):**
Pins the exact `n * ln 2 - (3/4) * ln n` front from BOTH above and below for all `n ≥ 1`,
and proves matching diffusive `y * exp(-2*y)` right-tail decay for all `n ≥ 16, y ≥ 1`. -/
theorem binary_mitosis_bramson_two_sided_front :
    (∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, 0 ≤ y →
      uSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y) ≤
        200 * (1 + y) * Real.exp (-(2 * y))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, y ≤ 0 →
      (1 / 200000000 : ℝ) ≤
        uSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y)) ∧
    (∀ n : ℕ, 16 ≤ n → ∀ y : ℝ, 1 ≤ y →
      (1 / 20000000 : ℝ) * y * Real.exp (-(2 * y)) *
          Real.exp (-(y ^ 2) / (2 * sigma2 * ((n : ℝ) - Real.sqrt (n : ℝ)))) ≤
        uSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y)) :=
  ⟨binary_mitosis_bramson_upper_tail,
   binary_mitosis_bramson_front_lower_bound,
   binary_mitosis_bramson_lower_tail_diffusive⟩

end

end ZetaZeroCertificates.BinaryMitosisLowerTail
