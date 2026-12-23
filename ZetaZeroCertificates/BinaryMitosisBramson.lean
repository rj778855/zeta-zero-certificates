/-
Binary Mitosis Branching Random Walk: Explicit Non-Asymptotic Bramson Upper Tail (Lean 4)

Formalizes with zero `sorry` and standard Mathlib axioms:
  For the binary mitosis Gaussian branching random walk with step variance
  `sigma^2 = (1/2) * ln 2` (the exact binary-tree model of `log |zeta(1/2 + it)|`),
  defined recursively by
      `u_0(x) = 1_{x < 0}`,
      `u_{n+1}(x) = 1 - (1 - (u_n * phi_sigma)(x))^2`,
  we construct an explicit global Ebert-van Saarloos heat-kernel derivative supersolution
  `w_n` with rational parameters `(n0, A, B, y0, xc, C) = (4, 15/4, 5/2, 1/2, 11/5, 200)`
  and prove end-to-end (Theorem 19):
      `∀ n ≥ 1, ∀ y ≥ 0, u_n(n * ln 2 - (3/4) * ln n + y) ≤ 200 * (1 + y) * exp(-2 * y)`.

Proof architecture (zero finite-step precomputation, zero numerical axioms):
  1. Exact tilted-frame reduction `2 * (w * phi_sigma)(z + ln 2) = exp(-2*z) * (F * phi_sigma)(z)`.
  2. Exact closed-form Gaussian derivative convolution `(g_v * phi_sigma)(x)`.
  3. Zero-calculus smooth step inequality via positive-coefficient degree-10 polynomial
     in `d = sqrt(t) - 2 ≥ 0` and exact cubic completion `(Y - Y_*)^2 * (p*Y + p*Y_*/2) ≥ 0`.
  4. Time-independent boundary cap deficit via concavity of `log x - c*x^2 - 2*x`,
     single sign-change monotonicity at `x = 1/20`, one-rectangle lower bound on `[13/10, 9/5]`,
     and elementary exponential tail upper bound on `(-∞, 1/20]`.
  5. Monotone induction from `n = 0` to `∞`.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

namespace ZetaZeroCertificates.BinaryMitosisBramson

noncomputable section

open MeasureTheory Set Filter

/-! ## Section 1: Constants, Gaussian Step Density & Elementary Bounds -/

/-- Step variance `sigma^2 = (1/2) * ln 2` of the binary mitosis Gaussian BRW. -/
def sigma2 : ℝ := Real.log 2 / 2

/-- Step standard deviation `sigma = sqrt((1/2) * ln 2)`. -/
def sigma : ℝ := Real.sqrt sigma2

/-- Standard Gaussian step density
`phi_sigma(w) = (sqrt(2*pi) * sigma)^{-1} * exp(-w^2 / (2*sigma^2))`. -/
def phiSigma (w : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(w ^ 2) / (2 * sigma2))

lemma sigma2_gt : (34657 / 100000 : ℝ) < sigma2 := by
  unfold sigma2
  have h := Real.log_two_gt_d9
  linarith

lemma sigma2_lt : sigma2 < (34658 / 100000 : ℝ) := by
  unfold sigma2
  have h := Real.log_two_lt_d9
  linarith

lemma sigma2_pos : 0 < sigma2 := by
  linarith [sigma2_gt]

lemma sigma_pos : 0 < sigma := Real.sqrt_pos.mpr sigma2_pos

lemma sigma_sq : sigma ^ 2 = sigma2 := Real.sq_sqrt (le_of_lt sigma2_pos)

lemma phiSigma_nonneg (w : ℝ) : 0 ≤ phiSigma w := by
  unfold phiSigma
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt sigma_pos)))
    (le_of_lt (Real.exp_pos _))

lemma phiSigma_pos (w : ℝ) : 0 < phiSigma w := by
  unfold phiSigma
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs : 0 < sigma := sigma_pos
  positivity

lemma integrable_phiSigma : Integrable phiSigma volume := by
  have hb : 0 < (2 * sigma2)⁻¹ := inv_pos.mpr (mul_pos two_pos sigma2_pos)
  have h := (integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * Real.pi) * sigma)⁻¹
  refine h.congr (ae_of_all _ fun w => ?_)
  dsimp only
  have heq : -(2 * sigma2)⁻¹ * w ^ 2 = -(w ^ 2) / (2 * sigma2) := by ring
  unfold phiSigma
  rw [heq]

/-- The Gaussian step density `phiSigma` integrates to `1` over `ℝ`. -/
lemma integral_phiSigma : ∫ w : ℝ, phiSigma w = 1 := by
  unfold phiSigma
  rw [MeasureTheory.integral_const_mul]
  have heq : (fun w : ℝ => Real.exp (-(w ^ 2) / (2 * sigma2))) =
      (fun w : ℝ => Real.exp (-((2 * sigma2)⁻¹) * w ^ 2)) := by
    ext w; congr 1; ring
  rw [heq, integral_gaussian]
  have hs2 : 0 < sigma2 := sigma2_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / (2 * sigma2)⁻¹ = (2 * Real.pi) * sigma2 := by field_simp
  rw [hdiv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  change (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * (Real.sqrt (2 * Real.pi) * sigma) = 1
  have hne : Real.sqrt (2 * Real.pi) * sigma ≠ 0 := by
    have := sigma_pos; positivity
  exact inv_mul_cancel₀ hne

/-- Elementary upper bound `Real.exp x ≤ (1 - x)⁻¹` for `x < 1`. -/
lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  have hinv := inv_anti₀ hpos h1
  simpa [inv_inv] using hinv

/-- Elementary upper bound `Real.log 3 < 111/100`, used for the base case at `n = 0`. -/
lemma log_three_lt : Real.log 3 < 111 / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
  have he1 : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (111 / 100 : ℝ) ≤ Real.exp (11 / 100) := by
    linarith [Real.add_one_le_exp (11 / 100 : ℝ)]
  have hsplit : Real.exp (111 / 100 : ℝ) = Real.exp 1 * Real.exp (11 / 100) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have h1 : (27182818283 / 10000000000 : ℝ) * (111 / 100) < Real.exp 1 * (111 / 100) :=
    mul_lt_mul_of_pos_right he1 (by norm_num)
  have h2 : Real.exp 1 * (111 / 100) ≤ Real.exp 1 * Real.exp (11 / 100) :=
    mul_le_mul_of_nonneg_left he2 (le_of_lt (Real.exp_pos 1))
  have hnum : (3 : ℝ) < (27182818283 / 10000000000 : ℝ) * (111 / 100) := by norm_num
  linarith

/-- Elementary upper bound `Real.exp (606 / 100) < 435`. -/
lemma exp_606_lt : Real.exp (606 / 100 : ℝ) < 435 := by
  have he1 : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have h6 : Real.exp 6 < (27182818286 / 10000000000 : ℝ) ^ 6 := by
    have : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hf : Real.exp (6 / 100 : ℝ) ≤ (1 - 6 / 100 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
  have hsplit : Real.exp (606 / 100 : ℝ) = Real.exp 6 * Real.exp (6 / 100) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have h1 : Real.exp 6 * Real.exp (6 / 100) ≤ Real.exp 6 * (1 - 6 / 100 : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 6))
  have h2 : Real.exp 6 * (1 - 6 / 100 : ℝ)⁻¹ <
      (27182818286 / 10000000000 : ℝ) ^ 6 * (1 - 6 / 100 : ℝ)⁻¹ :=
    mul_lt_mul_of_pos_right h6 (by norm_num)
  have hbound : (27182818286 / 10000000000 : ℝ) ^ 6 * (1 - 6 / 100 : ℝ)⁻¹ < 435 := by norm_num
  linarith

/-- Elementary upper bound `Real.exp 5 < 150`. -/
lemma exp_5_lt : Real.exp 5 < 150 := by
  have he1 : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h5]
  have hp : (Real.exp 1) ^ 5 < (27182818286 / 10000000000 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 5 < 150 := by norm_num
  linarith

/-- Elementary upper bound `Real.exp (-(548 / 100)) < 46 / 10000`. -/
lemma exp_neg_548_lt : Real.exp (-(548 / 100 : ℝ)) < 46 / 10000 := by
  rw [Real.exp_neg]
  have he1 : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : (27182818283 / 10000000000 : ℝ) ^ 5 < Real.exp 5 := by
    have : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  have hf : (1 + 48 / 100 : ℝ) ≤ Real.exp (48 / 100) := by
    linarith [Real.add_one_le_exp (48 / 100 : ℝ)]
  have hsplit : Real.exp (548 / 100 : ℝ) = Real.exp 5 * Real.exp (48 / 100) := by
    rw [← Real.exp_add]; norm_num
  have hgt : (219 : ℝ) < Real.exp (548 / 100) := by
    rw [hsplit]
    have hnum : (219 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 5 * (1 + 48 / 100) := by norm_num
    have h1 : (27182818283 / 10000000000 : ℝ) ^ 5 * (1 + 48 / 100) <
        Real.exp 5 * (1 + 48 / 100) := mul_lt_mul_of_pos_right h5 (by norm_num)
    have h2 : Real.exp 5 * (1 + 48 / 100) ≤ Real.exp 5 * Real.exp (48 / 100) :=
      mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 5))
    linarith
  have hinv : (Real.exp (548 / 100))⁻¹ < (219 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hgt
  have hnum2 : (219 : ℝ)⁻¹ < 46 / 10000 := by norm_num
  linarith

/-- Elementary lower bound `43 / 100 < Real.exp (43 / 100)` (for `[13/10, 9/5]` lower bound). -/
lemma exp_043_gt : (143 / 100 : ℝ) < Real.exp (43 / 100) := by
  have h := Real.add_one_le_exp (43 / 100 : ℝ)
  have hsq : Real.exp (43 / 100 : ℝ) = (Real.exp (43 / 200)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hsq]
  have h1 : (1 + 43 / 200 : ℝ) ≤ Real.exp (43 / 200) := by
    linarith [Real.add_one_le_exp (43 / 200 : ℝ)]
  nlinarith

/-! ## Section 2: Binary Mitosis Recursion, Monotonicity & Tilted Frame -/

/-- Gaussian convolution `(u * phiSigma)(x) = ∫ w, u(x - w) * phiSigma(w) dw`. -/
def convPhi (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ w : ℝ, u (x - w) * phiSigma w

/-- Binary mitosis operator `T[u](x) = 1 - (1 - (u * phiSigma)(x))^2`. -/
def mitosisStep (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  let p := convPhi u x
  1 - (1 - p) ^ 2

/-- Exact binary mitosis BRW upper-tail sequence `u_n(x) = P(M_n > x)`. -/
def uSeq : ℕ → ℝ → ℝ
  | 0, x => if x < 0 then 1 else 0
  | n + 1, x => mitosisStep (uSeq n) x

lemma convPhi_eq_sub_left (u : ℝ → ℝ) (x : ℝ) :
    convPhi u x = ∫ y : ℝ, u y * phiSigma (x - y) := by
  unfold convPhi
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun y : ℝ => u y * phiSigma (x - y)) volume x
  simpa [sub_sub_cancel] using h

lemma integrable_conv_integrand {u : ℝ → ℝ} (hm : Measurable u)
    (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) (x : ℝ) :
    Integrable (fun w : ℝ => u (x - w) * phiSigma w) volume := by
  refine integrable_phiSigma.mono' ?_ (ae_of_all _ fun w => ?_)
  · exact (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      (by unfold phiSigma; fun_prop)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 _) (phiSigma_nonneg _))]
    exact mul_le_of_le_one_left (phiSigma_nonneg _) (h1 _)

lemma convPhi_bounds {u : ℝ → ℝ} (hm : Measurable u)
    (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) (x : ℝ) :
    0 ≤ convPhi u x ∧ convPhi u x ≤ 1 := by
  constructor
  · exact integral_nonneg fun w => mul_nonneg (h0 _) (phiSigma_nonneg _)
  · calc convPhi u x = ∫ w : ℝ, u (x - w) * phiSigma w := rfl
      _ ≤ ∫ w : ℝ, phiSigma w :=
          integral_mono (integrable_conv_integrand hm h0 h1 x) integrable_phiSigma
            (fun w => mul_le_of_le_one_left (phiSigma_nonneg _) (h1 _))
      _ = 1 := integral_phiSigma

lemma convPhi_measurable {u : ℝ → ℝ} (hm : Measurable u) :
    Measurable (convPhi u) := by
  have heq : convPhi u = fun x : ℝ => ∫ y : ℝ, u y * phiSigma (x - y) := by
    ext x; exact convPhi_eq_sub_left u x
  rw [heq]
  have hprod : StronglyMeasurable (fun p : ℝ × ℝ => u p.2 * phiSigma (p.1 - p.2)) := by
    refine (hm.comp measurable_snd).stronglyMeasurable.mul ?_
    unfold phiSigma
    exact (Continuous.measurable (by fun_prop)).stronglyMeasurable
  exact hprod.integral_prod_right'.measurable

lemma uSeq_props (n : ℕ) :
    Measurable (uSeq n) ∧ (∀ x, 0 ≤ uSeq n x) ∧ (∀ x, uSeq n x ≤ 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    · intro x; unfold uSeq; split_ifs <;> norm_num
    · intro x; unfold uSeq; split_ifs <;> norm_num
  | succ n ih =>
    rcases ih with ⟨hm, h0, h1⟩
    have hcm : Measurable (convPhi (uSeq n)) := convPhi_measurable hm
    refine ⟨?_, ?_, ?_⟩
    · change Measurable (fun x => mitosisStep (uSeq n) x)
      unfold mitosisStep
      exact measurable_const.sub ((measurable_const.sub hcm).pow_const 2)
    · intro x
      unfold uSeq mitosisStep
      have ⟨hp0, hp1⟩ := convPhi_bounds hm h0 h1 x
      dsimp only; nlinarith
    · intro x
      unfold uSeq mitosisStep
      have ⟨hp0, hp1⟩ := convPhi_bounds hm h0 h1 x
      dsimp only; nlinarith

/-- Monotonicity of the binary mitosis operator `T` on `[0, 1]`-valued measurable functions. -/
lemma mitosisStep_mono {u v : ℝ → ℝ}
    (hmu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    (hmv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1)
    (hle : ∀ x, u x ≤ v x) (x : ℝ) :
    mitosisStep u x ≤ mitosisStep v x := by
  unfold mitosisStep
  have ⟨hp0, hp1⟩ := convPhi_bounds hmu hu0 hu1 x
  have ⟨hq0, hq1⟩ := convPhi_bounds hmv hv0 hv1 x
  have hpq : convPhi u x ≤ convPhi v x :=
    integral_mono (integrable_conv_integrand hmu hu0 hu1 x)
      (integrable_conv_integrand hmv hv0 hv1 x)
      (fun w => mul_le_mul_of_nonneg_right (hle (x - w)) (phiSigma_nonneg w))
  dsimp only
  nlinarith

/-- Hard-ceiling linear upper bound `T[w](x) ≤ min 1 (2 * (w * phiSigma)(x))`. -/
lemma mitosisStep_le_min_two_conv {w : ℝ → ℝ}
    (hmw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (x : ℝ) :
    mitosisStep w x ≤ min 1 (2 * convPhi w x) := by
  unfold mitosisStep
  have ⟨hp0, hp1⟩ := convPhi_bounds hmw hw0 hw1 x
  dsimp only
  exact le_min (by nlinarith) (by nlinarith)

/-- Translation equivariance of `mitosisStep`. -/
lemma mitosisStep_translate (w : ℝ → ℝ) (c x : ℝ) :
    mitosisStep (fun t => w (t - c)) (x + c) = mitosisStep w x := by
  unfold mitosisStep convPhi
  have h : (∫ y : ℝ, w (x + c - y - c) * phiSigma y) = ∫ y : ℝ, w (x - y) * phiSigma y := by
    congr 1; ext y; congr 2; ring
  rw [h]

/-- **Exact Tilted-Frame Identity:**
For `sigma2 = (1/2) * ln 2`, setting `F(u) = exp(2*u) * w(u)`,
`2 * (w * phiSigma)(z + ln 2) = exp(-2*z) * ∫ s, F(z - s) * phiSigma(s) ds`. -/
lemma tilted_conv_eq (w : ℝ → ℝ) (z : ℝ) :
    2 * convPhi w (z + Real.log 2) =
      Real.exp (-(2 * z)) * ∫ s : ℝ, (Real.exp (2 * (z - s)) * w (z - s)) * phiSigma s := by
  unfold convPhi
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun s : ℝ => 2 * (w (z + Real.log 2 - s) * phiSigma s)) (Real.log 2)
  rw [← hshift]
  congr 1; ext s
  have hsub : z + Real.log 2 - (s + Real.log 2) = z - s := by ring
  rw [hsub]
  unfold phiSigma
  have hs2 : 2 * sigma2 = Real.log 2 := by unfold sigma2; ring
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have hexp_id : 2 * Real.exp (-((s + Real.log 2) ^ 2) / (2 * sigma2)) =
      Real.exp (-(2 * s)) * Real.exp (-(s ^ 2) / (2 * sigma2)) := by
    have h2 : (2 : ℝ) * Real.exp (-((s + Real.log 2) ^ 2) / (2 * sigma2)) =
        Real.exp (Real.log 2) * Real.exp (-((s + Real.log 2) ^ 2) / (2 * sigma2)) := by
      rw [Real.exp_log two_pos]
    rw [h2, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hs2]
    field_simp [hlog_ne]
    ring
  calc 2 * (w (z - s) * ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
          Real.exp (-((s + Real.log 2) ^ 2) / (2 * sigma2))))
      = w (z - s) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
          (2 * Real.exp (-((s + Real.log 2) ^ 2) / (2 * sigma2))) := by ring
    _ = w (z - s) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
          (Real.exp (-(2 * s)) * Real.exp (-(s ^ 2) / (2 * sigma2))) := by rw [hexp_id]
    _ = Real.exp (-(2 * z)) * ((Real.exp (2 * (z - s)) * w (z - s)) *
          ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(s ^ 2) / (2 * sigma2)))) := by
        have hzz : Real.exp (-(2 * z)) * Real.exp (2 * (z - s)) = Real.exp (-(2 * s)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc w (z - s) * (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
              (Real.exp (-(2 * s)) * Real.exp (-(s ^ 2) / (2 * sigma2)))
            = Real.exp (-(2 * s)) * (w (z - s) * ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
                Real.exp (-(s ^ 2) / (2 * sigma2)))) := by ring
          _ = (Real.exp (-(2 * z)) * Real.exp (2 * (z - s))) *
              (w (z - s) * ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
                Real.exp (-(s ^ 2) / (2 * sigma2)))) := by rw [hzz]
          _ = _ := by ring

/-! ## Section 3: Exact Closed-Form Gaussian Derivative Convolution -/

/-- **Exact Gaussian Derivative Convolution Identity:**
For any `v > 0` and `x : ℝ`,
`∫ s, (x - s) * exp(-(x - s)^2 / (2*v)) * phiSigma(s) ds =
   (v / (v + sigma2)) * sqrt(v / (v + sigma2)) * x * exp(-x^2 / (2*(v + sigma2)))`. -/
lemma gaussian_deriv_conv {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ∫ s : ℝ, (x - s) * Real.exp (-((x - s) ^ 2) / (2 * v)) * phiSigma s =
      (v / (v + sigma2)) * Real.sqrt (v / (v + sigma2)) * x *
        Real.exp (-(x ^ 2) / (2 * (v + sigma2))) := by
  have hs2 : 0 < sigma2 := sigma2_pos
  have hvs : 0 < v + sigma2 := by linarith
  set r : ℝ := v / (v + sigma2) with hr_def
  set c : ℝ := (1 - r) * x with hc_def
  set a : ℝ := (v + sigma2) / (2 * v * sigma2) with ha_def
  have ha_pos : 0 < a := by positivity
  -- Complete the square in the exponent
  have hsq : ∀ s : ℝ,
      -((x - s) ^ 2) / (2 * v) + (-(s ^ 2) / (2 * sigma2)) =
        -(x ^ 2) / (2 * (v + sigma2)) + (-a * (s - c) ^ 2) := by
    intro s
    have h1r : 1 - r = sigma2 / (v + sigma2) := by
      rw [hr_def]; field_simp [ne_of_gt hvs]; ring
    rw [hc_def, h1r, ha_def]
    field_simp [ne_of_gt hv, ne_of_gt hs2, ne_of_gt hvs]
    ring
  -- Factor out constants and shift s = u + c
  have hrew : (fun s : ℝ => (x - s) * Real.exp (-((x - s) ^ 2) / (2 * v)) * phiSigma s) =
      fun s : ℝ =>
        ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(x ^ 2) / (2 * (v + sigma2)))) *
          ((x - s) * Real.exp (-a * (s - c) ^ 2)) := by
    ext s
    unfold phiSigma
    calc (x - s) * Real.exp (-((x - s) ^ 2) / (2 * v)) *
            ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(s ^ 2) / (2 * sigma2)))
        = (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * (x - s) *
            (Real.exp (-((x - s) ^ 2) / (2 * v)) * Real.exp (-(s ^ 2) / (2 * sigma2))) := by ring
      _ = (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * (x - s) *
            Real.exp (-((x - s) ^ 2) / (2 * v) + (-(s ^ 2) / (2 * sigma2))) := by
          rw [Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * (x - s) *
            (Real.exp (-(x ^ 2) / (2 * (v + sigma2))) * Real.exp (-a * (s - c) ^ 2)) := by
          rw [hsq s, Real.exp_add]
      _ = _ := by ring
  rw [hrew, MeasureTheory.integral_const_mul]
  -- Shift variable s = u + c
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun u : ℝ => (x - u) * Real.exp (-a * (u - c) ^ 2)) c
  rw [← hshift]
  have hlin : (fun u : ℝ => (x - (u + c)) * Real.exp (-a * (u + c - c) ^ 2)) =
      fun u : ℝ => (r * x) * Real.exp (-a * u ^ 2) - u * Real.exp (-a * u ^ 2) := by
    ext u
    have hxc : x - (u + c) = r * x - u := by rw [hc_def]; ring
    have huc : u + c - c = u := by ring
    rw [hxc, huc]; ring
  rw [hlin]
  have hi1 : Integrable (fun u : ℝ => (r * x) * Real.exp (-a * u ^ 2)) volume :=
    (integrable_exp_neg_mul_sq ha_pos).const_mul (r * x)
  have hi2 : Integrable (fun u : ℝ => u * Real.exp (-a * u ^ 2)) volume :=
    integrable_mul_exp_neg_mul_sq ha_pos
  rw [MeasureTheory.integral_sub hi1 hi2]
  -- Odd integral vanishes by u ↦ -u
  have hodd : ∫ u : ℝ, u * Real.exp (-a * u ^ 2) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self (fun u : ℝ => u * Real.exp (-a * u ^ 2)) volume
    have hsym : (fun u : ℝ => (-u) * Real.exp (-a * (-u) ^ 2)) =
        fun u : ℝ => -(u * Real.exp (-a * u ^ 2)) := by
      ext u; simp
    rw [hsym, MeasureTheory.integral_neg] at hneg
    linarith
  rw [hodd, sub_zero, MeasureTheory.integral_const_mul, integral_gaussian]
  -- Simplify √(π / a) / (√(2π) * σ) = √(v / (v + σ²))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs : 0 < sigma := sigma_pos
  have hsqrt_id : (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.sqrt (Real.pi / a) =
      Real.sqrt (v / (v + sigma2)) := by
    have h1 : Real.pi / a = (2 * Real.pi * sigma2) * (v / (v + sigma2)) := by
      rw [ha_def]; field_simp [ne_of_gt hv, ne_of_gt hs2, ne_of_gt hvs]
    rw [h1, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * sigma2),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    change (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
      (Real.sqrt (2 * Real.pi) * sigma * Real.sqrt (v / (v + sigma2))) = _
    have hne : Real.sqrt (2 * Real.pi) * sigma ≠ 0 := by positivity
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  calc (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(x ^ 2) / (2 * (v + sigma2))) *
          (r * x * Real.sqrt (Real.pi / a))
      = r * ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.sqrt (Real.pi / a)) * x *
          Real.exp (-(x ^ 2) / (2 * (v + sigma2))) := by ring
    _ = r * Real.sqrt (v / (v + sigma2)) * x * Real.exp (-(x ^ 2) / (2 * (v + sigma2))) := by
        rw [hsqrt_id]

/-! ## Section 4: Global Supersolution Definition & Zero-Calculus Smooth Step -/

/-- Scale function `s(t) = t + (5/2) * sqrt(t)`. -/
def sFn (t : ℝ) : ℝ := t + (5 / 2) * Real.sqrt t

/-- Variance envelope `v(t) = sigma2 * s(t)`. -/
def vFn (t : ℝ) : ℝ := sigma2 * sFn t

/-- Moving Bramson shift `b(t) = (3/4) * log(s(t))`. -/
def bFn (t : ℝ) : ℝ := (3 / 4) * Real.log (sFn t)

/-- Time index `t_n = n + 4`. -/
def tOf (n : ℕ) : ℝ := (n : ℝ) + 4

/-- Smooth tilted envelope `Phi_n(z)` with `(C, A, B, y0) = (200, 15/4, 5/2, 1/2)`. -/
def phiSup (n : ℕ) (z : ℝ) : ℝ :=
  let t := tOf n
  let s := sFn t
  let x := z + bFn t + 1 / 2
  200 * (s * Real.sqrt s)⁻¹ * Real.exp (-(15 / 4) / Real.sqrt t) * x *
    Real.exp (-(x ^ 2) / (2 * vFn t))

/-- Global supersolution `w_n(z)` with fixed cap threshold `xc = 11/5` (zero root-finding). -/
def wSup (n : ℕ) (z : ℝ) : ℝ :=
  if z + bFn (tOf n) + 1 / 2 ≤ 11 / 5 then 1 else min 1 (Real.exp (-(2 * z)) * phiSup n z)

/-- Tilted supersolution `F_n(z) = exp(2*z) * w_n(z)`. -/
def FSup (n : ℕ) (z : ℝ) : ℝ := Real.exp (2 * z) * wSup n z

lemma tOf_ge_four (n : ℕ) : (4 : ℝ) ≤ tOf n := by
  unfold tOf; linarith [Nat.cast_nonneg (α := ℝ) n]

lemma sqrt_tOf_ge_two (n : ℕ) : (2 : ℝ) ≤ Real.sqrt (tOf n) := by
  have h : (4 : ℝ) ≤ tOf n := tOf_ge_four n
  calc (2 : ℝ) = Real.sqrt 4 := by norm_num
    _ ≤ Real.sqrt (tOf n) := Real.sqrt_le_sqrt h

lemma sFn_pos {t : ℝ} (ht : 0 < t) : 0 < sFn t := by
  unfold sFn
  have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  linarith

lemma vFn_pos {t : ℝ} (ht : 0 < t) : 0 < vFn t := mul_pos sigma2_pos (sFn_pos ht)

lemma sFn_four : sFn 4 = 9 := by
  unfold sFn
  have h4 : Real.sqrt 4 = 2 := by norm_num
  rw [h4]; norm_num

lemma sFn_mono {t1 t2 : ℝ} (h : t1 ≤ t2) : sFn t1 ≤ sFn t2 := by
  unfold sFn
  have := Real.sqrt_le_sqrt h
  linarith

lemma sFn_step_gt {t : ℝ} (ht : 0 ≤ t) : sFn t + 1 < sFn (t + 1) := by
  unfold sFn
  have hlt : Real.sqrt t < Real.sqrt (t + 1) := Real.sqrt_lt_sqrt ht (by linarith)
  linarith

lemma wSup_measurable (n : ℕ) : Measurable (wSup n) := by
  unfold wSup phiSup
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_le (measurable_id.add measurable_const |>.add measurable_const)
      measurable_const
  · refine measurable_const.min ?_
    exact (Continuous.measurable (by fun_prop))

lemma wSup_bounds (n : ℕ) (z : ℝ) : 0 ≤ wSup n z ∧ wSup n z ≤ 1 := by
  unfold wSup
  split_ifs with hx
  · exact ⟨by norm_num, le_rfl⟩
  · refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
    unfold phiSup
    have ht : 0 < tOf n := by linarith [tOf_ge_four n]
    have hs : 0 < sFn (tOf n) := sFn_pos ht
    have hxp : 0 < z + bFn (tOf n) + 1 / 2 := by linarith
    positivity

/-- Core positive-coefficient degree-10 polynomial inequality for `u ≥ 2`:
`4 * (4*u^2 + 5*u + 1)^2 * (4*u^3 + 10*u^2 + 4*u + 5)^2 ≤
   600 * (3465/10000) * u^4 * (2*u^2 + 5*u + 2) * (2*u^2 + 5*u)^2`. -/
lemma smooth_poly_ineq {u : ℝ} (hu : 2 ≤ u) :
    4 * (4 * u ^ 2 + 5 * u + 1) ^ 2 * (4 * u ^ 3 + 10 * u ^ 2 + 4 * u + 5) ^ 2 ≤
      600 * (3465 / 10000 : ℝ) * u ^ 4 * (2 * u ^ 2 + 5 * u + 2) * (2 * u ^ 2 + 5 * u) ^ 2 := by
  set d : ℝ := u - 2
  have hd : 0 ≤ d := by linarith
  have hu_eq : u = d + 2 := by ring
  rw [hu_eq]
  have hdiff :
      600 * (3465 / 10000 : ℝ) * (d + 2) ^ 4 * (2 * (d + 2) ^ 2 + 5 * (d + 2) + 2) *
          (2 * (d + 2) ^ 2 + 5 * (d + 2)) ^ 2 -
        4 * (4 * (d + 2) ^ 2 + 5 * (d + 2) + 1) ^ 2 *
          (4 * (d + 2) ^ 3 + 10 * (d + 2) ^ 2 + 4 * (d + 2) + 5) ^ 2 =
      486972 + (49386024 / 5) * d + (147925692 / 5) * d ^ 2 + (207754152 / 5) * d ^ 3 +
        34282760 * d ^ 4 + (90529282 / 5) * d ^ 5 + (31576452 / 5) * d ^ 6 +
        (14500827 / 10) * d ^ 7 + (1054181 / 5) * d ^ 8 + 17578 * d ^ 9 +
        (3196 / 5) * d ^ 10 := by
    ring
  have hnonneg : 0 ≤ 486972 + (49386024 / 5) * d + (147925692 / 5) * d ^ 2 +
      (207754152 / 5) * d ^ 3 + 34282760 * d ^ 4 + (90529282 / 5) * d ^ 5 +
      (31576452 / 5) * d ^ 6 + (14500827 / 10) * d ^ 7 + (1054181 / 5) * d ^ 8 +
      17578 * d ^ 9 + (3196 / 5) * d ^ 10 := by positivity
  linarith

/-- Exact cubic completion: if `p > 0`, `q ≥ 0`, `d > 0`, `4 * q^3 ≤ 27 * p^2 * d`,
then `p * Y^3 - q * Y^2 + d ≥ 0` for all `Y > 0`. -/
lemma cubic_nonneg_of_disc {p q d Y : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hdisc : 4 * q ^ 3 ≤ 27 * p ^ 2 * d) (hY : 0 < Y) :
    0 ≤ p * Y ^ 3 - q * Y ^ 2 + d := by
  set y0 : ℝ := 2 * q / (3 * p)
  have hy0 : 0 ≤ y0 := by positivity
  have hfact : p * Y ^ 3 - q * Y ^ 2 + (4 * q ^ 3) / (27 * p ^ 2) =
      (Y - y0) ^ 2 * (p * Y + p * y0 / 2) := by
    dsimp only [y0]
    field_simp [ne_of_gt hp]
    ring
  have hsq : 0 ≤ (Y - y0) ^ 2 * (p * Y + p * y0 / 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have hle : (4 * q ^ 3) / (27 * p ^ 2) ≤ d := by
    rw [div_le_iff₀ (by positivity : 0 < 27 * p ^ 2)]
    linarith
  linarith

/-- Helper: algebraic discriminant inequality for the cubic completion in `smooth_step_le`. -/
lemma smooth_disc_raw {t : ℝ} (ht4 : 4 ≤ t) :
    16 * (bFn (t + 1) - bFn t) ^ 2 * (vFn (t + 1)) ^ 2 ≤
      27 * (vFn t + sigma2) * (vFn (t + 1) - (vFn t + sigma2)) ^ 2 := by
  have ht : 0 < t := by linarith
  have ht1 : 0 < t + 1 := by linarith
  set u : ℝ := Real.sqrt t
  set w : ℝ := Real.sqrt (t + 1)
  have hu2 : 2 ≤ u := by
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht4
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht1
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  have hw_sq : w ^ 2 = t + 1 := Real.sq_sqrt (le_of_lt ht1)
  have hwu_diff : (w - u) * (w + u) = 1 := by nlinarith
  have hwu_pos : 0 < w - u := by nlinarith
  have hwu_le : w ≤ u + 1 / (2 * u) := by
    have h1 : 2 * u < w + u := by nlinarith
    have h2 : w - u < 1 / (2 * u) := by
      rw [lt_div_iff₀ (by positivity : 0 < 2 * u)]; nlinarith
    linarith
  set s0 : ℝ := sFn t
  set s1 : ℝ := sFn (t + 1)
  set sp : ℝ := s0 + 1
  set delta : ℝ := bFn (t + 1) - bFn t
  have hs0_pos : 0 < s0 := sFn_pos ht
  have hs1_pos : 0 < s1 := sFn_pos ht1
  have hsp_pos : 0 < sp := by linarith
  have hdelta_pos : 0 < delta := by
    dsimp only [delta, bFn]
    have hlt : sFn t < sFn (t + 1) := by linarith [sFn_step_gt (le_of_lt ht)]
    linarith [Real.log_lt_log hs0_pos hlt]
  have hdelta_le : delta ≤ (3 / 4) * ((s1 - s0) / s0) := by
    dsimp only [delta, bFn]
    rw [← mul_sub, ← Real.log_div (ne_of_gt hs1_pos) (ne_of_gt hs0_pos)]
    have h := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
    have heq : s1 / s0 - 1 = (s1 - s0) / s0 := by field_simp [ne_of_gt hs0_pos]
    linarith
  have hs1_sub_s0 : s1 - s0 = 1 + (5 / 2) * (w - u) := by
    dsimp only [s1, s0, sFn, w, u]; ring
  have hv1_sub_vp : vFn (t + 1) - (vFn t + sigma2) = sigma2 * ((5 / 2) * (w - u)) := by
    dsimp only [vFn, sFn, w, u]; ring
  have hstep1 : 16 * delta ^ 2 * (vFn (t + 1)) ^ 2 ≤
      9 * ((s1 - s0) ^ 2 / s0 ^ 2) * (sigma2 ^ 2 * s1 ^ 2) := by
    have hd2 : delta ^ 2 ≤ ((3 / 4) * ((s1 - s0) / s0)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hdelta_pos) hdelta_le 2
    have hd2' : 16 * delta ^ 2 ≤ 9 * ((s1 - s0) ^ 2 / s0 ^ 2) := by
      have : 16 * ((3 / 4 : ℝ) * ((s1 - s0) / s0)) ^ 2 = 9 * ((s1 - s0) ^ 2 / s0 ^ 2) := by ring
      linarith
    have hv1_eq : (vFn (t + 1)) ^ 2 = sigma2 ^ 2 * s1 ^ 2 := by dsimp only [vFn, s1]; ring
    rw [hv1_eq]
    exact mul_le_mul_of_nonneg_right hd2' (by positivity)
  have hwu_sum : w + u + 5 / 2 ≤ (4 * u ^ 2 + 5 * u + 1) / (2 * u) := by
    have h1 : w + u + 5 / 2 ≤ (u + 1 / (2 * u)) + u + 5 / 2 := by linarith
    have h2 : (u + 1 / (2 * u)) + u + 5 / 2 = (4 * u ^ 2 + 5 * u + 1) / (2 * u) := by
      field_simp [ne_of_gt hu_pos]; ring
    linarith
  have hs1_ub : s1 ≤ (4 * u ^ 3 + 10 * u ^ 2 + 4 * u + 5) / (4 * u) := by
    have h1 : s1 = u ^ 2 + 1 + (5 / 2) * w := by
      dsimp only [s1, sFn]; change t + 1 + 5 / 2 * w = u ^ 2 + 1 + 5 / 2 * w; rw [hu_sq]
    have h2 : u ^ 2 + 1 + (5 / 2) * w ≤ u ^ 2 + 1 + (5 / 2) * (u + 1 / (2 * u)) := by linarith
    have h3 : u ^ 2 + 1 + (5 / 2) * (u + 1 / (2 * u)) =
        (4 * u ^ 3 + 10 * u ^ 2 + 4 * u + 5) / (4 * u) := by
      field_simp [ne_of_gt hu_pos]; ring
    linarith
  have hpoly := smooth_poly_ineq hu2
  have hs2_lo : (3465 / 10000 : ℝ) ≤ sigma2 := by linarith [sigma2_gt]
  have hsp_eq : 2 * sp = 2 * u ^ 2 + 5 * u + 2 := by
    dsimp only [sp, s0, sFn]; change 2 * (t + 5 / 2 * u + 1) = 2 * u ^ 2 + 5 * u + 2
    rw [hu_sq]; ring
  have hs0_eq : 2 * s0 = 2 * u ^ 2 + 5 * u := by
    dsimp only [s0, sFn]; change 2 * (t + 5 / 2 * u) = 2 * u ^ 2 + 5 * u
    rw [hu_sq]; ring
  have hmain_bound : 4 * (w + u + 5 / 2) ^ 2 * s1 ^ 2 ≤ 75 * sigma2 * sp * s0 ^ 2 := by
    have h1 : (w + u + 5 / 2) ^ 2 ≤ ((4 * u ^ 2 + 5 * u + 1) / (2 * u)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hwu_sum 2
    have h2 : s1 ^ 2 ≤ ((4 * u ^ 3 + 10 * u ^ 2 + 4 * u + 5) / (4 * u)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hs1_pos) hs1_ub 2
    have hprod : 4 * (w + u + 5 / 2) ^ 2 * s1 ^ 2 ≤
        4 * ((4 * u ^ 2 + 5 * u + 1) / (2 * u)) ^ 2 *
          ((4 * u ^ 3 + 10 * u ^ 2 + 4 * u + 5) / (4 * u)) ^ 2 := by
      have hm := mul_le_mul h1 h2 (sq_nonneg s1) (sq_nonneg _)
      have hm4 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)
      calc 4 * (w + u + 5 / 2) ^ 2 * s1 ^ 2 = 4 * ((w + u + 5 / 2) ^ 2 * s1 ^ 2) := by ring
        _ ≤ 4 * (((4 * u ^ 2 + 5 * u + 1) / (2 * u)) ^ 2 *
            ((4 * u ^ 3 + 10 * u ^ 2 + 4 * u + 5) / (4 * u)) ^ 2) := hm4
        _ = _ := by ring
    have hdiv_eq : 4 * ((4 * u ^ 2 + 5 * u + 1) / (2 * u)) ^ 2 *
          ((4 * u ^ 3 + 10 * u ^ 2 + 4 * u + 5) / (4 * u)) ^ 2 =
        (4 * (4 * u ^ 2 + 5 * u + 1) ^ 2 * (4 * u ^ 3 + 10 * u ^ 2 + 4 * u + 5) ^ 2) /
          (64 * u ^ 4) := by
      have hu4 : u ≠ 0 := ne_of_gt hu_pos
      field_simp [hu4]; ring
    have hrhs_eq : (600 * (3465 / 10000 : ℝ) * u ^ 4 * (2 * u ^ 2 + 5 * u + 2) *
          (2 * u ^ 2 + 5 * u) ^ 2) / (64 * u ^ 4) =
        75 * (3465 / 10000 : ℝ) * sp * s0 ^ 2 := by
      rw [← hsp_eq, ← hs0_eq]
      have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hu_pos)
      calc (600 * (3465 / 10000 : ℝ) * u ^ 4 * (2 * sp) * (2 * s0) ^ 2) / (64 * u ^ 4)
          = (75 * (3465 / 10000 : ℝ) * sp * s0 ^ 2 * (64 * u ^ 4)) / (64 * u ^ 4) := by ring
        _ = 75 * (3465 / 10000 : ℝ) * sp * s0 ^ 2 :=
            mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hu4)
    have hdiv_le := div_le_div_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤ 64 * u ^ 4)
    have hsig_le : 75 * (3465 / 10000 : ℝ) * sp * s0 ^ 2 ≤ 75 * sigma2 * sp * s0 ^ 2 := by
      have hsc : 0 ≤ 75 * sp * s0 ^ 2 := by positivity
      calc 75 * (3465 / 10000 : ℝ) * sp * s0 ^ 2
          = (3465 / 10000 : ℝ) * (75 * sp * s0 ^ 2) := by ring
        _ ≤ sigma2 * (75 * sp * s0 ^ 2) := mul_le_mul_of_nonneg_right hs2_lo hsc
        _ = 75 * sigma2 * sp * s0 ^ 2 := by ring
    calc 4 * (w + u + 5 / 2) ^ 2 * s1 ^ 2
        ≤ 4 * ((4 * u ^ 2 + 5 * u + 1) / (2 * u)) ^ 2 *
            ((4 * u ^ 3 + 10 * u ^ 2 + 4 * u + 5) / (4 * u)) ^ 2 := hprod
      _ = (4 * (4 * u ^ 2 + 5 * u + 1) ^ 2 * (4 * u ^ 3 + 10 * u ^ 2 + 4 * u + 5) ^ 2) /
            (64 * u ^ 4) := hdiv_eq
      _ ≤ (600 * (3465 / 10000 : ℝ) * u ^ 4 * (2 * u ^ 2 + 5 * u + 2) *
            (2 * u ^ 2 + 5 * u) ^ 2) / (64 * u ^ 4) := hdiv_le
      _ = 75 * (3465 / 10000 : ℝ) * sp * s0 ^ 2 := hrhs_eq
      _ ≤ 75 * sigma2 * sp * s0 ^ 2 := hsig_le
  have hstep2 : 9 * ((s1 - s0) ^ 2 / s0 ^ 2) * (sigma2 ^ 2 * s1 ^ 2) ≤
      27 * (vFn t + sigma2) * (vFn (t + 1) - (vFn t + sigma2)) ^ 2 := by
    rw [hs1_sub_s0, hv1_sub_vp]
    have hwu_mul : 1 + (5 / 2) * (w - u) = (w - u) * (w + u + 5 / 2) := by
      have : (w - u) * (w + u) = 1 := hwu_diff
      linarith
    rw [hwu_mul]
    have hvp_eq : vFn t + sigma2 = sigma2 * sp := by dsimp only [vFn, sp, s0]; ring
    rw [hvp_eq]
    have hfac_nn : 0 ≤ (9 / 4 : ℝ) * sigma2 ^ 2 * (w - u) ^ 2 / s0 ^ 2 := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hmain_bound hfac_nn
    have hs0_ne : s0 ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs0_pos)
    have hlhs_s : (9 / 4 : ℝ) * sigma2 ^ 2 * (w - u) ^ 2 / s0 ^ 2 *
        (4 * (w + u + 5 / 2) ^ 2 * s1 ^ 2) =
      9 * (((w - u) * (w + u + 5 / 2)) ^ 2 / s0 ^ 2) * (sigma2 ^ 2 * s1 ^ 2) := by
      field_simp [hs0_ne]
    have hrhs_s : (9 / 4 : ℝ) * sigma2 ^ 2 * (w - u) ^ 2 / s0 ^ 2 *
        (75 * sigma2 * sp * s0 ^ 2) =
      27 * (sigma2 * sp) * (sigma2 * ((5 / 2) * (w - u))) ^ 2 := by
      field_simp [hs0_ne]; ring
    rw [hlhs_s, hrhs_s] at hscaled
    exact hscaled
  exact le_trans hstep1 hstep2

/-- **Zero-Calculus Smooth Step Inequality (`Phi_n * phiSigma ≤ Phi_{n+1}`):**
For every `n : ℕ` and every `z : ℝ` with `Y > delta`,
`(∫ s, phiSup n (z - s) * phiSigma s) ≤ phiSup (n + 1) z`. -/
lemma smooth_step_le (n : ℕ) (z : ℝ)
    (hYgt : bFn (tOf (n + 1)) - bFn (tOf n) < z + bFn (tOf (n + 1)) + 1 / 2) :
    ∫ s : ℝ, phiSup n (z - s) * phiSigma s ≤ phiSup (n + 1) z := by
  set t : ℝ := tOf n
  have ht1_eq : tOf (n + 1) = t + 1 := by unfold t tOf; push_cast; ring
  rw [ht1_eq] at hYgt
  have ht4 : 4 ≤ t := tOf_ge_four n
  have ht : 0 < t := by linarith
  have ht1 : 0 < t + 1 := by linarith
  set u : ℝ := Real.sqrt t
  set w : ℝ := Real.sqrt (t + 1)
  have hu2 : 2 ≤ u := sqrt_tOf_ge_two n
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht1
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  have hw_sq : w ^ 2 = t + 1 := Real.sq_sqrt (le_of_lt ht1)
  have hwu_diff : (w - u) * (w + u) = 1 := by nlinarith
  have hwu_pos : 0 < w - u := by nlinarith
  have hwu_le : w ≤ u + 1 / (2 * u) := by
    have h1 : 2 * u < w + u := by nlinarith
    have h2 : w - u < 1 / (2 * u) := by
      rw [lt_div_iff₀ (by positivity : 0 < 2 * u)]
      nlinarith
    linarith
  set s0 : ℝ := sFn t
  set s1 : ℝ := sFn (t + 1)
  set sp : ℝ := s0 + 1
  set v0 : ℝ := vFn t
  set vp : ℝ := v0 + sigma2
  set v1 : ℝ := vFn (t + 1)
  set delta : ℝ := bFn (t + 1) - bFn t
  set Y : ℝ := z + bFn (t + 1) + 1 / 2
  have hs0_pos : 0 < s0 := sFn_pos ht
  have hs1_pos : 0 < s1 := sFn_pos ht1
  have hsp_pos : 0 < sp := by linarith
  have hv0_pos : 0 < v0 := vFn_pos ht
  have hvp_pos : 0 < vp := by linarith [sigma2_pos]
  have hv1_pos : 0 < v1 := vFn_pos ht1
  have hv1_gt_vp : vp < v1 := by
    have := sFn_step_gt (le_of_lt ht)
    have hs2 := sigma2_pos
    change sigma2 * sFn t + sigma2 < sigma2 * sFn (t + 1)
    nlinarith
  have hdelta_pos : 0 < delta := by
    unfold delta bFn
    have hlt : sFn t < sFn (t + 1) := by linarith [sFn_step_gt (le_of_lt ht)]
    have hlog := Real.log_lt_log hs0_pos hlt
    linarith
  have hY_pos : 0 < Y := by linarith
  have hYd_pos : 0 < Y - delta := by linarith
  -- Evaluate LHS exactly via gaussian_deriv_conv
  have hlhs : ∫ s : ℝ, phiSup n (z - s) * phiSigma s =
      200 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(15 / 4) / u) *
        ((v0 / vp) * Real.sqrt (v0 / vp) * (Y - delta) *
          Real.exp (-((Y - delta) ^ 2) / (2 * vp))) := by
    have hrew : (fun s : ℝ => phiSup n (z - s) * phiSigma s) =
        fun s : ℝ =>
          (200 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(15 / 4) / u)) *
            (((Y - delta) - s) * Real.exp (-(((Y - delta) - s) ^ 2) / (2 * v0)) *
              phiSigma s) := by
      ext s
      unfold phiSup
      have harg : z - s + bFn t + 1 / 2 = (Y - delta) - s := by dsimp only [Y, delta]; ring
      change 200 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(15 / 4) / u) *
          (z - s + bFn t + 1 / 2) * Real.exp (-((z - s + bFn t + 1 / 2) ^ 2) / (2 * v0)) *
          phiSigma s = _
      rw [harg]; ring
    rw [hrew, MeasureTheory.integral_const_mul, gaussian_deriv_conv hv0_pos (Y - delta)]
  rw [hlhs]
  -- Simplify (s0 * sqrt s0)^{-1} * (v0/vp) * sqrt(v0/vp) = (sp * sqrt sp)^{-1}
  have hv_rat : v0 / vp = s0 / sp := by
    dsimp only [v0, vp, vFn, sp, s0]
    have hne := ne_of_gt sigma2_pos
    field_simp [hne, ne_of_gt hsp_pos]
  have hcancel : (s0 * Real.sqrt s0)⁻¹ * ((v0 / vp) * Real.sqrt (v0 / vp)) =
      (sp * Real.sqrt sp)⁻¹ := by
    rw [hv_rat, Real.sqrt_div (le_of_lt hs0_pos)]
    have h1 : s0 ≠ 0 := ne_of_gt hs0_pos
    have h2 : Real.sqrt s0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs0_pos)
    have h3 : sp ≠ 0 := ne_of_gt hsp_pos
    have h4 : Real.sqrt sp ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsp_pos)
    field_simp [h1, h2, h3, h4]
  -- Express target phiSup (n + 1) z
  have hphi_next : phiSup (n + 1) z =
      200 * (s1 * Real.sqrt s1)⁻¹ * Real.exp (-(15 / 4) / w) * Y *
        Real.exp (-(Y ^ 2) / (2 * v1)) := by
    unfold phiSup; rw [ht1_eq]
  rw [hphi_next]
  -- Reduce to log of ratio ≤ 0
  have hpref_log : (3 / 2 : ℝ) * Real.log (s1 / sp) - (15 / 4) * (1 / u - 1 / w) ≤ 0 := by
    have hlog_le : Real.log (s1 / sp) ≤ (s1 - sp) / sp := by
      have h := Real.log_le_sub_one_of_pos (div_pos hs1_pos hsp_pos)
      have heq : s1 / sp - 1 = (s1 - sp) / sp := by field_simp [ne_of_gt hsp_pos]
      linarith
    have hs1_sub : s1 - sp = (5 / 2) * (w - u) := by
      dsimp only [s1, sp, s0, sFn, w, u]; ring
    have hinv_diff : 1 / u - 1 / w = (w - u) / (u * w) := by
      field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
    have hfactor : u * w ≤ sp := by
      dsimp only [sp, s0, sFn]
      have : u * w ≤ u * (u + 1 / (2 * u)) := mul_le_mul_of_nonneg_left hwu_le (le_of_lt hu_pos)
      have hmul : u * (u + 1 / (2 * u)) = u ^ 2 + 1 / 2 := by
        field_simp [ne_of_gt hu_pos]
      nlinarith
    have hdiv_le : (w - u) / sp ≤ (w - u) / (u * w) :=
      div_le_div_of_nonneg_left (le_of_lt hwu_pos) (mul_pos hu_pos hw_pos) hfactor
    rw [hs1_sub] at hlog_le
    rw [hinv_diff]
    have hmul_alg : (3 / 2 : ℝ) * ((5 / 2) * (w - u) / sp) = (15 / 4) * ((w - u) / sp) := by ring
    linarith [mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  -- Bound the Y-dependent exponent + log(1 - delta / Y) ≤ 0 via cubic completion!
  have hY_log : Real.log ((Y - delta) / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1) ≤ 0 := by
    have hln : Real.log ((Y - delta) / Y) ≤ -(delta / Y) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hYd_pos hY_pos)
      have heq : (Y - delta) / Y - 1 = -(delta / Y) := by field_simp [ne_of_gt hY_pos]; ring
      linarith
    set p : ℝ := 1 / (2 * vp) - 1 / (2 * v1)
    set q : ℝ := delta / vp
    have hp_pos : 0 < p := by
      dsimp only [p]
      have : 1 / (2 * v1) < 1 / (2 * vp) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    have hq_nn : 0 ≤ q := div_nonneg (le_of_lt hdelta_pos) (le_of_lt hvp_pos)
    have hdisc_raw : 16 * delta ^ 2 * v1 ^ 2 ≤ 27 * vp * (v1 - vp) ^ 2 := smooth_disc_raw ht4
    have hdisc : 4 * q ^ 3 ≤ 27 * p ^ 2 * delta := by
      dsimp only [p, q]
      have hp_eq : 1 / (2 * vp) - 1 / (2 * v1) = (v1 - vp) / (2 * vp * v1) := by
        field_simp [ne_of_gt hvp_pos, ne_of_gt hv1_pos]
      rw [hp_eq]
      have hscale : 0 < delta / (4 * vp ^ 3 * v1 ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdisc_raw (le_of_lt hscale)
      have hl : delta / (4 * vp ^ 3 * v1 ^ 2) * (16 * delta ^ 2 * v1 ^ 2) =
          4 * (delta / vp) ^ 3 := by
        field_simp [ne_of_gt hvp_pos, ne_of_gt hv1_pos]; ring
      have hr : delta / (4 * vp ^ 3 * v1 ^ 2) * (27 * vp * (v1 - vp) ^ 2) =
          27 * ((v1 - vp) / (2 * vp * v1)) ^ 2 * delta := by
        field_simp [ne_of_gt hvp_pos, ne_of_gt hv1_pos]; ring
      linarith
    have hcub := cubic_nonneg_of_disc hp_pos hq_nn hdisc hY_pos
    have hquad_le : -(delta / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1) ≤ 0 := by
      have hexp : (-(delta / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1)) * Y =
          -(p * Y ^ 3 - q * Y ^ 2 + delta) - delta ^ 2 * Y / (2 * vp) := by
        dsimp only [p, q]
        field_simp [ne_of_gt hY_pos, ne_of_gt hvp_pos, ne_of_gt hv1_pos]
        ring
      have hneg : (-(delta / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1)) * Y ≤ 0 := by
        have htail : 0 ≤ delta ^ 2 * Y / (2 * vp) := by positivity
        linarith
      exact nonpos_of_mul_nonpos_left hneg hY_pos
    linarith
  -- Combine hpref_log + hY_log ≤ 0 via Real.exp_le_one_iff
  have htot_log : (3 / 2 : ℝ) * Real.log (s1 / sp) - (15 / 4) * (1 / u - 1 / w) +
      Real.log ((Y - delta) / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1) ≤ 0 := by
    linarith
  have hexp_le : Real.exp ((3 / 2 : ℝ) * Real.log (s1 / sp) - (15 / 4) * (1 / u - 1 / w) +
      Real.log ((Y - delta) / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr htot_log
  -- Identify exp((3/2)*log(s1/sp)) = (s1 * sqrt s1) / (sp * sqrt sp)
  have hexp_32 : Real.exp ((3 / 2 : ℝ) * Real.log (s1 / sp)) =
      (s1 * Real.sqrt s1) / (sp * Real.sqrt sp) := by
    have h1 : Real.exp ((3 / 2 : ℝ) * Real.log (s1 / sp)) =
        Real.exp (Real.log (s1 / sp)) * Real.exp ((1 / 2 : ℝ) * Real.log (s1 / sp)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (Real.log (s1 / sp)) = s1 / sp := Real.exp_log (div_pos hs1_pos hsp_pos)
    have h3 : Real.exp ((1 / 2 : ℝ) * Real.log (s1 / sp)) = Real.sqrt (s1 / sp) := by
      have hsq_eq : (Real.exp ((1 / 2 : ℝ) * Real.log (s1 / sp))) ^ 2 = s1 / sp := by
        rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log (div_pos hs1_pos hsp_pos)
      rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq_eq]
    rw [h1, h2, h3, Real.sqrt_div (le_of_lt hs1_pos)]
    field_simp [ne_of_gt hsp_pos, ne_of_gt (Real.sqrt_pos.mpr hsp_pos)]
  -- Express LHS / RHS = exp(htot_log) ≤ 1
  have hrhs_pos : 0 < 200 * (s1 * Real.sqrt s1)⁻¹ * Real.exp (-(15 / 4) / w) * Y *
      Real.exp (-(Y ^ 2) / (2 * v1)) := by positivity
  have hrat_eq :
      (200 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(15 / 4) / u) *
        ((v0 / vp) * Real.sqrt (v0 / vp) * (Y - delta) *
          Real.exp (-((Y - delta) ^ 2) / (2 * vp)))) =
      (200 * (s1 * Real.sqrt s1)⁻¹ * Real.exp (-(15 / 4) / w) * Y *
        Real.exp (-(Y ^ 2) / (2 * v1))) *
      Real.exp ((3 / 2 : ℝ) * Real.log (s1 / sp) - (15 / 4) * (1 / u - 1 / w) +
        Real.log ((Y - delta) / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1)) := by
    have h1 : 200 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(15 / 4) / u) *
        ((v0 / vp) * Real.sqrt (v0 / vp) * (Y - delta) *
          Real.exp (-((Y - delta) ^ 2) / (2 * vp))) =
        200 * ((s0 * Real.sqrt s0)⁻¹ * ((v0 / vp) * Real.sqrt (v0 / vp))) *
          Real.exp (-(15 / 4) / u) * (Y - delta) *
          Real.exp (-((Y - delta) ^ 2) / (2 * vp)) := by ring
    rw [h1, hcancel]
    have hexp_split :
        Real.exp ((3 / 2 : ℝ) * Real.log (s1 / sp) - (15 / 4) * (1 / u - 1 / w) +
          Real.log ((Y - delta) / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1)) =
        Real.exp ((3 / 2 : ℝ) * Real.log (s1 / sp)) *
          Real.exp (-(15 / 4) * (1 / u - 1 / w)) *
          Real.exp (Real.log ((Y - delta) / Y)) *
          Real.exp (-((Y - delta) ^ 2) / (2 * vp)) *
          Real.exp (Y ^ 2 / (2 * v1)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hexp_split, hexp_32, Real.exp_log (div_pos hYd_pos hY_pos)]
    have he_amp : Real.exp (-(15 / 4) / w) * Real.exp (-(15 / 4) * (1 / u - 1 / w)) =
        Real.exp (-(15 / 4) / u) := by
      rw [← Real.exp_add]; congr 1; ring
    have he_y : Real.exp (-(Y ^ 2) / (2 * v1)) * Real.exp (Y ^ 2 / (2 * v1)) = 1 := by
      rw [← Real.exp_add, show -(Y ^ 2) / (2 * v1) + Y ^ 2 / (2 * v1) = 0 by ring, Real.exp_zero]
    have hs1_ne : s1 * Real.sqrt s1 ≠ 0 := ne_of_gt (mul_pos hs1_pos (Real.sqrt_pos.mpr hs1_pos))
    have hY_ne : Y ≠ 0 := ne_of_gt hY_pos
    have hsp_cancel : (s1 * Real.sqrt s1)⁻¹ * ((s1 * Real.sqrt s1) / (sp * Real.sqrt sp)) =
        (sp * Real.sqrt sp)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hs1_ne, one_mul]
    have hY_cancel : Y * ((Y - delta) / Y) = Y - delta := mul_div_cancel₀ _ hY_ne
    calc 200 * (sp * Real.sqrt sp)⁻¹ * Real.exp (-(15 / 4) / u) * (Y - delta) *
            Real.exp (-((Y - delta) ^ 2) / (2 * vp))
        = 200 * ((s1 * Real.sqrt s1)⁻¹ * ((s1 * Real.sqrt s1) / (sp * Real.sqrt sp))) *
            (Real.exp (-(15 / 4) / w) * Real.exp (-(15 / 4) * (1 / u - 1 / w))) *
            (Y * ((Y - delta) / Y)) * Real.exp (-((Y - delta) ^ 2) / (2 * vp)) *
            (Real.exp (-(Y ^ 2) / (2 * v1)) * Real.exp (Y ^ 2 / (2 * v1))) := by
          rw [hsp_cancel, he_amp, hY_cancel, he_y, mul_one]
      _ = _ := by ring
  rw [hrat_eq]
  exact mul_le_of_le_one_right (le_of_lt hrhs_pos) hexp_le

/-! ## Section 5: Time-Independent Boundary Deficit via Endpoint Concavity -/

/-- Scaled base profile `phi_sc(x, 4) = 200 * exp(-15/8) * x * exp(-x^2 / (18 * sigma2))`. -/
def phiScBase (x : ℝ) : ℝ :=
  200 * Real.exp (-(15 / 8)) * x * Real.exp (-(x ^ 2) / (18 * sigma2))

/-- Scaled cap function `cap_sc(x) = exp(2 * (x - 1/2))`. -/
def capSc (x : ℝ) : ℝ := Real.exp (2 * (x - 1 / 2))

/-- Log-ratio `hBase(x) = log(phiScBase x) - log(capSc x)` is strictly concave on `(0, ∞)`. -/
def hBase (x : ℝ) : ℝ :=
  Real.log 200 - 15 / 8 + Real.log x - x ^ 2 / (18 * sigma2) - 2 * (x - 1 / 2)

lemma hBase_concave : ConcaveOn ℝ (Ioi 0) hBase := by
  have hs2 := sigma2_pos
  have hlog : ConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hsq : ConcaveOn ℝ (Ioi 0) (fun x : ℝ => -(x ^ 2) / (18 * sigma2)) := by
    have hcx : ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ 2) :=
      (convexOn_pow 2).subset (fun x hx => Set.mem_Ici.mpr (le_of_lt hx)) (convex_Ioi 0)
    have hc := (hcx.smul (by positivity : (0 : ℝ) ≤ (18 * sigma2)⁻¹)).neg
    refine hc.congr ?_
    intro x _; simp [div_eq_mul_inv]; ring
  have haff : ConcaveOn ℝ (Ioi 0) (fun x : ℝ => Real.log 200 - 15 / 8 - 2 * (x - 1 / 2)) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have hlin : a * (Real.log 200 - 15 / 8 - 2 * (x - 1 / 2)) +
        b * (Real.log 200 - 15 / 8 - 2 * (y - 1 / 2)) =
        (a + b) * (Real.log 200 - 15 / 8 + 1) - 2 * (a * x + b * y) := by ring
    rw [hlin, hab]; linarith
  have hsum := (haff.add hlog).add hsq
  refine hsum.congr ?_
  intro x _; simp only [Pi.add_apply]; unfold hBase; ring

/-- Helper: if `c ≤ hBase a` and `c ≤ hBase b` with `0 < a ≤ x ≤ b`, then `c ≤ hBase x`. -/
lemma hBase_ge_of_endpoints {a b c x : ℝ} (ha : 0 < a) (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) (hca : c ≤ hBase a) (hcb : c ≤ hBase b) :
    c ≤ hBase x := by
  set lam : ℝ := (b - x) / (b - a)
  set mu : ℝ := (x - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hlam : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hba)
  have hmu : 0 ≤ mu := div_nonneg (by linarith) (le_of_lt hba)
  have hsum : lam + mu = 1 := by dsimp only [lam, mu]; field_simp [ne_of_gt hba]; ring
  have hcomb : lam * a + mu * b = x := by dsimp only [lam, mu]; field_simp [ne_of_gt hba]; ring
  have hconc := hBase_concave.2 ha (by linarith : (0 : ℝ) < b) hlam hmu hsum
  simp only [smul_eq_mul] at hconc
  rw [hcomb] at hconc
  have h1 : lam * c ≤ lam * hBase a := mul_le_mul_of_nonneg_left hca hlam
  have h2 : mu * c ≤ mu * hBase b := mul_le_mul_of_nonneg_left hcb hmu
  have h3 : lam * c + mu * c = c := by rw [← add_mul, hsum, one_mul]
  linarith

lemma hBase_at_apos : 0 ≤ hBase (1 / 20) := by
  unfold hBase
  rw [sub_nonneg]
  have h1 : 15 / 8 + (1 / 20 : ℝ) ^ 2 / (18 * sigma2) + 2 * (1 / 20 - 1 / 2) ≤ 1 := by
    have hs := sigma2_gt
    have hdiv : (1 / 20 : ℝ) ^ 2 / (18 * sigma2) < 1 / 2000 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  have h2 : (1 : ℝ) < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)]
    linarith [Real.exp_one_lt_d9]
  have hlog_eq : Real.log 200 + Real.log (1 / 20) = Real.log 10 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

lemma hBase_at_xc : 0 ≤ hBase (11 / 5) := by
  unfold hBase
  have hlog_eq : Real.log 200 + Real.log (11 / 5) = Real.log 440 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hrhs : 15 / 8 + (11 / 5 : ℝ) ^ 2 / (18 * sigma2) + 2 * (11 / 5 - 1 / 2) ≤ 606 / 100 := by
    have hs := sigma2_gt
    have hdiv : (11 / 5 : ℝ) ^ 2 / (18 * sigma2) < 785 / 1000 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  have h440 : (606 / 100 : ℝ) < Real.log 440 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 440)]
    linarith [exp_606_lt]
  linarith

lemma hBase_at_13_10 : Real.log 2 ≤ hBase (13 / 10) := by
  unfold hBase
  have hlog_eq : Real.log 200 + Real.log (13 / 10) - Real.log 2 = Real.log 130 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hrhs : 15 / 8 + (13 / 10 : ℝ) ^ 2 / (18 * sigma2) + 2 * (13 / 10 - 1 / 2) ≤ 4 := by
    have hs := sigma2_gt
    have hdiv : (13 / 10 : ℝ) ^ 2 / (18 * sigma2) < 3 / 10 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  have h130 : (4 : ℝ) < Real.log 130 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 130)]
    have he1 : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hp : (Real.exp 1) ^ 4 < (27182818286 / 10000000000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hnum : (27182818286 / 10000000000 : ℝ) ^ 4 < 130 := by norm_num
    linarith
  linarith

lemma hBase_at_9_5 : Real.log 2 ≤ hBase (9 / 5) := by
  unfold hBase
  have hlog_eq : Real.log 200 + Real.log (9 / 5) - Real.log 2 = Real.log 180 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hrhs : 15 / 8 + (9 / 5 : ℝ) ^ 2 / (18 * sigma2) + 2 * (9 / 5 - 1 / 2) ≤ 5 := by
    have hs := sigma2_gt
    have hdiv : (9 / 5 : ℝ) ^ 2 / (18 * sigma2) < 525 / 1000 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  have h180 : (5 : ℝ) < Real.log 180 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 180)]
    linarith [exp_5_lt]
  linarith

lemma phiScBase_ge_capSc {x : ℝ} (hlo : 1 / 20 ≤ x) (hhi : x ≤ 11 / 5) :
    capSc x ≤ phiScBase x := by
  have hx : 0 < x := by linarith
  have hh : 0 ≤ hBase x :=
    hBase_ge_of_endpoints (by norm_num) (by norm_num) hlo hhi hBase_at_apos hBase_at_xc
  have hlog_phi : Real.log (phiScBase x) =
      Real.log 200 - 15 / 8 + Real.log x - x ^ 2 / (18 * sigma2) := by
    unfold phiScBase
    have hp1 : (200 : ℝ) * Real.exp (-(15 / 8)) * x ≠ 0 := by positivity
    rw [Real.log_mul hp1 (ne_of_gt (Real.exp_pos _)),
        Real.log_mul (by positivity) (ne_of_gt hx),
        Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp, Real.log_exp]
    ring
  have hlog_cap : Real.log (capSc x) = 2 * (x - 1 / 2) := Real.log_exp _
  have hle : Real.log (capSc x) ≤ Real.log (phiScBase x) := by
    unfold hBase at hh; linarith
  have hpos_p : 0 < phiScBase x := by unfold phiScBase; positivity
  exact (Real.log_le_log_iff (Real.exp_pos _) hpos_p).mp hle

lemma phiScBase_sub_capSc_ge {x : ℝ} (hlo : 13 / 10 ≤ x) (hhi : x ≤ 9 / 5) :
    Real.exp (16 / 10) ≤ phiScBase x - capSc x := by
  have hx : 0 < x := by linarith
  have hh : Real.log 2 ≤ hBase x :=
    hBase_ge_of_endpoints (by norm_num) (by norm_num) hlo hhi hBase_at_13_10 hBase_at_9_5
  have hlog_phi : Real.log (phiScBase x) =
      Real.log 200 - 15 / 8 + Real.log x - x ^ 2 / (18 * sigma2) := by
    unfold phiScBase
    have hp1 : (200 : ℝ) * Real.exp (-(15 / 8)) * x ≠ 0 := by positivity
    rw [Real.log_mul hp1 (ne_of_gt (Real.exp_pos _)),
        Real.log_mul (by positivity) (ne_of_gt hx),
        Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp, Real.log_exp]
    ring
  have hlog_2cap : Real.log (2 * capSc x) = Real.log 2 + 2 * (x - 1 / 2) := by
    unfold capSc
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  have hle : Real.log (2 * capSc x) ≤ Real.log (phiScBase x) := by
    unfold hBase at hh; linarith
  have h2cap : 2 * capSc x ≤ phiScBase x :=
    (Real.log_le_log_iff (by unfold capSc; positivity) (by unfold phiScBase; positivity)).mp hle
  have hcap_lb : Real.exp (16 / 10) ≤ capSc x := by
    unfold capSc; exact Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Step size `delta_n = bFn (tOf (n+1)) - bFn (tOf n)` is bounded above by `15/100`. -/
lemma delta_le_15_100 (n : ℕ) : bFn (tOf (n + 1)) - bFn (tOf n) ≤ 15 / 100 := by
  set t : ℝ := tOf n
  have ht1_eq : tOf (n + 1) = t + 1 := by unfold t tOf; push_cast; ring
  rw [ht1_eq]
  have ht4 : 4 ≤ t := tOf_ge_four n
  have hs0 : 9 ≤ sFn t := by rw [← sFn_four]; exact sFn_mono ht4
  have hs0_pos : 0 < sFn t := by linarith
  have hs1_pos : 0 < sFn (t + 1) := sFn_pos (by linarith)
  have hlog : Real.log (sFn (t + 1) / sFn t) ≤ (sFn (t + 1) - sFn t) / sFn t := by
    have h := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
    have heq : sFn (t + 1) / sFn t - 1 = (sFn (t + 1) - sFn t) / sFn t := by
      field_simp [ne_of_gt hs0_pos]
    linarith
  have hdiff : sFn (t + 1) - sFn t ≤ 13 / 8 := by
    unfold sFn
    have hu2 : 2 ≤ Real.sqrt t := sqrt_tOf_ge_two n
    have hw_sub : Real.sqrt (t + 1) - Real.sqrt t ≤ 1 / 4 := by
      have hsq : (Real.sqrt (t + 1) - Real.sqrt t) * (Real.sqrt (t + 1) + Real.sqrt t) = 1 := by
        have h1 : (Real.sqrt (t + 1)) ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
        have h2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (by linarith)
        nlinarith
      have hsum : 4 ≤ Real.sqrt (t + 1) + Real.sqrt t := by
        have : Real.sqrt t ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by linarith)
        linarith
      nlinarith
    linarith
  have hfrac : (sFn (t + 1) - sFn t) / sFn t ≤ (13 / 8) / 9 := by
    calc (sFn (t + 1) - sFn t) / sFn t ≤ (13 / 8) / sFn t :=
          div_le_div_of_nonneg_right hdiff (le_of_lt hs0_pos)
      _ ≤ (13 / 8) / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs0
  unfold bFn
  rw [← mul_sub, ← Real.log_div (ne_of_gt hs1_pos) (ne_of_gt hs0_pos)]
  linarith

/-- Uniform `t`-independent lower bound function `D_low(x)` for the scaled boundary deficit. -/
def DLow (x : ℝ) : ℝ :=
  if x ≤ 0 then -(capSc x + 200 * (-x))
  else if x < 1 / 20 then -capSc x
  else if x ≤ 11 / 5 then phiScBase x - capSc x
  else 0

lemma DLow_nonpos_left {x : ℝ} (hx : x < 1 / 20) : DLow x ≤ 0 := by
  unfold DLow
  split_ifs with h1
  · have : 0 < capSc x := Real.exp_pos _
    linarith
  · have : 0 < capSc x := Real.exp_pos _
    linarith

lemma DLow_nonneg_right {x : ℝ} (hx : 1 / 20 ≤ x) : 0 ≤ DLow x := by
  unfold DLow
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · linarith [phiScBase_ge_capSc hx h3]
  · exact le_rfl

/-- Integrability of `phiSup n (z - s) * phiSigma s`. -/
lemma integrable_phiSup_conv (n : ℕ) (z : ℝ) :
    Integrable (fun s : ℝ => phiSup n (z - s) * phiSigma s) volume := by
  set t := tOf n
  have ht : 0 < t := by linarith [tOf_ge_four n]
  set v0 := vFn t
  have hv0 : 0 < v0 := vFn_pos ht
  set a : ℝ := (v0 + sigma2) / (2 * v0 * sigma2)
  have ha : 0 < a := by have := sigma2_pos; positivity
  set X : ℝ := z + bFn t + 1 / 2
  set r : ℝ := v0 / (v0 + sigma2)
  set c : ℝ := (1 - r) * X
  have hrew : (fun s : ℝ => phiSup n (z - s) * phiSigma s) =
      fun s : ℝ =>
        (200 * (sFn t * Real.sqrt (sFn t))⁻¹ * Real.exp (-(15 / 4) / Real.sqrt t) *
          (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(X ^ 2) / (2 * (v0 + sigma2)))) *
          ((X - s) * Real.exp (-a * (s - c) ^ 2)) := by
    ext s
    unfold phiSup phiSigma
    have hsq : -((X - s) ^ 2) / (2 * v0) + (-(s ^ 2) / (2 * sigma2)) =
        -(X ^ 2) / (2 * (v0 + sigma2)) + (-a * (s - c) ^ 2) := by
      have hs2 := sigma2_pos
      have hvs : 0 < v0 + sigma2 := by linarith
      have h1r : 1 - r = sigma2 / (v0 + sigma2) := by
        dsimp only [r]; field_simp [ne_of_gt hvs]; ring
      dsimp only [c, a]; rw [h1r]
      field_simp [ne_of_gt hv0, ne_of_gt hs2, ne_of_gt hvs]; ring
    have harg : z - s + bFn t + 1 / 2 = X - s := by dsimp only [X]; ring
    change 200 * (sFn t * Real.sqrt (sFn t))⁻¹ * Real.exp (-(15 / 4) / Real.sqrt t) *
        (z - s + bFn t + 1 / 2) * Real.exp (-((z - s + bFn t + 1 / 2) ^ 2) / (2 * v0)) *
        ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(s ^ 2) / (2 * sigma2))) = _
    rw [harg]
    calc 200 * (sFn t * Real.sqrt (sFn t))⁻¹ * Real.exp (-(15 / 4) / Real.sqrt t) *
          (X - s) * Real.exp (-((X - s) ^ 2) / (2 * v0)) *
          ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(s ^ 2) / (2 * sigma2)))
        = 200 * (sFn t * Real.sqrt (sFn t))⁻¹ * Real.exp (-(15 / 4) / Real.sqrt t) *
          (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * (X - s) *
          Real.exp (-((X - s) ^ 2) / (2 * v0) + (-(s ^ 2) / (2 * sigma2))) := by
            rw [Real.exp_add]; ring
      _ = _ := by rw [hsq, Real.exp_add]; ring
  rw [hrew]
  refine Integrable.const_mul ?_ _
  have h1 : Integrable (fun u : ℝ => (r * X) * Real.exp (-a * u ^ 2) -
      u * Real.exp (-a * u ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq ha).const_mul (r * X)).sub (integrable_mul_exp_neg_mul_sq ha)
  have h2 := h1.comp_sub_right c
  refine h2.congr (ae_of_all _ fun s => ?_)
  have : r * X - (s - c) = X - s := by dsimp only [c]; ring
  dsimp only [Function.comp_apply]
  linarith [show (r * X) * Real.exp (-a * (s - c) ^ 2) - (s - c) * Real.exp (-a * (s - c) ^ 2) =
    (r * X - (s - c)) * Real.exp (-a * (s - c) ^ 2) by ring, this]

/-- Integrability of `FSup n (z - s) * phiSigma s`. -/
lemma integrable_FSup_conv (n : ℕ) (z : ℝ) :
    Integrable (fun s : ℝ => FSup n (z - s) * phiSigma s) volume := by
  have hdom : Integrable (fun s : ℝ => Real.exp (2 * (z - s)) * phiSigma s) volume := by
    have hs2 := sigma2_pos
    have hb : 0 < (2 * sigma2)⁻¹ := inv_pos.mpr (mul_pos two_pos hs2)
    have h1 := ((integrable_exp_neg_mul_sq hb).comp_add_right (2 * sigma2)).const_mul
      ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (2 * z + 2 * sigma2))
    refine h1.congr (ae_of_all _ fun s => ?_)
    dsimp only [Function.comp_apply]
    unfold phiSigma
    have hexp_eq : Real.exp (2 * z + 2 * sigma2) *
        Real.exp (-(2 * sigma2)⁻¹ * (s + 2 * sigma2) ^ 2) =
        Real.exp (2 * (z - s)) * Real.exp (-(s ^ 2) / (2 * sigma2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [ne_of_gt hs2]; ring
    calc (Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (2 * z + 2 * sigma2) *
            Real.exp (-(2 * sigma2)⁻¹ * (s + 2 * sigma2) ^ 2)
        = (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            (Real.exp (2 * z + 2 * sigma2) *
              Real.exp (-(2 * sigma2)⁻¹ * (s + 2 * sigma2) ^ 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi) * sigma)⁻¹ *
            (Real.exp (2 * (z - s)) * Real.exp (-(s ^ 2) / (2 * sigma2))) := by rw [hexp_eq]
      _ = Real.exp (2 * (z - s)) *
            ((Real.sqrt (2 * Real.pi) * sigma)⁻¹ * Real.exp (-(s ^ 2) / (2 * sigma2))) := by ring
  refine hdom.mono' ?_ (ae_of_all _ fun s => ?_)
  · unfold FSup
    have hm : Measurable (fun s : ℝ => wSup n (z - s)) :=
      (wSup_measurable n).comp (measurable_const.sub measurable_id)
    exact ((Continuous.measurable (by fun_prop)).mul hm).aestronglyMeasurable.mul
      (by unfold phiSigma; fun_prop)
  · unfold FSup
    have ⟨h0, h1⟩ := wSup_bounds n (z - s)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) h0)
      (phiSigma_nonneg _))]
    have : Real.exp (2 * (z - s)) * wSup n (z - s) ≤ Real.exp (2 * (z - s)) :=
      mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) h1
    exact mul_le_mul_of_nonneg_right this (phiSigma_nonneg _)

/-- Reusable integrability helper for `DLow x * exp(-(Y0 - x)^2 / (2*sigma2))`. -/
lemma integrable_DLow_gauss (Y0 : ℝ) :
    Integrable (fun x : ℝ => DLow x * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2))) volume := by
  have hs2 := sigma2_pos
  have hb : 0 < (2 * sigma2)⁻¹ := inv_pos.mpr (mul_pos two_pos hs2)
  have hgauss : Integrable (fun x : ℝ => Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2))) volume := by
    have h := (integrable_exp_neg_mul_sq hb).comp_sub_right Y0
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only [Function.comp_apply]; congr 1; ring
  have hmulg : Integrable
      (fun x : ℝ => |x| * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2))) volume := by
    have h1 := ((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_right Y0)
    have h2 := hgauss.const_mul |Y0|
    refine (h1.add h2).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_of_lt (Real.exp_pos _)))]
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    have htri : |x| ≤ |x - Y0| + |Y0| := by
      have := abs_add_le (x - Y0) Y0; simpa using this
    have heq : Real.exp (-(2 * sigma2)⁻¹ * (x - Y0) ^ 2) =
        Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2)) := by congr 1; ring
    rw [heq]
    nlinarith [Real.exp_pos (-((Y0 - x) ^ 2) / (2 * sigma2))]
  have hbound : Integrable (fun x : ℝ =>
      (Real.exp (2 * (11 / 5 - 1 / 2)) + 200 * (11 / 5) + 200 * |x|) *
        Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2))) volume := by
    have h1 := hgauss.const_mul (Real.exp (2 * (11 / 5 - 1 / 2)) + 200 * (11 / 5))
    have h2 := hmulg.const_mul 200
    refine (h1.add h2).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]; ring
  refine hbound.mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold DLow capSc phiScBase
    refine Measurable.aestronglyMeasurable ?_
    refine (Measurable.ite measurableSet_Iic (Continuous.measurable (by fun_prop))
      (Measurable.ite measurableSet_Iio (Continuous.measurable (by fun_prop))
        (Measurable.ite measurableSet_Iic (Continuous.measurable (by fun_prop))
          measurable_const))).mul (Continuous.measurable (by fun_prop))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
    unfold DLow
    split_ifs with h1 h2 h3
    · rw [abs_neg, abs_of_nonneg
        (by unfold capSc; have := Real.exp_pos (2 * (x - 1 / 2)); linarith)]
      have hc : capSc x ≤ Real.exp (2 * (11 / 5 - 1 / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hx : -x ≤ |x| := by linarith [neg_le_abs x]
      linarith
    · unfold capSc
      rw [abs_neg, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      have hc : Real.exp (2 * (x - 1 / 2)) ≤ Real.exp (2 * (11 / 5 - 1 / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have : 0 ≤ |x| := abs_nonneg x
      linarith
    · rw [abs_of_nonneg (by linarith [phiScBase_ge_capSc (by linarith) h3])]
      have hp : phiScBase x ≤ 200 * (11 / 5) := by
        unfold phiScBase
        have he1 : Real.exp (-(15 / 8 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have he2 : Real.exp (-(x ^ 2) / (18 * sigma2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
        have hpx : 0 < x := by linarith
        have hb1 := mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 200)
        have hb2 := mul_le_mul_of_nonneg_left he2
          (by positivity : 0 ≤ 200 * Real.exp (-(15 / 8)) * x)
        nlinarith
      have hc0 : 0 < capSc x := Real.exp_pos _
      have : 0 ≤ |x| := abs_nonneg x
      have : 0 < Real.exp (2 * (11 / 5 - 1 / 2)) := Real.exp_pos _
      linarith
    · rw [abs_zero]; positivity

/-- **Core One-Rectangle vs Exponential-Tail Inequality:**
For any `Y0 ∈ [2, 11/5]`, `0 ≤ ∫ x, DLow x * exp(-(Y0 - x)^2 / (2*sigma2)) dx`. -/
lemma DLow_gaussian_integral_nonneg {Y0 : ℝ} (hlo : 2 ≤ Y0) (hhi : Y0 ≤ 11 / 5) :
    0 ≤ ∫ x : ℝ, DLow x * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2)) := by
  have hs2 := sigma2_pos
  have hint := integrable_DLow_gauss Y0
  -- Split ℝ = Iic (1/20) ∪ Ioi (1/20)
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Iic (a := (1 / 20 : ℝ))) hint
  rw [Set.compl_Iic] at hsplit
  rw [← hsplit]
  -- Part 1: Lower bound on Ioi (1/20) by single rectangle Ioc (13/10) (9/5)
  have hpos_lb : (1 / 2 : ℝ) * Real.exp (43 / 100) ≤
      ∫ x in Ioi (1 / 20 : ℝ), DLow x * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2)) := by
    have hsub : Ioc (13 / 10 : ℝ) (9 / 5) ⊆ Ioi (1 / 20 : ℝ) := fun x hx => by
      simp only [mem_Ioc, mem_Ioi] at hx ⊢; linarith
    have hrect_le : ∫ x in Ioc (13 / 10 : ℝ) (9 / 5),
        DLow x * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2)) ≤
      ∫ x in Ioi (1 / 20 : ℝ), DLow x * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2)) :=
      setIntegral_mono_set hint.integrableOn
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx =>
          mul_nonneg (DLow_nonneg_right (le_of_lt hx)) (le_of_lt (Real.exp_pos _))))
        (Eventually.of_forall hsub)
    have hpt : ∀ x ∈ Ioc (13 / 10 : ℝ) (9 / 5),
        Real.exp (43 / 100) ≤ DLow x * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2)) := by
      intro x hx
      have hx1 : 13 / 10 ≤ x := le_of_lt hx.1
      have hx2 : x ≤ 9 / 5 := hx.2
      have hd_eq : DLow x = phiScBase x - capSc x := by
        unfold DLow; split_ifs <;> linarith
      rw [hd_eq]
      have h1 : Real.exp (16 / 10) ≤ phiScBase x - capSc x := phiScBase_sub_capSc_ge hx1 hx2
      have h2 : Real.exp (-(117 / 100)) ≤ Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2)) := by
        apply Real.exp_le_exp.mpr
        have hdist : (Y0 - x) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
          have : -(9 / 10 : ℝ) ≤ Y0 - x := by linarith
          have : Y0 - x ≤ 9 / 10 := by linarith
          nlinarith
        have hdiv : (Y0 - x) ^ 2 / (2 * sigma2) ≤ 117 / 100 := by
          rw [div_le_iff₀ (by linarith)]
          have := sigma2_gt
          linarith
        rw [neg_div]; linarith
      have hprod := mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _))
        (by linarith [Real.exp_pos (16 / 10)])
      have hexp_eq : Real.exp (16 / 10) * Real.exp (-(117 / 100)) = Real.exp (43 / 100) := by
        rw [← Real.exp_add]; norm_num
      linarith
    have hconst_int : ∫ _x in Ioc (13 / 10 : ℝ) (9 / 5), Real.exp (43 / 100) =
        (1 / 2 : ℝ) * Real.exp (43 / 100) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 5 - 13 / 10)]
      ring
    have hmono_rect : ∫ _x in Ioc (13 / 10 : ℝ) (9 / 5), Real.exp (43 / 100) ≤
        ∫ x in Ioc (13 / 10 : ℝ) (9 / 5), DLow x * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2)) :=
      setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
        measurableSet_Ioc hpt
    linarith
  -- Part 2: Upper bound on -(∫_{Iic (1/20)} DLow * Gaussian) via elementary exponential tail
  have hneg_ub : -(∫ x in Iic (1 / 20 : ℝ), DLow x * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2))) ≤
      Real.exp (-(548 / 100)) * (1 / 7 + 50) := by
    rw [← MeasureTheory.integral_neg]
    have hexp_dom : ∀ x ≤ (1 / 20 : ℝ),
        Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2)) ≤
          Real.exp (-(548 / 100)) * Real.exp (5 * (x - 1 / 20)) := by
      intro x hx
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hL : 195 / 100 ≤ Y0 - 1 / 20 := by linarith
      have hu : 0 ≤ 1 / 20 - x := by linarith
      have hsq_lb : (195 / 100 : ℝ) ^ 2 + 2 * (195 / 100) * (1 / 20 - x) ≤ (Y0 - x) ^ 2 := by
        have : Y0 - x = (Y0 - 1 / 20) + (1 / 20 - x) := by ring
        nlinarith
      have h1 : (548 / 100 : ℝ) ≤ (195 / 100 : ℝ) ^ 2 / (2 * sigma2) := by
        rw [le_div_iff₀ (by linarith)]; linarith [sigma2_lt]
      have h2 : 5 * (1 / 20 - x) ≤ (2 * (195 / 100) * (1 / 20 - x)) / (2 * sigma2) := by
        rw [le_div_iff₀ (by linarith)]
        have := sigma2_lt
        nlinarith
      have h3 : ((195 / 100 : ℝ) ^ 2 + 2 * (195 / 100) * (1 / 20 - x)) / (2 * sigma2) ≤
          (Y0 - x) ^ 2 / (2 * sigma2) :=
        div_le_div_of_nonneg_right hsq_lb (by linarith)
      have h4 : ((195 / 100 : ℝ) ^ 2 + 2 * (195 / 100) * (1 / 20 - x)) / (2 * sigma2) =
          (195 / 100 : ℝ) ^ 2 / (2 * sigma2) + (2 * (195 / 100) * (1 / 20 - x)) / (2 * sigma2) :=
        add_div _ _ _
      rw [neg_div]; linarith
    have hpt_neg : ∀ x ∈ Iic (1 / 20 : ℝ),
        -(DLow x * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2))) ≤
          Real.exp (-(548 / 100)) *
            (Real.exp (-(5 / 4)) * Real.exp (7 * x) +
              200 * Real.exp (-(1 / 4)) * Real.exp (4 * x)) := by
      intro x hx
      have hx_le : x ≤ 1 / 20 := hx
      have hd_le : -DLow x ≤ capSc x + 200 * Real.exp (-x) := by
        unfold DLow
        split_ifs with h1 h2 h3
        · have hux : -x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
          linarith
        · have : 0 < Real.exp (-x) := Real.exp_pos _
          linarith
        · have hge := phiScBase_ge_capSc (by linarith) h3
          have : 0 < capSc x := Real.exp_pos _
          have : 0 < Real.exp (-x) := Real.exp_pos _
          linarith
        · linarith
      have h1 : -(DLow x * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2))) =
          (-DLow x) * Real.exp (-((Y0 - x) ^ 2) / (2 * sigma2)) := by ring
      rw [h1]
      have h2 := mul_le_mul hd_le (hexp_dom x hx_le) (le_of_lt (Real.exp_pos _))
        (by unfold capSc; positivity)
      have halg : (capSc x + 200 * Real.exp (-x)) *
            (Real.exp (-(548 / 100)) * Real.exp (5 * (x - 1 / 20))) =
          Real.exp (-(548 / 100)) *
            (Real.exp (-(5 / 4)) * Real.exp (7 * x) +
              200 * Real.exp (-(1 / 4)) * Real.exp (4 * x)) := by
        unfold capSc
        have e1 : Real.exp (2 * (x - 1 / 2)) * Real.exp (5 * (x - 1 / 20)) =
            Real.exp (-(5 / 4)) * Real.exp (7 * x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (-x) * Real.exp (5 * (x - 1 / 20)) =
            Real.exp (-(1 / 4)) * Real.exp (4 * x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc (Real.exp (2 * (x - 1 / 2)) + 200 * Real.exp (-x)) *
              (Real.exp (-(548 / 100)) * Real.exp (5 * (x - 1 / 20)))
            = Real.exp (-(548 / 100)) *
                (Real.exp (2 * (x - 1 / 2)) * Real.exp (5 * (x - 1 / 20)) +
                  200 * (Real.exp (-x) * Real.exp (5 * (x - 1 / 20)))) := by ring
          _ = _ := by rw [e1, e2]; ring
      linarith
    have hint_dom : IntegrableOn (fun x : ℝ =>
        Real.exp (-(548 / 100)) *
          (Real.exp (-(5 / 4)) * Real.exp (7 * x) +
            200 * Real.exp (-(1 / 4)) * Real.exp (4 * x))) (Iic (1 / 20)) volume := by
      refine Integrable.const_mul ?_ _
      exact ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 7) (1 / 20)).const_mul _).add
        ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 4) (1 / 20)).const_mul _)
    have hmono := setIntegral_mono_on hint.neg.integrableOn hint_dom measurableSet_Iic hpt_neg
    simp only [Pi.neg_apply] at hmono
    have heval : ∫ x in Iic (1 / 20 : ℝ),
        Real.exp (-(548 / 100)) *
          (Real.exp (-(5 / 4)) * Real.exp (7 * x) +
            200 * Real.exp (-(1 / 4)) * Real.exp (4 * x)) =
        Real.exp (-(548 / 100)) *
          (Real.exp (-(5 / 4)) * (Real.exp (7 * (1 / 20)) / 7) +
            200 * Real.exp (-(1 / 4)) * (Real.exp (4 * (1 / 20)) / 4)) := by
      rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add
            ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 7) (1 / 20)).const_mul _)
            ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 4) (1 / 20)).const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 7) (1 / 20),
          integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 4) (1 / 20)]
    have he1_le : Real.exp (-(5 / 4 : ℝ)) * Real.exp (7 * (1 / 20)) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
    have he2_le : Real.exp (-(1 / 4 : ℝ)) * Real.exp (4 * (1 / 20)) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
    have hfinal : Real.exp (-(548 / 100)) *
        (Real.exp (-(5 / 4)) * (Real.exp (7 * (1 / 20)) / 7) +
          200 * Real.exp (-(1 / 4)) * (Real.exp (4 * (1 / 20)) / 4)) ≤
      Real.exp (-(548 / 100)) * (1 / 7 + 50) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
      have h1 : Real.exp (-(5 / 4 : ℝ)) * (Real.exp (7 * (1 / 20)) / 7) ≤ 1 / 7 := by
        have : Real.exp (-(5 / 4 : ℝ)) * (Real.exp (7 * (1 / 20)) / 7) =
            (Real.exp (-(5 / 4)) * Real.exp (7 * (1 / 20))) / 7 := by ring
        linarith
      have h2 : 200 * Real.exp (-(1 / 4 : ℝ)) * (Real.exp (4 * (1 / 20)) / 4) ≤ 50 := by
        have : 200 * Real.exp (-(1 / 4 : ℝ)) * (Real.exp (4 * (1 / 20)) / 4) =
            50 * (Real.exp (-(1 / 4)) * Real.exp (4 * (1 / 20))) := by ring
        linarith
      linarith
    linarith
  -- Compare numerical margins: 0.5 * 1.43 = 0.715 > 0.231 = 0.0046 * 50.15!
  have hnum_pos : (715 / 1000 : ℝ) < (1 / 2 : ℝ) * Real.exp (43 / 100) := by
    linarith [exp_043_gt]
  have hnum_neg : Real.exp (-(548 / 100)) * (1 / 7 + 50) < 25 / 100 := by
    have := exp_neg_548_lt
    nlinarith
  linarith

/-- **Time-Independent Boundary Deficit Inequality:**
For EVERY `n : ℕ` and EVERY `z : ℝ` with `z + bFn (tOf (n + 1)) + 1/2 > 11/5`,
`∫ s, FSup n (z - s) * phiSigma s ≤ ∫ s, phiSup n (z - s) * phiSigma s`. -/
lemma boundary_deficit_nonneg (n : ℕ) (z : ℝ)
    (hYgt : (11 / 5 : ℝ) < z + bFn (tOf (n + 1)) + 1 / 2) :
    ∫ s : ℝ, FSup n (z - s) * phiSigma s ≤ ∫ s : ℝ, phiSup n (z - s) * phiSigma s := by
  set t := tOf n
  have ht4 : 4 ≤ t := tOf_ge_four n
  have ht : 0 < t := by linarith
  have hs0_pos : 0 < sFn t := sFn_pos ht
  have hs_pow_pos : 0 < sFn t * Real.sqrt (sFn t) := mul_pos hs0_pos (Real.sqrt_pos.mpr hs0_pos)
  set Y' : ℝ := z + bFn t + 1 / 2
  set delta : ℝ := bFn (tOf (n + 1)) - bFn t
  have hdelta_le : delta ≤ 15 / 100 := delta_le_15_100 n
  have hY'_ge : (2 : ℝ) ≤ Y' := by
    have h1 : Y' = (z + bFn (tOf (n + 1)) + 1 / 2) - delta := by dsimp only [Y', delta]; ring
    linarith
  -- Change variable x = z - s + bFn t + 1/2 = Y' - s, i.e., s = Y' - x
  have hsub_int : ∫ s : ℝ, (phiSup n (z - s) - FSup n (z - s)) * phiSigma s =
      ∫ x : ℝ, (phiSup n (x - bFn t - 1 / 2) - FSup n (x - bFn t - 1 / 2)) *
        phiSigma (Y' - x) := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun x : ℝ => (phiSup n (x - bFn t - 1 / 2) - FSup n (x - bFn t - 1 / 2)) *
        phiSigma (Y' - x)) volume Y'
    rw [← h]
    congr 1; ext s
    have h1 : Y' - s - bFn t - 1 / 2 = z - s := by dsimp only [Y']; ring
    have h2 : Y' - (Y' - s) = s := by ring
    rw [h1, h2]
  -- Reduce target to showing 0 ≤ ∫ (phiSup - FSup) * phiSigma
  suffices hdiff_nn : 0 ≤ ∫ s : ℝ, (phiSup n (z - s) - FSup n (z - s)) * phiSigma s by
    have hrew : (fun s : ℝ => (phiSup n (z - s) - FSup n (z - s)) * phiSigma s) =
        fun s : ℝ => phiSup n (z - s) * phiSigma s - FSup n (z - s) * phiSigma s := by
      ext s; ring
    rw [hrew, MeasureTheory.integral_sub
      (integrable_phiSup_conv n z) (integrable_FSup_conv n z)] at hdiff_nn
    linarith
  rw [hsub_int]
  -- Pointwise lower bound: DLow x ≤ (sFn t * sqrt(sFn t)) * (phiSup - FSup)
  have hpt_dom : ∀ x : ℝ,
      (sFn t * Real.sqrt (sFn t))⁻¹ * DLow x ≤
        phiSup n (x - bFn t - 1 / 2) - FSup n (x - bFn t - 1 / 2) := by
    intro x
    set zz : ℝ := x - bFn t - 1 / 2
    have hx_eq : zz + bFn t + 1 / 2 = x := by dsimp only [zz]; ring
    have hcap_eq : Real.exp (2 * zz) = (sFn t * Real.sqrt (sFn t))⁻¹ * capSc x := by
      unfold capSc
      have hrec : -(2 * ((3 / 4) * Real.log (sFn t))) =
          -(Real.log (sFn t) + (1 / 2) * Real.log (sFn t)) := by ring
      have hexp_b : Real.exp (-(2 * bFn t)) = (sFn t * Real.sqrt (sFn t))⁻¹ := by
        unfold bFn
        rw [hrec, Real.exp_neg, Real.exp_add, Real.exp_log hs0_pos]
        congr 1; congr 1
        have hsq : (Real.exp ((1 / 2) * Real.log (sFn t))) ^ 2 = sFn t := by
          rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hs0_pos
        have hrt : Real.exp ((1 / 2) * Real.log (sFn t)) = Real.sqrt (sFn t) := by
          rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq]
        exact hrt
      have hsplit : Real.exp (2 * zz) =
          Real.exp (-(2 * bFn t)) * Real.exp (2 * (x - 1 / 2)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [zz]; ring
      rw [hsplit, hexp_b]
    have hphi_eq : phiSup n zz =
        (sFn t * Real.sqrt (sFn t))⁻¹ *
          (200 * Real.exp (-(15 / 4) / Real.sqrt t) * x * Real.exp (-(x ^ 2) / (2 * vFn t))) := by
      unfold phiSup
      change 200 * (sFn t * Real.sqrt (sFn t))⁻¹ * Real.exp (-(15 / 4) / Real.sqrt t) *
          (zz + bFn t + 1 / 2) * Real.exp (-((zz + bFn t + 1 / 2) ^ 2) / (2 * vFn t)) = _
      rw [hx_eq]; ring
    -- Monotonicity of scaled Phi in t ≥ 4 (for x ≥ 0)
    have hphi_ge_base : ∀ (hx0 : 0 ≤ x),
        phiScBase x ≤ 200 * Real.exp (-(15 / 4) / Real.sqrt t) * x *
          Real.exp (-(x ^ 2) / (2 * vFn t)) := by
      intro hx0
      unfold phiScBase
      have hamp : Real.exp (-(15 / 8 : ℝ)) ≤ Real.exp (-(15 / 4) / Real.sqrt t) := by
        apply Real.exp_le_exp.mpr
        have hu2 := sqrt_tOf_ge_two n
        have : (15 / 4 : ℝ) / Real.sqrt t ≤ (15 / 4) / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu2
        rw [neg_div]; linarith
      have hgauss : Real.exp (-(x ^ 2) / (18 * sigma2)) ≤ Real.exp (-(x ^ 2) / (2 * vFn t)) := by
        apply Real.exp_le_exp.mpr
        have hv9 : 9 * sigma2 ≤ vFn t := by
          unfold vFn
          have : 9 ≤ sFn t := by rw [← sFn_four]; exact sFn_mono ht4
          nlinarith [sigma2_pos]
        have : x ^ 2 / (2 * vFn t) ≤ x ^ 2 / (18 * sigma2) :=
          div_le_div_of_nonneg_left (sq_nonneg x) (by linarith [sigma2_pos]) (by linarith)
        rw [neg_div, neg_div]; linarith
      have h1 : 200 * Real.exp (-(15 / 8)) * x ≤ 200 * Real.exp (-(15 / 4) / Real.sqrt t) * x := by
        nlinarith
      exact mul_le_mul h1 hgauss (le_of_lt (Real.exp_pos _)) (by positivity)
    -- Split by cases on x
    by_cases hxc : x ≤ 11 / 5
    · have hF_eq : FSup n zz = (sFn t * Real.sqrt (sFn t))⁻¹ * capSc x := by
        unfold FSup wSup
        change Real.exp (2 * zz) * (if zz + bFn t + 1 / 2 ≤ 11 / 5 then 1 else _) = _
        rw [hx_eq]
        split_ifs
        · rw [mul_one, hcap_eq]
      rw [hphi_eq, hF_eq, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hs_pow_pos))
      unfold DLow
      split_ifs with h1 h2
      · -- x ≤ 0: phi_sc(x, t) ≥ -200*(-x) since exp factors ≤ 1
        have he1 : Real.exp (-(15 / 4) / Real.sqrt t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num)
            (Real.sqrt_nonneg _))
        have he2 : Real.exp (-(x ^ 2) / (2 * vFn t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
            (le_of_lt (mul_pos two_pos (vFn_pos ht))))
        have hprod : Real.exp (-(15 / 4) / Real.sqrt t) *
            Real.exp (-(x ^ 2) / (2 * vFn t)) ≤ 1 := by
          have := mul_le_mul he1 he2 (le_of_lt (Real.exp_pos _)) (by norm_num)
          linarith
        have hneg_x : 0 ≤ -x := by linarith
        have hbound : 200 * (-x) *
            (Real.exp (-(15 / 4) / Real.sqrt t) * Real.exp (-(x ^ 2) / (2 * vFn t))) ≤
            200 * (-x) :=
          mul_le_of_le_one_right (by linarith) hprod
        linarith
      · -- 0 < x < 1/20: phi_sc(x, t) ≥ 0
        have hphi_nn : 0 ≤ 200 * Real.exp (-(15 / 4) / Real.sqrt t) * x *
            Real.exp (-(x ^ 2) / (2 * vFn t)) := by
          have : 0 ≤ x := by linarith
          have := Real.exp_pos (-(15 / 4) / Real.sqrt t)
          have := Real.exp_pos (-(x ^ 2) / (2 * vFn t))
          positivity
        linarith
      · -- 1/20 ≤ x ≤ 11/5: phi_sc(x, t) ≥ phiScBase x
        linarith [hphi_ge_base (by linarith)]
    · -- x > 11/5: DLow x = 0, and FSup n zz ≤ phiSup n zz!
      have hD0 : DLow x = 0 := by
        unfold DLow; split_ifs <;> try linarith
      rw [hD0, mul_zero, sub_nonneg]
      unfold FSup wSup
      change Real.exp (2 * zz) * (if zz + bFn t + 1 / 2 ≤ 11 / 5 then 1 else
          min 1 (Real.exp (-(2 * zz)) * phiSup n zz)) ≤ phiSup n zz
      rw [hx_eq, ite_eq_right_iff.mpr (fun h => absurd h hxc)]
      calc Real.exp (2 * zz) * min 1 (Real.exp (-(2 * zz)) * phiSup n zz)
          ≤ Real.exp (2 * zz) * (Real.exp (-(2 * zz)) * phiSup n zz) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt (Real.exp_pos _))
        _ = phiSup n zz := by
            rw [← mul_assoc, ← Real.exp_add]; simp
  -- Integrability of DLow(x) * phiSigma(Y' - x) directly from integrable_DLow_gauss!
  have hint_Y' : Integrable
      (fun x : ℝ => DLow x * Real.exp (-((Y' - x) ^ 2) / (2 * sigma2))) volume :=
    integrable_DLow_gauss Y'
  have hint_lhs : Integrable (fun x : ℝ => (sFn t * Real.sqrt (sFn t))⁻¹ * DLow x *
      phiSigma (Y' - x)) volume := by
    have h := hint_Y'.const_mul
      ((sFn t * Real.sqrt (sFn t))⁻¹ * (Real.sqrt (2 * Real.pi) * sigma)⁻¹)
    refine h.congr (ae_of_all _ fun x => ?_)
    unfold phiSigma; ring
  have hint_rhs : Integrable (fun x : ℝ =>
      (phiSup n (x - bFn t - 1 / 2) - FSup n (x - bFn t - 1 / 2)) * phiSigma (Y' - x)) volume := by
    have h := (integrable_phiSup_conv n z).sub (integrable_FSup_conv n z)
    have hcomp := h.comp_sub_left Y'
    refine hcomp.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    have h1 : z - (Y' - x) = x - bFn t - 1 / 2 := by dsimp only [Y']; ring
    rw [h1]; ring
  have hmono_int := integral_mono hint_lhs hint_rhs
    (fun x => mul_le_mul_of_nonneg_right (hpt_dom x) (phiSigma_nonneg _))
  -- Apply sign-monotonicity at x = 1/20 from Y0 = 2 ≤ Y'!
  suffices hDLow_Y' : 0 ≤ ∫ x : ℝ, DLow x * Real.exp (-((Y' - x) ^ 2) / (2 * sigma2)) by
    have hscale : ∫ x : ℝ, (sFn t * Real.sqrt (sFn t))⁻¹ * DLow x * phiSigma (Y' - x) =
        ((sFn t * Real.sqrt (sFn t))⁻¹ * (Real.sqrt (2 * Real.pi) * sigma)⁻¹) *
          ∫ x : ℝ, DLow x * Real.exp (-((Y' - x) ^ 2) / (2 * sigma2)) := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext x; unfold phiSigma; ring
    have hpos_c : 0 ≤ (sFn t * Real.sqrt (sFn t))⁻¹ * (Real.sqrt (2 * Real.pi) * sigma)⁻¹ := by
      have := sigma_pos; positivity
    linarith [mul_nonneg hpos_c hDLow_Y']
  set K : ℝ := Real.exp ((2 * (Y' - 2) * (1 / 20) - (Y' ^ 2 - 4)) / (2 * sigma2))
  have hK_pos : 0 < K := Real.exp_pos _
  have hsign : ∀ x : ℝ,
      K * (DLow x * Real.exp (-((2 - x) ^ 2) / (2 * sigma2))) ≤
        DLow x * Real.exp (-((Y' - x) ^ 2) / (2 * sigma2)) := by
    intro x
    have hratio : Real.exp (-((Y' - x) ^ 2) / (2 * sigma2)) =
        K * Real.exp ((Y' - 2) * (x - 1 / 20) / sigma2) *
          Real.exp (-((2 - x) ^ 2) / (2 * sigma2)) := by
      dsimp only [K]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [ne_of_gt sigma2_pos]; ring
    rw [hratio]
    by_cases hx : 1 / 20 ≤ x
    · have hD : 0 ≤ DLow x := DLow_nonneg_right hx
      have he : 1 ≤ Real.exp ((Y' - 2) * (x - 1 / 20) / sigma2) :=
        Real.one_le_exp (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt sigma2_pos))
      have hbase : 0 ≤ K * (DLow x * Real.exp (-((2 - x) ^ 2) / (2 * sigma2))) := by
        have := Real.exp_pos (-((2 - x) ^ 2) / (2 * sigma2)); positivity
      calc K * (DLow x * Real.exp (-((2 - x) ^ 2) / (2 * sigma2)))
          ≤ K * (DLow x * Real.exp (-((2 - x) ^ 2) / (2 * sigma2))) *
              Real.exp ((Y' - 2) * (x - 1 / 20) / sigma2) := le_mul_of_one_le_right hbase he
        _ = _ := by ring
    · have hD : DLow x ≤ 0 := DLow_nonpos_left (lt_of_not_ge hx)
      have he : Real.exp ((Y' - 2) * (x - 1 / 20) / sigma2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (le_of_lt sigma2_pos))
      have hbase : 0 ≤ K * ((-DLow x) * Real.exp (-((2 - x) ^ 2) / (2 * sigma2))) := by
        have := Real.exp_pos (-((2 - x) ^ 2) / (2 * sigma2))
        have : 0 ≤ -DLow x := by linarith
        positivity
      have hmul := mul_le_of_le_one_right hbase he
      linarith
  have hint_Y2 : Integrable (fun x : ℝ =>
      K * (DLow x * Real.exp (-((2 - x) ^ 2) / (2 * sigma2)))) volume :=
    (integrable_DLow_gauss 2).const_mul K
  have hfinal := integral_mono hint_Y2 hint_Y' hsign
  rw [MeasureTheory.integral_const_mul] at hfinal
  have hY2_nn := DLow_gaussian_integral_nonneg (Y0 := 2) le_rfl (by norm_num)
  linarith [mul_nonneg (le_of_lt hK_pos) hY2_nn]

/-! ## Section 6: Global Induction & Theorem 19 (Explicit Bramson Upper Tail) -/

/-- Base case `u_0(z) ≤ w_0(z)` for all `z : ℝ` (zero finite-step precomputation). -/
lemma base_case_le (z : ℝ) : uSeq 0 z ≤ wSup 0 z := by
  unfold uSeq
  split_ifs with hz
  · have hb0 : bFn (tOf 0) + 1 / 2 ≤ 11 / 5 := by
      have ht0 : tOf 0 = 4 := by unfold tOf; norm_num
      rw [ht0]
      unfold bFn
      rw [sFn_four]
      have hlog9 : Real.log 9 = 2 * Real.log 3 := by
        have : (9 : ℝ) = 3 ^ 2 := by norm_num
        rw [this, Real.log_pow]; norm_num
      rw [hlog9]
      linarith [log_three_lt]
    unfold wSup
    split_ifs <;> linarith
  · exact (wSup_bounds 0 z).1

/-- Inductive supersolution step `T[w_n](z + ln 2) ≤ w_{n+1}(z)` for all `n` and `z`. -/
lemma supersol_step_le (n : ℕ) (z : ℝ) :
    mitosisStep (wSup n) (z + Real.log 2) ≤ wSup (n + 1) z := by
  have hlin := mitosisStep_le_min_two_conv (wSup_measurable n)
    (fun x => (wSup_bounds n x).1) (fun x => (wSup_bounds n x).2) (z + Real.log 2)
  have hle1 : mitosisStep (wSup n) (z + Real.log 2) ≤ 1 := le_trans hlin (min_le_left _ _)
  have hle2 : mitosisStep (wSup n) (z + Real.log 2) ≤ 2 * convPhi (wSup n) (z + Real.log 2) :=
    le_trans hlin (min_le_right _ _)
  conv_rhs => unfold wSup
  split_ifs with hx
  · exact hle1
  · refine le_min hle1 ?_
    have hYgt : (11 / 5 : ℝ) < z + bFn (tOf (n + 1)) + 1 / 2 := lt_of_not_ge hx
    have hYgt_d : bFn (tOf (n + 1)) - bFn (tOf n) < z + bFn (tOf (n + 1)) + 1 / 2 := by
      linarith [delta_le_15_100 n]
    have htilt := tilted_conv_eq (wSup n) z
    have hbdry := boundary_deficit_nonneg n z hYgt
    have hsmooth := smooth_step_le n z hYgt_d
    have hF_le : ∫ s : ℝ, FSup n (z - s) * phiSigma s ≤ phiSup (n + 1) z :=
      le_trans hbdry hsmooth
    have hscaled : Real.exp (-(2 * z)) * ∫ s : ℝ, FSup n (z - s) * phiSigma s ≤
        Real.exp (-(2 * z)) * phiSup (n + 1) z :=
      mul_le_mul_of_nonneg_left hF_le (le_of_lt (Real.exp_pos _))
    have hF_def : (fun s : ℝ => (Real.exp (2 * (z - s)) * wSup n (z - s)) * phiSigma s) =
        fun s : ℝ => FSup n (z - s) * phiSigma s := rfl
    rw [hF_def] at htilt
    linarith

/-- Global moving-frame domination `u_n(n * ln 2 + z) ≤ w_n(z)` for ALL `n : ℕ` and `z : ℝ`. -/
lemma uSeq_le_wSup (n : ℕ) : ∀ z : ℝ, uSeq n ((n : ℝ) * Real.log 2 + z) ≤ wSup n z := by
  induction n with
  | zero =>
    intro z; simp only [Nat.cast_zero, zero_mul, zero_add]; exact base_case_le z
  | succ n ih =>
    intro z
    have hx_eq : ((n + 1 : ℕ) : ℝ) * Real.log 2 + z = (z + Real.log 2) + (n : ℝ) * Real.log 2 := by
      push_cast; ring
    rw [hx_eq]
    unfold uSeq
    have ⟨hmu, hu0, hu1⟩ := uSeq_props n
    have hmw_sh : Measurable (fun t : ℝ => wSup n (t - (n : ℝ) * Real.log 2)) :=
      (wSup_measurable n).comp (measurable_id.sub measurable_const)
    have hstep1 : mitosisStep (uSeq n) ((z + Real.log 2) + (n : ℝ) * Real.log 2) ≤
        mitosisStep (fun t : ℝ => wSup n (t - (n : ℝ) * Real.log 2))
          ((z + Real.log 2) + (n : ℝ) * Real.log 2) := by
      refine mitosisStep_mono hmu hu0 hu1 hmw_sh
        (fun t => (wSup_bounds n _).1) (fun t => (wSup_bounds n _).2) ?_ _
      intro t
      have ht_eq : t = (n : ℝ) * Real.log 2 + (t - (n : ℝ) * Real.log 2) := by ring
      conv_lhs => rw [ht_eq]
      exact ih (t - (n : ℝ) * Real.log 2)
    rw [mitosisStep_translate (wSup n) ((n : ℝ) * Real.log 2) (z + Real.log 2)] at hstep1
    exact le_trans hstep1 (supersol_step_le n z)

/-- Helper: `(u + 1/2) * exp(-2*u)` is decreasing on `[0, ∞)`. -/
lemma linear_exp_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b + 1 / 2) * Real.exp (-(2 * b)) ≤ (a + 1 / 2) * Real.exp (-(2 * a)) := by
  have h1 : b + 1 / 2 ≤ (a + 1 / 2) * Real.exp (2 * (b - a)) := by
    have he : 1 + 2 * (b - a) ≤ Real.exp (2 * (b - a)) := by
      linarith [Real.add_one_le_exp (2 * (b - a))]
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(2 * b))))
  have heq : Real.exp (2 * (b - a)) * Real.exp (-(2 * b)) = Real.exp (-(2 * a)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (b + 1 / 2) * Real.exp (-(2 * b))
      ≤ (a + 1 / 2) * Real.exp (2 * (b - a)) * Real.exp (-(2 * b)) := h2
    _ = (a + 1 / 2) * (Real.exp (2 * (b - a)) * Real.exp (-(2 * b))) := by ring
    _ = (a + 1 / 2) * Real.exp (-(2 * a)) := by rw [heq]

/-- **Theorem 19 (Explicit Non-Asymptotic Bramson Upper Tail for Binary Mitosis BRW):**
For EVERY generation `n ≥ 1` and EVERY height `y ≥ 0`,
`u_n(n * ln 2 - (3/4) * ln n + y) ≤ 200 * (1 + y) * exp(-2 * y)`. -/
theorem binary_mitosis_bramson_upper_tail (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    uSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y) ≤
      200 * (1 + y) * Real.exp (-(2 * y)) := by
  set z : ℝ := -(3 / 4) * Real.log (n : ℝ) + y
  have hx_eq : (n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y =
      (n : ℝ) * Real.log 2 + z := by dsimp only [z]; ring
  rw [hx_eq]
  refine le_trans (uSeq_le_wSup n z) ?_
  set t : ℝ := tOf n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_gt : (n : ℝ) ≤ sFn t := by
    unfold sFn t tOf
    have : 0 ≤ Real.sqrt ((n : ℝ) + 4) := Real.sqrt_nonneg _
    linarith
  have hd_nn : 0 ≤ bFn t - (3 / 4) * Real.log (n : ℝ) := by
    unfold bFn
    have hlog := Real.log_le_log hn_pos hs_gt
    linarith
  set yFam : ℝ := z + bFn t
  have hyFam_ge : y ≤ yFam := by dsimp only [yFam, z]; linarith
  unfold wSup
  split_ifs with hxc
  · -- When yFam + 1/2 ≤ 11/5, we have y ≤ 17/10, so 1 ≤ 200 * (1 + y) * exp(-2*y)
    have hy_le : y ≤ 17 / 10 := by linarith
    have he_le : Real.exp (2 * y) ≤ Real.exp (34 / 10) := Real.exp_le_exp.mpr (by linarith)
    have h34 : Real.exp (34 / 10 : ℝ) < 50 := by
      have he1 : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
      have h3 : Real.exp 3 < (27182818286 / 10000000000 : ℝ) ^ 3 := by
        have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; exact pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have hf : Real.exp (4 / 10 : ℝ) ≤ (1 - 4 / 10 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
      have hsp : Real.exp (34 / 10 : ℝ) = Real.exp 3 * Real.exp (4 / 10) := by
        rw [← Real.exp_add]; norm_num
      rw [hsp]
      have h1 : Real.exp 3 * Real.exp (4 / 10) ≤ Real.exp 3 * (1 - 4 / 10 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 3))
      have h2 : Real.exp 3 * (1 - 4 / 10 : ℝ)⁻¹ <
          (27182818286 / 10000000000 : ℝ) ^ 3 * (1 - 4 / 10 : ℝ)⁻¹ :=
        mul_lt_mul_of_pos_right h3 (by norm_num)
      have hnum : (27182818286 / 10000000000 : ℝ) ^ 3 * (1 - 4 / 10 : ℝ)⁻¹ < 50 := by norm_num
      linarith
    have hprod : Real.exp (2 * y) ≤ 200 * (1 + y) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos (-(2 * y))))
    have heq : Real.exp (2 * y) * Real.exp (-(2 * y)) = 1 := by rw [← Real.exp_add]; simp
    linarith
  · -- Tail branch: wSup n z ≤ exp(-2*z) * phiSup n z ≤ 200 * (yFam + 1/2) * exp(-2*yFam)
    refine le_trans (min_le_right _ _) ?_
    unfold phiSup
    have ht : 0 < t := by linarith [tOf_ge_four n]
    have hs0_pos : 0 < sFn t := sFn_pos ht
    have hexp_b : Real.exp (-(2 * z)) * (sFn t * Real.sqrt (sFn t))⁻¹ = Real.exp (-(2 * yFam)) := by
      have hb : (sFn t * Real.sqrt (sFn t))⁻¹ = Real.exp (-(2 * bFn t)) := by
        unfold bFn
        have h1 : -(2 * ((3 / 4) * Real.log (sFn t))) =
            -(Real.log (sFn t) + (1 / 2) * Real.log (sFn t)) := by ring
        rw [h1, Real.exp_neg, Real.exp_add, Real.exp_log hs0_pos]
        congr 1; congr 1
        have hsq : (Real.exp ((1 / 2) * Real.log (sFn t))) ^ 2 = sFn t := by
          rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hs0_pos
        have hrt : Real.exp ((1 / 2) * Real.log (sFn t)) = Real.sqrt (sFn t) := by
          rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq]
        exact hrt.symm
      rw [hb, ← Real.exp_add]; congr 1; dsimp only [yFam]; ring
    have he_amp : Real.exp (-(15 / 4) / Real.sqrt t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _))
    have he_g : Real.exp (-((yFam + 1 / 2) ^ 2) / (2 * vFn t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (le_of_lt (mul_pos two_pos (vFn_pos ht))))
    have hprod_le : Real.exp (-(15 / 4) / Real.sqrt t) *
        Real.exp (-((yFam + 1 / 2) ^ 2) / (2 * vFn t)) ≤ 1 := by
      have := mul_le_mul he_amp he_g (le_of_lt (Real.exp_pos _)) (by norm_num)
      linarith
    have hyFam_nn : 0 ≤ yFam + 1 / 2 := by linarith
    have hstep1 : Real.exp (-(2 * z)) * (200 * (sFn t * Real.sqrt (sFn t))⁻¹ *
          Real.exp (-(15 / 4) / Real.sqrt t) * (yFam + 1 / 2) *
          Real.exp (-((yFam + 1 / 2) ^ 2) / (2 * vFn t))) ≤
        200 * ((yFam + 1 / 2) * Real.exp (-(2 * yFam))) := by
      have hrew : Real.exp (-(2 * z)) * (200 * (sFn t * Real.sqrt (sFn t))⁻¹ *
            Real.exp (-(15 / 4) / Real.sqrt t) * (yFam + 1 / 2) *
            Real.exp (-((yFam + 1 / 2) ^ 2) / (2 * vFn t))) =
          (200 * ((yFam + 1 / 2) * (Real.exp (-(2 * z)) * (sFn t * Real.sqrt (sFn t))⁻¹))) *
            (Real.exp (-(15 / 4) / Real.sqrt t) *
              Real.exp (-((yFam + 1 / 2) ^ 2) / (2 * vFn t))) := by ring
      rw [hrew, hexp_b]
      exact mul_le_of_le_one_right (by have := Real.exp_pos (-(2 * yFam)); positivity) hprod_le
    have hstep2 := linear_exp_antitone hy hyFam_ge
    have hstep3 : (y + 1 / 2) * Real.exp (-(2 * y)) ≤ (1 + y) * Real.exp (-(2 * y)) := by
      have := Real.exp_pos (-(2 * y)); nlinarith
    linarith

end

end ZetaZeroCertificates.BinaryMitosisBramson
