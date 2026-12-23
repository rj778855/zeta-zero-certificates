/-
Inhomogeneous Prime-Shell Mitosis BRW & Sub-Gaussian Euler Product Bounds (Lean 4)

Formalizes with zero `sorry` and standard Mathlib axioms:
  Section 1-4 (Theorem 20, `inhomogeneous_prime_shell_bramson_upper_tail`):
    Extends the Binary Mitosis Bramson theorem from identical Gaussians to ANY inhomogeneous
    variance sequence `σ² : ℕ → ℝ` lying in the real-prime Mertens shell envelope:
      `(7 / 10) * σ_*² ≤ σ²(k) ≤ (7 / 4) * σ_*²`  (∀ k)  and  `|∑_{j<n} (σ²(j) - σ_*²)| ≤ 1/4`
    where `σ_*² = (1/2) * ln 2`. Proves for the inhomogeneous binary mitosis recursion
      `u_0(x) = 1_{x < 0}`, `u_{n+1}(x) = 1 - (1 - (u_n * phi_{σ_n})(x))^2`,
    with cumulative variance `V_n = ∑_{j<n} σ²(j)` (capturing the Meissel-Mertens shift `+M/2`):
      `∀ n ≥ 1, ∀ y ≥ 0, u_n((n/2)*ln 2 + V_n - (3/4)*ln n + y) ≤ 600 * (1 + y) * exp(-2*y)`,
    and Corollary 20b:
      `∀ n ≥ 1, ∀ y ≥ 0, u_n(n*ln 2 - (3/4)*ln n + y) ≤ 1000 * (1 + y) * exp(-2*y)`.

  Section 5 (Theorem 21, `prime_cosine_bessel_subgaussian` & `prime_shell_mgf_le_gaussian`):
    Proves from first principles (pure MVT + elementary calculus, zero Bessel axioms) that
    every Steinhaus prime step `cos(θ_p) / sqrt(p)` is strictly sub-Gaussian:
      `∀ x : ℝ, (2 * π)⁻¹ * ∫ θ in 0..(2*π), exp(x * cos θ) ≤ exp(x^2 / 4)`,
    hence for ANY finite set of positive primes `P` and ANY `β : ℝ`:
      `∏_{p ∈ P} ((2*π)⁻¹ * ∫ θ in 0..(2*π), exp((β/√p) * cos θ)) ≤ exp((β^2/4) * ∑_{p ∈ P} 1/p)`.

  Section 6 (Theorem 22, `real_prime_shells_1_2_verify_envelope`):
    Certifies that the actual first two dyadic prime shells of the Riemann Euler product,
    `P_1 = {2, 3, 5, 7}` (`σ_1^2 = 247/420`) and `P_2 = {11, 13, ..., 53}` (12 primes),
    both satisfy the exact Mertens variance envelope of Theorem 20.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

namespace ZetaZeroCertificates.InhomogeneousPrimeMitosis

noncomputable section

open MeasureTheory Set Filter Finset

/-! ## Section 1: Constants, Variable-Variance Gaussian Kernel & Elementary Bounds -/

/-- Reference binary-mitosis variance `sigma2 = (1/2) * ln 2`. -/
def sigma2 : ℝ := Real.log 2 / 2

lemma sigma2_gt : (34657 / 100000 : ℝ) < sigma2 := by
  unfold sigma2; linarith [Real.log_two_gt_d9]

lemma sigma2_lt : sigma2 < (34658 / 100000 : ℝ) := by
  unfold sigma2; linarith [Real.log_two_lt_d9]

lemma sigma2_pos : 0 < sigma2 := by linarith [sigma2_gt]

/-- Centered Gaussian density `phiVar v w = (sqrt(2*pi*v))^{-1} * exp(-w^2 / (2*v))`. -/
def phiVar (v w : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹ * Real.exp (-(w ^ 2) / (2 * v))

lemma phiVar_nonneg {v : ℝ} (_hv : 0 < v) (w : ℝ) : 0 ≤ phiVar v w := by
  unfold phiVar
  have h1 : 0 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt v :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact mul_nonneg (inv_nonneg.mpr h1) (le_of_lt (Real.exp_pos _))

lemma integrable_phiVar {v : ℝ} (hv : 0 < v) : Integrable (phiVar v) volume := by
  have hb : 0 < (2 * v)⁻¹ := inv_pos.mpr (mul_pos two_pos hv)
  have h := (integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹
  refine h.congr (ae_of_all _ fun w => ?_)
  dsimp only; unfold phiVar
  rw [show -(2 * v)⁻¹ * w ^ 2 = -(w ^ 2) / (2 * v) by ring]

lemma integral_phiVar {v : ℝ} (hv : 0 < v) : ∫ w : ℝ, phiVar v w = 1 := by
  unfold phiVar
  rw [MeasureTheory.integral_const_mul]
  have heq : (fun w : ℝ => Real.exp (-(w ^ 2) / (2 * v))) =
      (fun w : ℝ => Real.exp (-((2 * v)⁻¹) * w ^ 2)) := by
    ext w; congr 1; ring
  rw [heq, integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / (2 * v)⁻¹ = (2 * Real.pi) * v := by field_simp
  rw [hdiv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hne : Real.sqrt (2 * Real.pi) * Real.sqrt v ≠ 0 := by
    have : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    positivity
  exact inv_mul_cancel₀ hne

/-- Elementary upper bound `Real.exp x ≤ (1 - x)⁻¹` for `x < 1`. -/
lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  simpa [inv_inv] using inv_anti₀ hpos h1

lemma exp_1_gt : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

lemma exp_1_lt : Real.exp 1 < 27182818286 / 10000000000 := by
  linarith [Real.exp_one_lt_d9]

lemma log_ten_lt : Real.log 10 < 12 / 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 10)]
  have h2 : (27182818283 / 10000000000 : ℝ) ^ 2 < Real.exp 2 := by
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ exp_1_gt (by norm_num) (by norm_num)
  have hf : (7 / 5 : ℝ) ≤ Real.exp (2 / 5) := by linarith [Real.add_one_le_exp (2 / 5 : ℝ)]
  have hsp : Real.exp (12 / 5 : ℝ) = Real.exp 2 * Real.exp (2 / 5) := by
    rw [← Real.exp_add]; norm_num
  rw [hsp]
  have h1 := mul_lt_mul_of_pos_right h2 (by norm_num : (0 : ℝ) < 7 / 5)
  have h2' := mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 2))
  have hnum : (10 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 2 * (7 / 5) := by norm_num
  linarith

lemma exp_712_lt : Real.exp (712 / 100 : ℝ) < 1380 := by
  have h7 : Real.exp 7 < (27182818286 / 10000000000 : ℝ) ^ 7 := by
    have : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hf : Real.exp (12 / 100 : ℝ) ≤ (1 - 12 / 100 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
  have hsp : Real.exp (712 / 100 : ℝ) = Real.exp 7 * Real.exp (12 / 100) := by
    rw [← Real.exp_add]; norm_num
  rw [hsp]
  have h1 := mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 7))
  have h2 := mul_lt_mul_of_pos_right h7 (by norm_num : (0 : ℝ) < (1 - 12 / 100 : ℝ)⁻¹)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 7 * (1 - 12 / 100 : ℝ)⁻¹ < 1380 := by norm_num
  linarith

lemma exp_608_lt : Real.exp (608 / 100 : ℝ) < 456 := by
  have h6 : Real.exp 6 < (27182818286 / 10000000000 : ℝ) ^ 6 := by
    have : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hf : Real.exp (8 / 100 : ℝ) ≤ (1 - 8 / 100 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
  have hsp : Real.exp (608 / 100 : ℝ) = Real.exp 6 * Real.exp (8 / 100) := by
    rw [← Real.exp_add]; norm_num
  rw [hsp]
  have h1 := mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 6))
  have h2 := mul_lt_mul_of_pos_right h6 (by norm_num : (0 : ℝ) < (1 - 8 / 100 : ℝ)⁻¹)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 6 * (1 - 8 / 100 : ℝ)⁻¹ < 456 := by norm_num
  linarith

lemma exp_5_lt : Real.exp 5 < 150 := by
  have h5 : Real.exp 5 < (27182818286 / 10000000000 : ℝ) ^ 5 := by
    have : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 5 < 150 := by norm_num
  linarith

lemma exp_524_gt : (184 : ℝ) < Real.exp (524 / 100) := by
  have h5 : (27182818283 / 10000000000 : ℝ) ^ 5 < Real.exp 5 := by
    have : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ exp_1_gt (by norm_num) (by norm_num)
  have hf : (124 / 100 : ℝ) ≤ Real.exp (24 / 100) := by
    linarith [Real.add_one_le_exp (24 / 100 : ℝ)]
  have hsp : Real.exp (524 / 100 : ℝ) = Real.exp 5 * Real.exp (24 / 100) := by
    rw [← Real.exp_add]; norm_num
  rw [hsp]
  have h1 := mul_lt_mul_of_pos_right h5 (by norm_num : (0 : ℝ) < 124 / 100)
  have h2 := mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 5))
  have hnum : (184 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 5 * (124 / 100) := by norm_num
  linarith

lemma exp_half_lt : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp 1 < (5 / 3 : ℝ) ^ 2 := by
    have := exp_1_lt; norm_num at this ⊢; linarith
  have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

/-! ## Section 2: Inhomogeneous Mitosis Recursion, Variable Tilted Frame & Convolution -/

/-- Variable-variance Gaussian convolution `(u * phiVar v)(x)`. -/
def convVar (v : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ w : ℝ, u (x - w) * phiVar v w

/-- Variable-variance binary mitosis step `T_v[u](x) = 1 - (1 - (u * phiVar v)(x))^2`. -/
def mitosisVar (v : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  let p := convVar v u x
  1 - (1 - p) ^ 2

/-- Inhomogeneous binary mitosis BRW sequence driven by step variances `varSeq : ℕ → ℝ`. -/
def uInhomog (varSeq : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => if x < 0 then 1 else 0
  | n + 1, x => mitosisVar (varSeq n) (uInhomog varSeq n) x

/-- Cumulative variance `V_n = ∑_{j < n} varSeq j`. -/
def cumVar (varSeq : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, varSeq j

/-- Cumulative Mertens mismatch `Delta_n = V_n - n * sigma2`. -/
def cumDelta (varSeq : ℕ → ℝ) (n : ℕ) : ℝ := cumVar varSeq n - (n : ℝ) * sigma2

lemma cumVar_succ (varSeq : ℕ → ℝ) (n : ℕ) :
    cumVar varSeq (n + 1) = cumVar varSeq n + varSeq n := by
  unfold cumVar; rw [Finset.sum_range_succ]

lemma cumDelta_succ (varSeq : ℕ → ℝ) (n : ℕ) :
    cumDelta varSeq (n + 1) = cumDelta varSeq n + (varSeq n - sigma2) := by
  unfold cumDelta; rw [cumVar_succ]; push_cast; ring

lemma convVar_eq_sub_left (v : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    convVar v u x = ∫ y : ℝ, u y * phiVar v (x - y) := by
  unfold convVar
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun y : ℝ => u y * phiVar v (x - y)) volume x
  simpa [sub_sub_cancel] using h

lemma integrable_convVar {v : ℝ} (hv : 0 < v) {u : ℝ → ℝ} (hm : Measurable u)
    (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) (x : ℝ) :
    Integrable (fun w : ℝ => u (x - w) * phiVar v w) volume := by
  refine (integrable_phiVar hv).mono' ?_ (ae_of_all _ fun w => ?_)
  · exact (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      (by unfold phiVar; fun_prop)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 _) (phiVar_nonneg hv _))]
    exact mul_le_of_le_one_left (phiVar_nonneg hv _) (h1 _)

lemma convVar_bounds {v : ℝ} (hv : 0 < v) {u : ℝ → ℝ} (hm : Measurable u)
    (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) (x : ℝ) :
    0 ≤ convVar v u x ∧ convVar v u x ≤ 1 := by
  constructor
  · exact integral_nonneg fun w => mul_nonneg (h0 _) (phiVar_nonneg hv _)
  · calc convVar v u x = ∫ w : ℝ, u (x - w) * phiVar v w := rfl
      _ ≤ ∫ w : ℝ, phiVar v w :=
          integral_mono (integrable_convVar hv hm h0 h1 x) (integrable_phiVar hv)
            (fun w => mul_le_of_le_one_left (phiVar_nonneg hv _) (h1 _))
      _ = 1 := integral_phiVar hv

lemma convVar_measurable (v : ℝ) {u : ℝ → ℝ} (hm : Measurable u) :
    Measurable (convVar v u) := by
  have heq : convVar v u = fun x : ℝ => ∫ y : ℝ, u y * phiVar v (x - y) := by
    ext x; exact convVar_eq_sub_left v u x
  rw [heq]
  have hprod : StronglyMeasurable (fun p : ℝ × ℝ => u p.2 * phiVar v (p.1 - p.2)) := by
    refine (hm.comp measurable_snd).stronglyMeasurable.mul ?_
    unfold phiVar; exact (Continuous.measurable (by fun_prop)).stronglyMeasurable
  exact hprod.integral_prod_right'.measurable

lemma uInhomog_props {varSeq : ℕ → ℝ} (hpos : ∀ k, 0 < varSeq k) (n : ℕ) :
    Measurable (uInhomog varSeq n) ∧ (∀ x, 0 ≤ uInhomog varSeq n x) ∧
      (∀ x, uInhomog varSeq n x ≤ 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    · intro x; unfold uInhomog; split_ifs <;> norm_num
    · intro x; unfold uInhomog; split_ifs <;> norm_num
  | succ n ih =>
    rcases ih with ⟨hm, h0, h1⟩
    have hcm := convVar_measurable (varSeq n) hm
    refine ⟨?_, ?_, ?_⟩
    · change Measurable (fun x => mitosisVar (varSeq n) (uInhomog varSeq n) x)
      unfold mitosisVar
      exact measurable_const.sub ((measurable_const.sub hcm).pow_const 2)
    · intro x; unfold uInhomog mitosisVar
      have ⟨hp0, hp1⟩ := convVar_bounds (hpos n) hm h0 h1 x
      dsimp only; nlinarith
    · intro x; unfold uInhomog mitosisVar
      have ⟨hp0, hp1⟩ := convVar_bounds (hpos n) hm h0 h1 x
      dsimp only; nlinarith

lemma mitosisVar_mono {v : ℝ} (hv : 0 < v) {u w : ℝ → ℝ}
    (hmu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    (hmw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hle : ∀ x, u x ≤ w x) (x : ℝ) :
    mitosisVar v u x ≤ mitosisVar v w x := by
  unfold mitosisVar
  have ⟨hp0, hp1⟩ := convVar_bounds hv hmu hu0 hu1 x
  have ⟨hq0, hq1⟩ := convVar_bounds hv hmw hw0 hw1 x
  have hpq : convVar v u x ≤ convVar v w x :=
    integral_mono (integrable_convVar hv hmu hu0 hu1 x) (integrable_convVar hv hmw hw0 hw1 x)
      (fun s => mul_le_mul_of_nonneg_right (hle (x - s)) (phiVar_nonneg hv s))
  dsimp only; nlinarith

lemma mitosisVar_le_min_two_conv {v : ℝ} (hv : 0 < v) {w : ℝ → ℝ}
    (hmw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (x : ℝ) :
    mitosisVar v w x ≤ min 1 (2 * convVar v w x) := by
  unfold mitosisVar
  have ⟨hp0, hp1⟩ := convVar_bounds hv hmw hw0 hw1 x
  dsimp only
  exact le_min (by nlinarith) (by nlinarith)

lemma mitosisVar_translate (v : ℝ) (w : ℝ → ℝ) (c x : ℝ) :
    mitosisVar v (fun t => w (t - c)) (x + c) = mitosisVar v w x := by
  unfold mitosisVar convVar
  have h : (∫ y : ℝ, w (x + c - y - c) * phiVar v y) = ∫ y : ℝ, w (x - y) * phiVar v y := by
    congr 1; ext y; congr 2; ring
  rw [h]

/-- **Exact Inhomogeneous Tilted-Frame Identity:**
At instantaneous speed `2 * v` (exact zero tilted mean!),
`2 * (w * phiVar v)(z + 2*v) = exp(-2*(v - sigma2)) * exp(-2*z) *`
`∫ s, (exp(2*(z - s)) * w(z - s)) * phiVar v s`. -/
lemma tilted_convVar_eq {v : ℝ} (hv : 0 < v) (w : ℝ → ℝ) (z : ℝ) :
    2 * convVar v w (z + 2 * v) =
      Real.exp (-(2 * (v - sigma2))) * Real.exp (-(2 * z)) *
        ∫ s : ℝ, (Real.exp (2 * (z - s)) * w (z - s)) * phiVar v s := by
  unfold convVar
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun s : ℝ => 2 * (w (z + 2 * v - s) * phiVar v s)) (2 * v)
  rw [← hshift]
  congr 1; ext s
  have hsub : z + 2 * v - (s + 2 * v) = z - s := by ring
  rw [hsub]
  unfold phiVar
  have hexp_id : 2 * Real.exp (-((s + 2 * v) ^ 2) / (2 * v)) =
      Real.exp (-(2 * (v - sigma2))) * Real.exp (-(2 * s)) *
        Real.exp (-(s ^ 2) / (2 * v)) := by
    have h2 : (2 : ℝ) * Real.exp (-((s + 2 * v) ^ 2) / (2 * v)) =
        Real.exp (2 * sigma2) * Real.exp (-((s + 2 * v) ^ 2) / (2 * v)) := by
      unfold sigma2
      rw [show 2 * (Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log two_pos]
    rw [h2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [ne_of_gt hv]
    ring
  have hzz : Real.exp (-(2 * z)) * Real.exp (2 * (z - s)) = Real.exp (-(2 * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 2 * (w (z - s) * ((Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹ *
          Real.exp (-((s + 2 * v) ^ 2) / (2 * v))))
      = w (z - s) * (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹ *
          (2 * Real.exp (-((s + 2 * v) ^ 2) / (2 * v))) := by ring
    _ = w (z - s) * (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹ *
          (Real.exp (-(2 * (v - sigma2))) * Real.exp (-(2 * s)) *
            Real.exp (-(s ^ 2) / (2 * v))) := by rw [hexp_id]
    _ = Real.exp (-(2 * (v - sigma2))) * (Real.exp (-(2 * z)) * Real.exp (2 * (z - s))) *
          (w (z - s) * ((Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹ *
            Real.exp (-(s ^ 2) / (2 * v)))) := by rw [hzz]; ring
    _ = _ := by ring

/-- **Exact Closed-Form Variable-Variance Gaussian Derivative Convolution:**
For any `v > 0`, `vs > 0`, and `x : ℝ`,
`∫ s, (x - s) * exp(-(x - s)^2 / (2*v)) * phiVar vs s =
   (v / (v + vs)) * sqrt(v / (v + vs)) * x * exp(-x^2 / (2*(v + vs)))`. -/
lemma gaussian_deriv_convVar {v vs : ℝ} (hv : 0 < v) (hvs_pos : 0 < vs) (x : ℝ) :
    ∫ s : ℝ, (x - s) * Real.exp (-((x - s) ^ 2) / (2 * v)) * phiVar vs s =
      (v / (v + vs)) * Real.sqrt (v / (v + vs)) * x *
        Real.exp (-(x ^ 2) / (2 * (v + vs))) := by
  have hsum_pos : 0 < v + vs := by linarith
  set r : ℝ := v / (v + vs) with hr_def
  set c : ℝ := (1 - r) * x with hc_def
  set a : ℝ := (v + vs) / (2 * v * vs) with ha_def
  have ha_pos : 0 < a := by positivity
  have hsq : ∀ s : ℝ,
      -((x - s) ^ 2) / (2 * v) + (-(s ^ 2) / (2 * vs)) =
        -(x ^ 2) / (2 * (v + vs)) + (-a * (s - c) ^ 2) := by
    intro s
    have h1r : 1 - r = vs / (v + vs) := by
      rw [hr_def]; field_simp [ne_of_gt hsum_pos]; ring
    rw [hc_def, h1r, ha_def]
    field_simp [ne_of_gt hv, ne_of_gt hvs_pos, ne_of_gt hsum_pos]
    ring
  have hrew : (fun s : ℝ => (x - s) * Real.exp (-((x - s) ^ 2) / (2 * v)) * phiVar vs s) =
      fun s : ℝ =>
        ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(x ^ 2) / (2 * (v + vs)))) *
          ((x - s) * Real.exp (-a * (s - c) ^ 2)) := by
    ext s; unfold phiVar
    calc (x - s) * Real.exp (-((x - s) ^ 2) / (2 * v)) *
            ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(s ^ 2) / (2 * vs)))
        = (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * (x - s) *
            Real.exp (-((x - s) ^ 2) / (2 * v) + (-(s ^ 2) / (2 * vs))) := by
          rw [Real.exp_add]; ring
      _ = _ := by rw [hsq s, Real.exp_add]; ring
  rw [hrew, MeasureTheory.integral_const_mul]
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
  have hodd : ∫ u : ℝ, u * Real.exp (-a * u ^ 2) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self (fun u : ℝ => u * Real.exp (-a * u ^ 2)) volume
    have hsym : (fun u : ℝ => (-u) * Real.exp (-a * (-u) ^ 2)) =
        fun u : ℝ => -(u * Real.exp (-a * u ^ 2)) := by ext u; simp
    rw [hsym, MeasureTheory.integral_neg] at hneg
    linarith
  rw [hodd, sub_zero, MeasureTheory.integral_const_mul, integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_id : (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.sqrt (Real.pi / a) =
      Real.sqrt (v / (v + vs)) := by
    have h1 : Real.pi / a = (2 * Real.pi * vs) * (v / (v + vs)) := by
      rw [ha_def]; field_simp [ne_of_gt hv, ne_of_gt hvs_pos, ne_of_gt hsum_pos]
    rw [h1, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * vs),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hne : Real.sqrt (2 * Real.pi) * Real.sqrt vs ≠ 0 := by
      have : 0 < Real.sqrt vs := Real.sqrt_pos.mpr hvs_pos
      positivity
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  calc (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(x ^ 2) / (2 * (v + vs))) *
          (r * x * Real.sqrt (Real.pi / a))
      = r * ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.sqrt (Real.pi / a)) * x *
          Real.exp (-(x ^ 2) / (2 * (v + vs))) := by ring
    _ = r * Real.sqrt (v / (v + vs)) * x * Real.exp (-(x ^ 2) / (2 * (v + vs))) := by
        rw [hsqrt_id]

/-! ## Section 3: Prime-Variance Clock Supersolution & Zero-Calculus Smooth Step -/

/-- Scale function `sI(τ) = τ + 3 * sqrt(τ)` (`B = 3`, `A = 9/2`, `sI(4) = 10`). -/
def sI (τ : ℝ) : ℝ := τ + 3 * Real.sqrt τ

/-- Variance envelope `vI(τ) = sigma2 * sI(τ)`. -/
def vI (τ : ℝ) : ℝ := sigma2 * sI τ

/-- Moving Bramson shift `bI(τ) = (3/4) * log(sI(τ))`. -/
def bI (τ : ℝ) : ℝ := (3 / 4) * Real.log (sI τ)

/-- Prime-shell variance clock `tauOf varSeq n = 4 + cumVar varSeq n / sigma2`. -/
def tauOf (varSeq : ℕ → ℝ) (n : ℕ) : ℝ := 4 + cumVar varSeq n / sigma2

/-- Smooth tilted profile `phiI τ z` with `(C, A, B, y0) = (600, 9/2, 3, 1/2)`. -/
def phiI (τ z : ℝ) : ℝ :=
  let s := sI τ
  let x := z + bI τ + 1 / 2
  600 * (s * Real.sqrt s)⁻¹ * Real.exp (-(9 / 2) / Real.sqrt τ) * x *
    Real.exp (-(x ^ 2) / (2 * vI τ))

/-- Inhomogeneous global supersolution with cumulative Mertens factor `exp(-2 * Delta_n)`. -/
def wI (varSeq : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  if z + bI (tauOf varSeq n) + 1 / 2 ≤ 23 / 10 then 1
  else min 1 (Real.exp (-(2 * z)) * Real.exp (-(2 * cumDelta varSeq n)) *
    phiI (tauOf varSeq n) z)

/-- Tilted supersolution `FI(n, z) = exp(2*z) * wI(n, z)`. -/
def FI (varSeq : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ := Real.exp (2 * z) * wI varSeq n z

lemma sI_four : sI 4 = 10 := by
  unfold sI; rw [show Real.sqrt 4 = 2 by norm_num]; norm_num

lemma sI_pos {τ : ℝ} (hτ : 0 < τ) : 0 < sI τ := by
  unfold sI; linarith [Real.sqrt_pos.mpr hτ]

lemma vI_pos {τ : ℝ} (hτ : 0 < τ) : 0 < vI τ := mul_pos sigma2_pos (sI_pos hτ)

lemma sI_mono {t1 t2 : ℝ} (h : t1 ≤ t2) : sI t1 ≤ sI t2 := by
  unfold sI; linarith [Real.sqrt_le_sqrt h]

lemma tauOf_ge_four {varSeq : ℕ → ℝ} (hnn : ∀ k, 0 ≤ varSeq k) (n : ℕ) :
    (4 : ℝ) ≤ tauOf varSeq n := by
  unfold tauOf cumVar
  have hsum : 0 ≤ ∑ j ∈ Finset.range n, varSeq j := Finset.sum_nonneg (fun j _ => hnn j)
  have hdiv : 0 ≤ (∑ j ∈ Finset.range n, varSeq j) / sigma2 :=
    div_nonneg hsum (le_of_lt sigma2_pos)
  linarith

lemma wI_measurable (varSeq : ℕ → ℝ) (n : ℕ) : Measurable (wI varSeq n) := by
  unfold wI phiI
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_le (measurable_id.add measurable_const |>.add measurable_const)
      measurable_const
  · exact measurable_const.min (Continuous.measurable (by fun_prop))

lemma wI_bounds {varSeq : ℕ → ℝ} (hnn : ∀ k, 0 ≤ varSeq k) (n : ℕ) (z : ℝ) :
    0 ≤ wI varSeq n z ∧ wI varSeq n z ≤ 1 := by
  unfold wI
  split_ifs with hx
  · exact ⟨by norm_num, le_rfl⟩
  · refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
    unfold phiI
    have hτ : 0 < tauOf varSeq n := by linarith [tauOf_ge_four hnn n]
    have hs : 0 < sI (tauOf varSeq n) := sI_pos hτ
    have hxp : 0 < z + bI (tauOf varSeq n) + 1 / 2 := by linarith
    positivity

/-- Core positive-coefficient degree-10 polynomial for `B = 3`, `u ≥ 2`, `ρ ∈ [7/10, 7/4]`. -/
lemma inhomog_poly_ineq {u : ℝ} (hu : 2 ≤ u) :
    (16 * u ^ 2 + 24 * u + 7) ^ 2 * (8 * u ^ 3 + 24 * u ^ 2 + 14 * u + 21) ^ 2 ≤
      4096 * 27 * (3465 / 10000 : ℝ) * u ^ 4 * (u ^ 2 + 3 * u + 7 / 10) *
        (u ^ 2 + 3 * u) ^ 2 := by
  set d : ℝ := u - 2
  have hd : 0 ≤ d := by linarith
  have hu_eq : u = d + 2 := by ring
  rw [hu_eq]
  have hdiff :
      4096 * 27 * (3465 / 10000 : ℝ) * (d + 2) ^ 4 * ((d + 2) ^ 2 + 3 * (d + 2) + 7 / 10) *
          ((d + 2) ^ 2 + 3 * (d + 2)) ^ 2 -
        (16 * (d + 2) ^ 2 + 24 * (d + 2) + 7) ^ 2 *
          (8 * (d + 2) ^ 3 + 24 * (d + 2) ^ 2 + 14 * (d + 2) + 21) ^ 2 =
      936848759 / 25 + (65686649028 / 125) * d + (911881696204 / 625) * d ^ 2 +
        (1217951398992 / 625) * d ^ 3 + (192589957856 / 125) * d ^ 4 +
        (97704625024 / 125) * d ^ 5 + (32733288256 / 125) * d ^ 6 +
        (36032018432 / 625) * d ^ 7 + (5007944576 / 625) * d ^ 8 +
        (79518464 / 125) * d ^ 9 + (2742016 / 125) * d ^ 10 := by
    ring
  have hnn : 0 ≤ 936848759 / 25 + (65686649028 / 125) * d + (911881696204 / 625) * d ^ 2 +
      (1217951398992 / 625) * d ^ 3 + (192589957856 / 125) * d ^ 4 +
      (97704625024 / 125) * d ^ 5 + (32733288256 / 125) * d ^ 6 +
      (36032018432 / 625) * d ^ 7 + (5007944576 / 625) * d ^ 8 +
      (79518464 / 125) * d ^ 9 + (2742016 / 125) * d ^ 10 := by positivity
  linarith

/-- Exact cubic completion: `4 * q^3 ≤ 27 * p^2 * d` implies `p * Y^3 - q * Y^2 + d ≥ 0`. -/
lemma cubic_nonneg_of_disc {p q d Y : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hdisc : 4 * q ^ 3 ≤ 27 * p ^ 2 * d) (hY : 0 < Y) :
    0 ≤ p * Y ^ 3 - q * Y ^ 2 + d := by
  set y0 : ℝ := 2 * q / (3 * p)
  have hy0 : 0 ≤ y0 := by positivity
  have hfact : p * Y ^ 3 - q * Y ^ 2 + (4 * q ^ 3) / (27 * p ^ 2) =
      (Y - y0) ^ 2 * (p * Y + p * y0 / 2) := by
    dsimp only [y0]; field_simp [ne_of_gt hp]; ring
  have hsq : 0 ≤ (Y - y0) ^ 2 * (p * Y + p * y0 / 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have hle : (4 * q ^ 3) / (27 * p ^ 2) ≤ d := by
    rw [div_le_iff₀ (by positivity : 0 < 27 * p ^ 2)]; linarith
  linarith

/-- Inhomogeneous cubic discriminant bound for ALL `τ ≥ 4` and ALL `ρ ∈ [7/10, 7/4]`. -/
lemma inhomog_disc_raw {τ ρ : ℝ} (hτ4 : 4 ≤ τ) (hρlo : 7 / 10 ≤ ρ) (hρhi : ρ ≤ 7 / 4) :
    16 * (bI (τ + ρ) - bI τ) ^ 2 * (vI (τ + ρ)) ^ 2 ≤
      27 * (vI τ + ρ * sigma2) * (vI (τ + ρ) - (vI τ + ρ * sigma2)) ^ 2 := by
  have hτ : 0 < τ := by linarith
  have hρ : 0 < ρ := by linarith
  have hτ1 : 0 < τ + ρ := by linarith
  set u : ℝ := Real.sqrt τ
  set w : ℝ := Real.sqrt (τ + ρ)
  have hu2 : 2 ≤ u := by
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ4
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hτ1
  have hu_sq : u ^ 2 = τ := Real.sq_sqrt (le_of_lt hτ)
  have hw_sq : w ^ 2 = τ + ρ := Real.sq_sqrt (le_of_lt hτ1)
  have hwu_diff : (w - u) * (w + u) = ρ := by nlinarith
  have hwu_pos : 0 < w - u := by nlinarith only [hu_sq, hw_sq, hρ, hu_pos, hw_pos]
  have hwu_le : w ≤ u + 7 / (8 * u) := by
    have h1 : 2 * u < w + u := by nlinarith
    have h2 : w - u ≤ ρ / (2 * u) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * u)]; nlinarith
    have h3 : ρ / (2 * u) ≤ (7 / 4) / (2 * u) :=
      div_le_div_of_nonneg_right hρhi (by positivity)
    have h4 : (7 / 4 : ℝ) / (2 * u) = 7 / (8 * u) := by ring
    linarith
  set s0 : ℝ := sI τ
  set s1 : ℝ := sI (τ + ρ)
  set sp : ℝ := s0 + ρ
  set delta : ℝ := bI (τ + ρ) - bI τ
  have hs0_pos : 0 < s0 := sI_pos hτ
  have hs1_pos : 0 < s1 := sI_pos hτ1
  have hsp_pos : 0 < sp := by linarith
  have hdelta_pos : 0 < delta := by
    dsimp only [delta, bI]
    have hlt : sI τ < sI (τ + ρ) := by unfold sI; linarith
    linarith [Real.log_lt_log hs0_pos hlt]
  have hdelta_le : delta ≤ (3 / 4) * ((s1 - s0) / s0) := by
    dsimp only [delta, bI]
    rw [← mul_sub, ← Real.log_div (ne_of_gt hs1_pos) (ne_of_gt hs0_pos)]
    have h := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
    have heq : s1 / s0 - 1 = (s1 - s0) / s0 := by field_simp [ne_of_gt hs0_pos]
    linarith
  -- (w - u) factors out of BOTH s1 - s0 and vI(τ + ρ) - (vI τ + ρ*sigma2)!
  have hs1_sub_s0 : s1 - s0 = (w - u) * (w + u + 3) := by
    have h1 : s1 - s0 = ρ + 3 * (w - u) := by dsimp only [s1, s0, sI, w, u]; ring
    linarith
  have hv1_sub_vp : vI (τ + ρ) - (vI τ + ρ * sigma2) = 3 * sigma2 * (w - u) := by
    dsimp only [vI, sI, w, u]; ring
  have hstep1 : 16 * delta ^ 2 * (vI (τ + ρ)) ^ 2 ≤
      9 * ((s1 - s0) ^ 2 / s0 ^ 2) * (sigma2 ^ 2 * s1 ^ 2) := by
    have hd2 : delta ^ 2 ≤ ((3 / 4) * ((s1 - s0) / s0)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hdelta_pos) hdelta_le 2
    have hd2' : 16 * delta ^ 2 ≤ 9 * ((s1 - s0) ^ 2 / s0 ^ 2) := by
      have : 16 * ((3 / 4 : ℝ) * ((s1 - s0) / s0)) ^ 2 = 9 * ((s1 - s0) ^ 2 / s0 ^ 2) := by ring
      linarith
    have hv1_eq : (vI (τ + ρ)) ^ 2 = sigma2 ^ 2 * s1 ^ 2 := by dsimp only [vI, s1]; ring
    rw [hv1_eq]
    exact mul_le_mul_of_nonneg_right hd2' (by positivity)
  have hwu_sum : w + u + 3 ≤ (16 * u ^ 2 + 24 * u + 7) / (8 * u) := by
    have h1 : w + u + 3 ≤ (u + 7 / (8 * u)) + u + 3 := by linarith
    have h2 : (u + 7 / (8 * u)) + u + 3 = (16 * u ^ 2 + 24 * u + 7) / (8 * u) := by
      field_simp [ne_of_gt hu_pos]; ring
    linarith
  have hs1_ub : s1 ≤ (8 * u ^ 3 + 24 * u ^ 2 + 14 * u + 21) / (8 * u) := by
    have h1 : s1 = u ^ 2 + ρ + 3 * w := by
      dsimp only [s1, sI]; change τ + ρ + 3 * w = u ^ 2 + ρ + 3 * w; rw [hu_sq]
    have h2 : u ^ 2 + ρ + 3 * w ≤ u ^ 2 + 7 / 4 + 3 * (u + 7 / (8 * u)) := by linarith
    have h3 : u ^ 2 + 7 / 4 + 3 * (u + 7 / (8 * u)) =
        (8 * u ^ 3 + 24 * u ^ 2 + 14 * u + 21) / (8 * u) := by
      field_simp [ne_of_gt hu_pos]; ring
    linarith
  have hpoly := inhomog_poly_ineq hu2
  have hs2_lo : (3465 / 10000 : ℝ) ≤ sigma2 := by linarith [sigma2_gt]
  have hs0_eq : s0 = u ^ 2 + 3 * u := by
    dsimp only [s0, sI]; change τ + 3 * u = u ^ 2 + 3 * u; rw [hu_sq]
  have hsp_lb : u ^ 2 + 3 * u + 7 / 10 ≤ sp := by
    dsimp only [sp]; rw [hs0_eq]; linarith
  have hmain : (w + u + 3) ^ 2 * s1 ^ 2 ≤ 27 * sigma2 * sp * s0 ^ 2 := by
    have h1 : (w + u + 3) ^ 2 ≤ ((16 * u ^ 2 + 24 * u + 7) / (8 * u)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hwu_sum 2
    have h2 : s1 ^ 2 ≤ ((8 * u ^ 3 + 24 * u ^ 2 + 14 * u + 21) / (8 * u)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hs1_pos) hs1_ub 2
    have hprod := mul_le_mul h1 h2 (sq_nonneg s1) (sq_nonneg _)
    have hdiv_eq : ((16 * u ^ 2 + 24 * u + 7) / (8 * u)) ^ 2 *
          ((8 * u ^ 3 + 24 * u ^ 2 + 14 * u + 21) / (8 * u)) ^ 2 =
        ((16 * u ^ 2 + 24 * u + 7) ^ 2 * (8 * u ^ 3 + 24 * u ^ 2 + 14 * u + 21) ^ 2) /
          (4096 * u ^ 4) := by
      field_simp [ne_of_gt hu_pos]; ring
    have hdiv_le := div_le_div_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤ 4096 * u ^ 4)
    have hrhs_eq : (4096 * 27 * (3465 / 10000 : ℝ) * u ^ 4 * (u ^ 2 + 3 * u + 7 / 10) *
          (u ^ 2 + 3 * u) ^ 2) / (4096 * u ^ 4) =
        27 * (3465 / 10000 : ℝ) * (u ^ 2 + 3 * u + 7 / 10) * s0 ^ 2 := by
      have hu4 : 4096 * u ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 (ne_of_gt hu_pos))
      calc (4096 * 27 * (3465 / 10000 : ℝ) * u ^ 4 * (u ^ 2 + 3 * u + 7 / 10) *
              (u ^ 2 + 3 * u) ^ 2) / (4096 * u ^ 4)
          = (27 * (3465 / 10000 : ℝ) * (u ^ 2 + 3 * u + 7 / 10) * s0 ^ 2 * (4096 * u ^ 4)) /
              (4096 * u ^ 4) := by rw [hs0_eq]; ring
        _ = _ := mul_div_cancel_right₀ _ hu4
    have hsp_mono : 27 * (3465 / 10000 : ℝ) * (u ^ 2 + 3 * u + 7 / 10) * s0 ^ 2 ≤
        27 * sigma2 * sp * s0 ^ 2 := by
      have hm1 : 27 * (3465 / 10000 : ℝ) * (u ^ 2 + 3 * u + 7 / 10) ≤ 27 * sigma2 * sp := by
        have ha : 27 * (3465 / 10000 : ℝ) ≤ 27 * sigma2 := by linarith
        exact mul_le_mul ha hsp_lb (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hm1 (sq_nonneg s0)
    calc (w + u + 3) ^ 2 * s1 ^ 2
        ≤ ((16 * u ^ 2 + 24 * u + 7) / (8 * u)) ^ 2 *
            ((8 * u ^ 3 + 24 * u ^ 2 + 14 * u + 21) / (8 * u)) ^ 2 := hprod
      _ = ((16 * u ^ 2 + 24 * u + 7) ^ 2 * (8 * u ^ 3 + 24 * u ^ 2 + 14 * u + 21) ^ 2) /
            (4096 * u ^ 4) := hdiv_eq
      _ ≤ (4096 * 27 * (3465 / 10000 : ℝ) * u ^ 4 * (u ^ 2 + 3 * u + 7 / 10) *
            (u ^ 2 + 3 * u) ^ 2) / (4096 * u ^ 4) := hdiv_le
      _ = 27 * (3465 / 10000 : ℝ) * (u ^ 2 + 3 * u + 7 / 10) * s0 ^ 2 := hrhs_eq
      _ ≤ 27 * sigma2 * sp * s0 ^ 2 := hsp_mono
  have hstep2 : 9 * ((s1 - s0) ^ 2 / s0 ^ 2) * (sigma2 ^ 2 * s1 ^ 2) ≤
      27 * (vI τ + ρ * sigma2) * (vI (τ + ρ) - (vI τ + ρ * sigma2)) ^ 2 := by
    rw [hs1_sub_s0, hv1_sub_vp]
    have hvp_eq : vI τ + ρ * sigma2 = sigma2 * sp := by dsimp only [vI, sp, s0]; ring
    rw [hvp_eq]
    have hfac_nn : 0 ≤ 9 * sigma2 ^ 2 * (w - u) ^ 2 / s0 ^ 2 := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hmain hfac_nn
    have hs0_ne : s0 ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs0_pos)
    have hlhs_s : 9 * sigma2 ^ 2 * (w - u) ^ 2 / s0 ^ 2 * ((w + u + 3) ^ 2 * s1 ^ 2) =
        9 * (((w - u) * (w + u + 3)) ^ 2 / s0 ^ 2) * (sigma2 ^ 2 * s1 ^ 2) := by
      field_simp [hs0_ne]
    have hrhs_s : 9 * sigma2 ^ 2 * (w - u) ^ 2 / s0 ^ 2 * (27 * sigma2 * sp * s0 ^ 2) =
        27 * (sigma2 * sp) * (3 * sigma2 * (w - u)) ^ 2 := by
      field_simp [hs0_ne]; ring
    rw [hlhs_s, hrhs_s] at hscaled
    exact hscaled
  exact le_trans hstep1 hstep2

/-- **Inhomogeneous Zero-Calculus Smooth Step Inequality:**
For ANY `τ ≥ 4`, `ρ ∈ [7/10, 7/4]`, and `Y > delta`,
`(∫ s, phiI τ (z - s) * phiVar (ρ * sigma2) s) ≤ phiI (τ + ρ) z`. -/
lemma inhomog_smooth_step_le {τ ρ : ℝ} (hτ4 : 4 ≤ τ) (hρlo : 7 / 10 ≤ ρ) (hρhi : ρ ≤ 7 / 4)
    (z : ℝ) (hYgt : bI (τ + ρ) - bI τ < z + bI (τ + ρ) + 1 / 2) :
    ∫ s : ℝ, phiI τ (z - s) * phiVar (ρ * sigma2) s ≤ phiI (τ + ρ) z := by
  have hτ : 0 < τ := by linarith
  have hρ : 0 < ρ := by linarith
  have hτ1 : 0 < τ + ρ := by linarith
  have hvs : 0 < ρ * sigma2 := mul_pos hρ sigma2_pos
  set u : ℝ := Real.sqrt τ
  set w : ℝ := Real.sqrt (τ + ρ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hτ
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hτ1
  have hu_sq : u ^ 2 = τ := Real.sq_sqrt (le_of_lt hτ)
  have hw_sq : w ^ 2 = τ + ρ := Real.sq_sqrt (le_of_lt hτ1)
  have hwu_pos : 0 < w - u := by nlinarith only [hu_sq, hw_sq, hρ, hu_pos, hw_pos]
  set s0 : ℝ := sI τ
  set s1 : ℝ := sI (τ + ρ)
  set sp : ℝ := s0 + ρ
  set v0 : ℝ := vI τ
  set vp : ℝ := v0 + ρ * sigma2
  set v1 : ℝ := vI (τ + ρ)
  set delta : ℝ := bI (τ + ρ) - bI τ
  set Y : ℝ := z + bI (τ + ρ) + 1 / 2
  have hs0_pos : 0 < s0 := sI_pos hτ
  have hs1_pos : 0 < s1 := sI_pos hτ1
  have hsp_pos : 0 < sp := by linarith
  have hv0_pos : 0 < v0 := vI_pos hτ
  have hvp_pos : 0 < vp := by linarith
  have hv1_pos : 0 < v1 := vI_pos hτ1
  have hv1_gt_vp : vp < v1 := by
    have hlt : s0 + ρ < s1 := by dsimp only [s0, s1, sI]; linarith
    have hs2 := sigma2_pos
    change sigma2 * s0 + ρ * sigma2 < sigma2 * s1
    nlinarith only [hlt, hs2]
  have hdelta_pos : 0 < delta := by
    dsimp only [delta, bI]
    have hlt : sI τ < sI (τ + ρ) := by unfold sI; linarith
    linarith [Real.log_lt_log hs0_pos hlt]
  have hY_pos : 0 < Y := by linarith
  have hYd_pos : 0 < Y - delta := by linarith
  -- Evaluate convolution exactly via gaussian_deriv_convVar
  have hlhs : ∫ s : ℝ, phiI τ (z - s) * phiVar (ρ * sigma2) s =
      600 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(9 / 2) / u) *
        ((v0 / vp) * Real.sqrt (v0 / vp) * (Y - delta) *
          Real.exp (-((Y - delta) ^ 2) / (2 * vp))) := by
    have hrew : (fun s : ℝ => phiI τ (z - s) * phiVar (ρ * sigma2) s) =
        fun s : ℝ =>
          (600 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(9 / 2) / u)) *
            (((Y - delta) - s) * Real.exp (-(((Y - delta) - s) ^ 2) / (2 * v0)) *
              phiVar (ρ * sigma2) s) := by
      ext s; unfold phiI
      have harg : z - s + bI τ + 1 / 2 = (Y - delta) - s := by dsimp only [Y, delta]; ring
      change 600 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(9 / 2) / u) *
          (z - s + bI τ + 1 / 2) * Real.exp (-((z - s + bI τ + 1 / 2) ^ 2) / (2 * v0)) *
          phiVar (ρ * sigma2) s = _
      rw [harg]; ring
    rw [hrew, MeasureTheory.integral_const_mul, gaussian_deriv_convVar hv0_pos hvs (Y - delta)]
  rw [hlhs]
  have hv_rat : v0 / vp = s0 / sp := by
    dsimp only [v0, vp, vI, sp, s0]
    field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
  have hcancel : (s0 * Real.sqrt s0)⁻¹ * ((v0 / vp) * Real.sqrt (v0 / vp)) =
      (sp * Real.sqrt sp)⁻¹ := by
    rw [hv_rat, Real.sqrt_div (le_of_lt hs0_pos)]
    field_simp [ne_of_gt hs0_pos, ne_of_gt (Real.sqrt_pos.mpr hs0_pos),
      ne_of_gt hsp_pos, ne_of_gt (Real.sqrt_pos.mpr hsp_pos)]
  have hphi_next : phiI (τ + ρ) z =
      600 * (s1 * Real.sqrt s1)⁻¹ * Real.exp (-(9 / 2) / w) * Y *
        Real.exp (-(Y ^ 2) / (2 * v1)) := rfl
  rw [hphi_next]
  -- Prefactor + amplitude log ≤ 0 (1-line nlinarith u*w ≤ τ + ρ + 3*u!)
  have hpref_log : (3 / 2 : ℝ) * Real.log (s1 / sp) - (9 / 2) * (1 / u - 1 / w) ≤ 0 := by
    have hlog_le : Real.log (s1 / sp) ≤ (s1 - sp) / sp := by
      have h := Real.log_le_sub_one_of_pos (div_pos hs1_pos hsp_pos)
      have heq : s1 / sp - 1 = (s1 - sp) / sp := by field_simp [ne_of_gt hsp_pos]
      linarith
    have hs1_sub : s1 - sp = 3 * (w - u) := by dsimp only [s1, sp, s0, sI, w, u]; ring
    have hinv_diff : 1 / u - 1 / w = (w - u) / (u * w) := by
      field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
    have hfactor : u * w ≤ sp := by
      have hsp_eq : sp = u ^ 2 + 3 * u + ρ := by
        dsimp only [sp, s0, sI]; change τ + 3 * u + ρ = u ^ 2 + 3 * u + ρ; rw [hu_sq]
      rw [hsp_eq]
      have hsq : (u * w) ^ 2 ≤ (u ^ 2 + 3 * u + ρ) ^ 2 := by
        have h1 : (u * w) ^ 2 = u ^ 2 * (u ^ 2 + ρ) := by rw [mul_pow, hw_sq, hu_sq]
        rw [h1]
        have hdiff : (u ^ 2 + 3 * u + ρ) ^ 2 - u ^ 2 * (u ^ 2 + ρ) =
            6 * u ^ 3 + 9 * u ^ 2 + u ^ 2 * ρ + 6 * u * ρ + ρ ^ 2 := by ring
        have hpos_d : 0 ≤ 6 * u ^ 3 + 9 * u ^ 2 + u ^ 2 * ρ + 6 * u * ρ + ρ ^ 2 := by positivity
        linarith
      nlinarith only [hsq, hu_pos, hw_pos, hρ]
    have hdiv_le : (w - u) / sp ≤ (w - u) / (u * w) :=
      div_le_div_of_nonneg_left (le_of_lt hwu_pos) (mul_pos hu_pos hw_pos) hfactor
    rw [hs1_sub] at hlog_le
    rw [hinv_diff]
    have hmul_alg : (3 / 2 : ℝ) * (3 * (w - u) / sp) = (9 / 2) * ((w - u) / sp) := by ring
    linarith [mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  -- Cubic completion for Y-dependent exponent
  have hY_log : Real.log ((Y - delta) / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1) ≤ 0 := by
    have hln : Real.log ((Y - delta) / Y) ≤ -(delta / Y) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hYd_pos hY_pos)
      have heq : (Y - delta) / Y - 1 = -(delta / Y) := by field_simp [ne_of_gt hY_pos]; ring
      linarith
    set p : ℝ := 1 / (2 * vp) - 1 / (2 * v1)
    set q : ℝ := delta / vp
    have hp_pos : 0 < p := by
      dsimp only [p]
      linarith [one_div_lt_one_div_of_lt
        (by positivity : 0 < 2 * vp) (by linarith : 2 * vp < 2 * v1)]
    have hq_nn : 0 ≤ q := div_nonneg (le_of_lt hdelta_pos) (le_of_lt hvp_pos)
    have hdisc_raw : 16 * delta ^ 2 * v1 ^ 2 ≤ 27 * vp * (v1 - vp) ^ 2 :=
      inhomog_disc_raw hτ4 hρlo hρhi
    have hdisc : 4 * q ^ 3 ≤ 27 * p ^ 2 * delta := by
      dsimp only [p, q]
      have hp_eq : 1 / (2 * vp) - 1 / (2 * v1) = (v1 - vp) / (2 * vp * v1) := by
        field_simp [ne_of_gt hvp_pos, ne_of_gt hv1_pos]
      rw [hp_eq]
      have hscale : 0 < delta / (4 * vp ^ 3 * v1 ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdisc_raw (le_of_lt hscale)
      have hl : delta / (4 * vp ^ 3 * v1 ^ 2) * (16 * delta ^ 2 * v1 ^ 2) =
          4 * (delta / vp) ^ 3 := by field_simp [ne_of_gt hvp_pos, ne_of_gt hv1_pos]; ring
      have hr : delta / (4 * vp ^ 3 * v1 ^ 2) * (27 * vp * (v1 - vp) ^ 2) =
          27 * ((v1 - vp) / (2 * vp * v1)) ^ 2 * delta := by
        field_simp [ne_of_gt hvp_pos, ne_of_gt hv1_pos]; ring
      linarith
    have hcub := cubic_nonneg_of_disc hp_pos hq_nn hdisc hY_pos
    have hquad_le : -(delta / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1) ≤ 0 := by
      have hexp : (-(delta / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1)) * Y =
          -(p * Y ^ 3 - q * Y ^ 2 + delta) - delta ^ 2 * Y / (2 * vp) := by
        dsimp only [p, q]
        field_simp [ne_of_gt hY_pos, ne_of_gt hvp_pos, ne_of_gt hv1_pos]; ring
      have hneg : (-(delta / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1)) * Y ≤ 0 := by
        have : 0 ≤ delta ^ 2 * Y / (2 * vp) := by positivity
        linarith
      exact nonpos_of_mul_nonpos_left hneg hY_pos
    linarith
  have htot_log : (3 / 2 : ℝ) * Real.log (s1 / sp) - (9 / 2) * (1 / u - 1 / w) +
      Real.log ((Y - delta) / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1) ≤ 0 := by linarith
  have hexp_le := Real.exp_le_one_iff.mpr htot_log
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
  have hrhs_pos : 0 < 600 * (s1 * Real.sqrt s1)⁻¹ * Real.exp (-(9 / 2) / w) * Y *
      Real.exp (-(Y ^ 2) / (2 * v1)) := by positivity
  have hrat_eq :
      (600 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(9 / 2) / u) *
        ((v0 / vp) * Real.sqrt (v0 / vp) * (Y - delta) *
          Real.exp (-((Y - delta) ^ 2) / (2 * vp)))) =
      (600 * (s1 * Real.sqrt s1)⁻¹ * Real.exp (-(9 / 2) / w) * Y *
        Real.exp (-(Y ^ 2) / (2 * v1))) *
      Real.exp ((3 / 2 : ℝ) * Real.log (s1 / sp) - (9 / 2) * (1 / u - 1 / w) +
        Real.log ((Y - delta) / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1)) := by
    have h1 : 600 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(9 / 2) / u) *
        ((v0 / vp) * Real.sqrt (v0 / vp) * (Y - delta) *
          Real.exp (-((Y - delta) ^ 2) / (2 * vp))) =
        600 * ((s0 * Real.sqrt s0)⁻¹ * ((v0 / vp) * Real.sqrt (v0 / vp))) *
          Real.exp (-(9 / 2) / u) * (Y - delta) *
          Real.exp (-((Y - delta) ^ 2) / (2 * vp)) := by ring
    rw [h1, hcancel]
    have hexp_split :
        Real.exp ((3 / 2 : ℝ) * Real.log (s1 / sp) - (9 / 2) * (1 / u - 1 / w) +
          Real.log ((Y - delta) / Y) - (Y - delta) ^ 2 / (2 * vp) + Y ^ 2 / (2 * v1)) =
        Real.exp ((3 / 2 : ℝ) * Real.log (s1 / sp)) *
          Real.exp (-(9 / 2) * (1 / u - 1 / w)) *
          Real.exp (Real.log ((Y - delta) / Y)) *
          Real.exp (-((Y - delta) ^ 2) / (2 * vp)) *
          Real.exp (Y ^ 2 / (2 * v1)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp_split, hexp_32, Real.exp_log (div_pos hYd_pos hY_pos)]
    have he_amp : Real.exp (-(9 / 2) / w) * Real.exp (-(9 / 2) * (1 / u - 1 / w)) =
        Real.exp (-(9 / 2) / u) := by rw [← Real.exp_add]; congr 1; ring
    have he_y : Real.exp (-(Y ^ 2) / (2 * v1)) * Real.exp (Y ^ 2 / (2 * v1)) = 1 := by
      rw [← Real.exp_add, show -(Y ^ 2) / (2 * v1) + Y ^ 2 / (2 * v1) = 0 by ring, Real.exp_zero]
    have hs1_ne : s1 * Real.sqrt s1 ≠ 0 := ne_of_gt (mul_pos hs1_pos (Real.sqrt_pos.mpr hs1_pos))
    have hsp_cancel : (s1 * Real.sqrt s1)⁻¹ * ((s1 * Real.sqrt s1) / (sp * Real.sqrt sp)) =
        (sp * Real.sqrt sp)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hs1_ne, one_mul]
    have hY_cancel : Y * ((Y - delta) / Y) = Y - delta := mul_div_cancel₀ _ (ne_of_gt hY_pos)
    calc 600 * (sp * Real.sqrt sp)⁻¹ * Real.exp (-(9 / 2) / u) * (Y - delta) *
            Real.exp (-((Y - delta) ^ 2) / (2 * vp))
        = 600 * ((s1 * Real.sqrt s1)⁻¹ * ((s1 * Real.sqrt s1) / (sp * Real.sqrt sp))) *
            (Real.exp (-(9 / 2) / w) * Real.exp (-(9 / 2) * (1 / u - 1 / w))) *
            (Y * ((Y - delta) / Y)) * Real.exp (-((Y - delta) ^ 2) / (2 * vp)) *
            (Real.exp (-(Y ^ 2) / (2 * v1)) * Real.exp (Y ^ 2 / (2 * v1))) := by
          rw [hsp_cancel, he_amp, hY_cancel, he_y, mul_one]
      _ = _ := by ring
  rw [hrat_eq]
  exact mul_le_of_le_one_right (le_of_lt hrhs_pos) hexp_le

/-! ## Section 4: Universal Mertens Boundary Deficit & Theorem 20 -/

/-- Base scaled profile `phiIBase(x) = 600 * exp(-9/4) * x * exp(-x^2 / (20 * sigma2))`. -/
def phiIBase (x : ℝ) : ℝ :=
  600 * Real.exp (-(9 / 4)) * x * Real.exp (-(x ^ 2) / (20 * sigma2))

/-- Mertens-inflated cap function `capMertens(x) = exp(2 * (x - 1/2) + 1/2)`. -/
def capMertens (x : ℝ) : ℝ := Real.exp (2 * (x - 1 / 2) + 1 / 2)

/-- Concave log-ratio `hMertens(x) = log(phiIBase x) - log(capMertens x)`. -/
def hMertens (x : ℝ) : ℝ :=
  Real.log 600 - 9 / 4 + Real.log x - x ^ 2 / (20 * sigma2) - (2 * (x - 1 / 2) + 1 / 2)

lemma hMertens_concave : ConcaveOn ℝ (Ioi 0) hMertens := by
  have hs2 := sigma2_pos
  have hlog : ConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hsq : ConcaveOn ℝ (Ioi 0) (fun x : ℝ => -(x ^ 2) / (20 * sigma2)) := by
    have hcx : ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ 2) :=
      (convexOn_pow 2).subset (fun x hx => Set.mem_Ici.mpr (le_of_lt hx)) (convex_Ioi 0)
    have hc := (hcx.smul (by positivity : (0 : ℝ) ≤ (20 * sigma2)⁻¹)).neg
    refine hc.congr ?_
    intro x _; simp [div_eq_mul_inv]; ring
  have haff : ConcaveOn ℝ (Ioi 0)
      (fun x : ℝ => Real.log 600 - 9 / 4 - (2 * (x - 1 / 2) + 1 / 2)) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have hlin : a * (Real.log 600 - 9 / 4 - (2 * (x - 1 / 2) + 1 / 2)) +
        b * (Real.log 600 - 9 / 4 - (2 * (y - 1 / 2) + 1 / 2)) =
        (a + b) * (Real.log 600 - 7 / 4) - 2 * (a * x + b * y) := by ring
    rw [hlin, hab]; linarith
  have hsum := (haff.add hlog).add hsq
  refine hsum.congr ?_
  intro x _; simp only [Pi.add_apply]; unfold hMertens; ring

lemma hMertens_ge_of_endpoints {a b c x : ℝ} (ha : 0 < a) (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) (hca : c ≤ hMertens a) (hcb : c ≤ hMertens b) :
    c ≤ hMertens x := by
  set lam : ℝ := (b - x) / (b - a)
  set mu : ℝ := (x - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hlam : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hba)
  have hmu : 0 ≤ mu := div_nonneg (by linarith) (le_of_lt hba)
  have hsum : lam + mu = 1 := by dsimp only [lam, mu]; field_simp [ne_of_gt hba]; ring
  have hcomb : lam * a + mu * b = x := by dsimp only [lam, mu]; field_simp [ne_of_gt hba]; ring
  have hconc := hMertens_concave.2 ha (by linarith : (0 : ℝ) < b) hlam hmu hsum
  simp only [smul_eq_mul] at hconc
  rw [hcomb] at hconc
  have h1 := mul_le_mul_of_nonneg_left hca hlam
  have h2 := mul_le_mul_of_nonneg_left hcb hmu
  have h3 : lam * c + mu * c = c := by rw [← add_mul, hsum, one_mul]
  linarith

lemma hMertens_at_apos : 0 ≤ hMertens (1 / 20) := by
  unfold hMertens
  have hlog_eq : Real.log 600 + Real.log (1 / 20) = Real.log 30 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hrhs : 9 / 4 + (1 / 20 : ℝ) ^ 2 / (20 * sigma2) + (2 * (1 / 20 - 1 / 2) + 1 / 2) ≤ 2 := by
    have hs := sigma2_gt
    have hdiv : (1 / 20 : ℝ) ^ 2 / (20 * sigma2) < 1 / 2000 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have h30 : (2 : ℝ) < Real.log 30 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 30)]
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have hp := pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num : 2 ≠ 0)
    have hnum : (27182818286 / 10000000000 : ℝ) ^ 2 < 30 := by norm_num
    linarith
  linarith

lemma hMertens_at_xc : 0 ≤ hMertens (23 / 10) := by
  unfold hMertens
  have hlog_eq : Real.log 600 + Real.log (23 / 10) = Real.log 1380 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hrhs : 9 / 4 + (23 / 10 : ℝ) ^ 2 / (20 * sigma2) +
      (2 * (23 / 10 - 1 / 2) + 1 / 2) ≤ 712 / 100 := by
    have hs := sigma2_gt
    have hdiv : (23 / 10 : ℝ) ^ 2 / (20 * sigma2) < 77 / 100 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have h1380 : (712 / 100 : ℝ) < Real.log 1380 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 1380)]
    exact exp_712_lt
  linarith

lemma hMertens_at_7_5 : Real.log (5 / 2) ≤ hMertens (7 / 5) := by
  unfold hMertens
  have hlog_eq : Real.log 600 + Real.log (7 / 5) - Real.log (5 / 2) = Real.log 336 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hrhs : 9 / 4 + (7 / 5 : ℝ) ^ 2 / (20 * sigma2) +
      (2 * (7 / 5 - 1 / 2) + 1 / 2) ≤ 5 := by
    have hs := sigma2_gt
    have hdiv : (7 / 5 : ℝ) ^ 2 / (20 * sigma2) < 3 / 10 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have h336 : (5 : ℝ) < Real.log 336 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 336)]
    linarith [exp_5_lt]
  linarith

lemma hMertens_at_19_10 : Real.log (5 / 2) ≤ hMertens (19 / 10) := by
  unfold hMertens
  have hlog_eq : Real.log 600 + Real.log (19 / 10) - Real.log (5 / 2) = Real.log 456 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hrhs : 9 / 4 + (19 / 10 : ℝ) ^ 2 / (20 * sigma2) +
      (2 * (19 / 10 - 1 / 2) + 1 / 2) ≤ 608 / 100 := by
    have hs := sigma2_gt
    have hdiv : (19 / 10 : ℝ) ^ 2 / (20 * sigma2) < 53 / 100 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have h456 : (608 / 100 : ℝ) < Real.log 456 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 456)]
    exact exp_608_lt
  linarith

lemma phiIBase_ge_capMertens {x : ℝ} (hlo : 1 / 20 ≤ x) (hhi : x ≤ 23 / 10) :
    capMertens x ≤ phiIBase x := by
  have hx : 0 < x := by linarith
  have hh := hMertens_ge_of_endpoints (by norm_num) (by norm_num) hlo hhi
    hMertens_at_apos hMertens_at_xc
  have hlog_p : Real.log (phiIBase x) =
      Real.log 600 - 9 / 4 + Real.log x - x ^ 2 / (20 * sigma2) := by
    unfold phiIBase
    have hp1 : (600 : ℝ) * Real.exp (-(9 / 4)) * x ≠ 0 := by positivity
    rw [Real.log_mul hp1 (ne_of_gt (Real.exp_pos _)),
        Real.log_mul (by positivity) (ne_of_gt hx),
        Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp, Real.log_exp]; ring
  have hlog_c : Real.log (capMertens x) = 2 * (x - 1 / 2) + 1 / 2 := Real.log_exp _
  have hle : Real.log (capMertens x) ≤ Real.log (phiIBase x) := by unfold hMertens at hh; linarith
  exact (Real.log_le_log_iff (Real.exp_pos _) (by unfold phiIBase; positivity)).mp hle

lemma phiIBase_sub_capMertens_ge {x : ℝ} (hlo : 7 / 5 ≤ x) (hhi : x ≤ 19 / 10) :
    (3 / 2 : ℝ) * Real.exp (23 / 10) ≤ phiIBase x - capMertens x := by
  have hx : 0 < x := by linarith
  have hh := hMertens_ge_of_endpoints (by norm_num) (by norm_num) hlo hhi
    hMertens_at_7_5 hMertens_at_19_10
  have hlog_p : Real.log (phiIBase x) =
      Real.log 600 - 9 / 4 + Real.log x - x ^ 2 / (20 * sigma2) := by
    unfold phiIBase
    have hp1 : (600 : ℝ) * Real.exp (-(9 / 4)) * x ≠ 0 := by positivity
    rw [Real.log_mul hp1 (ne_of_gt (Real.exp_pos _)),
        Real.log_mul (by positivity) (ne_of_gt hx),
        Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp, Real.log_exp]; ring
  have hlog_c : Real.log ((5 / 2 : ℝ) * capMertens x) =
      Real.log (5 / 2) + (2 * (x - 1 / 2) + 1 / 2) := by
    unfold capMertens
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  have hle : Real.log ((5 / 2 : ℝ) * capMertens x) ≤ Real.log (phiIBase x) := by
    unfold hMertens at hh; linarith
  have h52 : (5 / 2 : ℝ) * capMertens x ≤ phiIBase x :=
    (Real.log_le_log_iff (by unfold capMertens; positivity)
      (by unfold phiIBase; positivity)).mp hle
  have hcap_lb : Real.exp (23 / 10) ≤ capMertens x := by
    unfold capMertens; exact Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Step size bound `bI(τ + ρ) - bI(τ) ≤ 1/4` for ALL `τ ≥ 4` and `0 < ρ ≤ 7/4`. -/
lemma deltaI_le_quarter {τ ρ : ℝ} (hτ4 : 4 ≤ τ) (hρ : 0 < ρ) (hρhi : ρ ≤ 7 / 4) :
    bI (τ + ρ) - bI τ ≤ 1 / 4 := by
  have hs0 : 10 ≤ sI τ := by rw [← sI_four]; exact sI_mono hτ4
  have hs0_pos : 0 < sI τ := by linarith
  have hs1_pos : 0 < sI (τ + ρ) := sI_pos (by linarith)
  have hlog : Real.log (sI (τ + ρ) / sI τ) ≤ (sI (τ + ρ) - sI τ) / sI τ := by
    have h := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
    have heq : sI (τ + ρ) / sI τ - 1 = (sI (τ + ρ) - sI τ) / sI τ := by
      field_simp [ne_of_gt hs0_pos]
    linarith
  have hdiff : sI (τ + ρ) - sI τ ≤ 49 / 16 := by
    unfold sI
    have hu2 : 2 ≤ Real.sqrt τ := by
      calc (2 : ℝ) = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ4
    have hw_sub : Real.sqrt (τ + ρ) - Real.sqrt τ ≤ 7 / 16 := by
      have hsq : (Real.sqrt (τ + ρ) - Real.sqrt τ) * (Real.sqrt (τ + ρ) + Real.sqrt τ) = ρ := by
        have h1 : (Real.sqrt (τ + ρ)) ^ 2 = τ + ρ := Real.sq_sqrt (by linarith)
        have h2 : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt (by linarith)
        nlinarith
      have hsum : 4 ≤ Real.sqrt (τ + ρ) + Real.sqrt τ := by
        have : Real.sqrt τ ≤ Real.sqrt (τ + ρ) := Real.sqrt_le_sqrt (by linarith)
        linarith
      nlinarith
    linarith
  have hfrac : (sI (τ + ρ) - sI τ) / sI τ ≤ (49 / 16) / 10 := by
    calc (sI (τ + ρ) - sI τ) / sI τ ≤ (49 / 16) / sI τ :=
          div_le_div_of_nonneg_right hdiff (le_of_lt hs0_pos)
      _ ≤ (49 / 16) / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs0
  unfold bI
  rw [← mul_sub, ← Real.log_div (ne_of_gt hs1_pos) (ne_of_gt hs0_pos)]
  linarith

/-- Uniform `τ`-independent, `Delta`-independent lower bound function `DMertens(x)`. -/
def DMertens (x : ℝ) : ℝ :=
  if x ≤ 0 then -(capMertens x + 600 * (-x))
  else if x < 1 / 20 then -capMertens x
  else if x ≤ 23 / 10 then phiIBase x - capMertens x
  else 0

lemma DMertens_nonpos_left {x : ℝ} (hx : x < 1 / 20) : DMertens x ≤ 0 := by
  unfold DMertens
  split_ifs with h1
  · have : 0 < capMertens x := Real.exp_pos _; linarith
  · have : 0 < capMertens x := Real.exp_pos _; linarith

lemma DMertens_nonneg_right {x : ℝ} (hx : 1 / 20 ≤ x) : 0 ≤ DMertens x := by
  unfold DMertens
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · linarith [phiIBase_ge_capMertens hx h3]
  · exact le_rfl

lemma integrable_DMertens_gauss {vs : ℝ} (hvs : 0 < vs) (Y0 : ℝ) :
    Integrable (fun x : ℝ => DMertens x * Real.exp (-((Y0 - x) ^ 2) / (2 * vs))) volume := by
  have hb : 0 < (2 * vs)⁻¹ := inv_pos.mpr (mul_pos two_pos hvs)
  have hgauss : Integrable (fun x : ℝ => Real.exp (-((Y0 - x) ^ 2) / (2 * vs))) volume := by
    have h := (integrable_exp_neg_mul_sq hb).comp_sub_right Y0
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only [Function.comp_apply]; congr 1; ring
  have hmulg : Integrable
      (fun x : ℝ => |x| * Real.exp (-((Y0 - x) ^ 2) / (2 * vs))) volume := by
    have h1 := ((integrable_mul_exp_neg_mul_sq hb).norm.comp_sub_right Y0)
    have h2 := hgauss.const_mul |Y0|
    refine (h1.add h2).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_of_lt (Real.exp_pos _)))]
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    have htri : |x| ≤ |x - Y0| + |Y0| := by
      have := abs_add_le (x - Y0) Y0; simpa using this
    have heq : Real.exp (-(2 * vs)⁻¹ * (x - Y0) ^ 2) =
        Real.exp (-((Y0 - x) ^ 2) / (2 * vs)) := by congr 1; ring
    rw [heq]
    nlinarith [Real.exp_pos (-((Y0 - x) ^ 2) / (2 * vs))]
  have hbound : Integrable (fun x : ℝ =>
      (Real.exp (2 * (23 / 10 - 1 / 2) + 1 / 2) + 600 * (23 / 10) + 600 * |x|) *
        Real.exp (-((Y0 - x) ^ 2) / (2 * vs))) volume := by
    have h1 := hgauss.const_mul (Real.exp (2 * (23 / 10 - 1 / 2) + 1 / 2) + 600 * (23 / 10))
    have h2 := hmulg.const_mul 600
    refine (h1.add h2).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]; ring
  refine hbound.mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold DMertens capMertens phiIBase
    refine Measurable.aestronglyMeasurable ?_
    refine (Measurable.ite measurableSet_Iic (Continuous.measurable (by fun_prop))
      (Measurable.ite measurableSet_Iio (Continuous.measurable (by fun_prop))
        (Measurable.ite measurableSet_Iic (Continuous.measurable (by fun_prop))
          measurable_const))).mul (Continuous.measurable (by fun_prop))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
    unfold DMertens
    split_ifs with h1 h2 h3
    · rw [abs_neg, abs_of_nonneg
        (by unfold capMertens; have := Real.exp_pos (2 * (x - 1 / 2) + 1 / 2); linarith)]
      have hc : capMertens x ≤ Real.exp (2 * (23 / 10 - 1 / 2) + 1 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hx : -x ≤ |x| := by linarith [neg_le_abs x]
      linarith
    · unfold capMertens
      rw [abs_neg, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      have hc : Real.exp (2 * (x - 1 / 2) + 1 / 2) ≤ Real.exp (2 * (23 / 10 - 1 / 2) + 1 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have : 0 ≤ |x| := abs_nonneg x
      linarith
    · rw [abs_of_nonneg (by linarith [phiIBase_ge_capMertens (by linarith) h3])]
      have hp : phiIBase x ≤ 600 * (23 / 10) := by
        unfold phiIBase
        have he1 : Real.exp (-(9 / 4 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have he2 : Real.exp (-(x ^ 2) / (20 * sigma2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
            (by linarith [sigma2_pos]))
        have hpx : 0 < x := by linarith
        have hb1 := mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 600)
        have hb2 := mul_le_mul_of_nonneg_left he2
          (by positivity : 0 ≤ 600 * Real.exp (-(9 / 4)) * x)
        nlinarith
      have hc0 : 0 < capMertens x := Real.exp_pos _
      have : 0 ≤ |x| := abs_nonneg x
      have : 0 < Real.exp (2 * (23 / 10 - 1 / 2) + 1 / 2) := Real.exp_pos _
      linarith
    · rw [abs_zero]; positivity

/-- **Universal Variable-Step Boundary Integral Inequality:**
For EVERY step variance `0 < vs ≤ (7/4) * sigma2`, at `Y0 = 41/20` (`2.05`),
`0 ≤ ∫ x, DMertens x * exp(-(41/20 - x)^2 / (2*vs)) dx`.
Uses the factored Gaussian ratio `exp((2^2 - 0.65^2)/(2*vs))` and `u ≤ (1/(α*e))*exp(α*u)`
with `α = λ/2`, proving positivity simultaneously for ALL `ρ ∈ (0, 7/4]`. -/
lemma DMertens_gaussian_integral_nonneg {vs : ℝ} (hvs : 0 < vs) (hvs_hi : vs ≤ (7 / 4) * sigma2) :
    0 ≤ ∫ x : ℝ, DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs)) := by
  have hint := integrable_DMertens_gauss hvs (41 / 20)
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Iic (a := (1 / 20 : ℝ))) hint
  rw [Set.compl_Iic] at hsplit
  rw [← hsplit]
  set lam : ℝ := 2 / vs
  have hvs_ub : vs < 6066 / 10000 := by linarith [sigma2_lt]
  have hlam_gt : (329 / 100 : ℝ) < lam := by
    dsimp only [lam]; rw [lt_div_iff₀ hvs]; linarith
  have hlam_pos : 0 < lam := by linarith
  -- Part 1: Lower bound on Ioi (1/20) by single rectangle Ioc (7/5) (19/10)
  have hpos_lb : (3 / 4 : ℝ) * Real.exp (23 / 10) *
        Real.exp (-((13 / 20 : ℝ) ^ 2) / (2 * vs)) ≤
      ∫ x in Ioi (1 / 20 : ℝ), DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs)) := by
    have hsub : Ioc (7 / 5 : ℝ) (19 / 10) ⊆ Ioi (1 / 20 : ℝ) := fun x hx => by
      simp only [Set.mem_Ioc, Set.mem_Ioi] at hx ⊢; linarith
    have hrect_le : ∫ x in Ioc (7 / 5 : ℝ) (19 / 10),
        DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs)) ≤
      ∫ x in Ioi (1 / 20 : ℝ), DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs)) :=
      setIntegral_mono_set hint.integrableOn
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx =>
          mul_nonneg (DMertens_nonneg_right (le_of_lt hx)) (le_of_lt (Real.exp_pos _))))
        (Eventually.of_forall hsub)
    have hpt : ∀ x ∈ Ioc (7 / 5 : ℝ) (19 / 10),
        (3 / 2 : ℝ) * Real.exp (23 / 10) * Real.exp (-((13 / 20 : ℝ) ^ 2) / (2 * vs)) ≤
          DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs)) := by
      intro x hx
      have hx1 : 7 / 5 ≤ x := le_of_lt hx.1
      have hx2 : x ≤ 19 / 10 := hx.2
      have hd_eq : DMertens x = phiIBase x - capMertens x := by
        unfold DMertens; split_ifs <;> linarith
      rw [hd_eq]
      have h1 := phiIBase_sub_capMertens_ge hx1 hx2
      have h2 : Real.exp (-((13 / 20 : ℝ) ^ 2) / (2 * vs)) ≤
          Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs)) := by
        apply Real.exp_le_exp.mpr
        have hdist : (41 / 20 - x) ^ 2 ≤ (13 / 20 : ℝ) ^ 2 := by
          have : -(13 / 20 : ℝ) ≤ 41 / 20 - x := by linarith
          have : 41 / 20 - x ≤ 13 / 20 := by linarith
          nlinarith
        have hdiv := div_le_div_of_nonneg_right hdist (by linarith : (0 : ℝ) ≤ 2 * vs)
        rw [neg_div, neg_div]; linarith
      exact mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _))
        (by linarith [Real.exp_pos (23 / 10 : ℝ)])
    have hconst_int : ∫ _x in Ioc (7 / 5 : ℝ) (19 / 10),
        (3 / 2 : ℝ) * Real.exp (23 / 10) * Real.exp (-((13 / 20 : ℝ) ^ 2) / (2 * vs)) =
        (3 / 4 : ℝ) * Real.exp (23 / 10) * Real.exp (-((13 / 20 : ℝ) ^ 2) / (2 * vs)) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 19 / 10 - 7 / 5)]
      ring
    have hmono := setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Ioc hpt
    linarith
  -- Part 2: Upper bound on -(∫_{Iic (1/20)} DMertens * Gaussian) via u ≤ (2/(lam*e))*exp((lam/2)*u)
  have hneg_ub : -(∫ x in Iic (1 / 20 : ℝ),
        DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs))) ≤
      Real.exp (-(2 / vs)) * (1 / (2 + lam) + 2400 / (Real.exp 1 * lam ^ 2)) := by
    rw [← MeasureTheory.integral_neg]
    have hexp_dom : ∀ x ≤ (1 / 20 : ℝ),
        Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs)) ≤
          Real.exp (-(2 / vs)) * Real.exp (lam * (x - 1 / 20)) := by
      intro x hx
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 4 + 4 * (1 / 20 - x) ≤ (41 / 20 - x) ^ 2 := by
        have : 41 / 20 - x = 2 + (1 / 20 - x) := by ring
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ 2 * vs)
      have halg : (4 + 4 * (1 / 20 - x)) / (2 * vs) = 2 / vs + lam * (1 / 20 - x) := by
        dsimp only [lam]; field_simp [ne_of_gt hvs]; ring
      rw [neg_div]; linarith
    have hpt_neg : ∀ x ∈ Iic (1 / 20 : ℝ),
        -(DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs))) ≤
          Real.exp (-(2 / vs)) *
            (Real.exp (-(1 / 2) - lam * (1 / 20)) * Real.exp ((2 + lam) * x) +
              (1200 / (lam * Real.exp 1)) * Real.exp (-(lam * (1 / 20))) *
                Real.exp ((lam / 2) * x)) := by
      intro x hx
      have hx_le : x ≤ 1 / 20 := hx
      have hd_le : -DMertens x ≤
          capMertens x + (1200 / (lam * Real.exp 1)) * Real.exp (-(lam / 2) * x) := by
        unfold DMertens
        split_ifs with h1 h2 h3
        · -- Elementary bound -x ≤ (2 / (lam * e)) * exp((lam/2) * (-x)) from 1 + y ≤ exp y!
          have hu_le : -x ≤ (2 / (lam * Real.exp 1)) * Real.exp (-(lam / 2) * x) := by
            have hy := Real.add_one_le_exp (-(lam / 2) * x - 1)
            have h1' : (lam / 2) * (-x) ≤ Real.exp (-(lam / 2) * x - 1) := by linarith
            rw [Real.exp_sub] at h1'
            have h2' : (lam / 2) * (-x) ≤ Real.exp (-(lam / 2) * x) / Real.exp 1 := h1'
            have hpos_l : 0 < lam / 2 := by positivity
            have hdiv := (le_div_iff₀' hpos_l).mpr h2'
            calc -x ≤ (Real.exp (-(lam / 2) * x) / Real.exp 1) / (lam / 2) := hdiv
              _ = (2 / (lam * Real.exp 1)) * Real.exp (-(lam / 2) * x) := by
                  field_simp [ne_of_gt hlam_pos, ne_of_gt (Real.exp_pos 1)]
          have h600 : 600 * (-x) ≤ (1200 / (lam * Real.exp 1)) * Real.exp (-(lam / 2) * x) := by
            have hm := mul_le_mul_of_nonneg_left hu_le (by norm_num : (0 : ℝ) ≤ 600)
            have halg' : 600 * ((2 / (lam * Real.exp 1)) * Real.exp (-(lam / 2) * x)) =
                (1200 / (lam * Real.exp 1)) * Real.exp (-(lam / 2) * x) := by ring
            linarith
          linarith
        · have : 0 ≤ (1200 / (lam * Real.exp 1)) * Real.exp (-(lam / 2) * x) := by positivity
          linarith
        · have hge := phiIBase_ge_capMertens (by linarith) h3
          have : 0 < capMertens x := Real.exp_pos _
          have : 0 ≤ (1200 / (lam * Real.exp 1)) * Real.exp (-(lam / 2) * x) := by positivity
          linarith
        · linarith
      have h1 : -(DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs))) =
          (-DMertens x) * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs)) := by ring
      rw [h1]
      have h2 := mul_le_mul hd_le (hexp_dom x hx_le) (le_of_lt (Real.exp_pos _))
        (by unfold capMertens; positivity)
      have halg : (capMertens x + (1200 / (lam * Real.exp 1)) * Real.exp (-(lam / 2) * x)) *
            (Real.exp (-(2 / vs)) * Real.exp (lam * (x - 1 / 20))) =
          Real.exp (-(2 / vs)) *
            (Real.exp (-(1 / 2) - lam * (1 / 20)) * Real.exp ((2 + lam) * x) +
              (1200 / (lam * Real.exp 1)) * Real.exp (-(lam * (1 / 20))) *
                Real.exp ((lam / 2) * x)) := by
        unfold capMertens
        have e1 : Real.exp (2 * (x - 1 / 2) + 1 / 2) * Real.exp (lam * (x - 1 / 20)) =
            Real.exp (-(1 / 2) - lam * (1 / 20)) * Real.exp ((2 + lam) * x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (-(lam / 2) * x) * Real.exp (lam * (x - 1 / 20)) =
            Real.exp (-(lam * (1 / 20))) * Real.exp ((lam / 2) * x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc (Real.exp (2 * (x - 1 / 2) + 1 / 2) +
                (1200 / (lam * Real.exp 1)) * Real.exp (-(lam / 2) * x)) *
              (Real.exp (-(2 / vs)) * Real.exp (lam * (x - 1 / 20)))
            = Real.exp (-(2 / vs)) *
                (Real.exp (2 * (x - 1 / 2) + 1 / 2) * Real.exp (lam * (x - 1 / 20)) +
                  (1200 / (lam * Real.exp 1)) *
                    (Real.exp (-(lam / 2) * x) * Real.exp (lam * (x - 1 / 20)))) := by ring
          _ = _ := by rw [e1, e2]; ring
      linarith
    have hint_dom : IntegrableOn (fun x : ℝ =>
        Real.exp (-(2 / vs)) *
          (Real.exp (-(1 / 2) - lam * (1 / 20)) * Real.exp ((2 + lam) * x) +
            (1200 / (lam * Real.exp 1)) * Real.exp (-(lam * (1 / 20))) *
              Real.exp ((lam / 2) * x))) (Iic (1 / 20)) volume := by
      refine Integrable.const_mul ?_ _
      exact ((integrableOn_exp_mul_Iic (by linarith : (0 : ℝ) < 2 + lam) (1 / 20)).const_mul _).add
        ((integrableOn_exp_mul_Iic (by positivity : (0 : ℝ) < lam / 2) (1 / 20)).const_mul _)
    have hmono := setIntegral_mono_on hint.neg.integrableOn hint_dom measurableSet_Iic hpt_neg
    simp only [Pi.neg_apply] at hmono
    have heval : ∫ x in Iic (1 / 20 : ℝ),
        Real.exp (-(2 / vs)) *
          (Real.exp (-(1 / 2) - lam * (1 / 20)) * Real.exp ((2 + lam) * x) +
            (1200 / (lam * Real.exp 1)) * Real.exp (-(lam * (1 / 20))) *
              Real.exp ((lam / 2) * x)) =
        Real.exp (-(2 / vs)) *
          (Real.exp (-(1 / 2) - lam * (1 / 20)) * (Real.exp ((2 + lam) * (1 / 20)) / (2 + lam)) +
            (1200 / (lam * Real.exp 1)) * Real.exp (-(lam * (1 / 20))) *
              (Real.exp ((lam / 2) * (1 / 20)) / (lam / 2))) := by
      rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add
            ((integrableOn_exp_mul_Iic (by linarith : (0 : ℝ) < 2 + lam) (1 / 20)).const_mul _)
            ((integrableOn_exp_mul_Iic (by positivity : (0 : ℝ) < lam / 2) (1 / 20)).const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          integral_exp_mul_Iic (by linarith : (0 : ℝ) < 2 + lam) (1 / 20),
          integral_exp_mul_Iic (by positivity : (0 : ℝ) < lam / 2) (1 / 20)]
    have he1_le : Real.exp (-(1 / 2) - lam * (1 / 20)) * Real.exp ((2 + lam) * (1 / 20)) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have he2_le : Real.exp (-(lam * (1 / 20))) * Real.exp ((lam / 2) * (1 / 20)) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hfinal : Real.exp (-(2 / vs)) *
        (Real.exp (-(1 / 2) - lam * (1 / 20)) * (Real.exp ((2 + lam) * (1 / 20)) / (2 + lam)) +
          (1200 / (lam * Real.exp 1)) * Real.exp (-(lam * (1 / 20))) *
            (Real.exp ((lam / 2) * (1 / 20)) / (lam / 2))) ≤
      Real.exp (-(2 / vs)) * (1 / (2 + lam) + 2400 / (Real.exp 1 * lam ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
      have h1 : Real.exp (-(1 / 2) - lam * (1 / 20)) *
          (Real.exp ((2 + lam) * (1 / 20)) / (2 + lam)) ≤ 1 / (2 + lam) := by
        rw [show Real.exp (-(1 / 2) - lam * (1 / 20)) *
              (Real.exp ((2 + lam) * (1 / 20)) / (2 + lam)) =
            (Real.exp (-(1 / 2) - lam * (1 / 20)) * Real.exp ((2 + lam) * (1 / 20))) / (2 + lam)
          by ring]
        exact div_le_div_of_nonneg_right he1_le (by linarith)
      have h2 : (1200 / (lam * Real.exp 1)) * Real.exp (-(lam * (1 / 20))) *
          (Real.exp ((lam / 2) * (1 / 20)) / (lam / 2)) ≤
          2400 / (Real.exp 1 * lam ^ 2) := by
        have hrew : (1200 / (lam * Real.exp 1)) * Real.exp (-(lam * (1 / 20))) *
            (Real.exp ((lam / 2) * (1 / 20)) / (lam / 2)) =
            (2400 / (Real.exp 1 * lam ^ 2)) *
              (Real.exp (-(lam * (1 / 20))) * Real.exp ((lam / 2) * (1 / 20))) := by
          field_simp [ne_of_gt hlam_pos, ne_of_gt (Real.exp_pos 1)]; ring
        rw [hrew]
        exact mul_le_of_le_one_right (by positivity) he2_le
      linarith
    linarith
  -- Compare positive vs negative after factoring out exp(-(2/vs))!
  have hcomp : Real.exp (-(2 / vs)) * (1 / (2 + lam) + 2400 / (Real.exp 1 * lam ^ 2)) ≤
      (3 / 4 : ℝ) * Real.exp (23 / 10) * Real.exp (-((13 / 20 : ℝ) ^ 2) / (2 * vs)) := by
    have hfactor_pos : (3 / 4 : ℝ) * Real.exp (23 / 10) *
        Real.exp (-((13 / 20 : ℝ) ^ 2) / (2 * vs)) =
        Real.exp (-(2 / vs)) *
          ((3 / 4 : ℝ) * Real.exp (23 / 10 + (7155 / 4000) / vs)) := by
      rw [mul_assoc (3 / 4 : ℝ), ← Real.exp_add,
          show Real.exp (-(2 / vs)) * ((3 / 4 : ℝ) * Real.exp (23 / 10 + (7155 / 4000) / vs)) =
            (3 / 4 : ℝ) * (Real.exp (-(2 / vs)) * Real.exp (23 / 10 + (7155 / 4000) / vs)) by ring,
          ← Real.exp_add]
      congr 2; field_simp [ne_of_gt hvs]; ring
    rw [hfactor_pos]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    have h1 : 1 / (2 + lam) ≤ 1 / (529 / 100) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 2400 / (Real.exp 1 * lam ^ 2) ≤
        2400 / ((27182818283 / 10000000000 : ℝ) * (329 / 100) ^ 2) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
      have hl2 : (329 / 100 : ℝ) ^ 2 < lam ^ 2 :=
        pow_lt_pow_left₀ hlam_gt (by norm_num) (by norm_num)
      exact le_of_lt (mul_lt_mul' (le_of_lt exp_1_gt) hl2 (by norm_num) (Real.exp_pos 1))
    have hlhs_num : 1 / (529 / 100 : ℝ) +
        2400 / ((27182818283 / 10000000000 : ℝ) * (329 / 100) ^ 2) < 100 := by norm_num
    have hexp_ge : (524 / 100 : ℝ) ≤ 23 / 10 + (7155 / 4000) / vs := by
      have hdiv : (294 / 100 : ℝ) ≤ (7155 / 4000) / vs := by
        rw [le_div_iff₀ hvs]; linarith
      linarith
    have hrhs_gt : (138 : ℝ) < (3 / 4 : ℝ) * Real.exp (23 / 10 + (7155 / 4000) / vs) := by
      have he := Real.exp_le_exp.mpr hexp_ge
      linarith [exp_524_gt]
    linarith
  linarith

/-- Integrability of `phiI τ (z - s) * phiVar vs s`. -/
lemma integrable_phiI_conv {τ vs : ℝ} (hτ : 0 < τ) (hvs : 0 < vs) (z : ℝ) :
    Integrable (fun s : ℝ => phiI τ (z - s) * phiVar vs s) volume := by
  set v0 := vI τ
  have hv0 : 0 < v0 := vI_pos hτ
  set a : ℝ := (v0 + vs) / (2 * v0 * vs)
  have ha : 0 < a := by positivity
  set X : ℝ := z + bI τ + 1 / 2
  set r : ℝ := v0 / (v0 + vs)
  set c : ℝ := (1 - r) * X
  have hrew : (fun s : ℝ => phiI τ (z - s) * phiVar vs s) =
      fun s : ℝ =>
        (600 * (sI τ * Real.sqrt (sI τ))⁻¹ * Real.exp (-(9 / 2) / Real.sqrt τ) *
          (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(X ^ 2) / (2 * (v0 + vs)))) *
          ((X - s) * Real.exp (-a * (s - c) ^ 2)) := by
    ext s; unfold phiI phiVar
    have hsq : -((X - s) ^ 2) / (2 * v0) + (-(s ^ 2) / (2 * vs)) =
        -(X ^ 2) / (2 * (v0 + vs)) + (-a * (s - c) ^ 2) := by
      have hsum : 0 < v0 + vs := by linarith
      have h1r : 1 - r = vs / (v0 + vs) := by dsimp only [r]; field_simp [ne_of_gt hsum]; ring
      dsimp only [c, a]; rw [h1r]
      field_simp [ne_of_gt hv0, ne_of_gt hvs, ne_of_gt hsum]; ring
    have harg : z - s + bI τ + 1 / 2 = X - s := by dsimp only [X]; ring
    change 600 * (sI τ * Real.sqrt (sI τ))⁻¹ * Real.exp (-(9 / 2) / Real.sqrt τ) *
        (z - s + bI τ + 1 / 2) * Real.exp (-((z - s + bI τ + 1 / 2) ^ 2) / (2 * v0)) *
        ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(s ^ 2) / (2 * vs))) = _
    rw [harg]
    calc 600 * (sI τ * Real.sqrt (sI τ))⁻¹ * Real.exp (-(9 / 2) / Real.sqrt τ) *
          (X - s) * Real.exp (-((X - s) ^ 2) / (2 * v0)) *
          ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (-(s ^ 2) / (2 * vs)))
        = 600 * (sI τ * Real.sqrt (sI τ))⁻¹ * Real.exp (-(9 / 2) / Real.sqrt τ) *
          (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * (X - s) *
          Real.exp (-((X - s) ^ 2) / (2 * v0) + (-(s ^ 2) / (2 * vs))) := by
            rw [Real.exp_add]; ring
      _ = _ := by rw [hsq, Real.exp_add]; ring
  rw [hrew]
  refine Integrable.const_mul ?_ _
  have h1 := ((integrable_exp_neg_mul_sq ha).const_mul (r * X)).sub
    (integrable_mul_exp_neg_mul_sq ha)
  have h2 := h1.comp_sub_right c
  refine h2.congr (ae_of_all _ fun s => ?_)
  simp only [Pi.sub_apply]
  have hxs : r * X - (s - c) = X - s := by dsimp only [c]; ring
  calc r * X * Real.exp (-a * (s - c) ^ 2) - (s - c) * Real.exp (-a * (s - c) ^ 2)
      = (r * X - (s - c)) * Real.exp (-a * (s - c) ^ 2) := by ring
    _ = (X - s) * Real.exp (-a * (s - c) ^ 2) := by rw [hxs]

/-- Integrability of `FI varSeq n (z - s) * phiVar vs s`. -/
lemma integrable_FI_conv {varSeq : ℕ → ℝ} (hnn : ∀ k, 0 ≤ varSeq k) {vs : ℝ} (hvs : 0 < vs)
    (n : ℕ) (z : ℝ) :
    Integrable (fun s : ℝ => FI varSeq n (z - s) * phiVar vs s) volume := by
  have hdom : Integrable (fun s : ℝ => Real.exp (2 * (z - s)) * phiVar vs s) volume := by
    have hb : 0 < (2 * vs)⁻¹ := inv_pos.mpr (mul_pos two_pos hvs)
    have h1 := ((integrable_exp_neg_mul_sq hb).comp_add_right (2 * vs)).const_mul
      ((Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (2 * z + 2 * vs))
    refine h1.congr (ae_of_all _ fun s => ?_)
    dsimp only [Function.comp_apply]; unfold phiVar
    have hexp_eq : Real.exp (2 * z + 2 * vs) * Real.exp (-(2 * vs)⁻¹ * (s + 2 * vs) ^ 2) =
        Real.exp (2 * (z - s)) * Real.exp (-(s ^ 2) / (2 * vs)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [ne_of_gt hvs]; ring
    calc (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ * Real.exp (2 * z + 2 * vs) *
            Real.exp (-(2 * vs)⁻¹ * (s + 2 * vs) ^ 2)
        = (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
            (Real.exp (2 * z + 2 * vs) * Real.exp (-(2 * vs)⁻¹ * (s + 2 * vs) ^ 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ *
            (Real.exp (2 * (z - s)) * Real.exp (-(s ^ 2) / (2 * vs))) := by rw [hexp_eq]
      _ = _ := by ring
  refine hdom.mono' ?_ (ae_of_all _ fun s => ?_)
  · unfold FI
    have hm : Measurable (fun s : ℝ => wI varSeq n (z - s)) :=
      (wI_measurable varSeq n).comp (measurable_const.sub measurable_id)
    exact ((Continuous.measurable (by fun_prop)).mul hm).aestronglyMeasurable.mul
      (by unfold phiVar; fun_prop)
  · unfold FI
    have ⟨h0, h1⟩ := wI_bounds hnn n (z - s)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) h0)
      (phiVar_nonneg hvs _))]
    have : Real.exp (2 * (z - s)) * wI varSeq n (z - s) ≤ Real.exp (2 * (z - s)) :=
      mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) h1
    exact mul_le_mul_of_nonneg_right this (phiVar_nonneg hvs _)

/-- **Inhomogeneous Mertens Boundary Deficit Inequality:**
For ANY step variance `varSeq n ∈ [(7/10)*sigma2, (7/4)*sigma2]` and `|cumDelta varSeq n| ≤ 1/4`,
`∫ s, FI varSeq n (z - s) * phiVar (varSeq n) s ≤
   exp(-2 * cumDelta varSeq n) * ∫ s, phiI (tauOf varSeq n) (z - s) * phiVar (varSeq n) s`. -/
lemma inhomog_boundary_deficit_nonneg {varSeq : ℕ → ℝ}
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ varSeq k) (hhi : ∀ k, varSeq k ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4) (n : ℕ) (z : ℝ)
    (hYgt : (23 / 10 : ℝ) < z + bI (tauOf varSeq (n + 1)) + 1 / 2) :
    ∫ s : ℝ, FI varSeq n (z - s) * phiVar (varSeq n) s ≤
      Real.exp (-(2 * cumDelta varSeq n)) *
        ∫ s : ℝ, phiI (tauOf varSeq n) (z - s) * phiVar (varSeq n) s := by
  have hnn : ∀ k, 0 ≤ varSeq k := fun k => by linarith [hlo k, sigma2_pos]
  set τ : ℝ := tauOf varSeq n
  set vs : ℝ := varSeq n
  set ρ : ℝ := vs / sigma2
  have hvs : 0 < vs := by linarith [hlo n, sigma2_pos]
  have hτ4 : 4 ≤ τ := tauOf_ge_four hnn n
  have hτ : 0 < τ := by linarith
  have hρlo : 7 / 10 ≤ ρ := by dsimp only [ρ]; rw [le_div_iff₀ sigma2_pos]; exact hlo n
  have hρhi : ρ ≤ 7 / 4 := by dsimp only [ρ]; rw [div_le_iff₀ sigma2_pos]; exact hhi n
  have hτ1_eq : tauOf varSeq (n + 1) = τ + ρ := by
    unfold τ ρ tauOf; rw [cumVar_succ, add_div]; ring
  rw [hτ1_eq] at hYgt
  have hs0_pos : 0 < sI τ := sI_pos hτ
  have hs_pow_pos : 0 < sI τ * Real.sqrt (sI τ) := mul_pos hs0_pos (Real.sqrt_pos.mpr hs0_pos)
  set Y' : ℝ := z + bI τ + 1 / 2
  have hY'_ge : (41 / 20 : ℝ) ≤ Y' := by
    have hd := deltaI_le_quarter hτ4 (by linarith : 0 < ρ) hρhi
    have h1 : Y' = (z + bI (τ + ρ) + 1 / 2) - (bI (τ + ρ) - bI τ) := by dsimp only [Y']; ring
    linarith
  set E : ℝ := Real.exp (-(2 * cumDelta varSeq n))
  have hE_pos : 0 < E := Real.exp_pos _
  -- Factor out E = exp(-2 * cumDelta n): prove 0 ≤ ∫ (phiI τ - E⁻¹ * FI n) * phiVar vs
  suffices hdiff_nn :
      0 ≤ ∫ s : ℝ, (phiI τ (z - s) - E⁻¹ * FI varSeq n (z - s)) * phiVar vs s by
    have hrew : (fun s : ℝ => (phiI τ (z - s) - E⁻¹ * FI varSeq n (z - s)) * phiVar vs s) =
        fun s : ℝ => phiI τ (z - s) * phiVar vs s -
          E⁻¹ * (FI varSeq n (z - s) * phiVar vs s) := by ext s; ring
    rw [hrew, MeasureTheory.integral_sub (integrable_phiI_conv hτ hvs z)
      ((integrable_FI_conv hnn hvs n z).const_mul E⁻¹),
      MeasureTheory.integral_const_mul] at hdiff_nn
    have hmul := mul_le_mul_of_nonneg_left (show E⁻¹ * ∫ s : ℝ, FI varSeq n (z - s) * phiVar vs s ≤
      ∫ s : ℝ, phiI τ (z - s) * phiVar vs s by linarith) (le_of_lt hE_pos)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hE_pos), one_mul] at hmul
    exact hmul
  have hsub_int : ∫ s : ℝ, (phiI τ (z - s) - E⁻¹ * FI varSeq n (z - s)) * phiVar vs s =
      ∫ x : ℝ, (phiI τ (x - bI τ - 1 / 2) - E⁻¹ * FI varSeq n (x - bI τ - 1 / 2)) *
        phiVar vs (Y' - x) := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun x : ℝ => (phiI τ (x - bI τ - 1 / 2) - E⁻¹ * FI varSeq n (x - bI τ - 1 / 2)) *
        phiVar vs (Y' - x)) volume Y'
    rw [← h]
    congr 1; ext s
    rw [show Y' - s - bI τ - 1 / 2 = z - s by dsimp only [Y']; ring,
        show Y' - (Y' - s) = s by ring]
  rw [hsub_int]
  have hDel_le : cumDelta varSeq n ≤ 1 / 4 := (abs_le.mp (hdel n)).2
  have hpt_dom : ∀ x : ℝ,
      (sI τ * Real.sqrt (sI τ))⁻¹ * DMertens x ≤
        phiI τ (x - bI τ - 1 / 2) - E⁻¹ * FI varSeq n (x - bI τ - 1 / 2) := by
    intro x
    set zz : ℝ := x - bI τ - 1 / 2
    have hx_eq : zz + bI τ + 1 / 2 = x := by dsimp only [zz]; ring
    have hexp_b : Real.exp (-(2 * bI τ)) = (sI τ * Real.sqrt (sI τ))⁻¹ := by
      unfold bI
      have h1 : -(2 * ((3 / 4) * Real.log (sI τ))) =
          -(Real.log (sI τ) + (1 / 2) * Real.log (sI τ)) := by ring
      rw [h1, Real.exp_neg, Real.exp_add, Real.exp_log hs0_pos]
      congr 1; congr 1
      have hsq : (Real.exp ((1 / 2) * Real.log (sI τ))) ^ 2 = sI τ := by
        rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hs0_pos
      rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq]
    have hcap_le : E⁻¹ * Real.exp (2 * zz) ≤ (sI τ * Real.sqrt (sI τ))⁻¹ * capMertens x := by
      have hsplit : Real.exp (2 * zz) = Real.exp (-(2 * bI τ)) * Real.exp (2 * (x - 1 / 2)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [zz]; ring
      rw [hsplit, hexp_b]
      have h2 : E⁻¹ * Real.exp (2 * (x - 1 / 2)) ≤ capMertens x := by
        dsimp only [E]; rw [← Real.exp_neg, neg_neg, ← Real.exp_add]
        unfold capMertens; exact Real.exp_le_exp.mpr (by linarith)
      calc E⁻¹ * ((sI τ * Real.sqrt (sI τ))⁻¹ * Real.exp (2 * (x - 1 / 2)))
          = (sI τ * Real.sqrt (sI τ))⁻¹ * (E⁻¹ * Real.exp (2 * (x - 1 / 2))) := by ring
        _ ≤ (sI τ * Real.sqrt (sI τ))⁻¹ * capMertens x :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hs_pow_pos))
    have hphi_eq : phiI τ zz =
        (sI τ * Real.sqrt (sI τ))⁻¹ *
          (600 * Real.exp (-(9 / 2) / Real.sqrt τ) * x * Real.exp (-(x ^ 2) / (2 * vI τ))) := by
      unfold phiI
      change 600 * (sI τ * Real.sqrt (sI τ))⁻¹ * Real.exp (-(9 / 2) / Real.sqrt τ) *
          (zz + bI τ + 1 / 2) * Real.exp (-((zz + bI τ + 1 / 2) ^ 2) / (2 * vI τ)) = _
      rw [hx_eq]; ring
    have hphi_ge_base : 0 ≤ x →
        phiIBase x ≤ 600 * Real.exp (-(9 / 2) / Real.sqrt τ) * x *
          Real.exp (-(x ^ 2) / (2 * vI τ)) := by
      intro hx0
      unfold phiIBase
      have hamp : Real.exp (-(9 / 4 : ℝ)) ≤ Real.exp (-(9 / 2) / Real.sqrt τ) := by
        apply Real.exp_le_exp.mpr
        have hu2 : 2 ≤ Real.sqrt τ := by
          calc (2 : ℝ) = Real.sqrt 4 := by norm_num
            _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ4
        have : (9 / 2 : ℝ) / Real.sqrt τ ≤ (9 / 2) / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu2
        rw [neg_div]; linarith
      have hgauss : Real.exp (-(x ^ 2) / (20 * sigma2)) ≤ Real.exp (-(x ^ 2) / (2 * vI τ)) := by
        apply Real.exp_le_exp.mpr
        have hv10 : 10 * sigma2 ≤ vI τ := by
          unfold vI
          have : 10 ≤ sI τ := by rw [← sI_four]; exact sI_mono hτ4
          nlinarith [sigma2_pos]
        have : x ^ 2 / (2 * vI τ) ≤ x ^ 2 / (20 * sigma2) :=
          div_le_div_of_nonneg_left (sq_nonneg x) (by linarith [sigma2_pos]) (by linarith)
        rw [neg_div, neg_div]; linarith
      have h1 : 600 * Real.exp (-(9 / 4)) * x ≤ 600 * Real.exp (-(9 / 2) / Real.sqrt τ) * x := by
        nlinarith
      exact mul_le_mul h1 hgauss (le_of_lt (Real.exp_pos _)) (by positivity)
    by_cases hxc : x ≤ 23 / 10
    · have hF_eq : FI varSeq n zz = Real.exp (2 * zz) := by
        unfold FI wI
        change Real.exp (2 * zz) * (if zz + bI τ + 1 / 2 ≤ 23 / 10 then 1 else _) = _
        rw [hx_eq]; split_ifs; ring
      rw [hF_eq, hphi_eq]
      have hmid : (sI τ * Real.sqrt (sI τ))⁻¹ * DMertens x ≤
          (sI τ * Real.sqrt (sI τ))⁻¹ *
            (600 * Real.exp (-(9 / 2) / Real.sqrt τ) * x * Real.exp (-(x ^ 2) / (2 * vI τ)) -
              capMertens x) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hs_pow_pos))
        unfold DMertens
        split_ifs with h1 h2
        · have he1 : Real.exp (-(9 / 2) / Real.sqrt τ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num)
              (Real.sqrt_nonneg _))
          have he2 : Real.exp (-(x ^ 2) / (2 * vI τ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
              (le_of_lt (mul_pos two_pos (vI_pos hτ))))
          have hprod : Real.exp (-(9 / 2) / Real.sqrt τ) *
              Real.exp (-(x ^ 2) / (2 * vI τ)) ≤ 1 := by
            linarith [mul_le_mul he1 he2 (le_of_lt (Real.exp_pos _)) (by norm_num)]
          have hbound := mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ 600 * (-x)) hprod
          linarith
        · have hnn_p : 0 ≤ 600 * Real.exp (-(9 / 2) / Real.sqrt τ) * x *
              Real.exp (-(x ^ 2) / (2 * vI τ)) := by
            have : 0 ≤ x := by linarith
            have := Real.exp_pos (-(9 / 2) / Real.sqrt τ)
            have := Real.exp_pos (-(x ^ 2) / (2 * vI τ))
            positivity
          linarith
        · linarith [hphi_ge_base (by linarith)]
      linarith [show (sI τ * Real.sqrt (sI τ))⁻¹ *
          (600 * Real.exp (-(9 / 2) / Real.sqrt τ) * x * Real.exp (-(x ^ 2) / (2 * vI τ)) -
            capMertens x) =
          (sI τ * Real.sqrt (sI τ))⁻¹ *
            (600 * Real.exp (-(9 / 2) / Real.sqrt τ) * x * Real.exp (-(x ^ 2) / (2 * vI τ))) -
          (sI τ * Real.sqrt (sI τ))⁻¹ * capMertens x by ring]
    · have hD0 : DMertens x = 0 := by unfold DMertens; split_ifs <;> linarith
      rw [hD0, mul_zero, sub_nonneg]
      unfold FI wI
      change E⁻¹ * (Real.exp (2 * zz) * (if zz + bI τ + 1 / 2 ≤ 23 / 10 then 1 else
        min 1 (Real.exp (-(2 * zz)) * E * phiI τ zz))) ≤ phiI τ zz
      rw [hx_eq, ite_eq_right_iff.mpr (fun h => absurd h hxc)]
      calc E⁻¹ * (Real.exp (2 * zz) * min 1 (Real.exp (-(2 * zz)) * E * phiI τ zz))
          ≤ E⁻¹ * (Real.exp (2 * zz) * (Real.exp (-(2 * zz)) * E * phiI τ zz)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt (Real.exp_pos _)))
              (inv_nonneg.mpr (le_of_lt hE_pos))
        _ = (E⁻¹ * E) * ((Real.exp (2 * zz) * Real.exp (-(2 * zz))) * phiI τ zz) := by ring
        _ = phiI τ zz := by
            rw [inv_mul_cancel₀ (ne_of_gt hE_pos), ← Real.exp_add]; simp
  have hint_Y' := integrable_DMertens_gauss hvs Y'
  have hint_lhs : Integrable (fun x : ℝ => (sI τ * Real.sqrt (sI τ))⁻¹ * DMertens x *
      phiVar vs (Y' - x)) volume := by
    have h := hint_Y'.const_mul
      ((sI τ * Real.sqrt (sI τ))⁻¹ * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹)
    refine h.congr (ae_of_all _ fun x => ?_)
    unfold phiVar; ring
  have hint_rhs : Integrable (fun x : ℝ =>
      (phiI τ (x - bI τ - 1 / 2) - E⁻¹ * FI varSeq n (x - bI τ - 1 / 2)) *
        phiVar vs (Y' - x)) volume := by
    have h := (integrable_phiI_conv hτ hvs z).sub
      ((integrable_FI_conv hnn hvs n z).const_mul E⁻¹)
    have hcomp := h.comp_sub_left Y'
    refine hcomp.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    rw [show z - (Y' - x) = x - bI τ - 1 / 2 by dsimp only [Y']; ring]; ring
  have hmono_int := integral_mono hint_lhs hint_rhs
    (fun x => mul_le_mul_of_nonneg_right (hpt_dom x) (phiVar_nonneg hvs _))
  suffices hDM_Y' : 0 ≤ ∫ x : ℝ, DMertens x * Real.exp (-((Y' - x) ^ 2) / (2 * vs)) by
    have hscale : ∫ x : ℝ, (sI τ * Real.sqrt (sI τ))⁻¹ * DMertens x * phiVar vs (Y' - x) =
        ((sI τ * Real.sqrt (sI τ))⁻¹ * (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹) *
          ∫ x : ℝ, DMertens x * Real.exp (-((Y' - x) ^ 2) / (2 * vs)) := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext x; unfold phiVar; ring
    have hpos_c : 0 ≤ (sI τ * Real.sqrt (sI τ))⁻¹ *
        (Real.sqrt (2 * Real.pi) * Real.sqrt vs)⁻¹ := by
      have : 0 < Real.sqrt vs := Real.sqrt_pos.mpr hvs
      positivity
    linarith [mul_nonneg hpos_c hDM_Y']
  -- Sign-monotonicity at x = 1/20 from Y0 = 41/20 ≤ Y'!
  set K : ℝ := Real.exp ((2 * (Y' - 41 / 20) * (1 / 20) - (Y' ^ 2 - (41 / 20) ^ 2)) / (2 * vs))
  have hK_pos : 0 < K := Real.exp_pos _
  have hsign : ∀ x : ℝ,
      K * (DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs))) ≤
        DMertens x * Real.exp (-((Y' - x) ^ 2) / (2 * vs)) := by
    intro x
    have hratio : Real.exp (-((Y' - x) ^ 2) / (2 * vs)) =
        K * Real.exp ((Y' - 41 / 20) * (x - 1 / 20) / vs) *
          Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs)) := by
      dsimp only [K]; rw [← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [ne_of_gt hvs]; ring
    rw [hratio]
    by_cases hx : 1 / 20 ≤ x
    · have hD := DMertens_nonneg_right hx
      have he : 1 ≤ Real.exp ((Y' - 41 / 20) * (x - 1 / 20) / vs) :=
        Real.one_le_exp (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hvs))
      have hbase : 0 ≤ K * (DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs))) := by
        have := Real.exp_pos (-((41 / 20 - x) ^ 2) / (2 * vs)); positivity
      calc K * (DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs)))
          ≤ K * (DMertens x * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs))) *
              Real.exp ((Y' - 41 / 20) * (x - 1 / 20) / vs) := le_mul_of_one_le_right hbase he
        _ = _ := by ring
    · have hD := DMertens_nonpos_left (lt_of_not_ge hx)
      have he : Real.exp ((Y' - 41 / 20) * (x - 1 / 20) / vs) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (le_of_lt hvs))
      have hbase : 0 ≤ K * ((-DMertens x) * Real.exp (-((41 / 20 - x) ^ 2) / (2 * vs))) := by
        have := Real.exp_pos (-((41 / 20 - x) ^ 2) / (2 * vs))
        have : 0 ≤ -DMertens x := by linarith
        positivity
      have hmul := mul_le_of_le_one_right hbase he
      linarith
  have hint_Y0 := (integrable_DMertens_gauss hvs (41 / 20)).const_mul K
  have hfinal := integral_mono hint_Y0 hint_Y' hsign
  rw [MeasureTheory.integral_const_mul] at hfinal
  have hY0_nn := DMertens_gaussian_integral_nonneg hvs (hhi n)
  linarith [mul_nonneg (le_of_lt hK_pos) hY0_nn]

/-- Base case `u_0(z) ≤ wI varSeq 0 z` (from `bI 4 + 1/2 = (3/4)*log 10 + 1/2 ≤ 23/10`). -/
lemma inhomog_base_case_le {varSeq : ℕ → ℝ} (hnn : ∀ k, 0 ≤ varSeq k) (z : ℝ) :
    uInhomog varSeq 0 z ≤ wI varSeq 0 z := by
  unfold uInhomog
  split_ifs with hz
  · have hb0 : bI (tauOf varSeq 0) + 1 / 2 ≤ 23 / 10 := by
      have ht0 : tauOf varSeq 0 = 4 := by unfold tauOf cumVar; simp
      rw [ht0]; unfold bI; rw [sI_four]
      linarith [log_ten_lt]
    unfold wI; split_ifs <;> linarith
  · exact (wI_bounds hnn 0 z).1

/-- Inductive step `T_{varSeq n}[wI n](z + 2 * varSeq n) ≤ wI (n + 1) z`. -/
lemma inhomog_supersol_step_le {varSeq : ℕ → ℝ}
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ varSeq k) (hhi : ∀ k, varSeq k ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4) (n : ℕ) (z : ℝ) :
    mitosisVar (varSeq n) (wI varSeq n) (z + 2 * varSeq n) ≤ wI varSeq (n + 1) z := by
  have hnn : ∀ k, 0 ≤ varSeq k := fun k => by linarith [hlo k, sigma2_pos]
  have hvs : 0 < varSeq n := by linarith [hlo n, sigma2_pos]
  have hlin := mitosisVar_le_min_two_conv hvs (wI_measurable varSeq n)
    (fun x => (wI_bounds hnn n x).1) (fun x => (wI_bounds hnn n x).2) (z + 2 * varSeq n)
  have hle1 : mitosisVar (varSeq n) (wI varSeq n) (z + 2 * varSeq n) ≤ 1 :=
    le_trans hlin (min_le_left _ _)
  have hle2 : mitosisVar (varSeq n) (wI varSeq n) (z + 2 * varSeq n) ≤
      2 * convVar (varSeq n) (wI varSeq n) (z + 2 * varSeq n) :=
    le_trans hlin (min_le_right _ _)
  conv_rhs => unfold wI
  split_ifs with hx
  · exact hle1
  · refine le_min hle1 ?_
    have hYgt : (23 / 10 : ℝ) < z + bI (tauOf varSeq (n + 1)) + 1 / 2 := lt_of_not_ge hx
    set τ : ℝ := tauOf varSeq n
    set ρ : ℝ := varSeq n / sigma2
    have hτ4 : 4 ≤ τ := tauOf_ge_four hnn n
    have hρlo : 7 / 10 ≤ ρ := by dsimp only [ρ]; rw [le_div_iff₀ sigma2_pos]; exact hlo n
    have hρhi : ρ ≤ 7 / 4 := by dsimp only [ρ]; rw [div_le_iff₀ sigma2_pos]; exact hhi n
    have hτ1_eq : tauOf varSeq (n + 1) = τ + ρ := by
      unfold τ ρ tauOf; rw [cumVar_succ, add_div]; ring
    have hYgt_d : bI (τ + ρ) - bI τ < z + bI (τ + ρ) + 1 / 2 := by
      have := deltaI_le_quarter hτ4 (by linarith : 0 < ρ) hρhi
      rw [hτ1_eq] at hYgt; linarith
    have htilt := tilted_convVar_eq hvs (wI varSeq n) z
    have hbdry := inhomog_boundary_deficit_nonneg hlo hhi hdel n z hYgt
    have hsmooth := inhomog_smooth_step_le hτ4 hρlo hρhi z hYgt_d
    have hvs_eq : ρ * sigma2 = varSeq n := div_mul_cancel₀ _ (ne_of_gt sigma2_pos)
    rw [hvs_eq] at hsmooth
    have hF_le : ∫ s : ℝ, FI varSeq n (z - s) * phiVar (varSeq n) s ≤
        Real.exp (-(2 * cumDelta varSeq n)) * phiI (τ + ρ) z :=
      le_trans hbdry (mul_le_mul_of_nonneg_left hsmooth (le_of_lt (Real.exp_pos _)))
    have hE_comb : Real.exp (-(2 * (varSeq n - sigma2))) * Real.exp (-(2 * z)) *
        (Real.exp (-(2 * cumDelta varSeq n)) * phiI (τ + ρ) z) =
        Real.exp (-(2 * z)) * Real.exp (-(2 * cumDelta varSeq (n + 1))) *
          phiI (tauOf varSeq (n + 1)) z := by
      rw [hτ1_eq, cumDelta_succ]
      have : Real.exp (-(2 * (varSeq n - sigma2))) * Real.exp (-(2 * cumDelta varSeq n)) =
          Real.exp (-(2 * (cumDelta varSeq n + (varSeq n - sigma2)))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(2 * (varSeq n - sigma2))) * Real.exp (-(2 * z)) *
              (Real.exp (-(2 * cumDelta varSeq n)) * phiI (τ + ρ) z)
          = Real.exp (-(2 * z)) *
              (Real.exp (-(2 * (varSeq n - sigma2))) * Real.exp (-(2 * cumDelta varSeq n))) *
              phiI (τ + ρ) z := by ring
        _ = _ := by rw [this]
    have hscaled := mul_le_mul_of_nonneg_left hF_le
      (mul_nonneg (le_of_lt (Real.exp_pos (-(2 * (varSeq n - sigma2)))))
        (le_of_lt (Real.exp_pos (-(2 * z)))))
    have hF_def : (fun s : ℝ => (Real.exp (2 * (z - s)) * wI varSeq n (z - s)) *
        phiVar (varSeq n) s) = fun s : ℝ => FI varSeq n (z - s) * phiVar (varSeq n) s := rfl
    rw [hF_def] at htilt
    linarith

/-- Global moving-frame domination `u_n(2 * V_n + z) ≤ wI varSeq n z`. -/
lemma uInhomog_le_wI {varSeq : ℕ → ℝ}
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ varSeq k) (hhi : ∀ k, varSeq k ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4) (n : ℕ) :
    ∀ z : ℝ, uInhomog varSeq n (2 * cumVar varSeq n + z) ≤ wI varSeq n z := by
  have hpos : ∀ k, 0 < varSeq k := fun k => by linarith [hlo k, sigma2_pos]
  have hnn : ∀ k, 0 ≤ varSeq k := fun k => le_of_lt (hpos k)
  induction n with
  | zero =>
    intro z
    have h0 : cumVar varSeq 0 = 0 := by unfold cumVar; simp
    rw [h0, mul_zero, zero_add]
    exact inhomog_base_case_le hnn z
  | succ n ih =>
    intro z
    have hx_eq : 2 * cumVar varSeq (n + 1) + z =
        (z + 2 * varSeq n) + 2 * cumVar varSeq n := by rw [cumVar_succ]; ring
    rw [hx_eq]
    unfold uInhomog
    have ⟨hmu, hu0, hu1⟩ := uInhomog_props hpos n
    have hmw_sh : Measurable (fun t : ℝ => wI varSeq n (t - 2 * cumVar varSeq n)) :=
      (wI_measurable varSeq n).comp (measurable_id.sub measurable_const)
    have hstep1 : mitosisVar (varSeq n) (uInhomog varSeq n)
          ((z + 2 * varSeq n) + 2 * cumVar varSeq n) ≤
        mitosisVar (varSeq n) (fun t : ℝ => wI varSeq n (t - 2 * cumVar varSeq n))
          ((z + 2 * varSeq n) + 2 * cumVar varSeq n) := by
      refine mitosisVar_mono (hpos n) hmu hu0 hu1 hmw_sh
        (fun t => (wI_bounds hnn n _).1) (fun t => (wI_bounds hnn n _).2) ?_ _
      intro t
      have ht_eq : t = 2 * cumVar varSeq n + (t - 2 * cumVar varSeq n) := by ring
      conv_lhs => rw [ht_eq]
      exact ih (t - 2 * cumVar varSeq n)
    rw [mitosisVar_translate (varSeq n) (wI varSeq n) (2 * cumVar varSeq n)
      (z + 2 * varSeq n)] at hstep1
    exact le_trans hstep1 (inhomog_supersol_step_le hlo hhi hdel n z)

/-- Helper: `(u + 3/4) * exp(-2*u)` is antitone on `[0, ∞)`. -/
lemma linear34_exp_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b + 3 / 4) * Real.exp (-(2 * b)) ≤ (a + 3 / 4) * Real.exp (-(2 * a)) := by
  have h1 : b + 3 / 4 ≤ (a + 3 / 4) * Real.exp (2 * (b - a)) := by
    have he : 1 + 2 * (b - a) ≤ Real.exp (2 * (b - a)) := by
      linarith [Real.add_one_le_exp (2 * (b - a))]
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(2 * b))))
  have heq : Real.exp (2 * (b - a)) * Real.exp (-(2 * b)) = Real.exp (-(2 * a)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (b + 3 / 4) * Real.exp (-(2 * b))
      ≤ (a + 3 / 4) * Real.exp (2 * (b - a)) * Real.exp (-(2 * b)) := h2
    _ = (a + 3 / 4) * (Real.exp (2 * (b - a)) * Real.exp (-(2 * b))) := by ring
    _ = (a + 3 / 4) * Real.exp (-(2 * a)) := by rw [heq]

/-- **Theorem 20 (Inhomogeneous Prime-Shell Mitosis BRW — Exact Mertens Shift):**
For ANY step-variance sequence `varSeq` in the real-prime Mertens shell envelope
`(7/10)*sigma2 ≤ varSeq k ≤ (7/4)*sigma2` and `|cumDelta varSeq n| ≤ 1/4`,
for EVERY `n ≥ 1` and EVERY `y ≥ 0`:
`u_n((n/2)*ln 2 + V_n - (3/4)*ln n + y) ≤ 600 * (1 + y) * exp(-2*y)`. -/
theorem inhomogeneous_prime_shell_bramson_upper_tail {varSeq : ℕ → ℝ}
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ varSeq k) (hhi : ∀ k, varSeq k ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4)
    (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    uInhomog varSeq n
        (((n : ℝ) / 2) * Real.log 2 + cumVar varSeq n - (3 / 4) * Real.log (n : ℝ) + y) ≤
      600 * (1 + y) * Real.exp (-(2 * y)) := by
  have hnn : ∀ k, 0 ≤ varSeq k := fun k => by linarith [hlo k, sigma2_pos]
  set z : ℝ := -cumDelta varSeq n - (3 / 4) * Real.log (n : ℝ) + y
  have hx_eq : ((n : ℝ) / 2) * Real.log 2 + cumVar varSeq n - (3 / 4) * Real.log (n : ℝ) + y =
      2 * cumVar varSeq n + z := by
    dsimp only [z, cumDelta]; unfold sigma2; ring
  rw [hx_eq]
  refine le_trans (uInhomog_le_wI hlo hhi hdel n z) ?_
  set τ : ℝ := tauOf varSeq n
  have hDel_lo : -(1 / 4 : ℝ) ≤ cumDelta varSeq n := (abs_le.mp (hdel n)).1
  have hDel_hi : cumDelta varSeq n ≤ 1 / 4 := (abs_le.mp (hdel n)).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hτ_gt_n : (n : ℝ) ≤ τ := by
    unfold τ tauOf
    have hV : cumVar varSeq n = (n : ℝ) * sigma2 + cumDelta varSeq n := by
      unfold cumDelta; ring
    rw [hV, add_div, mul_div_cancel_right₀ _ (ne_of_gt sigma2_pos)]
    have hdiv_ge : -(1 : ℝ) ≤ cumDelta varSeq n / sigma2 := by
      rw [le_div_iff₀ sigma2_pos]; linarith [sigma2_gt]
    linarith
  have hs_gt : (n : ℝ) ≤ sI τ := by
    unfold sI; linarith [Real.sqrt_nonneg τ]
  have hd_nn : 0 ≤ bI τ - (3 / 4) * Real.log (n : ℝ) := by
    unfold bI; linarith [Real.log_le_log hn_pos hs_gt]
  set yFam : ℝ := y + (bI τ - (3 / 4) * Real.log (n : ℝ))
  have hyFam_ge : y ≤ yFam := by dsimp only [yFam]; linarith
  have hx_rel : z + bI τ + 1 / 2 = yFam + 1 / 2 - cumDelta varSeq n := by
    dsimp only [z, yFam]; ring
  unfold wI
  split_ifs with hxc
  · -- Cap branch: yFam + 1/2 - Delta ≤ 23/10 => y ≤ 41/20 => exp(2*y) < 100 ≤ 600*(1+y)
    have hy_le : y ≤ 41 / 20 := by linarith
    have he_le : Real.exp (2 * y) ≤ Real.exp (41 / 10) := Real.exp_le_exp.mpr (by linarith)
    have h41 : Real.exp (41 / 10 : ℝ) < 100 := by
      have h4 : Real.exp 4 < (27182818286 / 10000000000 : ℝ) ^ 4 := by
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; exact pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have hf : Real.exp (1 / 10 : ℝ) ≤ (1 - 1 / 10 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
      have hsp : Real.exp (41 / 10 : ℝ) = Real.exp 4 * Real.exp (1 / 10) := by
        rw [← Real.exp_add]; norm_num
      rw [hsp]
      have h1 := mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 4))
      have h2 := mul_lt_mul_of_pos_right h4 (by norm_num : (0 : ℝ) < (1 - 1 / 10 : ℝ)⁻¹)
      have hnum : (27182818286 / 10000000000 : ℝ) ^ 4 * (1 - 1 / 10 : ℝ)⁻¹ < 100 := by norm_num
      linarith
    have hprod : Real.exp (2 * y) ≤ 600 * (1 + y) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos (-(2 * y))))
    have heq : Real.exp (2 * y) * Real.exp (-(2 * y)) = 1 := by rw [← Real.exp_add]; simp
    linarith
  · -- Tail branch
    refine le_trans (min_le_right _ _) ?_
    unfold phiI
    have hτ_pos : 0 < τ := by linarith [tauOf_ge_four hnn n]
    have hs0_pos : 0 < sI τ := sI_pos hτ_pos
    have hexp_b : Real.exp (-(2 * z)) * Real.exp (-(2 * cumDelta varSeq n)) *
        (sI τ * Real.sqrt (sI τ))⁻¹ = Real.exp (-(2 * yFam)) := by
      have hb : (sI τ * Real.sqrt (sI τ))⁻¹ = Real.exp (-(2 * bI τ)) := by
        unfold bI
        have h1 : -(2 * ((3 / 4) * Real.log (sI τ))) =
            -(Real.log (sI τ) + (1 / 2) * Real.log (sI τ)) := by ring
        rw [h1, Real.exp_neg, Real.exp_add, Real.exp_log hs0_pos]
        congr 1; congr 1
        have hsq : (Real.exp ((1 / 2) * Real.log (sI τ))) ^ 2 = sI τ := by
          rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hs0_pos
        have hrt : Real.exp ((1 / 2) * Real.log (sI τ)) = Real.sqrt (sI τ) := by
          rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq]
        exact hrt.symm
      rw [hb, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [z, yFam]; ring
    have he_amp : Real.exp (-(9 / 2) / Real.sqrt τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _))
    have he_g : Real.exp (-((z + bI τ + 1 / 2) ^ 2) / (2 * vI τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (le_of_lt (mul_pos two_pos (vI_pos hτ_pos))))
    have hprod_le : Real.exp (-(9 / 2) / Real.sqrt τ) *
        Real.exp (-((z + bI τ + 1 / 2) ^ 2) / (2 * vI τ)) ≤ 1 := by
      linarith [mul_le_mul he_amp he_g (le_of_lt (Real.exp_pos _)) (by norm_num)]
    have hx_nn : 0 ≤ z + bI τ + 1 / 2 := by linarith
    have hx_le34 : z + bI τ + 1 / 2 ≤ yFam + 3 / 4 := by linarith
    have hstep1 : Real.exp (-(2 * z)) * Real.exp (-(2 * cumDelta varSeq n)) *
          (600 * (sI τ * Real.sqrt (sI τ))⁻¹ * Real.exp (-(9 / 2) / Real.sqrt τ) *
            (z + bI τ + 1 / 2) * Real.exp (-((z + bI τ + 1 / 2) ^ 2) / (2 * vI τ))) ≤
        600 * ((z + bI τ + 1 / 2) * Real.exp (-(2 * yFam))) := by
      have hrew : Real.exp (-(2 * z)) * Real.exp (-(2 * cumDelta varSeq n)) *
            (600 * (sI τ * Real.sqrt (sI τ))⁻¹ * Real.exp (-(9 / 2) / Real.sqrt τ) *
              (z + bI τ + 1 / 2) * Real.exp (-((z + bI τ + 1 / 2) ^ 2) / (2 * vI τ))) =
          (600 * ((z + bI τ + 1 / 2) * (Real.exp (-(2 * z)) *
              Real.exp (-(2 * cumDelta varSeq n)) * (sI τ * Real.sqrt (sI τ))⁻¹))) *
            (Real.exp (-(9 / 2) / Real.sqrt τ) *
              Real.exp (-((z + bI τ + 1 / 2) ^ 2) / (2 * vI τ))) := by ring
      rw [hrew, hexp_b]
      exact mul_le_of_le_one_right (by have := Real.exp_pos (-(2 * yFam)); positivity) hprod_le
    have hstep2 : (z + bI τ + 1 / 2) * Real.exp (-(2 * yFam)) ≤
        (yFam + 3 / 4) * Real.exp (-(2 * yFam)) :=
      mul_le_mul_of_nonneg_right hx_le34 (le_of_lt (Real.exp_pos _))
    have hstep3 := linear34_exp_antitone hy hyFam_ge
    have hstep4 : (y + 3 / 4) * Real.exp (-(2 * y)) ≤ (1 + y) * Real.exp (-(2 * y)) := by
      have := Real.exp_pos (-(2 * y)); nlinarith
    linarith

/-- **Corollary 20b (Standard Bramson Frame `n * ln 2 - (3/4) * ln n + y`):**
Absorbing the bounded Mertens constant shift `|Delta_n| ≤ 1/4` yields
`u_n(n * ln 2 - (3/4) * ln n + y) ≤ 1000 * (1 + y) * exp(-2*y)` for ALL `n ≥ 1, y ≥ 0`. -/
theorem inhomogeneous_prime_shell_bramson_standard_frame {varSeq : ℕ → ℝ}
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ varSeq k) (hhi : ∀ k, varSeq k ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumDelta varSeq k| ≤ 1 / 4)
    (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    uInhomog varSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y) ≤
      1000 * (1 + y) * Real.exp (-(2 * y)) := by
  have hDel_lo : -(1 / 4 : ℝ) ≤ cumDelta varSeq n := (abs_le.mp (hdel n)).1
  have hDel_hi : cumDelta varSeq n ≤ 1 / 4 := (abs_le.mp (hdel n)).2
  by_cases hy_small : y < cumDelta varSeq n
  · -- When 0 ≤ y < Delta_n ≤ 1/4, u_n ≤ 1 ≤ 1000 * (1 + y) * exp(-2*y)
    have hpos : ∀ k, 0 < varSeq k := fun k => by linarith [hlo k, sigma2_pos]
    have hu1 : uInhomog varSeq n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y) ≤ 1 :=
      (uInhomog_props hpos n).2.2 _
    have he : Real.exp (2 * y) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    have hprod : Real.exp (2 * y) ≤ 1000 * (1 + y) := by linarith [exp_half_lt]
    have hmul := mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos (-(2 * y))))
    have heq : Real.exp (2 * y) * Real.exp (-(2 * y)) = 1 := by rw [← Real.exp_add]; simp
    linarith
  · set y' : ℝ := y - cumDelta varSeq n
    have hy' : 0 ≤ y' := by dsimp only [y']; linarith
    have hx_eq : (n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y =
        ((n : ℝ) / 2) * Real.log 2 + cumVar varSeq n - (3 / 4) * Real.log (n : ℝ) + y' := by
      dsimp only [y', cumDelta]; unfold sigma2; ring
    rw [hx_eq]
    refine le_trans (inhomogeneous_prime_shell_bramson_upper_tail hlo hhi hdel n hn y' hy') ?_
    -- Compare 600*(1+y')*exp(-2*y') vs 1000*(1+y)*exp(-2*y) using y' = y - Delta and |Delta| ≤ 1/4!
    have hexp_shift : Real.exp (-(2 * y')) =
        Real.exp (2 * cumDelta varSeq n) * Real.exp (-(2 * y)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [y']; ring
    rw [hexp_shift]
    by_cases hDpos : 0 ≤ cumDelta varSeq n
    · -- Delta ≥ 0 => 1 + y' ≤ 1 + y and exp(2*Delta) ≤ exp(1/2) < 5/3 => 600*(5/3) = 1000!
      have heD : Real.exp (2 * cumDelta varSeq n) ≤ 5 / 3 :=
        le_trans (Real.exp_le_exp.mpr (by linarith)) (le_of_lt exp_half_lt)
      have h1 : 600 * (1 + y') * Real.exp (2 * cumDelta varSeq n) ≤ 1000 * (1 + y) := by
        have hy_le : 1 + y' ≤ 1 + y := by dsimp only [y']; linarith
        have hm := mul_le_mul hy_le heD (le_of_lt (Real.exp_pos _)) (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(2 * y))))
      linarith
    · -- Delta < 0 => y' = y + (-Delta) > y, use linear_exp_antitone!
      have hDneg : cumDelta varSeq n < 0 := lt_of_not_ge hDpos
      have hanti : (1 + y') * Real.exp (-(2 * y')) ≤ (1 + y) * Real.exp (-(2 * y)) := by
        have h1 : 1 + y' ≤ (1 + y) * Real.exp (2 * (y' - y)) := by
          have he := Real.add_one_le_exp (2 * (y' - y))
          have hdy : 0 ≤ y' - y := by dsimp only [y']; linarith
          nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(2 * y'))))
        have heq : Real.exp (2 * (y' - y)) * Real.exp (-(2 * y')) = Real.exp (-(2 * y)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (1 + y') * Real.exp (-(2 * y'))
            ≤ (1 + y) * Real.exp (2 * (y' - y)) * Real.exp (-(2 * y')) := h2
          _ = (1 + y) * (Real.exp (2 * (y' - y)) * Real.exp (-(2 * y'))) := by ring
          _ = (1 + y) * Real.exp (-(2 * y)) := by rw [heq]
      rw [← hexp_shift]
      have hnn_rhs : 0 ≤ (1 + y) * Real.exp (-(2 * y)) := by positivity
      linarith

/-! ## Section 5: Theorem 21 — Exact Sub-Gaussianity of Real Prime Cosine Steps -/

/-- Helper: `Real.cosh y ≤ Real.exp (y ^ 2 / 2)` for ALL `y : ℝ` (pure elementary calculus). -/
lemma cosh_le_exp_half_sq (y : ℝ) : Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 y with hy | hy
    · exact hnonneg y hy
    · have := hnonneg (-y) (by linarith)
      simpa [Real.cosh_neg, neg_sq] using this
  intro t ht
  -- First show sinh u ≤ u * cosh u for all u ≥ 0 via antitone (sinh u - u * cosh u)
  have hsinh_le : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := by
    intro u hu
    have hd : ∀ s ∈ Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ => Real.sinh s - s * Real.cosh s) (-(s * Real.sinh s)) s := by
      intro s _
      have hd1 := Real.hasDerivAt_sinh s
      have hd2 := (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
      exact ((hd1.sub hd2).congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp)
    have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (Continuous.continuousOn (f := fun s : ℝ => Real.sinh s - s * Real.cosh s) (by fun_prop))
      (fun s hs => by
        rw [interior_Ici] at hs
        exact (hd s (Set.mem_Ici.mpr (le_of_lt hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hd s (Set.mem_Ici.mpr (le_of_lt hs))).deriv]
        have hsn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr (le_of_lt hs)
        have : 0 ≤ s := le_of_lt hs
        nlinarith)
    have h0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    simp at h0
    linarith
  -- Now show g(u) = exp(-u^2/2) * cosh u is antitone on [0, ∞), so g(t) ≤ g(0) = 1!
  have hg_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2)) * Real.cosh s)
        (Real.exp (-(s ^ 2 / 2)) * (Real.sinh s - s * Real.cosh s)) s := by
    intro s _
    have hd1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-s) s := by
      have h : HasDerivAt (fun s : ℝ => (-(1 / 2 : ℝ)) * s ^ 2) (-s) s :=
        ((hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => by ring)
    have hd2 := hd1.exp
    have hd3 := Real.hasDerivAt_cosh s
    exact ((hd2.mul hd3).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp)
  have hg_anti := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (Continuous.continuousOn
      (f := fun s : ℝ => Real.exp (-(s ^ 2 / 2)) * Real.cosh s) (by fun_prop))
    (fun s hs => by
      rw [interior_Ici] at hs
      exact (hg_deriv s (Set.mem_Ici.mpr (le_of_lt hs))).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Ici] at hs
      rw [(hg_deriv s (Set.mem_Ici.mpr (le_of_lt hs))).deriv]
      have hle := hsinh_le s (le_of_lt hs)
      have he := Real.exp_pos (-(s ^ 2 / 2))
      nlinarith)
  have hgt := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
    Real.cosh_zero, mul_one] at hgt
  have hmul := mul_le_mul_of_nonneg_right hgt (le_of_lt (Real.exp_pos (t ^ 2 / 2)))
  have heq : Real.exp (-(t ^ 2 / 2)) * Real.cosh t * Real.exp (t ^ 2 / 2) = Real.cosh t := by
    calc Real.exp (-(t ^ 2 / 2)) * Real.cosh t * Real.exp (t ^ 2 / 2)
        = (Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2)) * Real.cosh t := by ring
      _ = Real.cosh t := by rw [← Real.exp_add]; simp
  linarith

/-- Helper: `Real.cosh (x * u) ≤ 1 + u ^ 2 * (Real.cosh x - 1)` for ALL `x : ℝ` and `|u| ≤ 1`.
Proved by our 8-line double-MVT argument on the strictly decreasing second derivative `q''(u)`. -/
lemma cosh_mul_le_quad (x u : ℝ) (hu : |u| ≤ 1) :
    Real.cosh (x * u) ≤ 1 + u ^ 2 * (Real.cosh x - 1) := by
  suffices hpos : ∀ a v : ℝ, 0 ≤ a → 0 ≤ v → v ≤ 1 →
      Real.cosh (a * v) ≤ 1 + v ^ 2 * (Real.cosh a - 1) by
    have h1 := hpos |x| |u| (abs_nonneg x) (abs_nonneg u) hu
    have hc1 : Real.cosh (|x| * |u|) = Real.cosh (x * u) := by
      rw [← abs_mul]; rcases abs_cases (x * u) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, Real.cosh_neg]
    have hc2 : Real.cosh |x| = Real.cosh x := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, Real.cosh_neg]
    rw [hc1, hc2, sq_abs] at h1
    exact h1
  intro a v ha hv0 hv1
  by_cases ha0 : a = 0
  · subst ha0; simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  by_cases hv_end : v = 0 ∨ v = 1
  · rcases hv_end with rfl | rfl <;> simp
  have hv_gt : 0 < v := lt_of_le_of_ne hv0 (fun h => hv_end (Or.inl h.symm))
  have hv_lt : v < 1 := lt_of_le_of_ne hv1 (fun h => hv_end (Or.inr h))
  -- Define q(t) = 1 + t^2 * (cosh a - 1) - cosh(a * t): q(0)=q(1)=q'(0)=0, q'' decreasing.
  set q : ℝ → ℝ := fun t => 1 + t ^ 2 * (Real.cosh a - 1) - Real.cosh (a * t)
  set q' : ℝ → ℝ := fun t => 2 * t * (Real.cosh a - 1) - a * Real.sinh (a * t)
  set q'' : ℝ → ℝ := fun t => 2 * (Real.cosh a - 1) - a ^ 2 * Real.cosh (a * t)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (q' t) t := by
    intro t
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * (Real.cosh a - 1))
        (2 * t * (Real.cosh a - 1)) t := by
      have := ((hasDerivAt_pow 2 t).mul_const (Real.cosh a - 1)).const_add 1
      simpa using this.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ => Real.cosh (a * t)) (a * Real.sinh (a * t)) t := by
      have hlin : HasDerivAt (fun t : ℝ => a * t) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have hcomp := (Real.hasDerivAt_cosh (a * t)).comp t hlin
      exact (hcomp.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    exact hd1.sub hd2
  have hq'_deriv : ∀ t : ℝ, HasDerivAt q' (q'' t) t := by
    intro t
    have hd1 : HasDerivAt (fun t : ℝ => 2 * t * (Real.cosh a - 1)) (2 * (Real.cosh a - 1)) t := by
      have := ((hasDerivAt_id t).const_mul 2).mul_const (Real.cosh a - 1)
      simpa using this.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ => a * Real.sinh (a * t)) (a ^ 2 * Real.cosh (a * t)) t := by
      have hlin : HasDerivAt (fun t : ℝ => a * t) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have hcomp := (Real.hasDerivAt_sinh (a * t)).comp t hlin
      simpa using (hcomp.const_mul a).congr_deriv (by ring)
    exact hd1.sub hd2
  by_contra hlt_neg
  have hqv_neg : q v < 0 := by dsimp only [q]; linarith
  have hq0 : q 0 = 0 := by dsimp only [q]; simp
  have hq1 : q 1 = 0 := by dsimp only [q]; simp
  have hq'0 : q' 0 = 0 := by dsimp only [q']; simp
  -- MVT on [0, v] gives c1 ∈ (0, v) with q'(c1) < 0
  have ⟨c1, ⟨hc1_lo, hc1_hi⟩, hc1_eq⟩ := exists_hasDerivAt_eq_slope q q' hv_gt
    (fun t _ => (hq_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => hq_deriv t)
  have hq'c1_neg : q' c1 < 0 := by
    rw [hc1_eq, hq0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hqv_neg hv_gt
  -- MVT on [v, 1] gives c2 ∈ (v, 1) with q'(c2) > 0
  have ⟨c2, ⟨hc2_lo, _⟩, hc2_eq⟩ := exists_hasDerivAt_eq_slope q q' hv_lt
    (fun t _ => (hq_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => hq_deriv t)
  have hq'c2_pos : 0 < q' c2 := by
    rw [hc2_eq, hq1, zero_sub]
    exact div_pos (by linarith) (by linarith)
  -- MVT on [0, c1] gives d1 ∈ (0, c1) with q''(d1) < 0
  have ⟨d1, ⟨hd1_lo, hd1_hi⟩, hd1_eq⟩ := exists_hasDerivAt_eq_slope q' q'' hc1_lo
    (fun t _ => (hq'_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => hq'_deriv t)
  have hq''d1_neg : q'' d1 < 0 := by
    rw [hd1_eq, hq'0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hq'c1_neg hc1_lo
  -- MVT on [c1, c2] gives d2 ∈ (c1, c2) with q''(d2) > 0
  have hc12 : c1 < c2 := lt_trans hc1_hi hc2_lo
  have ⟨d2, ⟨hd2_lo, _⟩, hd2_eq⟩ := exists_hasDerivAt_eq_slope q' q'' hc12
    (fun t _ => (hq'_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => hq'_deriv t)
  have hq''d2_pos : 0 < q'' d2 := by
    rw [hd2_eq]; exact div_pos (by linarith) (by linarith)
  -- Contradiction: 0 < d1 < d2 implies cosh(a*d1) ≤ cosh(a*d2), hence q''(d2) ≤ q''(d1) < 0!
  have hd12 : d1 < d2 := lt_trans hd1_hi hd2_lo
  have hcosh_le : Real.cosh (a * d1) ≤ Real.cosh (a * d2) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have h1 : 0 ≤ Real.exp (a * d2) - Real.exp (a * d1) := by
      have : a * d1 ≤ a * d2 := by nlinarith
      linarith [Real.exp_le_exp.mpr this]
    have h2 : 0 ≤ 1 - Real.exp (-(a * d1 + a * d2)) := by
      have : -(a * d1 + a * d2) ≤ 0 := by nlinarith
      linarith [Real.exp_le_one_iff.mpr this]
    have hprod : 0 ≤ (Real.exp (a * d2) - Real.exp (a * d1)) *
        (1 - Real.exp (-(a * d1 + a * d2))) := mul_nonneg h1 h2
    have hexp1 : Real.exp (a * d2) * Real.exp (-(a * d1 + a * d2)) = Real.exp (-(a * d1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (a * d1) * Real.exp (-(a * d1 + a * d2)) = Real.exp (-(a * d2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexpand : (Real.exp (a * d2) - Real.exp (a * d1)) *
          (1 - Real.exp (-(a * d1 + a * d2))) =
        (Real.exp (a * d2) + Real.exp (-(a * d2))) -
          (Real.exp (a * d1) + Real.exp (-(a * d1))) := by
      calc (Real.exp (a * d2) - Real.exp (a * d1)) * (1 - Real.exp (-(a * d1 + a * d2)))
          = Real.exp (a * d2) - Real.exp (a * d2) * Real.exp (-(a * d1 + a * d2)) -
              Real.exp (a * d1) + Real.exp (a * d1) * Real.exp (-(a * d1 + a * d2)) := by ring
        _ = _ := by rw [hexp1, hexp2]; ring
    linarith
  have hq''_le : q'' d2 ≤ q'' d1 := by
    dsimp only [q'']; nlinarith
  linarith

/-- **Theorem 21a (Exact Prime-Cosine Bessel Sub-Gaussian Domination):**
For EVERY real `x : ℝ`, the Steinhaus random prime step satisfies
`(2 * π)⁻¹ * ∫ θ in 0..(2 * π), exp(x * cos θ) ≤ exp(x^2 / 4)`. -/
theorem prime_cosine_bessel_subgaussian (x : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (x * Real.cos θ) ≤
      Real.exp (x ^ 2 / 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Step 1: Symmetrize exp(x * cos θ) and exp(x * cos(θ + π)) = exp(-x * cos θ) into cosh.
  have hshift_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (x * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(x * Real.cos θ)) := by
    have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(x * Real.cos θ)) =
        ∫ θ in (Real.pi : ℝ)..(3 * Real.pi), Real.exp (x * Real.cos θ) := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun θ : ℝ => Real.exp (x * Real.cos θ)) Real.pi (a := 0) (b := 2 * Real.pi)
      have h0 : (0 : ℝ) + Real.pi = Real.pi := zero_add _
      have h2 : 2 * Real.pi + Real.pi = 3 * Real.pi := by ring
      rw [h0, h2] at hcomp
      rw [← hcomp]
      congr 1; ext θ; rw [Real.cos_add_pi]; ring_nf
    have h2 : ∫ θ in (Real.pi : ℝ)..(3 * Real.pi), Real.exp (x * Real.cos θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (x * Real.cos θ) := by
      have hper : Function.Periodic (fun θ : ℝ => Real.exp (x * Real.cos θ)) (2 * Real.pi) := by
        intro θ; simp [Real.cos_add_two_pi]
      have h := hper.intervalIntegral_add_eq Real.pi 0
      simpa [show Real.pi + 2 * Real.pi = 3 * Real.pi by ring] using h
    rw [h1, h2]
  have hcosh_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (x * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cosh (x * Real.cos θ) := by
    have hi1 : IntervalIntegrable (fun θ : ℝ => Real.exp (x * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hi2 : IntervalIntegrable (fun θ : ℝ => Real.exp (-(x * Real.cos θ))) volume 0
        (2 * Real.pi) := (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hadd := intervalIntegral.integral_add hi1 hi2
    have hdef : ∀ θ : ℝ, Real.cosh (x * Real.cos θ) =
        (1 / 2 : ℝ) * (Real.exp (x * Real.cos θ) + Real.exp (-(x * Real.cos θ))) := by
      intro θ; rw [Real.cosh_eq]; ring
    simp_rw [hdef]
    rw [intervalIntegral.integral_const_mul, hadd, ← hshift_eq]
    ring
  -- Step 2: Apply cosh_mul_le_quad pointwise and integrate 1 + cos^2(θ) * (cosh x - 1)
  have hcos2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 = Real.pi := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ => θ / 2 + Real.sin (2 * θ) / 4)
      (f' := fun θ : ℝ => (Real.cos θ) ^ 2)
      (a := 0) (b := 2 * Real.pi)
      (fun θ _ => by
        have hd1 : HasDerivAt (fun θ : ℝ => θ / 2) (1 / 2) θ := by
          simpa using (hasDerivAt_id θ).div_const 2
        have hd2 : HasDerivAt (fun θ : ℝ => Real.sin (2 * θ) / 4)
            (Real.cos (2 * θ) / 2) θ := by
          have hlin : HasDerivAt (fun θ : ℝ => 2 * θ) 2 θ := by
            simpa using (hasDerivAt_id θ).const_mul 2
          have hc := ((Real.hasDerivAt_sin (2 * θ)).comp θ hlin).div_const 4
          simpa using hc.congr_deriv (by ring)
        have htot := hd1.add hd2
        refine htot.congr_deriv ?_
        have hcos2t : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
        linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hftc]
    have hs1 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
          Real.sin_two_pi]
    rw [hs1]; simp
  have hquad_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 + (Real.cos θ) ^ 2 * (Real.cosh x - 1)) = Real.pi * (1 + Real.cosh x) := by
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun θ : ℝ => (Real.cos θ) ^ 2 * (Real.cosh x - 1)) volume 0
        (2 * Real.pi) := (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
        intervalIntegral.integral_mul_const, hcos2]
    simp only [sub_zero, smul_eq_mul, mul_one]
    ring
  have hle_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cosh (x * Real.cos θ) ≤
      Real.pi * (1 + Real.cosh x) := by
    rw [← hquad_int]
    exact intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun θ _ => cosh_mul_le_quad x (Real.cos θ) (Real.abs_cos_le_one θ))
  -- Step 3: (1 + cosh x) / 2 = cosh(x / 2)^2 ≤ exp(x^2 / 4)!
  have hcosh_half : (1 + Real.cosh x) / 2 = (Real.cosh (x / 2)) ^ 2 := by
    have h2 := Real.cosh_two_mul (x / 2)
    have hsq := Real.cosh_sq_sub_sinh_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2
    linarith
  have hsubg : (1 + Real.cosh x) / 2 ≤ Real.exp (x ^ 2 / 4) := by
    rw [hcosh_half]
    have h1 := cosh_le_exp_half_sq (x / 2)
    have h2 : (Real.cosh (x / 2)) ^ 2 ≤ (Real.exp ((x / 2) ^ 2 / 2)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (Real.cosh_pos _)) h1 2
    have h3 : (Real.exp ((x / 2) ^ 2 / 2)) ^ 2 = Real.exp (x ^ 2 / 4) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  rw [hcosh_int]
  have hmul := mul_le_mul_of_nonneg_left hle_int
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  have hsimp : (2 * Real.pi)⁻¹ * (Real.pi * (1 + Real.cosh x)) = (1 + Real.cosh x) / 2 := by
    field_simp [ne_of_gt hpi]
  linarith

/-- **Theorem 21b (Sub-Gaussian MGF Domination for Arbitrary Finite Prime Shells):**
For ANY finite set of positive primes `P` and ANY `β : ℝ`, the Steinhaus Euler product shell
`X_P = ∑_{p ∈ P} cos(θ_p) / √p` has Laplace transform dominated by the Gaussian of variance
`V_P = ∑_{p ∈ P} 1 / (2 * p)`. -/
theorem prime_shell_mgf_le_gaussian (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (β : ℝ) :
    ∏ p ∈ P, ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp ((β / Real.sqrt (p : ℝ)) * Real.cos θ)) ≤
      Real.exp ((β ^ 2 / 4) * ∑ p ∈ P, (1 / (p : ℝ))) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod ?_ ?_
  · intro p _
    have hpi : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
    exact mul_nonneg hpi (intervalIntegral.integral_nonneg (by positivity)
      (fun θ _ => le_of_lt (Real.exp_pos _)))
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp)
    have hstep := prime_cosine_bessel_subgaussian (β / Real.sqrt (p : ℝ))
    have hexp_eq : (β / Real.sqrt (p : ℝ)) ^ 2 / 4 = β ^ 2 / 4 * (1 / (p : ℝ)) := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hp_pos)]; ring
    rwa [hexp_eq] at hstep

/-! ## Section 6: Theorem 22 — Verification of Real Dyadic Prime Shells `P_1` and `P_2` -/

/-- Exact prime-shell variance of `P_1 = {2, 3, 5, 7}` (`e^0 < p ≤ e^2`): `247 / 420`. -/
def primeShell1Var : ℝ := (1 / 2) * (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7)

/-- Exact prime-shell variance of `P_2 = {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}`
(`e^2 < p ≤ e^4`). -/
def primeShell2Var : ℝ :=
  (1 / 2) * (1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 + 1 / 29 +
    1 / 31 + 1 / 37 + 1 / 41 + 1 / 43 + 1 / 47 + 1 / 53)

/-- **Theorem 22 (Real Prime Shells `P_1, P_2` Satisfy Theorem 20's Mertens Envelope):**
Proves `primeShell1Var = 247 / 420`, both `primeShell1Var` and `primeShell2Var` lie inside
`[(7/10)*sigma2, (7/4)*sigma2]`, and both cumulative Mertens deviations satisfy
`|Delta_k| ≤ 1/4`. -/
theorem real_prime_shells_1_2_verify_envelope :
    primeShell1Var = 247 / 420 ∧
    (7 / 10) * sigma2 ≤ primeShell1Var ∧ primeShell1Var ≤ (7 / 4) * sigma2 ∧
    (7 / 10) * sigma2 ≤ primeShell2Var ∧ primeShell2Var ≤ (7 / 4) * sigma2 ∧
    |primeShell1Var - sigma2| ≤ 1 / 4 ∧
    |(primeShell1Var + primeShell2Var) - 2 * sigma2| ≤ 1 / 4 := by
  have hs_gt := sigma2_gt
  have hs_lt := sigma2_lt
  have h1 : primeShell1Var = 247 / 420 := by unfold primeShell1Var; norm_num
  have h2_lo : (25216 / 100000 : ℝ) < primeShell2Var := by unfold primeShell2Var; norm_num
  have h2_hi : primeShell2Var < (25217 / 100000 : ℝ) := by unfold primeShell2Var; norm_num
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

end

end ZetaZeroCertificates.InhomogeneousPrimeMitosis
