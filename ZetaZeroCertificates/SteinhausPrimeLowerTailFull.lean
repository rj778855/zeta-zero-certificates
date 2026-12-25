/-
Exact Non-Gaussian Steinhaus Prime-Cosine Mitosis BRW: Full Lower Tail & Two-Sided Front (Lean 4)

Imports `ZetaZeroCertificates.SteinhausPrimeLowerTail` (Bessel/Riccati engine & Theorem 30)
and proves end-to-end with zero `sorry` and standard Mathlib axioms:
  - Theorem 31 (`steinhaus_prime_shell_bramson_lower_tail_diffusive`):
      Diffusive right-tail lower bound for `uPrime shells n` for all `n ≥ 145` and
      `1 ≤ y ≤ √(V_n - √(sigma2 * V_n))` under the Mertens + quartic (`cumPrimeQuartic ≤ 1/2`)
      envelope.
  - Theorem 32 (`steinhaus_prime_shell_bramson_front_lower_bound`):
      Uniform front lower bound `uPrime shells n ((n/2)*ln 2 + V_n - (3/4)*ln n + y) ≥ c_0 > 0`
      for all `n ≥ 1` and `y ≤ 0`.
  - Corollary 32b (`steinhaus_prime_shell_bramson_two_sided_front`):
      Complete two-sided non-Gaussian Steinhaus Bramson `- (3/4) ln n` front combining
      Module 10 (Theorem 28) with Theorems 31 and 32.
  - Theorem 33 (`real_steinhaus_shells_1_2_verify_quartic`):
      Certifies the real prime shells `P_1 = [2, 3, 5, 7]` and `P_2 = [11, ..., 53]`
      satisfy the quartic hypothesis `cumPrimeQuartic ≤ 1/2`.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic
public import ZetaZeroCertificates.SteinhausPrimeLowerTail

@[expose] public section

namespace ZetaZeroCertificates.SteinhausPrimeLowerTailFull

noncomputable section

open MeasureTheory Set Filter
open ZetaZeroCertificates.InhomogeneousPrimeMitosis
open ZetaZeroCertificates.InhomogeneousPrimeLowerTail
open ZetaZeroCertificates.SteinhausPrimeMitosis
open ZetaZeroCertificates.SteinhausPrimeLowerTail

/-! ## Section 1: Small-Step Gaussian Subsolution Surplus (`t ≥ 144`, `0 < r ≤ 3/4`, `A_F = 6`) -/

lemma sM_ge_132 {t : ℝ} (ht : 144 ≤ t) : 132 ≤ sM t := by
  have hu : 12 ≤ Real.sqrt t := by
    calc (12 : ℝ) = Real.sqrt 144 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (by linarith)
  unfold sM; nlinarith only [hu, hsq]

lemma vM_ge_45 {t : ℝ} (ht : 144 ≤ t) : 45 ≤ vM t := by
  unfold vM
  have hs := sM_ge_132 ht
  have h2 := sigma2_gt
  nlinarith only [hs, h2]

lemma deltaM_small_bounds {t r : ℝ} (ht : 144 ≤ t) (hr0 : 0 < r) (hr_hi : r ≤ 3 / 4) :
    0 < bM (t + r) - bM t ∧ bM (t + r) - bM t < (3 / 4) * (r / sM t) ∧
      bM (t + r) - bM t < r / 170 := by
  set u := Real.sqrt t
  set w := Real.sqrt (t + r)
  have hu12 : 12 ≤ u := by
    calc (12 : ℝ) = Real.sqrt 144 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = t + r := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = r := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos, hr0]
  have hwu_lt : w - u < r / 24 := by
    have : 24 < w + u := by nlinarith only [hu12, hwu_pos]
    nlinarith only [hwu_prod, this, hr0]
  set s0 := sM t
  set s1 := sM (t + r)
  have hs0_ge : 132 ≤ s0 := sM_ge_132 ht
  have hs0_pos : 0 < s0 := by linarith
  have hs1_diff : s1 - s0 = r - (w - u) := by dsimp only [s1, s0, sM, u, w]; ring
  have hs1_gt : s0 < s1 := by linarith
  have hs1_pos : 0 < s1 := by linarith
  have hd_eq : bM (t + r) - bM t = (3 / 4) * Real.log (s1 / s0) := by
    unfold bM; rw [Real.log_div (ne_of_gt hs1_pos) (ne_of_gt hs0_pos)]; ring
  have hd_pos : 0 < bM (t + r) - bM t := by
    rw [hd_eq]
    have h1 : 1 < s1 / s0 := (one_lt_div hs0_pos).mpr hs1_gt
    have := Real.log_pos h1
    linarith
  have hd_lt : bM (t + r) - bM t < (3 / 4) * (r / s0) := by
    rw [hd_eq]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
    have hsub : s1 / s0 - 1 = (r - (w - u)) / s0 := by
      rw [← hs1_diff]; field_simp [ne_of_gt hs0_pos]
    have hlt : (r - (w - u)) / s0 < r / s0 :=
      div_lt_div_of_pos_right (by linarith) hs0_pos
    linarith
  have hd_170 : bM (t + r) - bM t < r / 170 := by
    have h1 : r / s0 ≤ r / 132 := div_le_div_of_nonneg_left (le_of_lt hr0) (by norm_num) hs0_ge
    linarith
  exact ⟨hd_pos, hd_lt, hd_170⟩

/-- Small-step Term 1 log margin for ALL `t ≥ 144` and `0 < r ≤ 3/4`. -/
lemma term1_small_log_margin {t r : ℝ} (ht : 144 ≤ t) (hr0 : 0 < r) (hr_hi : r ≤ 3 / 4) :
    0 ≤ 5 * (1 / Real.sqrt t - 1 / Real.sqrt (t + r)) -
        (3 / 2) * Real.log ((sM t + r) / sM (t + r)) -
        (bM (t + r) - bM t) / (vM t + r * sigma2) -
        (bM (t + r) - bM t) ^ 2 / (2 * (vM t + r * sigma2)) := by
  set u := Real.sqrt t
  set w := Real.sqrt (t + r)
  have hu12 : 12 ≤ u := by
    calc (12 : ℝ) = Real.sqrt 144 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = t + r := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = r := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos, hr0]
  have hwu_lt : w - u < r / (2 * u) := by
    have : 2 * u < w + u := by linarith
    rw [lt_div_iff₀ (by positivity)]; nlinarith only [hwu_prod, this, hr0]
  have hw_le : w ≤ (25 / 24) * u := by
    have h1 : w - u < r / 24 := by
      have : 24 < w + u := by nlinarith only [hu12, hwu_pos]
      nlinarith only [hwu_prod, this, hr0]
    linarith
  set s0 := sM t
  set s1 := sM (t + r)
  set sp := s0 + r
  set vp := vM t + r * sigma2
  set delta := bM (t + r) - bM t
  have hs0_ge : 132 ≤ s0 := sM_ge_132 ht
  have hs0_pos : 0 < s0 := by linarith
  have hs1_pos : 0 < s1 := sM_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hvp_pos : 0 < vp := by linarith [vM_pos (by linarith : 16 ≤ t), mul_pos hr0 sigma2_pos]
  have hs1_ge : (11 / 12 : ℝ) * u ^ 2 ≤ s1 := by
    have hs1_eq : s1 = w ^ 2 - w := by dsimp only [s1, sM, w]; rw [hw_sq]
    rw [hs1_eq]
    have hw_ge : u ≤ w := by linarith
    have : (11 / 12 : ℝ) * u ^ 2 ≤ u ^ 2 - u := by nlinarith only [hu12]
    nlinarith only [this, hw_ge, hu12]
  have hsp_sub : sp - s1 = w - u := by dsimp only [sp, s0, s1, sM, u, w]; ring
  -- 1. Lower bound on 5*(1/u - 1/w): ≥ (5 / (2 * (25/24)^2)) * r / u^3 ≥ 2.2 * r / u^3
  have h_gain : (22 / 10 : ℝ) * (r / u ^ 3) ≤ 5 * (1 / u - 1 / w) := by
    have hid : 1 / u - 1 / w = r / (u * w * (w + u)) := by
      have : w - u = r / (w + u) := by
        rw [eq_div_iff (by positivity)]; exact hwu_prod
      calc 1 / u - 1 / w = (w - u) / (u * w) := by field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
        _ = (r / (w + u)) / (u * w) := by rw [this]
        _ = r / (u * w * (w + u)) := by field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
    rw [hid]
    have hden : u * w * (w + u) ≤ (25 / 24) * (49 / 24) * u ^ 3 := by
      have h1 : w + u ≤ (49 / 24) * u := by linarith
      have h2 : u * w ≤ (25 / 24) * u ^ 2 := by nlinarith only [hw_le, hu_pos]
      have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
      linarith [show (25 / 24 : ℝ) * u ^ 2 * ((49 / 24) * u) = (25 / 24) * (49 / 24) * u ^ 3 by ring]
    have hdiv := div_le_div_of_nonneg_left (le_of_lt hr0) (by positivity : 0 < u * w * (w + u)) hden
    have hnum : (22 / 10 : ℝ) * (r / u ^ 3) ≤ 5 * (r / ((25 / 24) * (49 / 24) * u ^ 3)) := by
      have hrew : 5 * (r / ((25 / 24 : ℝ) * (49 / 24) * u ^ 3)) = (2880 / 1225) * (r / u ^ 3) := by
        ring
      rw [hrew]; have : 0 < r / u ^ 3 := by positivity
      linarith
    linarith
  -- 2. Upper bound on (3/2)*log(sp/s1): ≤ (3/2)*(w-u)/s1 ≤ (3/4)*(r/u) / ((11/12)*u^2) = (9/11)*(r/u^3)
  have h_log : (3 / 2 : ℝ) * Real.log (sp / s1) ≤ (9 / 10) * (r / u ^ 3) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hsp_pos hs1_pos)
    have hsub : sp / s1 - 1 = (w - u) / s1 := by
      rw [← hsp_sub]; field_simp [ne_of_gt hs1_pos]
    have h2 : (w - u) / s1 ≤ (r / (2 * u)) / ((11 / 12) * u ^ 2) :=
      calc (w - u) / s1 ≤ (r / (2 * u)) / s1 :=
            div_le_div_of_nonneg_right (le_of_lt hwu_lt) (le_of_lt hs1_pos)
        _ ≤ (r / (2 * u)) / ((11 / 12) * u ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hs1_ge
    have h3 : (3 / 2 : ℝ) * ((r / (2 * u)) / ((11 / 12) * u ^ 2)) = (9 / 11) * (r / u ^ 3) := by
      field_simp [ne_of_gt hu_pos]; ring
    have hnn : 0 ≤ r / u ^ 3 := by positivity
    linarith
  -- 3. Upper bound on delta/vp + delta^2/(2*vp) ≤ (3/10) * (r/u^3)
  have ⟨hd_pos, hd_lt, hd_170⟩ := deltaM_small_bounds ht hr0 hr_hi
  have hs0_lb : (11 / 12 : ℝ) * u ^ 2 ≤ s0 := by
    have : s0 = u ^ 2 - u := by dsimp only [s0, sM, u]; rw [hu_sq]
    rw [this]; nlinarith only [hu12]
  have hvp_lb : (3 / 10 : ℝ) * u ^ 2 ≤ vp := by
    have hs2 := sigma2_gt
    have h1 : (3 / 10 : ℝ) * u ^ 2 ≤ sigma2 * s0 := by
      have := mul_le_mul (le_of_lt hs2) hs0_lb (by positivity) (by positivity)
      nlinarith only [this, sq_nonneg u]
    dsimp only [vp, vM, s0]; linarith [mul_pos hr0 sigma2_pos]
  have h_del : delta / vp + delta ^ 2 / (2 * vp) ≤ (4 / 10 : ℝ) * (r / u ^ 3) := by
    have hd_u2 : delta ≤ r / u ^ 2 := by
      have h1 : (3 / 4 : ℝ) * (r / s0) ≤ r / u ^ 2 := by
        have := div_le_div_of_nonneg_left (le_of_lt hr0) (by positivity : 0 < (11 / 12 : ℝ) * u ^ 2) hs0_lb
        have hrew : (3 / 4 : ℝ) * (r / ((11 / 12) * u ^ 2)) = (9 / 11) * (r / u ^ 2) := by
          field_simp [ne_of_gt hu_pos]; ring
        have hnn : 0 ≤ r / u ^ 2 := by positivity
        linarith
      linarith
    have hd_le1 : delta ≤ 1 / 100 := by linarith
    have hcomb : delta / vp + delta ^ 2 / (2 * vp) ≤ (11 / 10) * (delta / vp) := by
      have h1 : delta ^ 2 / (2 * vp) = (delta / 2) * (delta / vp) := by ring
      rw [h1]; have hnn : 0 ≤ delta / vp := by positivity
      nlinarith only [hd_le1, hnn]
    have hdiv : delta / vp ≤ (r / u ^ 2) / ((3 / 10) * u ^ 2) :=
      calc delta / vp ≤ (r / u ^ 2) / vp := div_le_div_of_nonneg_right hd_u2 (le_of_lt hvp_pos)
        _ ≤ (r / u ^ 2) / ((3 / 10) * u ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hvp_lb
    have h4 : (11 / 10 : ℝ) * ((r / u ^ 2) / ((3 / 10) * u ^ 2)) = (11 / 3) * (r / u ^ 4) := by
      field_simp [ne_of_gt hu_pos]
    have h5 : (11 / 3 : ℝ) * (r / u ^ 4) ≤ (11 / 36) * (r / u ^ 3) := by
      have hrew : r / u ^ 4 = (1 / u) * (r / u ^ 3) := by field_simp [ne_of_gt hu_pos]
      rw [hrew]
      have hu_inv : 1 / u ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hu12
      have hnn : 0 ≤ r / u ^ 3 := by positivity
      nlinarith only [hu_inv, hnn]
    have hnn : 0 ≤ r / u ^ 3 := by positivity
    have h45 : (11 / 10 : ℝ) * (delta / vp) ≤ (11 / 36) * (r / u ^ 3) := by linarith
    linarith
  have hnn : 0 ≤ r / u ^ 3 := by positivity
  linarith

/-- Small-step Term 1 pointwise bound for `t ≥ 144`, `0 < r ≤ 3/4`, `X > 0` with `5 / √t`. -/
lemma term1_small_pointwise {t r : ℝ} (ht : 144 ≤ t) (hr0 : 0 < r) (hr_hi : r ≤ 3 / 4)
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
  have hu12 : 12 ≤ u := by
    calc (12 : ℝ) = Real.sqrt 144 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = t + r := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = r := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos, hr0]
  have hs0_ge : 132 ≤ s0 := sM_ge_132 ht
  have hs0_pos : 0 < s0 := by linarith
  have hs1_pos : 0 < s1 := sM_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hv0_pos : 0 < v0 := vM_pos (by linarith : 16 ≤ t)
  have hv1_pos : 0 < v1 := vM_pos (by linarith)
  have hvs_pos : 0 < vs := mul_pos hr0 sigma2_pos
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
  have ⟨hd_pos, hd_lt, _⟩ := deltaM_small_bounds ht hr0 hr_hi
  have hd0_pos : 0 < r / s0 - delta := by
    have : 0 < r / s0 := div_pos hr0 hs0_pos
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
    have hm := term1_small_log_margin ht hr0 hr_hi
    have hR_ge1 : 1 ≤ Rtot :=
      Real.one_le_exp (by dsimp only [s0, s1, vp, v0, vs, delta, u, w] at *; linarith)
    nlinarith only [hR_ge1, hY0, hd0_pos]
  · -- Y < 0 (0 < X < 1/4): need Rtot * (Y + (r/s0 - delta)) ≥ Y, i.e., (Rtot - 1) * (-Y) ≤ Rtot * (r/s0 - delta)
    push Not at hY0
    have hY_lo : -(1 / 4 : ℝ) < Y := by dsimp only [Y]; linarith
    have hW_neg : W < 0 := by dsimp only [W, Y] at *; linarith
    have hW_sq_le : W ^ 2 ≤ 25 / 16 := by dsimp only [W, Y] at *; nlinarith only [hX, hY0]
    have hsp_gt : s1 < sp := by dsimp only [s1, sp, s0, sM, u, w]; linarith
    have hlog_pos : 0 < Real.log (sp / s1) := Real.log_pos ((one_lt_div hs1_pos).mpr hsp_gt)
    have hquad_ub : W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp) ≤
        (25 / 16 : ℝ) * (1 / (2 * v1) - 1 / (2 * vp)) := by
      have hrew : W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp) =
          (1 / (2 * v1) - 1 / (2 * vp)) * W ^ 2 + (delta / vp) * W - delta ^ 2 / (2 * vp) := by
        field_simp [ne_of_gt hv1_pos, ne_of_gt hvp_pos]; ring
      rw [hrew]
      have hp_pos : 0 < 1 / (2 * v1) - 1 / (2 * vp) := by
        rw [sub_pos]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have h1 : (1 / (2 * v1) - 1 / (2 * vp)) * W ^ 2 ≤ (25 / 16) * (1 / (2 * v1) - 1 / (2 * vp)) := by
        nlinarith only [hp_pos, hW_sq_le]
      have h2 : (delta / vp) * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt hW_neg)
      have h3 : 0 ≤ delta ^ 2 / (2 * vp) := by positivity
      linarith
    have hwu_le : w - u ≤ r / (2 * u) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hwu_prod, hwu_pos, hu_pos]
    have hE_ub : 5 * (1 / u - 1 / w) + (25 / 16) * (1 / (2 * v1) - 1 / (2 * vp)) ≤ 3 * r / u ^ 3 := by
      have h1 : 5 * (1 / u - 1 / w) ≤ 5 * r / (2 * u ^ 3) := by
        have heq : 1 / u - 1 / w = (w - u) / (u * w) := by field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
        rw [heq]
        have ha : (w - u) / (u * w) ≤ (r / (2 * u)) / (u * w) :=
          div_le_div_of_nonneg_right hwu_le (by positivity)
        have hb : (r / (2 * u)) / (u * w) ≤ r / (2 * u ^ 3) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : u ^ 2 ≤ u * w := by nlinarith only [hu_pos, hwu_pos]
          have : 2 * u ^ 3 ≤ 2 * u * (u * w) := by nlinarith only [this, hu_pos]
          nlinarith only [this, hr0]
        linarith [show 5 * (r / (2 * u ^ 3)) = 5 * r / (2 * u ^ 3) by ring]
      have h2 : (25 / 16 : ℝ) * (1 / (2 * v1) - 1 / (2 * vp)) ≤ r / (2 * u ^ 3) := by
        have hdiff : 1 / (2 * v1) - 1 / (2 * vp) = (w - u) / (2 * sigma2 * s1 * sp) := by
          have hsp_sub : sp - s1 = w - u := by dsimp only [sp, s0, s1, sM, u, w]; ring
          rw [hvp_eq]; change 1 / (2 * (sigma2 * s1)) - 1 / (2 * (sigma2 * sp)) = _
          rw [← hsp_sub]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hs1_pos, ne_of_gt hsp_pos]
        rw [hdiff]
        have hden : 2 * sigma2 * s0 * s0 ≤ 2 * sigma2 * s1 * sp := by
          have hs1_gt : s0 ≤ s1 := by
            have : s1 - s0 = r - (w - u) := by dsimp only [s1, s0, sM, u, w]; ring
            have hwu24 : w - u ≤ r / 24 := by
              have : 24 ≤ 2 * u := by linarith
              exact le_trans hwu_le (div_le_div_of_nonneg_left (le_of_lt hr0) (by norm_num) this)
            linarith
          have hsp_ge : s0 ≤ sp := by dsimp only [sp]; linarith
          have := mul_le_mul hs1_gt hsp_ge (le_of_lt hs0_pos) (le_of_lt hs1_pos)
          nlinarith only [this, sigma2_pos]
        have hs2_pos := sigma2_pos
        have ha : (w - u) / (2 * sigma2 * s1 * sp) ≤ (r / (2 * u)) / (2 * sigma2 * s0 * s0) :=
          calc (w - u) / (2 * sigma2 * s1 * sp)
              ≤ (r / (2 * u)) / (2 * sigma2 * s1 * sp) :=
                div_le_div_of_nonneg_right hwu_le (by positivity)
            _ ≤ (r / (2 * u)) / (2 * sigma2 * s0 * s0) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have hs0_lb : (3 / 4 : ℝ) * u ^ 2 ≤ s0 := by
          have : s0 = u ^ 2 - u := by dsimp only [s0, sM, u]; rw [hu_sq]
          rw [this]; nlinarith only [hu12]
        have hb : (25 / 16 : ℝ) * ((r / (2 * u)) / (2 * sigma2 * s0 * s0)) ≤ r / (2 * u ^ 3) := by
          rw [div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hs0_sq : (9 / 16 : ℝ) * u ^ 4 ≤ s0 * s0 := by nlinarith only [hs0_lb, hu_pos]
          have hs2 := sigma2_gt
          have hmul : (34657 / 100000 : ℝ) * ((9 / 16) * u ^ 4) ≤ sigma2 * (s0 * s0) :=
            mul_le_mul (le_of_lt hs2) hs0_sq (by positivity) (by positivity)
          have hu5 : 144 * u ^ 3 ≤ u ^ 5 := by
            have : 144 ≤ u ^ 2 := by nlinarith only [hu12]
            nlinarith only [this, pow_nonneg (le_of_lt hu_pos) 3]
          have hstep : (25 / 16 : ℝ) * (2 * u ^ 3) ≤
              4 * u * ((34657 / 100000) * ((9 / 16) * u ^ 4)) := by
            have hrew5 : 4 * u * ((34657 / 100000 : ℝ) * ((9 / 16) * u ^ 4)) =
                (4 * (34657 / 100000) * (9 / 16)) * u ^ 5 := by ring
            rw [hrew5]; nlinarith only [hu5, pow_nonneg (le_of_lt hu_pos) 3]
          have hstep_r := mul_le_mul_of_nonneg_left hstep (le_of_lt hr0)
          have hmul_r : r * (4 * u * ((34657 / 100000) * ((9 / 16) * u ^ 4))) ≤
              r * (4 * u * (sigma2 * (s0 * s0))) := by
            have : 0 ≤ r * (4 * u) := by positivity
            nlinarith only [hmul, this]
          linarith [show 25 / 16 * r * (2 * u ^ 3) = r * ((25 / 16) * (2 * u ^ 3)) by ring,
            show r * (2 * u * (2 * sigma2 * s0 * s0)) = r * (4 * u * (sigma2 * (s0 * s0))) by ring]
        linarith
      linarith [show 5 * r / (2 * u ^ 3) + r / (2 * u ^ 3) = 3 * r / u ^ 3 by ring]
    have hR_le : Rtot ≤ 1 + 4 * (r / s0 - delta) := by
      have harg_le : 5 * (1 / u - 1 / w) - (3 / 2) * Real.log (sp / s1) +
          (W ^ 2 / (2 * v1) - (W - delta) ^ 2 / (2 * vp)) ≤ 3 * r / u ^ 3 := by linarith
      have h3r_le : 3 * r / u ^ 3 ≤ 1 / 10 := by
        have hu3 : (1728 : ℝ) ≤ u ^ 3 := by
          have : 144 ≤ u ^ 2 := by nlinarith only [hu12]
          nlinarith only [hu12, this]
        calc 3 * r / u ^ 3 ≤ 3 * (3 / 4) / u ^ 3 :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ 3 * (3 / 4) / 1728 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu3
          _ ≤ 1 / 10 := by norm_num
      have hexp_le : Real.exp (3 * r / u ^ 3) - 1 ≤ (10 / 9) * (3 * r / u ^ 3) := by
        have h1 := exp_le_inv_one_sub (by linarith : 3 * r / u ^ 3 < 1)
        have hpos : 0 < 1 - 3 * r / u ^ 3 := by linarith
        have h2 : (1 - 3 * r / u ^ 3)⁻¹ - 1 = (3 * r / u ^ 3) / (1 - 3 * r / u ^ 3) := by
          have hpos3 : 0 < u ^ 3 - 3 * r := by
            have hu3_pos : 0 < u ^ 3 := by positivity
            have : 3 * r ≤ (1 / 10) * u ^ 3 := (div_le_iff₀ hu3_pos).mp h3r_le
            linarith
          field_simp [ne_of_gt hpos, ne_of_gt hpos3]; ring
        have h3 : (3 * r / u ^ 3) / (1 - 3 * r / u ^ 3) ≤ (10 / 9) * (3 * r / u ^ 3) := by
          rw [div_le_iff₀ hpos]; nlinarith only [h3r_le, show 0 ≤ 3 * r / u ^ 3 by positivity]
        linarith
      have h10_9 : (10 / 9 : ℝ) * (3 * r / u ^ 3) ≤ r / s0 := by
        have hs0_le : s0 ≤ u ^ 2 := by
          have : s0 = u ^ 2 - u := by dsimp only [s0, sM, u]; rw [hu_sq]
          linarith
        have h1 : r / u ^ 2 ≤ r / s0 := div_le_div_of_nonneg_left (le_of_lt hr0) hs0_pos hs0_le
        have h2 : (10 / 9 : ℝ) * (3 * r / u ^ 3) ≤ r / u ^ 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hu12, show 0 ≤ r * u ^ 2 by positivity]
        linarith
      have h4d : r / s0 ≤ 4 * (r / s0 - delta) := by linarith
      have hR_exp : Rtot ≤ Real.exp (3 * r / u ^ 3) := Real.exp_le_exp.mpr harg_le
      linarith
    have hR_pos : 0 < Rtot := Real.exp_pos _
    by_cases hR1 : 1 ≤ Rtot
    · nlinarith only [hR_le, hR1, hY_lo, hY0, hd0_pos]
    · push Not at hR1
      nlinarith only [hR_pos, hR1, hY0, hd0_pos]

/-- Small-step Term 2 pointwise bound for `t ≥ 144`, `0 < r ≤ 3/4`, `X > 0` with `5 / √t`. -/
lemma term2_small_pointwise {t r : ℝ} (ht : 144 ≤ t) (hr0 : 0 < r) (hr_hi : r ≤ 3 / 4)
    {X : ℝ} (hX : 0 < X) :
    (sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ * Real.exp (5 / Real.sqrt (t + r)) *
        (1 / 4) * Real.exp (-X) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r))) ≤
      (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
        ((1 / 4 : ℝ) * Real.sqrt (vM t / (vM t + r * sigma2)) *
          Real.exp (-(X - (bM (t + r) - bM t)) +
            (r * sigma2 / (vM t + r * sigma2)) * (X - (bM (t + r) - bM t) - 5 / 4) +
            (r * sigma2 / 2) * (vM t / (vM t + r * sigma2))) *
          Real.exp (-((X - (bM (t + r) - bM t) - 5 / 4) ^ 2) / (2 * (vM t + r * sigma2)))) := by
  set u := Real.sqrt t
  set w := Real.sqrt (t + r)
  have hu12 : 12 ≤ u := by
    calc (12 : ℝ) = Real.sqrt 144 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = t + r := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = r := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos, hr0]
  have hwu_lt : w - u < r / 24 := by
    have : 24 < w + u := by nlinarith only [hu12, hwu_pos]
    nlinarith only [hwu_prod, this, hr0]
  set s0 := sM t
  set s1 := sM (t + r)
  set sp := s0 + r
  set v0 := vM t
  set v1 := vM (t + r)
  set vs := r * sigma2
  set vp := v0 + vs
  set delta := bM (t + r) - bM t
  set W := X - 5 / 4
  have hs0_ge : 132 ≤ s0 := sM_ge_132 ht
  have hs0_pos : 0 < s0 := by linarith
  have hs1_pos : 0 < s1 := sM_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hv0_pos : 0 < v0 := vM_pos (by linarith : 16 ≤ t)
  have hv1_pos : 0 < v1 := vM_pos (by linarith)
  have hvs_pos : 0 < vs := mul_pos hr0 sigma2_pos
  have hvp_pos : 0 < vp := by linarith
  have hvp_eq : vp = sigma2 * sp := by dsimp only [vp, v0, vM, vs, sp, s0]; ring
  have hv1_lt_vp : v1 < vp := by
    rw [hvp_eq]; change sigma2 * s1 < sigma2 * sp
    have : s1 < sp := by dsimp only [s1, sp, s0, sM, u, w]; linarith
    nlinarith only [this, sigma2_pos]
  -- Prefactor ratio: (s1*√s1)⁻¹ ≤ (s0*√s0)⁻¹ * √(v0/vp)
  have hpref : (s1 * Real.sqrt s1)⁻¹ ≤ (s0 * Real.sqrt s0)⁻¹ * Real.sqrt (v0 / vp) := by
    have hrat : v0 / vp = s0 / sp := by
      rw [hvp_eq]; dsimp only [v0, vM, s0]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
    rw [hrat, Real.sqrt_div (le_of_lt hs0_pos)]
    have hsq_ge : s0 ^ 2 * sp ≤ s1 ^ 3 := by
      have hs1_lb : s0 + (7 / 8) * r ≤ s1 := by
        have : s1 = s0 + (r - (w - u)) := by dsimp only [s1, s0, sM, u, w]; ring
        linarith
      have h1 : (s0 + (7 / 8) * r) ^ 3 ≤ s1 ^ 3 := pow_le_pow_left₀ (by linarith) hs1_lb 3
      have h2 : s0 ^ 2 * (s0 + r) ≤ (s0 + (7 / 8) * r) ^ 3 := by
        nlinarith only [hs0_pos, hr0, sq_nonneg r, sq_nonneg s0]
      dsimp only [sp]; linarith
    have hrt : s0 * Real.sqrt sp ≤ s1 * Real.sqrt s1 := by
      have hsq : (s0 * Real.sqrt sp) ^ 2 ≤ (s1 * Real.sqrt s1) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hsp_pos), Real.sq_sqrt (le_of_lt hs1_pos)]
        nlinarith only [hsq_ge]
      nlinarith only [hsq, show 0 ≤ s0 * Real.sqrt sp by positivity,
        show 0 ≤ s1 * Real.sqrt s1 by positivity]
    have hrew : (s0 * Real.sqrt s0)⁻¹ * (Real.sqrt s0 / Real.sqrt sp) = (s0 * Real.sqrt sp)⁻¹ := by
      field_simp [ne_of_gt hs0_pos, ne_of_gt (Real.sqrt_pos.mpr hs0_pos),
        ne_of_gt (Real.sqrt_pos.mpr hsp_pos)]
    rw [hrew]; exact inv_anti₀ (by positivity) hrt
  have hamp : Real.exp (5 / w) ≤ Real.exp (5 / u) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) hu_pos (by linarith))
  -- Exponential gain ≥ 0 for ALL r > 0 when t ≥ 144!
  have ⟨hd_pos, _, hd_170⟩ := deltaM_small_bounds ht hr0 hr_hi
  have hexp_gain : 0 ≤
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
      have hlin := mul_le_mul_of_nonneg_left hW_lb (div_nonneg (le_of_lt hd_pos) (le_of_lt hvp_pos))
      have hsq_nn : 0 ≤ (1 / (2 * v1) - 1 / (2 * vp)) * W ^ 2 :=
        mul_nonneg (le_of_lt hp) (sq_nonneg W)
      linarith [show (delta / vp) * (-(5 / 4)) = -((5 / 4) * delta / vp) by ring]
    have hlinW : -(5 / 4) * (vs / vp) - (vs / vp) * delta ≤ (vs / vp) * (W - delta) := by
      have hW_lb : -(5 / 4 : ℝ) - delta ≤ W - delta := by dsimp only [W]; linarith
      have := mul_le_mul_of_nonneg_left hW_lb (div_nonneg (le_of_lt hvs_pos) (le_of_lt hvp_pos))
      linarith
    have hvp_ge : 45 ≤ vp := by linarith [vM_ge_45 ht, hvs_pos]
    have hvs_vp : vs / vp ≤ 1 / 50 := by
      rw [hvp_eq, show vs / (sigma2 * sp) = r / sp by
        dsimp only [vs]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]]
      rw [div_le_iff₀ hsp_pos]; dsimp only [sp]; linarith
    have h54_vp : 5 / (4 * vp) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hd_2vp : delta / (2 * vp) ≤ 1 / 100 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hdelta_part : 0 ≤ delta - (vs / vp) * delta - (5 / 4) * delta / vp - delta ^ 2 / (2 * vp) := by
      have hrew : delta - (vs / vp) * delta - (5 / 4) * delta / vp - delta ^ 2 / (2 * vp) =
          delta * (1 - vs / vp - 5 / (4 * vp) - delta / (2 * vp)) := by field_simp [ne_of_gt hvp_pos]
      rw [hrew]; exact mul_nonneg (le_of_lt hd_pos) (by linarith)
    have hmain_part : 0 ≤ (vs / 2) * (v0 / vp) - (5 / 4) * (vs / vp) := by
      have hrew : (vs / 2) * (v0 / vp) - (5 / 4) * (vs / vp) =
          r * ((sigma2 / 2) * s0 - 5 / 4) / sp := by
        rw [hvp_eq]; dsimp only [vs, v0, vM, s0]
        field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
      rw [hrew]
      have hs := sigma2_gt
      have : 0 ≤ (sigma2 / 2) * s0 - 5 / 4 := by nlinarith only [hs, hs0_ge]
      positivity
    linarith
  have hexp_le : Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1)) ≤
      Real.exp (-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp)) *
        Real.exp (-((W - delta) ^ 2) / (2 * vp)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]; linarith
  have hcomb1 : (s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) ≤
      (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) := by
    have hm := mul_le_mul hpref hamp (le_of_lt (Real.exp_pos _)) (by positivity)
    linarith [show (s0 * Real.sqrt s0)⁻¹ * Real.sqrt (v0 / vp) * Real.exp (5 / u) =
      (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) by ring]
  have hfinal := mul_le_mul hcomb1 hexp_le (by positivity) (by positivity)
  have hquarter := mul_le_mul_of_nonneg_left hfinal (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hW_arg : X - (bM (t + r) - bM t) - 5 / 4 = W - delta := by dsimp only [W, delta]; ring
  rw [hW_arg]
  linarith [show (1 / 4 : ℝ) * ((s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) *
        (Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1)))) =
      (s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) * (1 / 4) * Real.exp (-X) *
        Real.exp (-(W ^ 2) / (2 * v1)) by ring,
    show (1 / 4 : ℝ) * ((s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) *
        (Real.exp (-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp)) *
          Real.exp (-((W - delta) ^ 2) / (2 * vp)))) =
      (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) *
        ((1 / 4) * Real.sqrt (v0 / vp) *
          Real.exp (-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp)) *
          Real.exp (-((W - delta) ^ 2) / (2 * vp))) by ring]

/-! ## Section 2: `Fsub`, `Gcut`, `vSubS`, Cutoff Geometry & Single-Prime / Shell Steps -/

/-- Shifted-Gaussian subsolution factor with `A_F = 6` and quartic penalty `exp(-5 * Q)`. -/
def phiFS (t Q z : ℝ) : ℝ :=
  (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / Real.sqrt t - 5 * Q) *
    ((z + bM t - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t))) *
    Real.exp (-((z + bM t - 5 / 4) ^ 2) / (2 * vM t))

/-- Zero-drift Mertens subsolution `Fsub`. -/
def Fsub (t Δ Q z : ℝ) : ℝ :=
  Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * phiFS t Q z

/-- Shifted Module 10 cutoff supersolution `Gcut` (reuses `phiP t (z + 5)`). -/
def Gcut (t Δ z : ℝ) : ℝ :=
  (1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (phiP t (z + 5) / 80000)

/-- Truncated Steinhaus lower-tail subsolution `vSubS`. -/
def vSubS (eps t Δ Q z : ℝ) : ℝ :=
  if 0 < z + bM t then eps * max 0 (Fsub t Δ Q z - Gcut t Δ z) else 0

lemma vSubS_nonneg {eps : ℝ} (heps : 0 ≤ eps) (t Δ Q z : ℝ) : 0 ≤ vSubS eps t Δ Q z := by
  unfold vSubS; split_ifs
  · exact mul_nonneg heps (le_max_left _ _)
  · exact le_rfl

lemma vSubS_measurable (eps t Δ Q : ℝ) : Measurable (vSubS eps t Δ Q) := by
  unfold vSubS
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_id.add measurable_const)) ?_
    measurable_const
  exact measurable_const.mul (measurable_const.max
    ((Continuous.measurable (by unfold Fsub phiFS; fun_prop)).sub
      (Continuous.measurable (by unfold Gcut phiP; fun_prop))))

/-- Key sign property: for `Y ∈ [-1, 0]`, `(Y - 1/4) + (1/4) * exp(-Y) ≤ 0`. -/
lemma subKernel_factor_nonpos_on_neg_one {Y : ℝ} (hY_lo : -1 ≤ Y) (hY_hi : Y ≤ 0) :
    (Y - 1 / 4) + (1 / 4) * Real.exp (-Y) ≤ 0 := by
  set u := -Y
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hhalf : Real.exp (u / 2) ≤ (1 - u / 2)⁻¹ := exp_le_inv_one_sub (by linarith)
  have hsq : Real.exp u = (Real.exp (u / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h1 : Real.exp u ≤ ((1 - u / 2)⁻¹) ^ 2 := by
    rw [hsq]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hhalf 2
  have h2 : ((1 - u / 2)⁻¹) ^ 2 ≤ 1 + 4 * u := by
    have hpos : 0 < (1 - u / 2) ^ 2 := by nlinarith only [hu0, hu1]
    rw [inv_pow, inv_le_comm₀ hpos (by linarith)]
    have hid : (1 + 4 * u) * (1 - u / 2) ^ 2 - 1 = u * ((1 - u) * (3 - 3 * u / 4) + u ^ 2 / 4) := by
      ring
    have hnn : 0 ≤ u * ((1 - u) * (3 - 3 * u / 4) + u ^ 2 / 4) := by
      have ha : 0 ≤ (1 - u) * (3 - 3 * u / 4) := mul_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ u ^ 2 / 4 := by positivity
      nlinarith only [hu0, ha, hb]
    have hmul1 : 1 ≤ (1 + 4 * u) * (1 - u / 2) ^ 2 := by linarith
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  have h3 : Real.exp (-Y) ≤ 1 - 4 * Y := by dsimp only [u] at h1 h2; linarith
  linarith

/-- Helper: `bP t - bM t` bounds for `t ≥ 144` (recall `bM t = (3/4)*log(sM t) + 1`). -/
lemma bP_sub_bM_bounds {t : ℝ} (ht : 144 ≤ t) :
    -1 < bP t - bM t ∧ bP t - bM t < -(7 / 10) := by
  have hu12 : 12 ≤ Real.sqrt t := by
    calc (12 : ℝ) = Real.sqrt 144 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < Real.sqrt t := by linarith
  have hsM_ge : 132 ≤ sM t := sM_ge_132 ht
  have hsM_pos : 0 < sM t := by linarith
  have hsP_gt : sM t < sP t := by unfold sP sM; linarith
  have hsP_pos : 0 < sP t := by linarith
  have hdiff : bP t - bM t = (3 / 4) * Real.log (sP t / sM t) - 1 := by
    unfold bP bM; rw [Real.log_div (ne_of_gt hsP_pos) (ne_of_gt hsM_pos)]; ring
  refine ⟨?_, ?_⟩
  · rw [hdiff]; have := Real.log_pos ((one_lt_div hsM_pos).mpr hsP_gt); linarith
  · rw [hdiff]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hsP_pos hsM_pos)
    have hsub : sP t / sM t - 1 = 4 * Real.sqrt t / sM t := by
      have hsm_ne : t - Real.sqrt t ≠ 0 := ne_of_gt hsM_pos
      unfold sP sM; field_simp [hsm_ne]; ring
    have hrat : 4 * Real.sqrt t / sM t ≤ 4 / 11 := by
      rw [div_le_div_iff₀ hsM_pos (by norm_num)]
      have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (by linarith)
      unfold sM; nlinarith only [hu12, hsq]
    linarith

/-- Single-prime `Gcut` supersolution step (reuses Module 10 Theorem 27 + `smooth_gauss_step_le`). -/
lemma single_prime_Gcut_step_le {p : ℕ} (hp : 2 ≤ p) {t Δ : ℝ} (ht : 144 ≤ t) {z : ℝ}
    (hz : 0 < z + bM (t + 1 / (2 * (p : ℝ)) / sigma2)) :
    primeConv p (Gcut t Δ) (z + 1 / (p : ℝ)) ≤
      Real.exp (-(1 / (p : ℝ))) * Gcut (t + 1 / (2 * (p : ℝ)) / sigma2) Δ z := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set vp : ℝ := 1 / (2 * (p : ℝ))
  set r : ℝ := vp / sigma2
  have hvp_pos : 0 < vp := by dsimp only [vp]; positivity
  have hr0 : 0 < r := div_pos hvp_pos sigma2_pos
  have hr_hi : r ≤ 3 / 4 := by
    dsimp only [r, vp]; rw [div_le_iff₀ sigma2_pos]
    have h1 : 1 / (2 * (p : ℝ)) ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith only [h1, sigma2_gt]
  have h2vp : 2 * vp = 1 / (p : ℝ) := by dsimp only [vp]; field_simp [ne_of_gt hp_pos]
  have hr_s2 : r * sigma2 = vp := div_mul_cancel₀ vp (ne_of_gt sigma2_pos)
  have ht16 : 16 ≤ t := by linarith
  have hG_rew : ∀ y : ℝ, Gcut t Δ y =
      ((1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp 10 / 80000) *
        (Real.exp (-(2 * (y + 5))) * phiP t (y + 5)) := by
    intro y; unfold Gcut
    have : Real.exp 10 * Real.exp (-(2 * (y + 5))) = Real.exp (-(2 * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp (-(2 * y)) * (phiP t (y + 5) / 80000)
        = (1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * (Real.exp 10 * Real.exp (-(2 * (y + 5)))) *
            (phiP t (y + 5) / 80000) := by rw [this]
      _ = _ := by ring
  have hG_rew_t1 : Gcut (t + r) Δ z =
      ((1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp 10 / 80000) *
        (Real.exp (-(2 * (z + 5))) * phiP (t + r) (z + 5)) := by
    unfold Gcut
    have : Real.exp 10 * Real.exp (-(2 * (z + 5))) = Real.exp (-(2 * z)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (phiP (t + r) (z + 5) / 80000)
        = (1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * (Real.exp 10 * Real.exp (-(2 * (z + 5)))) *
            (phiP (t + r) (z + 5) / 80000) := by rw [this]
      _ = _ := by ring
  change primeConv p (Gcut t Δ) (z + 1 / (p : ℝ)) ≤ Real.exp (-(1 / (p : ℝ))) * Gcut (t + r) Δ z
  have hfun : Gcut t Δ = fun y => ((1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp 10 / 80000) *
      (fun u => Real.exp (-(2 * u)) * phiP t u) (y + 5) := by ext y; exact hG_rew y
  rw [hfun, primeConv_const_mul, hG_rew_t1]
  have htr : primeConv p (fun y => (fun u => Real.exp (-(2 * u)) * phiP t u) (y + 5)) (z + 1 / (p : ℝ)) =
      primeConv p (fun u => Real.exp (-(2 * u)) * phiP t u) ((z + 5) + 1 / (p : ℝ)) := by
    have := primeConv_translate p (fun u => Real.exp (-(2 * u)) * phiP t u) (-5) ((z + 5) + 1 / (p : ℝ))
    have h1 : ∀ y : ℝ, y - (-5 : ℝ) = y + 5 := fun y => by ring
    have h2 : (z + 5) + 1 / (p : ℝ) + (-5) = z + 1 / (p : ℝ) := by ring
    simp_rw [h1] at this; rw [h2] at this; exact this
  rw [htr]
  have hC_nn : 0 ≤ (1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp 10 / 80000 := by positivity
  have ⟨_, _, hd_170⟩ := deltaM_small_bounds ht hr0 hr_hi
  have hd_le_1p : bM (t + r) - bM t ≤ 1 / (p : ℝ) := by
    have : r / 170 ≤ 1 / (p : ℝ) := by
      dsimp only [r, vp]
      have hrew : 1 / (2 * (p : ℝ)) / sigma2 / 170 = 1 / (340 * sigma2 * (p : ℝ)) := by
        field_simp [ne_of_gt hp_pos, ne_of_gt sigma2_pos]; ring
      have hden_pos : 0 < 340 * sigma2 * (p : ℝ) := mul_pos (mul_pos (by norm_num) sigma2_pos) hp_pos
      rw [hrew, div_le_div_iff₀ hden_pos hp_pos]
      have hs := sigma2_gt; nlinarith only [hs, hp_pos]
    linarith
  have ⟨hbPM_lo, _⟩ := bP_sub_bM_bounds ht
  have hxc : 9 / 2 ≤ ((z + 5) + 1 / (p : ℝ)) + (bP t + 1 / 2) := by linarith
  have hvP_19 : (19 / 2 : ℝ) ≤ vP t := by linarith [vP_ge ht16]
  have hthm27 := steinhaus_single_prime_gauss_deriv_le hp hvP_19 (bP t + 1 / 2)
    ((z + 5) + 1 / (p : ℝ)) hxc
  have hphi_fac : ∀ y : ℝ, Real.exp (-(2 * y)) * phiP t y =
      (80000 * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / Real.sqrt t))) *
        (Real.exp (-(2 * y)) * (y + (bP t + 1 / 2)) *
          Real.exp (-((y + (bP t + 1 / 2)) ^ 2) / (2 * vP t))) := by
    intro y; unfold phiP; ring
  have hstep2 : primeConv p (fun u => Real.exp (-(2 * u)) * phiP t u) ((z + 5) + 1 / (p : ℝ)) ≤
      convVar vp (fun u => Real.exp (-(2 * u)) * phiP t u) ((z + 5) + 1 / (p : ℝ)) := by
    have hfun2 : (fun u => Real.exp (-(2 * u)) * phiP t u) =
        fun u => (80000 * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / Real.sqrt t))) *
          (Real.exp (-(2 * u)) * (u + (bP t + 1 / 2)) *
            Real.exp (-((u + (bP t + 1 / 2)) ^ 2) / (2 * vP t))) := by ext u; exact hphi_fac u
    rw [hfun2, primeConv_const_mul]
    have hcv_cm : convVar vp (fun u => (80000 * (sP t * Real.sqrt (sP t))⁻¹ *
          Real.exp (-(6 / Real.sqrt t))) *
          (Real.exp (-(2 * u)) * (u + (bP t + 1 / 2)) *
            Real.exp (-((u + (bP t + 1 / 2)) ^ 2) / (2 * vP t)))) ((z + 5) + 1 / (p : ℝ)) =
        (80000 * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / Real.sqrt t))) *
          convVar vp (fun u => Real.exp (-(2 * u)) * (u + (bP t + 1 / 2)) *
            Real.exp (-((u + (bP t + 1 / 2)) ^ 2) / (2 * vP t))) ((z + 5) + 1 / (p : ℝ)) := by
      unfold convVar; rw [← MeasureTheory.integral_const_mul]; congr 1; ext s; ring
    rw [hcv_cm]
    have hsP_pos := sP_pos ht16
    exact mul_le_mul_of_nonneg_left hthm27 (by positivity)
  have hstep3 : convVar vp (fun u => Real.exp (-(2 * u)) * phiP t u) ((z + 5) + 1 / (p : ℝ)) ≤
      Real.exp (-(1 / (p : ℝ))) * (Real.exp (-(2 * (z + 5))) * phiP (t + r) (z + 5)) := by
    rw [← h2vp, ← hr_s2]
    have hsm := smooth_gauss_step_le ht16 hr0 hr_hi (z + 5)
      (by
        have hle : sP t ≤ sP (t + r) := by
          unfold sP; linarith [Real.sqrt_le_sqrt (by linarith : t ≤ t + r)]
        have : bP t ≤ bP (t + r) := by
          unfold bP; linarith [Real.log_le_log (sP_pos ht16) hle]
        linarith)
    linarith [show Real.exp (-(2 * (r * sigma2))) * Real.exp (-(2 * (z + 5))) * phiP (t + r) (z + 5) =
      Real.exp (-(2 * (r * sigma2))) * (Real.exp (-(2 * (z + 5))) * phiP (t + r) (z + 5)) by ring]
  have hcomb := le_trans hstep2 hstep3
  have hfinal := mul_le_mul_of_nonneg_left hcomb hC_nn
  linarith [show ((1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp 10 / 80000) *
      (Real.exp (-(1 / (p : ℝ))) * (Real.exp (-(2 * (z + 5))) * phiP (t + r) (z + 5))) =
    Real.exp (-(1 / (p : ℝ))) *
      (((1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp 10 / 80000) *
        (Real.exp (-(2 * (z + 5))) * phiP (t + r) (z + 5))) by ring]

/-- Term 2 exponential-Gaussian component of `Fsub`. -/
def T2sub (t Δ Q z : ℝ) : ℝ :=
  Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹ *
    Real.exp (6 / Real.sqrt t - 5 * Q) * (1 / 4) * Real.exp (-(z + bM t)) *
    Real.exp (-((z + bM t - 5 / 4) ^ 2) / (2 * vM t))

lemma T2sub_pos {t : ℝ} (ht : 144 ≤ t) (Δ Q z : ℝ) : 0 < T2sub t Δ Q z := by
  unfold T2sub; have := sM_pos (by linarith : 16 ≤ t); positivity

/-- Exact cancellation `exp(-2 * z) * (sM t * √(sM t))⁻¹ = exp(-2 * (z + bM t))`. -/
lemma exp_neg_two_z_mul_sM_inv {t : ℝ} (ht : 16 ≤ t) (z : ℝ) :
    Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹ =
      Real.exp 2 * Real.exp (-(2 * (z + bM t))) := by
  have hs_pos : 0 < sM t := sM_pos ht
  have h1 : Real.exp (2 * bM t) = Real.exp 2 * (sM t * Real.sqrt (sM t)) := by
    unfold bM
    have ha : 2 * ((3 / 4 : ℝ) * Real.log (sM t) + 1) =
        2 + (Real.log (sM t) + (1 / 2) * Real.log (sM t)) := by ring
    rw [ha, Real.exp_add, Real.exp_add, Real.exp_log hs_pos]
    congr 2
    have hsq : (Real.exp ((1 / 2) * Real.log (sM t))) ^ 2 = sM t := by
      rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hs_pos
    rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq]
  have h2 : (sM t * Real.sqrt (sM t))⁻¹ = Real.exp 2 * Real.exp (-(2 * bM t)) := by
    rw [Real.exp_neg, h1]
    field_simp [ne_of_gt hs_pos, ne_of_gt (Real.sqrt_pos.mpr hs_pos), ne_of_gt (Real.exp_pos 2)]
  rw [h2, show Real.exp (-(2 * z)) * (Real.exp 2 * Real.exp (-(2 * bM t))) =
      Real.exp 2 * (Real.exp (-(2 * z)) * Real.exp (-(2 * bM t))) by ring, ← Real.exp_add]
  congr 2; ring

/-- Key quadratic dominance: `(vSubS eps t Δ Q z)^2 ≤ (180 * eps) * (eps * T2sub t Δ Q z)` for ALL `z`. -/
lemma vSubS_sq_le_T2sub {eps t Δ Q : ℝ} (heps : 0 ≤ eps) (ht : 144 ≤ t) (hΔ : |Δ| ≤ 1 / 4)
    (hQ : 0 ≤ Q) (z : ℝ) :
    (vSubS eps t Δ Q z) ^ 2 ≤ (180 * eps) * (eps * T2sub t Δ Q z) := by
  have hT2_nn : 0 ≤ T2sub t Δ Q z := le_of_lt (T2sub_pos ht Δ Q z)
  unfold vSubS
  split_ifs with hz
  · set X := z + bM t
    have hG_nn : 0 ≤ Gcut t Δ z := by
      unfold Gcut phiP
      have hsP := sP_pos (by linarith : 16 ≤ t)
      have ⟨hbPM, _⟩ := bP_sub_bM_bounds ht
      have harg : 0 < z + 5 + bP t + 1 / 2 := by dsimp only [X] at hz; linarith
      positivity
    have hF_nn : 0 ≤ Fsub t Δ Q z := by
      unfold Fsub phiFS
      have hsM := sM_pos (by linarith : 16 ≤ t)
      have hfac : 0 ≤ (X - 1 / 4) + (1 / 4) * Real.exp (-X) := by
        have := Real.add_one_le_exp (-X)
        linarith
      positivity
    have hmax_le : max 0 (Fsub t Δ Q z - Gcut t Δ z) ≤ Fsub t Δ Q z :=
      max_le hF_nn (by linarith)
    have hv_le : eps * max 0 (Fsub t Δ Q z - Gcut t Δ z) ≤ eps * Fsub t Δ Q z :=
      mul_le_mul_of_nonneg_left hmax_le heps
    have hsq_le : (eps * max 0 (Fsub t Δ Q z - Gcut t Δ z)) ^ 2 ≤ (eps * Fsub t Δ Q z) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg heps (le_max_left _ _)) hv_le 2
    -- Prove `Fsub^2 ≤ 180 * T2sub`
    have hF_sq : (Fsub t Δ Q z) ^ 2 ≤ 180 * T2sub t Δ Q z := by
      have hcancel := exp_neg_two_z_mul_sM_inv (by linarith : 16 ≤ t) z
      have hF_eq : Fsub t Δ Q z = Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
          Real.exp (-(2 * X)) * ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) *
          Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
        unfold Fsub phiFS; dsimp only [X]
        rw [show Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
              ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / Real.sqrt t - 5 * Q) *
                ((z + bM t - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t))) *
                Real.exp (-((z + bM t - 5 / 4) ^ 2) / (2 * vM t))) =
            (Real.exp (-(2 * Δ)) * Real.exp (6 / Real.sqrt t - 5 * Q)) *
              (Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹) *
              ((z + bM t - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t))) *
              Real.exp (-((z + bM t - 5 / 4) ^ 2) / (2 * vM t)) by ring]
        rw [hcancel]
        have he : Real.exp (-(2 * Δ)) * Real.exp (6 / Real.sqrt t - 5 * Q) *
            (Real.exp 2 * Real.exp (-(2 * (z + bM t)))) =
            Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) * Real.exp (-(2 * (z + bM t))) := by
          rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        rw [he]
      have hT2_eq : T2sub t Δ Q z = Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
          Real.exp (-(2 * X)) * (1 / 4) * Real.exp (-X) *
          Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
        unfold T2sub; dsimp only [X]
        rw [show Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹ *
              Real.exp (6 / Real.sqrt t - 5 * Q) * (1 / 4) * Real.exp (-(z + bM t)) *
              Real.exp (-((z + bM t - 5 / 4) ^ 2) / (2 * vM t)) =
            (Real.exp (-(2 * Δ)) * Real.exp (6 / Real.sqrt t - 5 * Q)) *
              (Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹) * (1 / 4) *
              Real.exp (-(z + bM t)) *
              Real.exp (-((z + bM t - 5 / 4) ^ 2) / (2 * vM t)) by ring]
        rw [hcancel]
        have he : Real.exp (-(2 * Δ)) * Real.exp (6 / Real.sqrt t - 5 * Q) *
            (Real.exp 2 * Real.exp (-(2 * (z + bM t)))) =
            Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) * Real.exp (-(2 * (z + bM t))) := by
          rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        rw [he]
      rw [hF_eq, hT2_eq]
      have hE0_le : Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) ≤ 22 := by
        have hΔ' : -Δ ≤ 1 / 4 := by linarith [(abs_le.mp hΔ).1]
        have hu12 : 12 ≤ Real.sqrt t := by
          calc (12 : ℝ) = Real.sqrt 144 := by
                rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
        have h6 : 6 / Real.sqrt t ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        have h1 : Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) ≤ Real.exp 1 * Real.exp 2 := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have he1 : Real.exp 1 < 28 / 10 := by linarith [exp_1_lt]
        have he2 : Real.exp 2 < 74 / 10 := exp_2_lt
        nlinarith only [h1, he1, he2, Real.exp_pos 1, Real.exp_pos 2]
      have hfac_le : (X - 1 / 4) + (1 / 4) * Real.exp (-X) ≤ X := by
        have : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have hfac_nn : 0 ≤ (X - 1 / 4) + (1 / 4) * Real.exp (-X) := by
        have := Real.add_one_le_exp (-X); linarith
      have hX2_exp : X ^ 2 * Real.exp (-X) ≤ 2 := by
        have h1 : X ^ 2 / 2 ≤ Real.exp X := by
          have := Real.sum_le_exp_of_nonneg (le_of_lt hz) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          nlinarith only [this, hz]
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos X)]; linarith
      have hG1 : Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith [vM_pos (by linarith : 16 ≤ t)]))
      have hsq_fac : ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) ^ 2 ≤ X ^ 2 :=
        pow_le_pow_left₀ hfac_nn hfac_le 2
      have hcomb : Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
            ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) ^ 2 * Real.exp (-X) *
            Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) ≤ 44 := by
        have h1 : ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) ^ 2 * Real.exp (-X) ≤ 2 :=
          le_trans (mul_le_mul_of_nonneg_right hsq_fac (le_of_lt (Real.exp_pos _))) hX2_exp
        have h2 : Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
              (((X - 1 / 4) + (1 / 4) * Real.exp (-X)) ^ 2 * Real.exp (-X)) ≤ 44 :=
          le_trans (mul_le_mul hE0_le h1 (by positivity) (by norm_num)) (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left hG1 (by positivity :
          0 ≤ Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
            ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) ^ 2 * Real.exp (-X))
        linarith
      have hbase_nn : 0 ≤ Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
          Real.exp (-(2 * X)) * Real.exp (-X) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hcomb hbase_nn
      have hlhs_eq : (Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) * Real.exp (-(2 * X)) *
            ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))) ^ 2 =
          (Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) * Real.exp (-(2 * X)) *
            Real.exp (-X) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))) *
          (Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
            ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) ^ 2 * Real.exp (-X) *
            Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))) := by
        have h4x : Real.exp (-(2 * X)) * Real.exp (-(2 * X)) = Real.exp (-(2 * X)) * Real.exp (-X) * Real.exp (-X) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hpow : (Real.exp (-(2 * X))) ^ 2 = Real.exp (-(2 * X)) * Real.exp (-X) * Real.exp (-X) := by
          rw [sq]; exact h4x
        calc _ = (Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2)) ^ 2 * (Real.exp (-(2 * X))) ^ 2 *
              ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) ^ 2 *
              (Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))) ^ 2 := by ring
          _ = _ := by rw [hpow]; ring
      rw [hlhs_eq]; linarith
    calc (eps * max 0 (Fsub t Δ Q z - Gcut t Δ z)) ^ 2
        ≤ (eps * Fsub t Δ Q z) ^ 2 := hsq_le
      _ = eps ^ 2 * (Fsub t Δ Q z) ^ 2 := by ring
      _ ≤ eps ^ 2 * (180 * T2sub t Δ Q z) := mul_le_mul_of_nonneg_left hF_sq (sq_nonneg eps)
      _ = (180 * eps) * (eps * T2sub t Δ Q z) := by ring
  · rw [sq, mul_zero]; positivity

/-- Jensen's inequality for `primeConv p` on `x ↦ x^2`. -/
lemma primeConv_jensen_sq (p : ℕ) {f : ℝ → ℝ} (hm : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ M) (x : ℝ) :
    (primeConv p f x) ^ 2 ≤ primeConv p (fun y => (f y) ^ 2) x := by
  set c := primeConv p f x
  have hsq_m : Measurable (fun y => (f y) ^ 2) := hm.pow_const 2
  have h_int1 := intervalIntegrable_prime hm hM h0 h1 p x
  have h_int2 := intervalIntegrable_prime hsq_m (sq_nonneg M) (fun y => sq_nonneg (f y))
    (fun y => pow_le_pow_left₀ (h0 y) (h1 y) 2) p x
  have hnn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (f (x - Real.cos θ / Real.sqrt (p : ℝ)) - c) ^ 2 := by
    refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
    exact intervalIntegral.integral_nonneg (by positivity) (fun θ _ => sq_nonneg _)
  have hexp : (fun θ : ℝ => (f (x - Real.cos θ / Real.sqrt (p : ℝ)) - c) ^ 2) =
      fun θ => (f (x - Real.cos θ / Real.sqrt (p : ℝ))) ^ 2 -
        (2 * c) * f (x - Real.cos θ / Real.sqrt (p : ℝ)) + c ^ 2 := by ext θ; ring
  rw [hexp, intervalIntegral.integral_add
        (h_int2.sub (h_int1.const_mul (2 * c))) intervalIntegrable_const,
      intervalIntegral.integral_sub h_int2 (h_int1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hnn
  have hpi : (2 * Real.pi)⁻¹ * (2 * Real.pi * c ^ 2) = c ^ 2 := by
    have : 2 * Real.pi ≠ 0 := by positivity
    field_simp [this]
  have hmean : (2 * Real.pi)⁻¹ * ((2 * c) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (x - Real.cos θ / Real.sqrt (p : ℝ))) = 2 * c ^ 2 := by
    have hc_def : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (x - Real.cos θ / Real.sqrt (p : ℝ)) = c := rfl
    calc (2 * Real.pi)⁻¹ * ((2 * c) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f (x - Real.cos θ / Real.sqrt (p : ℝ)))
        = 2 * c * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f (x - Real.cos θ / Real.sqrt (p : ℝ))) := by ring
      _ = 2 * c * c := by rw [hc_def]
      _ = 2 * c ^ 2 := by ring
  change c ^ 2 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (f (x - Real.cos θ / Real.sqrt (p : ℝ))) ^ 2
  linarith [show (2 * Real.pi)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        (f (x - Real.cos θ / Real.sqrt (p : ℝ))) ^ 2) -
        (2 * c) * (∫ θ in (0 : ℝ)..(2 * Real.pi), f (x - Real.cos θ / Real.sqrt (p : ℝ))) +
        2 * Real.pi * c ^ 2) =
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (f (x - Real.cos θ / Real.sqrt (p : ℝ))) ^ 2) -
      (2 * Real.pi)⁻¹ * ((2 * c) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (x - Real.cos θ / Real.sqrt (p : ℝ))) +
      (2 * Real.pi)⁻¹ * (2 * Real.pi * c ^ 2) by ring]

/-- Cutoff support bound: whenever `Fsub (t+r) Δ Q z > Gcut (t+r) Δ z`, `z + bM (t+r) ≤ 2 * vM t`. -/
lemma Fsub_gt_Gcut_imp_le_two_vM {t r Δ Q z : ℝ} (ht : 144 ≤ t) (hr0 : 0 < r) (hr_hi : r ≤ 3 / 4)
    (hQ : 0 ≤ Q) (hz : 0 < z + bM (t + r)) (hFG : Gcut (t + r) Δ z < Fsub (t + r) Δ Q z) :
    z + bM (t + r) ≤ 2 * vM t := by
  by_contra hgt
  push Not at hgt
  set t1 := t + r
  set X1 := z + bM t1
  set u1 := Real.sqrt t1
  have ht1 : 144 ≤ t1 := by dsimp only [t1]; linarith
  have hu12 : 12 ≤ u1 := by
    calc (12 : ℝ) = Real.sqrt 144 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u1 := Real.sqrt_le_sqrt ht1
  have hu1_pos : 0 < u1 := by linarith
  have hu1_sq : u1 ^ 2 = t1 := Real.sq_sqrt (by linarith)
  have hsM1_ge : 132 ≤ sM t1 := sM_ge_132 ht1
  have hsM1_pos : 0 < sM t1 := by linarith
  have hsP1_pos : 0 < sP t1 := sP_pos (by linarith : 16 ≤ t1)
  have hvM1_ge : 45 ≤ vM t1 := vM_ge_45 ht1
  have hvM1_pos : 0 < vM t1 := by linarith
  have hvP1_pos : 0 < vP t1 := vP_pos (by linarith : 16 ≤ t1)
  have ⟨hbPM_lo, hbPM_lt⟩ := bP_sub_bM_bounds ht1
  have hX1_pos : 0 < X1 := hz
  -- Show X1 ≥ (198 / 100) * vM t1
  have hX1_ge : (198 / 100 : ℝ) * vM t1 ≤ X1 := by
    have hsM_diff : sM t1 ≤ sM t + r := by
      unfold sM; dsimp only [t1]; linarith [Real.sqrt_le_sqrt (by linarith : t ≤ t + r)]
    have hsM_ge : 132 ≤ sM t := sM_ge_132 ht
    have hrat : (99 / 100 : ℝ) * sM t1 ≤ sM t := by linarith
    have hv_rat : (99 / 100 : ℝ) * vM t1 ≤ vM t := by
      unfold vM; nlinarith only [hrat, sigma2_pos]
    dsimp only [X1, t1] at hgt ⊢; linarith
  -- Prove Fsub t1 Δ Q z ≤ Gcut t1 Δ z, contradicting hFG
  unfold Fsub phiFS Gcut phiP at hFG
  -- Factor out exp(-2*Δ) * exp(-2*z) > 0
  have hpre_pos : 0 < Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) := by positivity
  have hcancel_G : (1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
        (80000 * (sP t1 * Real.sqrt (sP t1))⁻¹ * Real.exp (-(6 / u1)) *
          (z + 5 + bP t1 + 1 / 2) * Real.exp (-((z + 5 + bP t1 + 1 / 2) ^ 2) / (2 * vP t1)) / 80000) =
      (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z))) *
        ((1 / 250 : ℝ) * (sP t1 * Real.sqrt (sP t1))⁻¹ * Real.exp (-(6 / u1)) *
          (X1 + (bP t1 - bM t1) + 11 / 2) *
          Real.exp (-((X1 + (bP t1 - bM t1) + 11 / 2) ^ 2) / (2 * vP t1))) := by
    dsimp only [X1, u1]; ring
  have hcancel_F : Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
        ((sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (6 / u1 - 5 * Q) *
          ((X1 - 1 / 4) + (1 / 4) * Real.exp (-X1)) * Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * vM t1))) =
      (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z))) *
        ((sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (6 / u1 - 5 * Q) *
          ((X1 - 1 / 4) + (1 / 4) * Real.exp (-X1)) * Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * vM t1))) := rfl
  -- Bound prefactor ratio ≤ exp 8 and exponent gain ≥ 8
  have hratio_s : (sP t1 * Real.sqrt (sP t1)) / (sM t1 * Real.sqrt (sM t1)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsp_le : sP t1 ≤ (15 / 11) * sM t1 := by
      unfold sP sM; change t1 + 3 * u1 ≤ (15 / 11) * (t1 - u1)
      nlinarith only [hu12, hu1_sq]
    have hrt_le : Real.sqrt (sP t1) ≤ (13 / 11) * Real.sqrt (sM t1) := by
      have hsq : (Real.sqrt (sP t1)) ^ 2 ≤ ((13 / 11) * Real.sqrt (sM t1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hsP1_pos), Real.sq_sqrt (le_of_lt hsM1_pos)]
        nlinarith only [hsp_le, hsM1_pos]
      nlinarith only [hsq, Real.sqrt_nonneg (sP t1), Real.sqrt_nonneg (sM t1)]
    have hmul := mul_le_mul hsp_le hrt_le (Real.sqrt_nonneg _) (by positivity)
    nlinarith only [hmul, show 0 ≤ sM t1 * Real.sqrt (sM t1) by positivity]
  have hs_inv : (sM t1 * Real.sqrt (sM t1))⁻¹ ≤ 2 * (sP t1 * Real.sqrt (sP t1))⁻¹ := by
    rw [div_le_iff₀ (by positivity)] at hratio_s
    have h1 := inv_anti₀ (by positivity : 0 < sP t1 * Real.sqrt (sP t1)) hratio_s
    have h2 : (2 * (sM t1 * Real.sqrt (sM t1)))⁻¹ = (1 / 2) * (sM t1 * Real.sqrt (sM t1))⁻¹ := by
      rw [mul_inv]; ring
    linarith
  have hexp12 : Real.exp (6 / u1 - 5 * Q) ≤ 3 * Real.exp (-(6 / u1)) := by
    have h12 : 12 / u1 ≤ 1 := by rw [div_le_iff₀ hu1_pos]; linarith
    have h1 : Real.exp (6 / u1 - 5 * Q) = Real.exp (12 / u1 - 5 * Q) * Real.exp (-(6 / u1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have h2 : Real.exp (12 / u1 - 5 * Q) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp 1 ≤ 3 := by linarith [exp_1_lt]
    exact mul_le_mul_of_nonneg_right (le_trans h2 h3) (le_of_lt (Real.exp_pos _))
  have hfac_le : (X1 - 1 / 4) + (1 / 4) * Real.exp (-X1) ≤ X1 + (bP t1 - bM t1) + 11 / 2 := by
    have : Real.exp (-X1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hfac_nn : 0 ≤ (X1 - 1 / 4) + (1 / 4) * Real.exp (-X1) := by
    have := Real.add_one_le_exp (-X1); linarith
  -- Gaussian exponent difference ≥ 8
  have hE_ge8 : 8 ≤ (X1 - 5 / 4) ^ 2 / (2 * vM t1) -
      (X1 + (bP t1 - bM t1) + 11 / 2) ^ 2 / (2 * vP t1) := by
    have hX1_5 : (X1 + (bP t1 - bM t1) + 11 / 2) ^ 2 ≤ (X1 + 5) ^ 2 := by
      have : 0 ≤ X1 + (bP t1 - bM t1) + 11 / 2 := by linarith
      nlinarith only [this, hbPM_lt]
    have hstep1 : (X1 + (bP t1 - bM t1) + 11 / 2) ^ 2 / (2 * vP t1) ≤ (X1 + 5) ^ 2 / (2 * vP t1) :=
      div_le_div_of_nonneg_right hX1_5 (by positivity)
    suffices h : 8 ≤ (X1 - 5 / 4) ^ 2 / (2 * vM t1) - (X1 + 5) ^ 2 / (2 * vP t1) by linarith
    have hdiff_v : vP t1 - vM t1 = 4 * sigma2 * u1 := by
      unfold vP vM sP sM; dsimp only [u1]; ring
    have hrew : (X1 - 5 / 4) ^ 2 / (2 * vM t1) - (X1 + 5) ^ 2 / (2 * vP t1) =
        ((vP t1 - vM t1) * X1 ^ 2 - (5 / 2) * vP t1 * X1 - 10 * vM t1 * X1 +
          (25 / 16) * vP t1 - 25 * vM t1) / (2 * vM t1 * vP t1) := by
      field_simp [ne_of_gt hvM1_pos, ne_of_gt hvP1_pos]; ring
    rw [hrew, le_div_iff₀ (by positivity : 0 < 2 * vM t1 * vP t1)]
    have hvM_lt_vP : vM t1 ≤ vP t1 := by linarith [mul_pos sigma2_pos hu1_pos]
    have hlin_ub : (5 / 2) * vP t1 * X1 + 10 * vM t1 * X1 ≤ (25 / 2) * vP t1 * X1 := by
      nlinarith only [hvM_lt_vP, hX1_pos]
    -- Show (vP - vM) * X1 ≥ 24 * vP
    have hdom : 24 * vP t1 ≤ (vP t1 - vM t1) * X1 := by
      rw [hdiff_v]
      have hs2_pos : 0 < sigma2 := sigma2_pos
      have h4_pos : 0 < 4 * sigma2 * u1 := by positivity
      have h1 : (198 / 100 : ℝ) * (4 * sigma2 * u1 * vM t1) ≤ (4 * sigma2 * u1) * X1 := by
        nlinarith only [hX1_ge, h4_pos]
      have hsp_le : vP t1 ≤ (15 / 11) * vM t1 := by
        unfold vP vM sP sM; change sigma2 * (t1 + 3 * u1) ≤ (15 / 11) * (sigma2 * (t1 - u1))
        have : t1 + 3 * u1 ≤ (15 / 11) * (t1 - u1) := by nlinarith only [hu12, hu1_sq]
        nlinarith only [this, sigma2_pos]
      have hs2 := sigma2_gt
      have h2 : 24 * ((15 / 11) * vM t1) ≤ (198 / 100) * (4 * sigma2 * u1 * vM t1) := by
        have h3 : (24 * 15 / 11 : ℝ) ≤ (198 / 100) * (4 * sigma2 * u1) := by
          nlinarith only [hs2, hu12]
        nlinarith only [h3, hvM1_pos]
      nlinarith only [h1, h2, hsp_le]
    -- Therefore (vP - vM) * X1^2 - (25/2)*vP*X1 ≥ (11/24) * (vP - vM) * X1^2 ≥ 16 * vM * vP + 25 * vM!
    have hmain : 16 * vM t1 * vP t1 + 25 * vM t1 ≤ (11 / 24) * ((vP t1 - vM t1) * X1 ^ 2) := by
      have h1 : (11 / 24) * (24 * vP t1) * ((198 / 100) * vM t1) ≤
          (11 / 24) * ((vP t1 - vM t1) * X1) * X1 := by
        have hb : 0 ≤ (198 / 100 : ℝ) * vM t1 := by positivity
        have hdom_nn : 0 ≤ (11 / 24 : ℝ) * ((vP t1 - vM t1) * X1) := by nlinarith only [hdom, hvP1_pos]
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hdom (by norm_num : (0 : ℝ) ≤ 11 / 24))
          hX1_ge hb hdom_nn
        linarith
      have h2 : (11 / 24) * (24 * vP t1) * ((198 / 100) * vM t1) = (2178 / 100) * vM t1 * vP t1 := by
        ring
      have hvP_ge : 45 ≤ vP t1 := by linarith
      nlinarith only [h1, h2, hvM1_pos, hvP_ge]
    have hdomX : (25 / 2) * vP t1 * X1 ≤ (13 / 24) * ((vP t1 - vM t1) * X1 ^ 2) := by
      nlinarith only [hdom, hX1_pos, hvP1_pos]
    nlinarith only [hlin_ub, hdomX, hmain, hvP1_pos]
  have h1500_le_exp8 : (1500 : ℝ) ≤ Real.exp 8 := by
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 8
    norm_num at h2; linarith
  have hgauss_le : 1500 * Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * vM t1)) ≤
      Real.exp (-((X1 + (bP t1 - bM t1) + 11 / 2) ^ 2) / (2 * vP t1)) := by
    have h1 : Real.exp 8 * Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * vM t1)) ≤
        Real.exp (-((X1 + (bP t1 - bM t1) + 11 / 2) ^ 2) / (2 * vP t1)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; rw [neg_div, neg_div]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1500_le_exp8 (le_of_lt (Real.exp_pos (-((X1 - 5 / 4) ^ 2) / (2 * vM t1))))
    linarith
  -- Combine all factors to get Fsub ≤ Gcut
  have hbody : (sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (6 / u1 - 5 * Q) *
        ((X1 - 1 / 4) + (1 / 4) * Real.exp (-X1)) * Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * vM t1)) ≤
      (1 / 250 : ℝ) * (sP t1 * Real.sqrt (sP t1))⁻¹ * Real.exp (-(6 / u1)) *
        (X1 + (bP t1 - bM t1) + 11 / 2) *
        Real.exp (-((X1 + (bP t1 - bM t1) + 11 / 2) ^ 2) / (2 * vP t1)) := by
    have hX1_11_pos : 0 ≤ X1 + (bP t1 - bM t1) + 11 / 2 := by linarith
    have h1 := mul_le_mul hs_inv hexp12 (le_of_lt (Real.exp_pos _)) (by positivity)
    have h2 := mul_le_mul h1 hfac_le hfac_nn (by positivity)
    have h3 := mul_le_mul h2 hgauss_le (by positivity) (by positivity)
    linarith [show 2 * (sP t1 * Real.sqrt (sP t1))⁻¹ * (3 * Real.exp (-(6 / u1))) *
          (X1 + (bP t1 - bM t1) + 11 / 2) *
          Real.exp (-((X1 + (bP t1 - bM t1) + 11 / 2) ^ 2) / (2 * vP t1)) =
        1500 * ((1 / 250 : ℝ) * (sP t1 * Real.sqrt (sP t1))⁻¹ * Real.exp (-(6 / u1)) *
          (X1 + (bP t1 - bM t1) + 11 / 2) *
          Real.exp (-((X1 + (bP t1 - bM t1) + 11 / 2) ^ 2) / (2 * vP t1))) by ring,
      show (sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (6 / u1 - 5 * Q) *
          ((X1 - 1 / 4) + (1 / 4) * Real.exp (-X1)) *
          (1500 * Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * vM t1))) =
        1500 * ((sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (6 / u1 - 5 * Q) *
          ((X1 - 1 / 4) + (1 / 4) * Real.exp (-X1)) *
          Real.exp (-((X1 - 5 / 4) ^ 2) / (2 * vM t1))) by ring]
  have hfinal := mul_le_mul_of_nonneg_left hbody (le_of_lt hpre_pos)
  linarith [hcancel_G, hcancel_F]

/-- Bulk dominance: for `t ≥ 144`, `0 ≤ Q ≤ 1/2`, `1 ≤ z + bM t ≤ √(vM t)`,
`Gcut t Δ z ≤ (1 / 2) * Fsub t Δ Q z`. -/
lemma Gcut_le_half_Fsub_on_bulk {t Δ Q z : ℝ} (ht : 144 ≤ t) (hQ0 : 0 ≤ Q) (hQ_hi : Q ≤ 1 / 2)
    (hX_lo : 1 ≤ z + bM t) (hX_hi : z + bM t ≤ Real.sqrt (vM t)) :
    Gcut t Δ z ≤ (1 / 2) * Fsub t Δ Q z := by
  set X := z + bM t
  set u := Real.sqrt t
  have hu12 : 12 ≤ u := by
    calc (12 : ℝ) = Real.sqrt 144 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := by linarith
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hsM_pos : 0 < sM t := sM_pos (by linarith : 16 ≤ t)
  have hsP_pos : 0 < sP t := sP_pos (by linarith : 16 ≤ t)
  have hvM_pos : 0 < vM t := vM_pos (by linarith : 16 ≤ t)
  have hvP_pos : 0 < vP t := vP_pos (by linarith : 16 ≤ t)
  have ⟨hbPM_lo, hbPM_lt⟩ := bP_sub_bM_bounds ht
  unfold Gcut phiP Fsub phiFS
  have hpre_pos : 0 < Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) := by positivity
  -- Bound each factor:
  -- 1. (sP * √sP)⁻¹ ≤ (sM * √sM)⁻¹
  have hs_le : (sP t * Real.sqrt (sP t))⁻¹ ≤ (sM t * Real.sqrt (sM t))⁻¹ := by
    apply inv_anti₀ (by positivity)
    have h1 : sM t ≤ sP t := by unfold sM sP; linarith
    exact mul_le_mul h1 (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (le_of_lt hsP_pos)
  -- 2. exp(-6/u) ≤ 13 * exp(6/u - 5*Q)
  have hexp_le : Real.exp (-(6 / u)) ≤ 13 * Real.exp (6 / u - 5 * Q) := by
    have hrew : Real.exp (-(6 / u)) = Real.exp (5 * Q - 12 / u) * Real.exp (6 / u - 5 * Q) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    have h1 : Real.exp (5 * Q - 12 / u) ≤ Real.exp (5 / 2) := by
      have h12u : 0 < 12 / u := div_pos (by norm_num) hu_pos
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (5 / 2 : ℝ) ≤ 13 := by
      rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by ring, Real.exp_add]
      have he2 : Real.exp 2 < 74 / 10 := exp_2_lt
      have heh : Real.exp (1 / 2 : ℝ) ≤ (1 - 1 / 8 : ℝ)⁻¹ ^ 4 := by
        rw [show (1 / 2 : ℝ) = (4 : ℕ) * (1 / 8) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (exp_le_inv_one_sub (by norm_num)) 4
      norm_num at heh; nlinarith only [he2, heh, Real.exp_pos (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt (Real.exp_pos _))
  -- 3. (X + dB + 11/2) ≤ 8 * ((X - 1/4) + (1/4) * exp(-X))
  have hlin_le : X + (bP t - bM t) + 11 / 2 ≤ 8 * ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) := by
    have : 0 < Real.exp (-X) := Real.exp_pos _
    linarith
  -- 4. Gaussian ratio ≤ 7 / 6
  have hgauss_le : Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t)) ≤
      (7 / 6) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
    have h1 : (X - 5 / 4) ^ 2 / (2 * vM t) - (X + (bP t - bM t) + 11 / 2) ^ 2 / (2 * vP t) ≤ 1 / 7 := by
      have hX_sq : X ^ 2 ≤ vM t := by
        have := pow_le_pow_left₀ (by linarith) hX_hi 2
        rwa [Real.sq_sqrt (le_of_lt hvM_pos)] at this
      have ha : (X - 5 / 4) ^ 2 ≤ X ^ 2 := by nlinarith only [hX_lo]
      have hb : X ^ 2 ≤ (X + (bP t - bM t) + 11 / 2) ^ 2 := by nlinarith only [hX_lo, hbPM_lo]
      have hvP_le : vP t ≤ (15 / 11) * vM t := by
        unfold vP vM sP sM
        have : t + 3 * u ≤ (15 / 11) * (t - u) := by nlinarith only [hu12, hu_sq]
        nlinarith only [this, sigma2_pos]
      have hc : (11 / 15) * (X ^ 2 / (2 * vM t)) ≤ (X + (bP t - bM t) + 11 / 2) ^ 2 / (2 * vP t) := by
        calc (11 / 15) * (X ^ 2 / (2 * vM t)) = X ^ 2 / (2 * ((15 / 11) * vM t)) := by ring
          _ ≤ X ^ 2 / (2 * vP t) := div_le_div_of_nonneg_left (sq_nonneg X) (by positivity) (by linarith)
          _ ≤ (X + (bP t - bM t) + 11 / 2) ^ 2 / (2 * vP t) := div_le_div_of_nonneg_right hb (by positivity)
      have hd : (X - 5 / 4) ^ 2 / (2 * vM t) ≤ X ^ 2 / (2 * vM t) :=
        div_le_div_of_nonneg_right ha (by positivity)
      have he : X ^ 2 / (2 * vM t) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have h2 : Real.exp (1 / 7 : ℝ) ≤ 7 / 6 := by
      have := exp_le_inv_one_sub (by norm_num : (1 / 7 : ℝ) < 1)
      norm_num at this; exact this
    have h3 : Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t)) ≤
        Real.exp (1 / 7) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; rw [neg_div, neg_div]; linarith
    have h4 := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (-((X - 5 / 4) ^ 2) / (2 * vM t))))
    linarith
  have hfac_nn : 0 ≤ (X - 1 / 4) + (1 / 4) * Real.exp (-X) := by linarith [Real.exp_pos (-X)]
  have h1 := mul_le_mul hs_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
  have h2 := mul_le_mul h1 hlin_le (by linarith) (by positivity)
  have h3 := mul_le_mul h2 hgauss_le (le_of_lt (Real.exp_pos _)) (by positivity)
  have hcoef : (1 / 250 : ℝ) * (13 * 8 * (7 / 6)) ≤ 1 / 2 := by norm_num
  have hbody_nn : 0 ≤ (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / u - 5 * Q) *
      ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
    have : 0 ≤ (X - 1 / 4) + (1 / 4) * Real.exp (-X) := by linarith [Real.exp_pos (-X)]
    positivity
  have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 250)
  have h5 := mul_le_mul_of_nonneg_right hcoef hbody_nn
  have h6 : (1 / 250 : ℝ) * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / u)) *
        (X + (bP t - bM t) + 11 / 2) *
        Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t)) ≤
      (1 / 2) * ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / u - 5 * Q) *
        ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) *
        Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))) := by
    linarith [show (1 / 250 : ℝ) * ((sM t * Real.sqrt (sM t))⁻¹ * (13 * Real.exp (6 / u - 5 * Q)) *
          (8 * ((X - 1 / 4) + (1 / 4) * Real.exp (-X))) *
          ((7 / 6) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)))) =
        (1 / 250) * (13 * 8 * (7 / 6)) * ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / u - 5 * Q) *
          ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) *
          Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))) by ring,
      show (1 / 250 : ℝ) * ((sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / u)) *
          (X + (bP t - bM t) + 11 / 2) *
          Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t))) =
        (1 / 250) * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / u)) *
          (X + (bP t - bM t) + 11 / 2) *
          Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t)) by ring]
  have h7 := mul_le_mul_of_nonneg_left h6 (le_of_lt hpre_pos)
  have hrewL : (1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
        (80000 * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / u)) *
          (z + 5 + bP t + 1 / 2) * Real.exp (-((z + 5 + bP t + 1 / 2) ^ 2) / (2 * vP t)) / 80000) =
      (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z))) *
        ((1 / 250 : ℝ) * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / u)) *
          (X + (bP t - bM t) + 11 / 2) *
          Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t))) := by
    dsimp only [X, u]; ring
  have hrewR : (1 / 2 : ℝ) * (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
        ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / u - 5 * Q) *
          ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) *
          Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)))) =
      (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z))) *
        ((1 / 2 : ℝ) * ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / u - 5 * Q) *
          ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) *
          Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)))) := by ring
  dsimp only [X, u] at hrewL hrewR h7 ⊢; linarith

/-- Term 2 uniform `+ r / 10` surplus for ALL `t ≥ 144`, `0 < r ≤ 3/4`, `X > 0`. -/
lemma term2_small_surplus {t r : ℝ} (ht : 144 ≤ t) (hr0 : 0 < r) (hr_hi : r ≤ 3 / 4)
    {X : ℝ} (hX : 0 < X) :
    (1 + r / 10) * ((sM (t + r) * Real.sqrt (sM (t + r)))⁻¹ * Real.exp (5 / Real.sqrt (t + r)) *
        (1 / 4) * Real.exp (-X) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM (t + r)))) ≤
      (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
        ((1 / 4 : ℝ) * Real.sqrt (vM t / (vM t + r * sigma2)) *
          Real.exp (-(X - (bM (t + r) - bM t)) +
            (r * sigma2 / (vM t + r * sigma2)) * (X - (bM (t + r) - bM t) - 5 / 4) +
            (r * sigma2 / 2) * (vM t / (vM t + r * sigma2))) *
          Real.exp (-((X - (bM (t + r) - bM t) - 5 / 4) ^ 2) / (2 * (vM t + r * sigma2)))) := by
  -- Reuse exact same proof as term2_small_pointwise with `(vs/2)*(v0/vp) - (5/4)*(vs/vp) ≥ r/10`
  set u := Real.sqrt t
  set w := Real.sqrt (t + r)
  have hu12 : 12 ≤ u := by
    calc (12 : ℝ) = Real.sqrt 144 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = t + r := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = r := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos, hr0]
  have hwu_lt : w - u < r / 24 := by
    have : 24 < w + u := by nlinarith only [hu12, hwu_pos]
    nlinarith only [hwu_prod, this, hr0]
  set s0 := sM t
  set s1 := sM (t + r)
  set sp := s0 + r
  set v0 := vM t
  set v1 := vM (t + r)
  set vs := r * sigma2
  set vp := v0 + vs
  set delta := bM (t + r) - bM t
  set W := X - 5 / 4
  have hs0_ge : 132 ≤ s0 := sM_ge_132 ht
  have hs0_pos : 0 < s0 := by linarith
  have hs1_pos : 0 < s1 := sM_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hv0_pos : 0 < v0 := vM_pos (by linarith : 16 ≤ t)
  have hv1_pos : 0 < v1 := vM_pos (by linarith)
  have hvs_pos : 0 < vs := mul_pos hr0 sigma2_pos
  have hvp_pos : 0 < vp := by linarith
  have hvp_eq : vp = sigma2 * sp := by dsimp only [vp, v0, vM, vs, sp, s0]; ring
  have hv1_lt_vp : v1 < vp := by
    rw [hvp_eq]; change sigma2 * s1 < sigma2 * sp
    have : s1 < sp := by dsimp only [s1, sp, s0, sM, u, w]; linarith
    nlinarith only [this, sigma2_pos]
  have hpref : (s1 * Real.sqrt s1)⁻¹ ≤ (s0 * Real.sqrt s0)⁻¹ * Real.sqrt (v0 / vp) := by
    have hrat : v0 / vp = s0 / sp := by
      rw [hvp_eq]; dsimp only [v0, vM, s0]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
    rw [hrat, Real.sqrt_div (le_of_lt hs0_pos)]
    have hsq_ge : s0 ^ 2 * sp ≤ s1 ^ 3 := by
      have hs1_lb : s0 + (7 / 8) * r ≤ s1 := by
        have : s1 = s0 + (r - (w - u)) := by dsimp only [s1, s0, sM, u, w]; ring
        linarith
      have h1 : (s0 + (7 / 8) * r) ^ 3 ≤ s1 ^ 3 := pow_le_pow_left₀ (by linarith) hs1_lb 3
      have h2 : s0 ^ 2 * (s0 + r) ≤ (s0 + (7 / 8) * r) ^ 3 := by
        nlinarith only [hs0_pos, hr0, sq_nonneg r, sq_nonneg s0]
      dsimp only [sp]; linarith
    have hrt : s0 * Real.sqrt sp ≤ s1 * Real.sqrt s1 := by
      have hsq : (s0 * Real.sqrt sp) ^ 2 ≤ (s1 * Real.sqrt s1) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hsp_pos), Real.sq_sqrt (le_of_lt hs1_pos)]
        nlinarith only [hsq_ge]
      nlinarith only [hsq, show 0 ≤ s0 * Real.sqrt sp by positivity,
        show 0 ≤ s1 * Real.sqrt s1 by positivity]
    have hrew : (s0 * Real.sqrt s0)⁻¹ * (Real.sqrt s0 / Real.sqrt sp) = (s0 * Real.sqrt sp)⁻¹ := by
      field_simp [ne_of_gt hs0_pos, ne_of_gt (Real.sqrt_pos.mpr hs0_pos),
        ne_of_gt (Real.sqrt_pos.mpr hsp_pos)]
    rw [hrew]; exact inv_anti₀ (by positivity) hrt
  have hamp : Real.exp (5 / w) ≤ Real.exp (5 / u) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) hu_pos (by linarith))
  have ⟨hd_pos, _, hd_170⟩ := deltaM_small_bounds ht hr0 hr_hi
  have hexp_gain : r / 10 ≤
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
      have hlin := mul_le_mul_of_nonneg_left hW_lb (div_nonneg (le_of_lt hd_pos) (le_of_lt hvp_pos))
      have hsq_nn : 0 ≤ (1 / (2 * v1) - 1 / (2 * vp)) * W ^ 2 :=
        mul_nonneg (le_of_lt hp) (sq_nonneg W)
      linarith [show (delta / vp) * (-(5 / 4)) = -((5 / 4) * delta / vp) by ring]
    have hlinW : -(5 / 4) * (vs / vp) - (vs / vp) * delta ≤ (vs / vp) * (W - delta) := by
      have hW_lb : -(5 / 4 : ℝ) - delta ≤ W - delta := by dsimp only [W]; linarith
      have := mul_le_mul_of_nonneg_left hW_lb (div_nonneg (le_of_lt hvs_pos) (le_of_lt hvp_pos))
      linarith
    have hvp_ge : 45 ≤ vp := by linarith [vM_ge_45 ht, hvs_pos]
    have hvs_vp : vs / vp ≤ 1 / 50 := by
      rw [hvp_eq, show vs / (sigma2 * sp) = r / sp by
        dsimp only [vs]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]]
      rw [div_le_iff₀ hsp_pos]; dsimp only [sp]; linarith
    have h54_vp : 5 / (4 * vp) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hd_2vp : delta / (2 * vp) ≤ 1 / 100 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hdelta_part : 0 ≤ delta - (vs / vp) * delta - (5 / 4) * delta / vp - delta ^ 2 / (2 * vp) := by
      have hrew : delta - (vs / vp) * delta - (5 / 4) * delta / vp - delta ^ 2 / (2 * vp) =
          delta * (1 - vs / vp - 5 / (4 * vp) - delta / (2 * vp)) := by field_simp [ne_of_gt hvp_pos]
      rw [hrew]; exact mul_nonneg (le_of_lt hd_pos) (by linarith)
    have hmain_part : r / 10 ≤ (vs / 2) * (v0 / vp) - (5 / 4) * (vs / vp) := by
      have hrew : (vs / 2) * (v0 / vp) - (5 / 4) * (vs / vp) =
          r * ((sigma2 / 2) * s0 - 5 / 4) / sp := by
        rw [hvp_eq]; dsimp only [vs, v0, vM, s0]
        field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
      rw [hrew, le_div_iff₀ hsp_pos]
      have hs := sigma2_gt
      have hcoef : 0 ≤ (sigma2 / 2) * s0 - 5 / 4 - (1 / 10) * sp := by
        dsimp only [sp]; nlinarith only [hs, hs0_ge, hr_hi]
      nlinarith only [hcoef, hr0]
    linarith
  have hexp_le : (1 + r / 10) * (Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1))) ≤
      Real.exp (-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp)) *
        Real.exp (-((W - delta) ^ 2) / (2 * vp)) := by
    have h1 : 1 + r / 10 ≤ Real.exp (r / 10) := by linarith [Real.add_one_le_exp (r / 10)]
    have h2 : Real.exp (r / 10) * (Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1))) ≤
        Real.exp (-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp)) *
          Real.exp (-((W - delta) ^ 2) / (2 * vp)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; rw [neg_div, neg_div]; linarith
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1)))
    linarith
  have hcomb1 : (s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) ≤
      (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) := by
    have hm := mul_le_mul hpref hamp (le_of_lt (Real.exp_pos _)) (by positivity)
    linarith [show (s0 * Real.sqrt s0)⁻¹ * Real.sqrt (v0 / vp) * Real.exp (5 / u) =
      (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) by ring]
  have hfinal := mul_le_mul hcomb1 hexp_le (by positivity) (by positivity)
  have hquarter := mul_le_mul_of_nonneg_left hfinal (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hW_arg : X - (bM (t + r) - bM t) - 5 / 4 = W - delta := by dsimp only [W, delta]; ring
  rw [hW_arg]
  linarith [show (1 / 4 : ℝ) * ((s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) *
        ((1 + r / 10) * (Real.exp (-X) * Real.exp (-(W ^ 2) / (2 * v1))))) =
      (1 + r / 10) * ((s1 * Real.sqrt s1)⁻¹ * Real.exp (5 / w) * (1 / 4) * Real.exp (-X) *
        Real.exp (-(W ^ 2) / (2 * v1))) by ring,
    show (1 / 4 : ℝ) * ((s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) * Real.sqrt (v0 / vp) *
        (Real.exp (-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp)) *
          Real.exp (-((W - delta) ^ 2) / (2 * vp)))) =
      (s0 * Real.sqrt s0)⁻¹ * Real.exp (5 / u) *
        ((1 / 4) * Real.sqrt (v0 / vp) *
          Real.exp (-(X - delta) + (vs / vp) * (W - delta) + (vs / 2) * (v0 / vp)) *
          Real.exp (-((W - delta) ^ 2) / (2 * vp))) by ring]

/-- Uniform upper bound on `vSubS` (for integrability & monotonicity of `primeConv`). -/
lemma vSubS_le_const {eps t Δ Q : ℝ} (heps : 0 ≤ eps) (ht : 144 ≤ t) (hΔ : |Δ| ≤ 1 / 4)
    (hQ : 0 ≤ Q) (z : ℝ) : vSubS eps t Δ Q z ≤ 24 * eps := by
  unfold vSubS
  split_ifs with hz
  · set X := z + bM t
    have hG_nn : 0 ≤ Gcut t Δ z := by
      unfold Gcut phiP
      have hsP := sP_pos (by linarith : 16 ≤ t)
      have ⟨hbPM, _⟩ := bP_sub_bM_bounds ht
      have : 0 < z + 5 + bP t + 1 / 2 := by dsimp only [X] at hz; linarith
      positivity
    have hF_le : Fsub t Δ Q z ≤ 24 := by
      have hcancel := exp_neg_two_z_mul_sM_inv (by linarith : 16 ≤ t) z
      have hF_eq : Fsub t Δ Q z = Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
          (Real.exp (-(2 * X)) * ((X - 1 / 4) + (1 / 4) * Real.exp (-X))) *
          Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
        unfold Fsub phiFS; dsimp only [X]
        rw [show Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
              ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / Real.sqrt t - 5 * Q) *
                ((z + bM t - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t))) *
                Real.exp (-((z + bM t - 5 / 4) ^ 2) / (2 * vM t))) =
            (Real.exp (-(2 * Δ)) * Real.exp (6 / Real.sqrt t - 5 * Q)) *
              ((Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹) *
                ((z + bM t - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t)))) *
              Real.exp (-((z + bM t - 5 / 4) ^ 2) / (2 * vM t)) by ring]
        rw [hcancel]
        have he : Real.exp (-(2 * Δ)) * Real.exp (6 / Real.sqrt t - 5 * Q) *
            (Real.exp 2 * Real.exp (-(2 * (z + bM t))) *
              ((z + bM t - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t)))) =
            Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
              (Real.exp (-(2 * (z + bM t))) *
                ((z + bM t - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t)))) := by
          have h1 : Real.exp (-(2 * Δ)) * Real.exp (6 / Real.sqrt t - 5 * Q) * Real.exp 2 =
              Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← h1]; ring
        rw [he]
      rw [hF_eq]
      have hE0 : Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) ≤ 24 := by
        have hΔ' : -Δ ≤ 1 / 4 := by linarith [(abs_le.mp hΔ).1]
        have hu12 : 12 ≤ Real.sqrt t := by
          calc (12 : ℝ) = Real.sqrt 144 := by
                rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
        have h6 : 6 / Real.sqrt t ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        have h1 : Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) ≤ Real.exp 1 * Real.exp 2 := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have he1 : Real.exp 1 < 28 / 10 := by linarith [exp_1_lt]
        have he2 : Real.exp 2 < 74 / 10 := exp_2_lt
        nlinarith only [h1, he1, he2, Real.exp_pos 1, Real.exp_pos 2]
      have hfac : Real.exp (-(2 * X)) * ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) ≤ 1 := by
        have h1 : (X - 1 / 4) + (1 / 4) * Real.exp (-X) ≤ X := by
          linarith [Real.exp_le_one_iff.mpr (by linarith : -X ≤ 0)]
        have h2 : X ≤ Real.exp (2 * X) := by linarith [Real.add_one_le_exp (2 * X)]
        have h3 : Real.exp (-(2 * X)) * X ≤ 1 := by
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
        exact le_trans (mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))) h3
      have hG1 : Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
          (by linarith [vM_pos (by linarith : 16 ≤ t)]))
      have hfac_nn : 0 ≤ Real.exp (-(2 * X)) * ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) := by
        have : 0 ≤ (X - 1 / 4) + (1 / 4) * Real.exp (-X) := by linarith [Real.add_one_le_exp (-X)]
        positivity
      calc _ ≤ Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
              (Real.exp (-(2 * X)) * ((X - 1 / 4) + (1 / 4) * Real.exp (-X))) :=
            mul_le_of_le_one_right (mul_nonneg (le_of_lt (Real.exp_pos _)) hfac_nn) hG1
        _ ≤ 24 * 1 := mul_le_mul hE0 hfac hfac_nn (by norm_num)
        _ = 24 := by ring
    have hmax : max 0 (Fsub t Δ Q z - Gcut t Δ z) ≤ 24 := max_le (by norm_num) (by linarith)
    nlinarith only [hmax, heps]
  · linarith

set_option maxHeartbeats 600000 in
/-- **Single-Prime Steinhaus Subsolution Step with Exact Quadratic Surplus:**
For EVERY `p ≥ 2`, `t ≥ 144`, `|Δ| ≤ 1/4`, `Q ≥ 0`, `eps > 0`, and ALL `z : ℝ`:
`primeConv p (vSubS eps t Δ Q) (z + 1/p) ≥`
  `exp(-1/p) * (vSubS eps (t + r_p) Δ (Q + 1/p^2) z + (r_p / (1800 * eps)) * (vSubS ...)^2)`. -/
lemma single_prime_vSubS_step_ge {p : ℕ} (hp : 2 ≤ p) {eps t Δ Q : ℝ} (heps : 0 < eps)
    (ht : 144 ≤ t) (hΔ : |Δ| ≤ 1 / 4) (hQ : 0 ≤ Q) (z : ℝ) :
    Real.exp (-(1 / (p : ℝ))) *
        (vSubS eps (t + 1 / (2 * (p : ℝ)) / sigma2) Δ (Q + 1 / (p : ℝ) ^ 2) z +
          ((1 / (2 * (p : ℝ)) / sigma2) / (1800 * eps)) *
            (vSubS eps (t + 1 / (2 * (p : ℝ)) / sigma2) Δ (Q + 1 / (p : ℝ) ^ 2) z) ^ 2) ≤
      primeConv p (vSubS eps t Δ Q) (z + 1 / (p : ℝ)) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set vp : ℝ := 1 / (2 * (p : ℝ))
  set r : ℝ := vp / sigma2
  set t1 : ℝ := t + r
  set Q1 : ℝ := Q + 1 / (p : ℝ) ^ 2
  have hvp_pos : 0 < vp := by dsimp only [vp]; positivity
  have hr0 : 0 < r := div_pos hvp_pos sigma2_pos
  have hr_hi : r ≤ 3 / 4 := by
    dsimp only [r, vp]; rw [div_le_iff₀ sigma2_pos]
    have h1 : 1 / (2 * (p : ℝ)) ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith only [h1, sigma2_gt]
  have hr_s2 : r * sigma2 = vp := div_mul_cancel₀ vp (ne_of_gt sigma2_pos)
  have h2vp : 2 * vp = 1 / (p : ℝ) := by dsimp only [vp]; field_simp [ne_of_gt hp_pos]
  have ht1 : 144 ≤ t1 := by dsimp only [t1]; linarith
  have hQ1 : 0 ≤ Q1 := by dsimp only [Q1]; positivity
  have hconv_nn : 0 ≤ primeConv p (vSubS eps t Δ Q) (z + 1 / (p : ℝ)) :=
    (primeConv_bounds (vSubS_measurable eps t Δ Q) (by positivity : 0 ≤ 24 * eps)
      (vSubS_nonneg (le_of_lt heps) t Δ Q) (vSubS_le_const (le_of_lt heps) ht hΔ hQ) p _).1
  by_cases hz : 0 < z + bM t1
  · by_cases hFG : Gcut t1 Δ z < Fsub t1 Δ Q1 z
    · -- Non-trivial case: 0 < X1 ≤ 2 * vM t and Fsub > Gcut!
      have hX1_hi : z + bM t1 ≤ 2 * vM t :=
        Fsub_gt_Gcut_imp_le_two_vM ht hr0 hr_hi hQ1 hz hFG
      have h_v1_eq : vSubS eps t1 Δ Q1 z = eps * (Fsub t1 Δ Q1 z - Gcut t1 Δ z) := by
        unfold vSubS; rw [if_pos hz, max_eq_right (by linarith)]
      -- Step 1: Pointwise lower bound `eps * (Fsub t Δ Q y - Gcut t Δ y) ≤ vSubS eps t Δ Q y` for all θ
      have ⟨hd_pos, _, hd_170⟩ := deltaM_small_bounds ht hr0 hr_hi
      have hd_le_160p : bM t1 - bM t ≤ (1 / 60) / (p : ℝ) := by
        have : r / 170 ≤ (1 / 60) / (p : ℝ) := by
          dsimp only [r, vp]
          have hrew : 1 / (2 * (p : ℝ)) / sigma2 / 170 = 1 / (340 * sigma2 * (p : ℝ)) := by
            field_simp [ne_of_gt hp_pos, ne_of_gt sigma2_pos]; ring
          have hs := sigma2_gt
          have hden_pos : 0 < 340 * sigma2 * (p : ℝ) := by positivity
          rw [hrew, div_le_div_iff₀ hden_pos hp_pos]
          nlinarith only [hs, hp_pos]
        linarith
      have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
          eps * (Fsub t Δ Q (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)) -
            Gcut t Δ (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ))) ≤
          vSubS eps t Δ Q (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)) := by
        intro θ _
        set y := z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)
        unfold vSubS
        split_ifs with hy
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt heps)
        · push Not at hy
          -- Show -1 ≤ y + bM t ≤ 0, so Fsub t Δ Q y ≤ 0 and Gcut t Δ y ≥ 0!
          have hcos_le : Real.cos θ / Real.sqrt (p : ℝ) ≤ 1 / Real.sqrt 2 := by
            have hrt : Real.sqrt 2 ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hp_real
            calc Real.cos θ / Real.sqrt (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) :=
                  div_le_div_of_nonneg_right (Real.cos_le_one θ) (Real.sqrt_nonneg _)
              _ ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hrt
          have hrt2 : (1 / Real.sqrt 2 : ℝ) < 3 / 4 := by
            rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
            have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith only [hsq, Real.sqrt_nonneg 2]
          have hy_lo : -1 ≤ y + bM t := by
            have : y + bM t = (z + bM t1) - (bM t1 - bM t) + 1 / (p : ℝ) -
                Real.cos θ / Real.sqrt (p : ℝ) := by dsimp only [y]; ring
            have h1p : 0 < 1 / (p : ℝ) := by positivity
            linarith
          have hF_nonpos : Fsub t Δ Q y ≤ 0 := by
            unfold Fsub phiFS
            have hfac := subKernel_factor_nonpos_on_neg_one hy_lo hy
            have hsM := sM_pos (by linarith : 16 ≤ t)
            have hpos1 : 0 ≤ Real.exp (-(2 * Δ)) * Real.exp (-(2 * y)) := by positivity
            have hpos2 : 0 ≤ (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / Real.sqrt t - 5 * Q) := by
              positivity
            have hpos3 : 0 ≤ Real.exp (-((y + bM t - 5 / 4) ^ 2) / (2 * vM t)) :=
              le_of_lt (Real.exp_pos _)
            have h1 : (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / Real.sqrt t - 5 * Q) *
                ((y + bM t - 1 / 4) + (1 / 4) * Real.exp (-(y + bM t))) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hpos2 hfac
            have h2 := mul_nonpos_of_nonpos_of_nonneg h1 hpos3
            exact mul_nonpos_of_nonneg_of_nonpos hpos1 h2
          have hG_nn : 0 ≤ Gcut t Δ y := by
            unfold Gcut phiP
            have hsP := sP_pos (by linarith : 16 ≤ t)
            have ⟨hbPM, _⟩ := bP_sub_bM_bounds ht
            have harg : 0 < y + 5 + bP t + 1 / 2 := by linarith
            positivity
          nlinarith only [heps, hF_nonpos, hG_nn]
      have hstep1 : eps * (primeConv p (Fsub t Δ Q) (z + 1 / (p : ℝ)) -
            primeConv p (Gcut t Δ) (z + 1 / (p : ℝ))) ≤
          primeConv p (vSubS eps t Δ Q) (z + 1 / (p : ℝ)) := by
        have hrew : eps * (primeConv p (Fsub t Δ Q) (z + 1 / (p : ℝ)) -
              primeConv p (Gcut t Δ) (z + 1 / (p : ℝ))) =
            (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              eps * (Fsub t Δ Q (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)) -
                Gcut t Δ (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ))) := by
          unfold primeConv
          rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_sub
                (Continuous.intervalIntegrable (by unfold Fsub phiFS; fun_prop) _ _)
                (Continuous.intervalIntegrable (by unfold Gcut phiP; fun_prop) _ _)]
          ring
        rw [hrew]; unfold primeConv
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
        exact intervalIntegral.integral_mono_on (by positivity)
          (Continuous.intervalIntegrable (by unfold Fsub phiFS Gcut phiP; fun_prop) _ _)
          (intervalIntegrable_prime (vSubS_measurable eps t Δ Q) (by positivity : 0 ≤ 24 * eps)
            (vSubS_nonneg (le_of_lt heps) t Δ Q) (vSubS_le_const (le_of_lt heps) ht hΔ hQ) p _)
          hpt
      -- Step 2: Apply Theorem 30 to `primeConv p (Fsub t Δ Q) (z + 1/p)`
      have hxc_lo : (59 / 60) / (p : ℝ) ≤ (z + 1 / (p : ℝ)) + bM t := by
        have hrew : (z + 1 / (p : ℝ)) + bM t = (z + bM t1) - (bM t1 - bM t) + 1 / (p : ℝ) := by ring
        have h59 : (59 / 60 : ℝ) / (p : ℝ) = 1 / (p : ℝ) - (1 / 60) / (p : ℝ) := by ring
        rw [hrew, h59]; linarith
      have hxc_hi : (z + 1 / (p : ℝ)) + bM t ≤ 2 * vM t + 1 := by
        have h1p : 1 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
        have : (z + 1 / (p : ℝ)) + bM t = (z + bM t1) - (bM t1 - bM t) + 1 / (p : ℝ) := by ring
        rw [this]; linarith
      have hv40 : 40 ≤ vM t := by linarith [vM_ge_45 ht]
      have hthm30 := steinhaus_single_prime_subsol_ge hp hv40 (bM t) (z + 1 / (p : ℝ)) hxc_lo hxc_hi
      have hF_fac : ∀ y : ℝ, Fsub t Δ Q y =
          (Real.exp (-(2 * Δ)) * (sM t * Real.sqrt (sM t))⁻¹ *
            Real.exp (6 / Real.sqrt t - 5 * Q)) * subKernel (vM t) (bM t) y := by
        intro y; unfold Fsub phiFS subKernel hM; ring
      have hF_step : Real.exp (-(1 / (p : ℝ))) * (Fsub t1 Δ Q1 z + (r / 10) * T2sub t1 Δ Q1 z) ≤
          primeConv p (Fsub t Δ Q) (z + 1 / (p : ℝ)) := by
        have hfun : Fsub t Δ Q = fun y => (Real.exp (-(2 * Δ)) * (sM t * Real.sqrt (sM t))⁻¹ *
            Real.exp (6 / Real.sqrt t - 5 * Q)) * subKernel (vM t) (bM t) y := by
          ext y; exact hF_fac y
        rw [hfun, primeConv_const_mul]
        have hsM_pos : 0 < sM t := sM_pos (by linarith : 16 ≤ t)
        have h1 := mul_le_mul_of_nonneg_left hthm30
          (by positivity : 0 ≤ Real.exp (-(2 * Δ)) * (sM t * Real.sqrt (sM t))⁻¹ *
            Real.exp (6 / Real.sqrt t - 5 * Q))
        rw [convVar_subKernel_eq hp (vM_pos (by linarith : 16 ≤ t)) (bM t) (z + 1 / (p : ℝ))] at h1
        -- Rewrite the Gaussian output using `term1_small_pointwise` + `term2_small_surplus`!
        have harg_eq : z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) = (z + bM t1) - (bM t1 - bM t) := by ring
        have h1_2p : 1 / (2 * (p : ℝ)) = r * sigma2 := by dsimp only [r, vp]; rw [hr_s2]
        have hT1 := term1_small_pointwise ht hr0 hr_hi hz
        have hT2 := term2_small_surplus ht hr0 hr_hi hz
        have hexp_1 : Real.exp (1 / Real.sqrt t1) ≤ Real.exp (1 / Real.sqrt t) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num)
            (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by dsimp only [t1]; linarith)))
        have hexp_6t : Real.exp (6 / Real.sqrt t - 5 * Q) * Real.exp (-(5 / (p : ℝ) ^ 2)) =
            Real.exp (1 / Real.sqrt t) * Real.exp (-(5 * Q1)) * Real.exp (5 / Real.sqrt t) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [Q1]; ring
        have hexp_6t1 : Real.exp (6 / Real.sqrt t1 - 5 * Q1) =
            Real.exp (1 / Real.sqrt t1) * Real.exp (-(5 * Q1)) * Real.exp (5 / Real.sqrt t1) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hexp_z : Real.exp (-(2 * (z + 1 / (p : ℝ))) + 1 / (p : ℝ)) =
            Real.exp (-(1 / (p : ℝ))) * Real.exp (-(2 * z)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsum_T := add_le_add hT1 hT2
        have hsum_nn : 0 ≤ (sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (5 / Real.sqrt t1) *
              (z + bM t1 - 1 / 4) * Real.exp (-((z + bM t1 - 5 / 4) ^ 2) / (2 * vM t1)) +
            (1 + r / 10) * ((sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (5 / Real.sqrt t1) *
              (1 / 4) * Real.exp (-(z + bM t1)) *
              Real.exp (-((z + bM t1 - 5 / 4) ^ 2) / (2 * vM t1))) := by
          have hfac : 0 ≤ (z + bM t1 - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t1)) := by
            linarith [Real.add_one_le_exp (-(z + bM t1))]
          have hs1 := sM_pos (by linarith : 16 ≤ t1)
          have hterm_nn : 0 ≤ (sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (5 / Real.sqrt t1) *
              ((z + bM t1 - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t1))) *
              Real.exp (-((z + bM t1 - 5 / 4) ^ 2) / (2 * vM t1)) := by positivity
          have hextra_nn : 0 ≤ (r / 10) * ((sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (5 / Real.sqrt t1) *
              (1 / 4) * Real.exp (-(z + bM t1)) *
              Real.exp (-((z + bM t1 - 5 / 4) ^ 2) / (2 * vM t1))) := by positivity
          linarith
        have hmul_e1 := mul_le_mul hexp_1 hsum_T hsum_nn (le_of_lt (Real.exp_pos _))
        have hmul_all := mul_le_mul_of_nonneg_left hmul_e1
          (by positivity : 0 ≤ Real.exp (-(1 / (p : ℝ))) * Real.exp (-(2 * Δ)) *
            Real.exp (-(2 * z)) * Real.exp (-(5 * Q1)))
        -- Match both sides algebraically
        have hL : Real.exp (-(1 / (p : ℝ))) * (Fsub t1 Δ Q1 z + (r / 10) * T2sub t1 Δ Q1 z) =
            Real.exp (-(1 / (p : ℝ))) * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
              Real.exp (-(5 * Q1)) * (Real.exp (1 / Real.sqrt t1) *
                ((sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (5 / Real.sqrt t1) *
                  (z + bM t1 - 1 / 4) * Real.exp (-((z + bM t1 - 5 / 4) ^ 2) / (2 * vM t1)) +
                (1 + r / 10) * ((sM t1 * Real.sqrt (sM t1))⁻¹ * Real.exp (5 / Real.sqrt t1) *
                  (1 / 4) * Real.exp (-(z + bM t1)) *
                  Real.exp (-((z + bM t1 - 5 / 4) ^ 2) / (2 * vM t1))))) := by
          unfold Fsub phiFS T2sub; rw [hexp_6t1]; ring
        have hR : Real.exp (-(2 * Δ)) * (sM t * Real.sqrt (sM t))⁻¹ *
              Real.exp (6 / Real.sqrt t - 5 * Q) *
              (Real.exp (-(5 / (p : ℝ) ^ 2)) *
                (Real.exp (-(2 * (z + 1 / (p : ℝ))) + 1 / (p : ℝ)) *
                  ((vM t / (vM t + 1 / (2 * (p : ℝ)))) * Real.sqrt (vM t / (vM t + 1 / (2 * (p : ℝ)))) *
                    (z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 1 / 4 + 1 / (2 * (p : ℝ)) / vM t) *
                    Real.exp (-((z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) ^ 2) /
                      (2 * (vM t + 1 / (2 * (p : ℝ))))) +
                  1 / 4 * Real.sqrt (vM t / (vM t + 1 / (2 * (p : ℝ)))) *
                    Real.exp (-(z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ)) +
                      1 / (2 * (p : ℝ)) / (vM t + 1 / (2 * (p : ℝ))) *
                        (z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) +
                      1 / (2 * (p : ℝ)) / 2 * (vM t / (vM t + 1 / (2 * (p : ℝ))))) *
                    Real.exp (-((z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) ^ 2) /
                      (2 * (vM t + 1 / (2 * (p : ℝ)))))))) =
            Real.exp (-(1 / (p : ℝ))) * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
              Real.exp (-(5 * Q1)) * (Real.exp (1 / Real.sqrt t) *
                ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
                  ((vM t / (vM t + r * sigma2)) * Real.sqrt (vM t / (vM t + r * sigma2)) *
                    (z + bM t1 - (bM t1 - bM t) - 1 / 4 + r * sigma2 / vM t) *
                    Real.exp (-((z + bM t1 - (bM t1 - bM t) - 5 / 4) ^ 2) / (2 * (vM t + r * sigma2)))) +
                (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (5 / Real.sqrt t) *
                  (1 / 4 * Real.sqrt (vM t / (vM t + r * sigma2)) *
                    Real.exp (-(z + bM t1 - (bM t1 - bM t)) +
                      r * sigma2 / (vM t + r * sigma2) * (z + bM t1 - (bM t1 - bM t) - 5 / 4) +
                      r * sigma2 / 2 * (vM t / (vM t + r * sigma2))) *
                    Real.exp (-((z + bM t1 - (bM t1 - bM t) - 5 / 4) ^ 2) / (2 * (vM t + r * sigma2)))))) := by
          rw [harg_eq, h1_2p, hexp_z]
          have htmp : Real.exp (-(2 * Δ)) * (sM t * Real.sqrt (sM t))⁻¹ *
                Real.exp (6 / Real.sqrt t - 5 * Q) * (Real.exp (-(5 / (p : ℝ) ^ 2)) *
                (Real.exp (-(1 / (p : ℝ))) * Real.exp (-(2 * z)) *
                  ((vM t / (vM t + r * sigma2)) * Real.sqrt (vM t / (vM t + r * sigma2)) *
                    (z + bM t1 - (bM t1 - bM t) - 1 / 4 + r * sigma2 / vM t) *
                    Real.exp (-((z + bM t1 - (bM t1 - bM t) - 5 / 4) ^ 2) / (2 * (vM t + r * sigma2))) +
                  1 / 4 * Real.sqrt (vM t / (vM t + r * sigma2)) *
                    Real.exp (-(z + bM t1 - (bM t1 - bM t)) +
                      r * sigma2 / (vM t + r * sigma2) * (z + bM t1 - (bM t1 - bM t) - 5 / 4) +
                      r * sigma2 / 2 * (vM t / (vM t + r * sigma2))) *
                    Real.exp (-((z + bM t1 - (bM t1 - bM t) - 5 / 4) ^ 2) / (2 * (vM t + r * sigma2)))))) =
              Real.exp (-(1 / (p : ℝ))) * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
                (Real.exp (6 / Real.sqrt t - 5 * Q) * Real.exp (-(5 / (p : ℝ) ^ 2))) *
                ((sM t * Real.sqrt (sM t))⁻¹ *
                  ((vM t / (vM t + r * sigma2)) * Real.sqrt (vM t / (vM t + r * sigma2)) *
                    (z + bM t1 - (bM t1 - bM t) - 1 / 4 + r * sigma2 / vM t) *
                    Real.exp (-((z + bM t1 - (bM t1 - bM t) - 5 / 4) ^ 2) / (2 * (vM t + r * sigma2))) +
                  1 / 4 * Real.sqrt (vM t / (vM t + r * sigma2)) *
                    Real.exp (-(z + bM t1 - (bM t1 - bM t)) +
                      r * sigma2 / (vM t + r * sigma2) * (z + bM t1 - (bM t1 - bM t) - 5 / 4) +
                      r * sigma2 / 2 * (vM t / (vM t + r * sigma2))) *
                    Real.exp (-((z + bM t1 - (bM t1 - bM t) - 5 / 4) ^ 2) / (2 * (vM t + r * sigma2))))) := by
            ring
          rw [htmp, hexp_6t]; ring
        have h1_conv : Real.exp (-(2 * (z + 1 / (p : ℝ)))) *
              Real.exp (-((z + 1 / (p : ℝ) + bM t - 5 / 4) ^ 2) / (2 * vM t)) *
              (((1 + 1 / (2 * (p : ℝ) * vM t)) * Real.sqrt (1 + 1 / (2 * (p : ℝ) * vM t)))⁻¹ *
                (z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 1 / 4 + 1 / (2 * (p : ℝ) * vM t)) *
                Real.exp ((2 + (z + 1 / (p : ℝ) + bM t - 5 / 4) / vM t) ^ 2 * (1 / (p : ℝ)) /
                  (4 * (1 + 1 / (2 * (p : ℝ) * vM t)))) +
              1 / 4 * Real.exp (-(z + 1 / (p : ℝ) + bM t)) *
                (Real.sqrt (1 + 1 / (2 * (p : ℝ) * vM t)))⁻¹ *
                Real.exp ((3 + (z + 1 / (p : ℝ) + bM t - 5 / 4) / vM t) ^ 2 * (1 / (p : ℝ)) /
                  (4 * (1 + 1 / (2 * (p : ℝ) * vM t))))) =
            Real.exp (-(2 * (z + 1 / (p : ℝ))) + 1 / (p : ℝ)) *
              ((vM t / (vM t + 1 / (2 * (p : ℝ)))) * Real.sqrt (vM t / (vM t + 1 / (2 * (p : ℝ)))) *
                (z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 1 / 4 + 1 / (2 * (p : ℝ)) / vM t) *
                Real.exp (-((z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) ^ 2) /
                  (2 * (vM t + 1 / (2 * (p : ℝ))))) +
              1 / 4 * Real.sqrt (vM t / (vM t + 1 / (2 * (p : ℝ)))) *
                Real.exp (-(z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ)) +
                  1 / (2 * (p : ℝ)) / (vM t + 1 / (2 * (p : ℝ))) *
                    (z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) +
                  1 / (2 * (p : ℝ)) / 2 * (vM t / (vM t + 1 / (2 * (p : ℝ))))) *
                Real.exp (-((z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) ^ 2) /
                  (2 * (vM t + 1 / (2 * (p : ℝ)))))) := by
          have hvM_pos : 0 < vM t := vM_pos (by linarith : 16 ≤ t)
          have hvp_pos' : 0 < vM t + 1 / (2 * (p : ℝ)) := by positivity
          have hrat1 : (1 + 1 / (2 * (p : ℝ) * vM t))⁻¹ = vM t / (vM t + 1 / (2 * (p : ℝ))) := by
            field_simp [ne_of_gt hvM_pos, ne_of_gt hp_pos, ne_of_gt hvp_pos']
          have hrat_rt : (Real.sqrt (1 + 1 / (2 * (p : ℝ) * vM t)))⁻¹ =
              Real.sqrt (vM t / (vM t + 1 / (2 * (p : ℝ)))) := by
            rw [← Real.sqrt_inv, hrat1]
          have h2pv : 1 / (2 * (p : ℝ) * vM t) = 1 / (2 * (p : ℝ)) / vM t := by ring
          have hexp_t1 : -(2 * (z + 1 / (p : ℝ))) +
                (-((z + 1 / (p : ℝ) + bM t - 5 / 4) ^ 2) / (2 * vM t) +
                (2 + (z + 1 / (p : ℝ) + bM t - 5 / 4) / vM t) ^ 2 * (1 / (p : ℝ)) /
                  (4 * (1 + 1 / (2 * (p : ℝ) * vM t)))) =
              -(2 * (z + 1 / (p : ℝ))) + 1 / (p : ℝ) +
                (-((z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) ^ 2) /
                  (2 * (vM t + 1 / (2 * (p : ℝ))))) := by
            have h1_pos : 0 < 1 + 1 / (2 * (p : ℝ) * vM t) := by positivity
            field_simp [ne_of_gt hvM_pos, ne_of_gt hp_pos, ne_of_gt hvp_pos', ne_of_gt h1_pos]; ring
          have hexp_t2 : -(2 * (z + 1 / (p : ℝ))) +
                (-((z + 1 / (p : ℝ) + bM t - 5 / 4) ^ 2) / (2 * vM t) +
                (-(z + 1 / (p : ℝ) + bM t) +
                (3 + (z + 1 / (p : ℝ) + bM t - 5 / 4) / vM t) ^ 2 * (1 / (p : ℝ)) /
                  (4 * (1 + 1 / (2 * (p : ℝ) * vM t))))) =
              -(2 * (z + 1 / (p : ℝ))) + 1 / (p : ℝ) +
                ((-(z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ)) +
                  1 / (2 * (p : ℝ)) / (vM t + 1 / (2 * (p : ℝ))) *
                    (z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) +
                  1 / (2 * (p : ℝ)) / 2 * (vM t / (vM t + 1 / (2 * (p : ℝ))))) +
                (-((z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) ^ 2) /
                  (2 * (vM t + 1 / (2 * (p : ℝ)))))) := by
            have h1_pos : 0 < 1 + 1 / (2 * (p : ℝ) * vM t) := by positivity
            field_simp [ne_of_gt hvM_pos, ne_of_gt hp_pos, ne_of_gt hvp_pos', ne_of_gt h1_pos]; ring
          rw [mul_inv, hrat1, hrat_rt, h2pv]
          have hL1 : Real.exp (-(2 * (z + 1 / (p : ℝ)))) *
                Real.exp (-((z + 1 / (p : ℝ) + bM t - 5 / 4) ^ 2) / (2 * vM t)) *
                Real.exp ((2 + (z + 1 / (p : ℝ) + bM t - 5 / 4) / vM t) ^ 2 * (1 / (p : ℝ)) /
                  (4 * (1 + 1 / (2 * (p : ℝ) * vM t)))) =
              Real.exp (-(2 * (z + 1 / (p : ℝ))) + 1 / (p : ℝ)) *
                Real.exp (-((z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) ^ 2) /
                  (2 * (vM t + 1 / (2 * (p : ℝ))))) := by
            rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hexp_t1]
          have hL2 : Real.exp (-(2 * (z + 1 / (p : ℝ)))) *
                Real.exp (-((z + 1 / (p : ℝ) + bM t - 5 / 4) ^ 2) / (2 * vM t)) *
                Real.exp (-(z + 1 / (p : ℝ) + bM t)) *
                Real.exp ((3 + (z + 1 / (p : ℝ) + bM t - 5 / 4) / vM t) ^ 2 * (1 / (p : ℝ)) /
                  (4 * (1 + 1 / (2 * (p : ℝ) * vM t)))) =
              Real.exp (-(2 * (z + 1 / (p : ℝ))) + 1 / (p : ℝ)) *
                Real.exp (-(z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ)) +
                  1 / (2 * (p : ℝ)) / (vM t + 1 / (2 * (p : ℝ))) *
                    (z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) +
                  1 / (2 * (p : ℝ)) / 2 * (vM t / (vM t + 1 / (2 * (p : ℝ))))) *
                Real.exp (-((z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 5 / 4) ^ 2) /
                  (2 * (vM t + 1 / (2 * (p : ℝ))))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; linarith [hexp_t2]
          calc _ = vM t / (vM t + 1 / (2 * (p : ℝ))) * Real.sqrt (vM t / (vM t + 1 / (2 * (p : ℝ)))) *
                (z + 1 / (p : ℝ) + bM t - 1 / (p : ℝ) - 1 / 4 + 1 / (2 * (p : ℝ)) / vM t) *
                (Real.exp (-(2 * (z + 1 / (p : ℝ)))) *
                  Real.exp (-((z + 1 / (p : ℝ) + bM t - 5 / 4) ^ 2) / (2 * vM t)) *
                  Real.exp ((2 + (z + 1 / (p : ℝ) + bM t - 5 / 4) / vM t) ^ 2 * (1 / (p : ℝ)) /
                    (4 * (1 + 1 / (2 * (p : ℝ) * vM t))))) +
              1 / 4 * Real.sqrt (vM t / (vM t + 1 / (2 * (p : ℝ)))) *
                (Real.exp (-(2 * (z + 1 / (p : ℝ)))) *
                  Real.exp (-((z + 1 / (p : ℝ) + bM t - 5 / 4) ^ 2) / (2 * vM t)) *
                  Real.exp (-(z + 1 / (p : ℝ) + bM t)) *
                  Real.exp ((3 + (z + 1 / (p : ℝ) + bM t - 5 / 4) / vM t) ^ 2 * (1 / (p : ℝ)) /
                    (4 * (1 + 1 / (2 * (p : ℝ) * vM t))))) := by ring
            _ = _ := by rw [hL1, hL2]; ring
        rw [h1_conv] at h1
        exact le_trans (le_of_eq hL) (le_trans hmul_all (le_trans (le_of_eq hR.symm) h1))
      -- Step 3: Subtract `single_prime_Gcut_step_le` and replace `(r/10) * eps * T2sub` with `(r/(1800*eps)) * vSubS^2`!
      have hG_step := single_prime_Gcut_step_le hp ht (Δ := Δ) hz
      have hT2_sq := vSubS_sq_le_T2sub (le_of_lt heps) ht1 hΔ hQ1 z
      have hsq_bound : (r / (1800 * eps)) * (vSubS eps t1 Δ Q1 z) ^ 2 ≤
          eps * ((r / 10) * T2sub t1 Δ Q1 z) := by
        have h1 := mul_le_mul_of_nonneg_left hT2_sq (by positivity : 0 ≤ r / (1800 * eps))
        have hrew : (r / (1800 * eps)) * ((180 * eps) * (eps * T2sub t1 Δ Q1 z)) =
            eps * ((r / 10) * T2sub t1 Δ Q1 z) := by
          field_simp [ne_of_gt heps]; ring
        linarith
      have hdiff := mul_le_mul_of_nonneg_left (sub_le_sub hF_step hG_step) (le_of_lt heps)
      have hcomb : Real.exp (-(1 / (p : ℝ))) *
            (eps * (Fsub t1 Δ Q1 z - Gcut t1 Δ z) + eps * ((r / 10) * T2sub t1 Δ Q1 z)) ≤
          primeConv p (vSubS eps t Δ Q) (z + 1 / (p : ℝ)) := by
        linarith [show eps * (Real.exp (-(1 / (p : ℝ))) * (Fsub t1 Δ Q1 z + (r / 10) * T2sub t1 Δ Q1 z) -
              Real.exp (-(1 / (p : ℝ))) * Gcut t1 Δ z) =
            Real.exp (-(1 / (p : ℝ))) *
              (eps * (Fsub t1 Δ Q1 z - Gcut t1 Δ z) + eps * ((r / 10) * T2sub t1 Δ Q1 z)) by ring]
      rw [h_v1_eq]
      have hfinal := mul_le_mul_of_nonneg_left (add_le_add_left hsq_bound (eps * (Fsub t1 Δ Q1 z - Gcut t1 Δ z)))
        (le_of_lt (Real.exp_pos (-(1 / (p : ℝ)))))
      rw [h_v1_eq] at hfinal
      linarith
    · -- Fsub ≤ Gcut ⇒ vSubS = 0
      have hv0 : vSubS eps t1 Δ Q1 z = 0 := by
        unfold vSubS; rw [if_pos hz, max_eq_left (by linarith)]; ring
      change Real.exp (-(1 / (p : ℝ))) * (vSubS eps t1 Δ Q1 z + (r / (1800 * eps)) * (vSubS eps t1 Δ Q1 z) ^ 2) ≤ _
      rw [hv0, sq, mul_zero, mul_zero, add_zero, mul_zero]; exact hconv_nn
  · -- z + bM t1 ≤ 0 ⇒ vSubS = 0
    have hv0 : vSubS eps t1 Δ Q1 z = 0 := by unfold vSubS; exact if_neg hz
    change Real.exp (-(1 / (p : ℝ))) * (vSubS eps t1 Δ Q1 z + (r / (1800 * eps)) * (vSubS eps t1 Δ Q1 z) ^ 2) ≤ _
    rw [hv0, sq, mul_zero, mul_zero, add_zero, mul_zero]; exact hconv_nn

/-- **Exact Shell-Fold Step via Jensen's Inequality:**
For ANY finite prime list `ps` with `∀ p ∈ ps, 2 ≤ p`, `t ≥ 144`, `|Δ| ≤ 1/4`, `Q ≥ 0`, `eps > 0`, and ALL `z : ℝ`:
`shellConv ps (vSubS eps t Δ Q) (z + 2 * shellVar ps) ≥`
  `exp(-2 * shellVar ps) * vSubS ... + exp(-4 * shellVar ps) * ((shellVar ps / sigma2) / (1800 * eps)) * (vSubS ...)^2`. -/
lemma shell_vSubS_step_ge (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) {eps t Δ Q : ℝ} (heps : 0 < eps)
    (ht : 144 ≤ t) (hΔ : |Δ| ≤ 1 / 4) (hQ : 0 ≤ Q) (z : ℝ) :
    Real.exp (-(2 * shellVar ps)) *
        vSubS eps (t + shellVar ps / sigma2) Δ (Q + shellQuartic ps) z +
      Real.exp (-(4 * shellVar ps)) * ((shellVar ps / sigma2) / (1800 * eps)) *
        (vSubS eps (t + shellVar ps / sigma2) Δ (Q + shellQuartic ps) z) ^ 2 ≤
      shellConv ps (vSubS eps t Δ Q) (z + 2 * shellVar ps) := by
  induction ps generalizing z with
  | nil =>
    simp [shellConv, shellVar, shellQuartic]
  | cons p ps ih =>
    have hp : 2 ≤ p := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, 2 ≤ q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set vp : ℝ := 1 / (2 * (p : ℝ))
    set Vs : ℝ := shellVar ps
    have hVs_nn : 0 ≤ Vs := shellVar_nonneg ps
    have hQs_nn : 0 ≤ shellQuartic ps := shellQuartic_nonneg ps
    set t' : ℝ := t + Vs / sigma2
    set Q' : ℝ := Q + shellQuartic ps
    have ht' : 144 ≤ t' := by
      have : 0 ≤ Vs / sigma2 := div_nonneg hVs_nn (le_of_lt sigma2_pos)
      dsimp only [t']; linarith
    have hQ' : 0 ≤ Q' := by dsimp only [Q']; linarith
    have hV_cons : shellVar (p :: ps) = vp + Vs := rfl
    have hQ_cons : shellQuartic (p :: ps) = 1 / (p : ℝ) ^ 2 + shellQuartic ps := rfl
    have h2vp : 2 * vp = 1 / (p : ℝ) := by dsimp only [vp]; field_simp [ne_of_gt hp_pos]
    have ht_eq : t + shellVar (p :: ps) / sigma2 = t' + vp / sigma2 := by
      rw [hV_cons]; dsimp only [t']; ring
    have hQ_eq : Q + shellQuartic (p :: ps) = Q' + 1 / (p : ℝ) ^ 2 := by
      rw [hQ_cons]; dsimp only [Q']; ring
    set v_mid : ℝ → ℝ := vSubS eps t' Δ Q'
    set v_end : ℝ := vSubS eps (t' + vp / sigma2) Δ (Q' + 1 / (p : ℝ) ^ 2) z
    have hv_end_nn : 0 ≤ v_end := vSubS_nonneg (le_of_lt heps) _ _ _ _
    -- Translate `shellConv ps` by `2 * Vs`
    have hsc_rew : shellConv (p :: ps) (vSubS eps t Δ Q) (z + 2 * shellVar (p :: ps)) =
        primeConv p (fun y => shellConv ps (vSubS eps t Δ Q) (y + 2 * Vs)) (z + 1 / (p : ℝ)) := by
      rw [shellConv, hV_cons]
      have htr := primeConv_translate p (shellConv ps (vSubS eps t Δ Q)) (-(2 * Vs)) (z + 2 * (vp + Vs))
      have harg1 : z + 2 * (vp + Vs) + -(2 * Vs) = z + 1 / (p : ℝ) := by rw [← h2vp]; ring
      rw [harg1] at htr
      rw [← htr]
      congr 1; ext y; congr 1; ring
    rw [hsc_rew, ht_eq, hQ_eq]
    -- Apply `primeConv_mono` using IH!
    have hsc_props := shellConv_props ps (by positivity : 0 ≤ 24 * eps)
      (vSubS_measurable eps t Δ Q) (vSubS_nonneg (le_of_lt heps) t Δ Q)
      (vSubS_le_const (le_of_lt heps) ht hΔ hQ)
    set g : ℝ → ℝ := fun y => Real.exp (-(2 * Vs)) * v_mid y +
      Real.exp (-(4 * Vs)) * ((Vs / sigma2) / (1800 * eps)) * (v_mid y) ^ 2
    have hg_meas : Measurable g :=
      (measurable_const.mul (vSubS_measurable eps t' Δ Q')).add
        (measurable_const.mul ((vSubS_measurable eps t' Δ Q').pow_const 2))
    have hg_nn : ∀ y, 0 ≤ g y := fun y => by
      dsimp only [g]
      have := vSubS_nonneg (le_of_lt heps) t' Δ Q' y
      have : 0 ≤ Vs / sigma2 := div_nonneg hVs_nn (le_of_lt sigma2_pos)
      positivity
    have hg_le : ∀ y, g y ≤ 24 * eps := fun y => le_trans (ih hps' y) (hsc_props.2.2 _)
    have hmono : primeConv p g (z + 1 / (p : ℝ)) ≤
        primeConv p (fun y => shellConv ps (vSubS eps t Δ Q) (y + 2 * Vs)) (z + 1 / (p : ℝ)) :=
      primeConv_mono (by positivity : 0 ≤ 24 * eps) hg_meas hg_nn hg_le
        (hsc_props.1.comp (measurable_id.add measurable_const))
        (fun y => hsc_props.2.1 _) (fun y => hsc_props.2.2 _)
        (fun y => ih hps' y) p _
    -- Split `primeConv p g` by linearity
    have h_int_v := intervalIntegrable_prime (vSubS_measurable eps t' Δ Q') (by positivity : 0 ≤ 24 * eps)
      (vSubS_nonneg (le_of_lt heps) t' Δ Q') (vSubS_le_const (le_of_lt heps) ht' hΔ hQ') p (z + 1 / (p : ℝ))
    have h_int_v2 := intervalIntegrable_prime ((vSubS_measurable eps t' Δ Q').pow_const 2)
      (by positivity : 0 ≤ (24 * eps) ^ 2) (fun y => sq_nonneg _)
      (fun y => pow_le_pow_left₀ (vSubS_nonneg (le_of_lt heps) t' Δ Q' y)
        (vSubS_le_const (le_of_lt heps) ht' hΔ hQ' y) 2) p (z + 1 / (p : ℝ))
    have hlin : primeConv p g (z + 1 / (p : ℝ)) =
        Real.exp (-(2 * Vs)) * primeConv p v_mid (z + 1 / (p : ℝ)) +
        Real.exp (-(4 * Vs)) * ((Vs / sigma2) / (1800 * eps)) *
          primeConv p (fun y => (v_mid y) ^ 2) (z + 1 / (p : ℝ)) := by
      unfold primeConv; dsimp only [g]
      rw [intervalIntegral.integral_add
            (h_int_v.const_mul _) (h_int_v2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    -- Apply `single_prime_vSubS_step_ge` to `primeConv p v_mid` and `primeConv_jensen_sq` to `v_mid^2`!
    have hs2_pos : 0 < sigma2 := sigma2_pos
    have hsp := single_prime_vSubS_step_ge hp heps ht' hΔ hQ' z
    change Real.exp (-(1 / (p : ℝ))) * (v_end + ((vp / sigma2) / (1800 * eps)) * v_end ^ 2) ≤
      primeConv p v_mid (z + 1 / (p : ℝ)) at hsp
    have hjen := primeConv_jensen_sq p (vSubS_measurable eps t' Δ Q') (by positivity : 0 ≤ 24 * eps)
      (vSubS_nonneg (le_of_lt heps) t' Δ Q') (vSubS_le_const (le_of_lt heps) ht' hΔ hQ') (z + 1 / (p : ℝ))
    have hsp_lin : Real.exp (-(1 / (p : ℝ))) * v_end ≤ primeConv p v_mid (z + 1 / (p : ℝ)) := by
      have : 0 ≤ (vp / sigma2 / (1800 * eps)) * v_end ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right this : v_end ≤ v_end + _)
        (le_of_lt (Real.exp_pos (-(1 / (p : ℝ)))))
      exact le_trans this hsp
    have hsp_sq : Real.exp (-(2 / (p : ℝ))) * v_end ^ 2 ≤
        primeConv p (fun y => (v_mid y) ^ 2) (z + 1 / (p : ℝ)) := by
      have h1 : (Real.exp (-(1 / (p : ℝ))) * v_end) ^ 2 ≤ (primeConv p v_mid (z + 1 / (p : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsp_lin 2
      have h2 : (Real.exp (-(1 / (p : ℝ))) * v_end) ^ 2 = Real.exp (-(2 / (p : ℝ))) * v_end ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      linarith
    -- Combine exponential factors!
    have he2 : Real.exp (-(2 * Vs)) * Real.exp (-(1 / (p : ℝ))) = Real.exp (-(2 * shellVar (p :: ps))) := by
      rw [← Real.exp_add, hV_cons, ← h2vp]; congr 1; ring
    have he4 : Real.exp (-(4 * Vs)) * Real.exp (-(2 / (p : ℝ))) = Real.exp (-(4 * shellVar (p :: ps))) := by
      rw [← Real.exp_add, hV_cons, show 2 / (p : ℝ) = 2 * (1 / (p : ℝ)) by ring, ← h2vp]; congr 1; ring
    have he2_ge_he4 : Real.exp (-(4 * shellVar (p :: ps))) ≤ Real.exp (-(2 * shellVar (p :: ps))) :=
      Real.exp_le_exp.mpr (by have := shellVar_nonneg (p :: ps); linarith)
    have hterm1 := mul_le_mul_of_nonneg_left hsp (le_of_lt (Real.exp_pos (-(2 * Vs))))
    have hterm2 := mul_le_mul_of_nonneg_left hsp_sq
      (by have : 0 ≤ Vs / sigma2 := div_nonneg hVs_nn (le_of_lt sigma2_pos); positivity :
        0 ≤ Real.exp (-(4 * Vs)) * ((Vs / sigma2) / (1800 * eps)))
    have hnew_quad : Real.exp (-(4 * shellVar (p :: ps))) * ((vp / sigma2) / (1800 * eps)) * v_end ^ 2 ≤
        Real.exp (-(2 * shellVar (p :: ps))) * ((vp / sigma2) / (1800 * eps)) * v_end ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right he2_ge_he4 (by positivity : 0 ≤ ((vp / sigma2) / (1800 * eps)) * v_end ^ 2)
      linarith
    have hsum_coef : Real.exp (-(4 * shellVar (p :: ps))) * ((shellVar (p :: ps) / sigma2) / (1800 * eps)) * v_end ^ 2 =
        Real.exp (-(4 * shellVar (p :: ps))) * ((vp / sigma2) / (1800 * eps)) * v_end ^ 2 +
        Real.exp (-(4 * shellVar (p :: ps))) * ((Vs / sigma2) / (1800 * eps)) * v_end ^ 2 := by
      rw [hV_cons]; ring
    rw [hlin] at hmono
    have hcomb1 : Real.exp (-(2 * shellVar (p :: ps))) * v_end +
          Real.exp (-(2 * shellVar (p :: ps))) * ((vp / sigma2) / (1800 * eps)) * v_end ^ 2 ≤
        Real.exp (-(2 * Vs)) * primeConv p v_mid (z + 1 / (p : ℝ)) := by
      have heq1 : Real.exp (-(2 * Vs)) * (Real.exp (-(1 / (p : ℝ))) *
            (v_end + (vp / sigma2) / (1800 * eps) * v_end ^ 2)) =
          Real.exp (-(2 * shellVar (p :: ps))) * v_end +
          Real.exp (-(2 * shellVar (p :: ps))) * ((vp / sigma2) / (1800 * eps)) * v_end ^ 2 := by
        rw [← he2]; ring
      linarith
    have hcomb2 : Real.exp (-(4 * shellVar (p :: ps))) * ((Vs / sigma2) / (1800 * eps)) * v_end ^ 2 ≤
        Real.exp (-(4 * Vs)) * ((Vs / sigma2) / (1800 * eps)) *
          primeConv p (fun y => (v_mid y) ^ 2) (z + 1 / (p : ℝ)) := by
      have heq2 : Real.exp (-(4 * Vs)) * ((Vs / sigma2) / (1800 * eps)) *
            (Real.exp (-(2 / (p : ℝ))) * v_end ^ 2) =
          Real.exp (-(4 * shellVar (p :: ps))) * ((Vs / sigma2) / (1800 * eps)) * v_end ^ 2 := by
        rw [← he4]; ring
      linarith
    linarith

/-- **Full Nonlinear Mitosis Shell Step (`2*q - q^2 ≥ vSubS`):**
For ANY `ps` with `∀ p ∈ ps, 2 ≤ p`, `(7/10)*sigma2 ≤ shellVar ps ≤ (7/4)*sigma2`, `t ≥ 144`,
`|Δ| ≤ 1/4`, `|Δ + shellVar ps - sigma2| ≤ 1/4`, `Q ≥ 0`, `0 < eps ≤ 1 / 100000`, and ALL `z : ℝ`:
`mitosisShell ps (fun x => vSubS eps t Δ Q (x - 2 * V)) (2 * (V + shellVar ps) + z) ≥`
  `vSubS eps (t + shellVar ps / sigma2) (Δ + shellVar ps - sigma2) (Q + shellQuartic ps) z`. -/
lemma mitosisShell_vSubS_step_ge (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p)
    {V t Δ Q eps : ℝ} (hVs_lo : (7 / 10) * sigma2 ≤ shellVar ps)
    (hVs_hi : shellVar ps ≤ (7 / 4) * sigma2)
    (ht : 144 ≤ t) (hΔ : |Δ| ≤ 1 / 4) (hΔ' : |Δ + shellVar ps - sigma2| ≤ 1 / 4)
    (hQ : 0 ≤ Q) (heps0 : 0 < eps) (heps_hi : eps ≤ 1 / 100000) (z : ℝ) :
    vSubS eps (t + shellVar ps / sigma2) (Δ + shellVar ps - sigma2) (Q + shellQuartic ps) z ≤
      mitosisShell ps (fun x => vSubS eps t Δ Q (x - 2 * V)) (2 * (V + shellVar ps) + z) := by
  set Vs := shellVar ps
  set t1 := t + Vs / sigma2
  set Δ1 := Δ + Vs - sigma2
  set Q1 := Q + shellQuartic ps
  have hVs_pos : 0 < Vs := by linarith [sigma2_pos]
  have ht1 : 144 ≤ t1 := by dsimp only [t1]; linarith [div_pos hVs_pos sigma2_pos]
  have hQ1 : 0 ≤ Q1 := by dsimp only [Q1]; linarith [shellQuartic_nonneg ps]
  -- Translate `shellConv ps` to zero-drift frame
  have htr : shellConv ps (fun x => vSubS eps t Δ Q (x - 2 * V)) (2 * (V + Vs) + z) =
      shellConv ps (vSubS eps t Δ Q) (z + 2 * Vs) := by
    have harg : 2 * (V + Vs) + z = (z + 2 * Vs) + 2 * V := by ring
    rw [harg]
    exact shellConv_translate ps (vSubS eps t Δ Q) (2 * V) (z + 2 * Vs)
  set q := shellConv ps (vSubS eps t Δ Q) (z + 2 * Vs)
  have hsc_props := shellConv_props ps (by positivity : 0 ≤ 24 * eps)
    (vSubS_measurable eps t Δ Q) (vSubS_nonneg (le_of_lt heps0) t Δ Q)
    (vSubS_le_const (le_of_lt heps0) ht hΔ hQ)
  have hq0 : 0 ≤ q := hsc_props.2.1 _
  have hq1 : q ≤ 1 := le_trans (hsc_props.2.2 _) (by linarith)
  -- Relate `vSubS ... Δ1` to `vSubS ... Δ` via `exp(-2*(Vs - sigma2)) = 2 * exp(-2*Vs)`
  have hv_scale : vSubS eps t1 Δ1 Q1 z = 2 * Real.exp (-(2 * Vs)) * vSubS eps t1 Δ Q1 z := by
    have heq_fac : Real.exp (-(2 * Δ1)) = 2 * Real.exp (-(2 * Vs)) * Real.exp (-(2 * Δ)) := by
      have h2s : Real.exp (2 * sigma2) = 2 := by
        unfold sigma2; rw [show 2 * (Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log (by norm_num)]
      rw [show 2 * Real.exp (-(2 * Vs)) * Real.exp (-(2 * Δ)) =
          Real.exp (2 * sigma2) * Real.exp (-(2 * Vs)) * Real.exp (-(2 * Δ)) by rw [h2s],
        ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [Δ1]; ring
    have hF : Fsub t1 Δ1 Q1 z = 2 * Real.exp (-(2 * Vs)) * Fsub t1 Δ Q1 z := by
      unfold Fsub; rw [heq_fac]; ring
    have hG : Gcut t1 Δ1 z = 2 * Real.exp (-(2 * Vs)) * Gcut t1 Δ z := by
      unfold Gcut; rw [heq_fac]; ring
    unfold vSubS
    split_ifs
    · rw [hF, hG, show 2 * Real.exp (-(2 * Vs)) * Fsub t1 Δ Q1 z - 2 * Real.exp (-(2 * Vs)) * Gcut t1 Δ z =
          (2 * Real.exp (-(2 * Vs))) * (Fsub t1 Δ Q1 z - Gcut t1 Δ z) by ring,
        show (0 : ℝ) = (2 * Real.exp (-(2 * Vs))) * 0 by ring,
        ← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 * Real.exp (-(2 * Vs)))]
      ring
    · ring
  -- Apply `shell_vSubS_step_ge`!
  have hstep := shell_vSubS_step_ge ps hps heps0 ht hΔ hQ z
  set v1 := vSubS eps t1 Δ1 Q1 z
  have hv1_nn : 0 ≤ v1 := vSubS_nonneg (le_of_lt heps0) t1 Δ1 Q1 z
  have hv1_le : v1 ≤ 24 * eps := vSubS_le_const (le_of_lt heps0) ht1 hΔ' hQ1 z
  -- Rewrite hstep in terms of `v1 = 2 * exp(-2*Vs) * vSubS eps t1 Δ Q1 z`!
  -- Notice `exp(-2*Vs) * v_old = v1 / 2`, and `exp(-4*Vs) * v_old^2 = v1^2 / 4`!
  have hq_lb : v1 / 2 + (1 / 2) * v1 ^ 2 ≤ q := by
    have hr_lo : (7 / 10 : ℝ) ≤ Vs / sigma2 := (le_div_iff₀ sigma2_pos).mpr hVs_lo
    have hcoef_ge : 2 ≤ (Vs / sigma2) / (1800 * eps) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hr_lo, heps0, heps_hi]
    have hrew1 : Real.exp (-(2 * Vs)) * vSubS eps t1 Δ Q1 z = v1 / 2 := by
      rw [show v1 = 2 * Real.exp (-(2 * Vs)) * vSubS eps t1 Δ Q1 z from hv_scale]; ring
    have hrew2 : Real.exp (-(4 * Vs)) * (vSubS eps t1 Δ Q1 z) ^ 2 = v1 ^ 2 / 4 := by
      rw [show v1 = 2 * Real.exp (-(2 * Vs)) * vSubS eps t1 Δ Q1 z from hv_scale, mul_pow, mul_pow]
      have : (Real.exp (-(2 * Vs))) ^ 2 = Real.exp (-(4 * Vs)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [this]; ring
    have hq_tmp : Real.exp (-(2 * Vs)) * vSubS eps t1 Δ Q1 z +
          2 * (Real.exp (-(4 * Vs)) * (vSubS eps t1 Δ Q1 z) ^ 2) ≤ q := by
      have h1 := mul_le_mul_of_nonneg_right hcoef_ge
        (by positivity : 0 ≤ Real.exp (-(4 * Vs)) * (vSubS eps t1 Δ Q1 z) ^ 2)
      linarith [show Real.exp (-(4 * Vs)) * ((Vs / sigma2) / (1800 * eps)) * (vSubS eps t1 Δ Q1 z) ^ 2 =
        ((Vs / sigma2) / (1800 * eps)) * (Real.exp (-(4 * Vs)) * (vSubS eps t1 Δ Q1 z) ^ 2) by ring]
    rw [hrew1, hrew2] at hq_tmp; linarith
  -- Now `mitosisShell = 2 * q - q^2`, and `x ↦ 2x - x^2` is increasing on `[0, 1]`!
  change v1 ≤ mitosisShell ps (fun x => vSubS eps t Δ Q (x - 2 * V)) (2 * (V + Vs) + z)
  unfold mitosisShell; rw [htr]
  change v1 ≤ 1 - (1 - q) ^ 2
  set q0 := v1 / 2 + (1 / 2) * v1 ^ 2
  have hq0_le1 : q0 ≤ 1 := by dsimp only [q0]; nlinarith only [hv1_nn, hv1_le, heps_hi]
  have hmono_mit : 1 - (1 - q0) ^ 2 ≤ 1 - (1 - q) ^ 2 := by nlinarith only [hq_lb, hq0_le1, hq1]
  have hq0_beats : v1 ≤ 1 - (1 - q0) ^ 2 := by
    have hid : (1 - (1 - q0) ^ 2) - v1 = v1 ^ 2 * (3 / 4 - v1 / 2 - v1 ^ 2 / 4) := by
      dsimp only [q0]; ring
    have hpos : 0 ≤ 3 / 4 - v1 / 2 - v1 ^ 2 / 4 := by nlinarith only [hv1_nn, hv1_le, heps_hi]
    nlinarith only [hid, hpos, sq_nonneg v1]
  linarith

/-! ## Section 3: Antitonicity & Quadratic-Parabola Tilting Base Case (Zero Measure Theory) -/

lemma uPrime_antitone (shells : ℕ → List ℕ) (n : ℕ) : Antitone (uPrime shells n) := by
  induction n with
  | zero =>
    intro x y hxy; unfold uPrime
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_le_of_lt hxy h1))
    · norm_num
    · exact le_rfl
  | succ n ih =>
    intro x y hxy
    have ⟨hm, h0, h1⟩ := uPrime_props shells n
    have hsc := shellConv_props (shells n) (by norm_num : (0 : ℝ) ≤ 1) hm h0 h1
    have hmono : shellConv (shells n) (uPrime shells n) y ≤
        shellConv (shells n) (uPrime shells n) x := by
      have htr := shellConv_translate (shells n) (uPrime shells n) (x - y) y
      have harg : y + (x - y) = x := by ring
      rw [harg] at htr
      rw [← htr]
      exact shellConv_mono (shells n) (by norm_num : (0 : ℝ) ≤ 1)
        (hm.comp (measurable_id.sub measurable_const)) (fun z => h0 _) (fun z => h1 _)
        hm h0 h1 (fun z => ih (by linarith : z ≤ z - (x - y))) x
    have hq0 := hsc.2.1 y
    have hq1 := hsc.2.2 x
    change mitosisShell (shells n) (uPrime shells n) y ≤ mitosisShell (shells n) (uPrime shells n) x
    unfold mitosisShell; dsimp only; nlinarith only [hmono, hq0, hq1]

/-- Tilted quadratic parabola kernel `exp(-lam*(y+R)) * (1 - ((y+R/2)/(R/2))^2 - s)`
with shift `μ` and variance budget `s ≥ 0`. -/
def paraKer (lam R μ s y : ℝ) : ℝ :=
  Real.exp (-lam * (y + R)) * (1 - ((y - μ + R / 2) / (R / 2)) ^ 2 - s)

lemma paraKer_le_u0 {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) (y : ℝ) :
    paraKer lam R 0 0 y ≤ (if y < 0 then 1 else 0) := by
  unfold paraKer; simp only [sub_zero]
  by_cases hy : y < 0
  · rw [if_pos hy]
    by_cases hyR : y + R ≤ 0
    · have hsq : 1 ≤ ((y + R / 2) / (R / 2)) ^ 2 := by
        have h1 : -(y + R / 2) ≥ R / 2 := by linarith
        have h2 : (R / 2) ^ 2 ≤ (y + R / 2) ^ 2 := by nlinarith only [h1, hR]
        rw [div_pow, one_le_div (by positivity)]
        exact h2
      have : Real.exp (-lam * (y + R)) * (1 - ((y + R / 2) / (R / 2)) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
      linarith
    · push Not at hyR
      have he : Real.exp (-lam * (y + R)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hlam, hyR])
      have hq : 1 - ((y + R / 2) / (R / 2)) ^ 2 ≤ 1 := by linarith [sq_nonneg ((y + R / 2) / (R / 2))]
      by_cases hq0 : 0 ≤ 1 - ((y + R / 2) / (R / 2)) ^ 2
      · exact le_trans (mul_le_mul he hq hq0 (by norm_num)) (by norm_num)
      · linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos (-lam * (y + R)))) (le_of_not_ge hq0)]
  · rw [if_neg hy]; push Not at hy
    have hsq : 1 ≤ ((y + R / 2) / (R / 2)) ^ 2 := by
      rw [div_pow, one_le_div (by positivity)]
      nlinarith only [hy, hR]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)

/-- Exact single-prime `primeConv p` of `paraKer` in closed form via `besselI0`, `besselRatio`,
and `integral_cos_sq_exp_cos`! -/
lemma primeConv_paraKer_eq {p : ℕ} (hp : 2 ≤ p) {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    (μ s x : ℝ) :
    primeConv p (paraKer lam R μ s) x =
      besselI0 (lam / Real.sqrt (p : ℝ)) *
        paraKer lam R
          (μ + besselRatio (lam / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ))
          (s + (1 - besselRatio (lam / Real.sqrt (p : ℝ)) / (lam / Real.sqrt (p : ℝ)) -
            (besselRatio (lam / Real.sqrt (p : ℝ))) ^ 2) / ((p : ℝ) * (R / 2) ^ 2)) x := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hrt_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hp_pos)
  set r := (Real.sqrt (p : ℝ))⁻¹
  set a := lam / Real.sqrt (p : ℝ)
  set c := besselRatio a
  set H := R / 2
  have ha_pos : 0 < a := div_pos hlam hrt_pos
  have hH_pos : 0 < H := by dsimp only [H]; linarith
  have hr_eq : ∀ θ : ℝ, Real.cos θ / Real.sqrt (p : ℝ) = r * Real.cos θ := fun θ => by
    dsimp only [r]; ring
  have h_integrand : ∀ θ : ℝ,
      paraKer lam R μ s (x - Real.cos θ / Real.sqrt (p : ℝ)) =
        Real.exp (-lam * (x + R)) *
          ((1 - ((x - μ + H) / H) ^ 2 - s) * Real.exp (a * Real.cos θ) +
           (2 * (x - μ + H) * r / H ^ 2) * (Real.cos θ * Real.exp (a * Real.cos θ)) -
           (r ^ 2 / H ^ 2) * ((Real.cos θ) ^ 2 * Real.exp (a * Real.cos θ))) := by
    intro θ; unfold paraKer
    have hexp : Real.exp (-lam * (x - Real.cos θ / Real.sqrt (p : ℝ) + R)) =
        Real.exp (-lam * (x + R)) * Real.exp (a * Real.cos θ) := by
      rw [← Real.exp_add]; congr 1; dsimp only [a]; field_simp [ne_of_gt hrt_pos]; ring
    rw [hexp, hr_eq θ]
    change Real.exp (-lam * (x + R)) * Real.exp (a * Real.cos θ) *
        (1 - ((x - r * Real.cos θ - μ + H) / H) ^ 2 - s) = _
    field_simp [ne_of_gt hH_pos]; ring
  unfold primeConv
  simp_rw [h_integrand]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hI0 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (a * Real.cos θ) =
      besselI0 a := rfl
  have hI1 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos θ * Real.exp (a * Real.cos θ) = c * besselI0 a := by
    have h1 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos θ * Real.exp (a * Real.cos θ) = besselI1 a := rfl
    rw [h1]; dsimp only [c, besselRatio]; field_simp [ne_of_gt (besselI0_pos a)]
  have hI2 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.cos θ) ^ 2 * Real.exp (a * Real.cos θ) = (1 - c / a) * besselI0 a := by
    rw [integral_cos_sq_exp_cos (ne_of_gt ha_pos)]
    dsimp only [c, besselRatio]; field_simp [ne_of_gt (besselI0_pos a), ne_of_gt ha_pos]
  have hsplit : (2 * Real.pi)⁻¹ * (Real.exp (-lam * (x + R)) *
        ((1 - ((x - μ + H) / H) ^ 2 - s) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (a * Real.cos θ)) +
         2 * (x - μ + H) * r / H ^ 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.exp (a * Real.cos θ)) -
         r ^ 2 / H ^ 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 * Real.exp (a * Real.cos θ)))) =
      Real.exp (-lam * (x + R)) *
        ((1 - ((x - μ + H) / H) ^ 2 - s) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (a * Real.cos θ)) +
         2 * (x - μ + H) * r / H ^ 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.exp (a * Real.cos θ)) -
         r ^ 2 / H ^ 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 * Real.exp (a * Real.cos θ))) := by
    ring
  rw [hsplit, hI0, hI1, hI2]
  unfold paraKer
  change Real.exp (-lam * (x + R)) *
      ((1 - ((x - μ + H) / H) ^ 2 - s) * besselI0 a +
       2 * (x - μ + H) * r / H ^ 2 * (c * besselI0 a) -
       r ^ 2 / H ^ 2 * ((1 - c / a) * besselI0 a)) =
    besselI0 a * (Real.exp (-lam * (x + R)) *
      (1 - ((x - (μ + c / Real.sqrt (p : ℝ)) + H) / H) ^ 2 -
        (s + (1 - c / a - c ^ 2) / ((p : ℝ) * H ^ 2))))
  have hr_sq : r ^ 2 = (p : ℝ)⁻¹ := by dsimp only [r]; rw [inv_pow, hrt_sq]
  have hp_eq : (p : ℝ) = (r ^ 2)⁻¹ := by rw [hr_sq, inv_inv]
  have hr_div : c / Real.sqrt (p : ℝ) = c * r := by dsimp only [r]; ring
  have hr_pos : 0 < r := inv_pos.mpr hrt_pos
  rw [hr_div, hp_eq]
  field_simp [ne_of_gt hH_pos, ne_of_gt hr_pos, ne_of_gt ha_pos]
  ring

/-- Single-prime step: if `paraKer lam R μ s ≤ u` everywhere (with `0 ≤ u ≤ 1`), then
`paraKer lam R (μ + μ_p) (s + var_p / (R/2)^2) ≤ primeConv p u` everywhere! -/
lemma paraKer_primeConv_le {p : ℕ} (hp : 2 ≤ p) {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    {u : ℝ → ℝ} (hm : Measurable u) (h0 : ∀ y, 0 ≤ u y) (h1 : ∀ y, u y ≤ 1)
    {μ s : ℝ} (hle : ∀ y, paraKer lam R μ s y ≤ u y) (x : ℝ) :
    paraKer lam R
        (μ + besselRatio (lam / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ))
        (s + (1 - besselRatio (lam / Real.sqrt (p : ℝ)) / (lam / Real.sqrt (p : ℝ)) -
          (besselRatio (lam / Real.sqrt (p : ℝ))) ^ 2) / ((p : ℝ) * (R / 2) ^ 2)) x ≤
      primeConv p u x := by
  have hmono : primeConv p (paraKer lam R μ s) x ≤ primeConv p u x := by
    unfold primeConv
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
    exact intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by unfold paraKer; fun_prop) _ _)
      (intervalIntegrable_prime hm (by norm_num) h0 h1 p x)
      (fun θ _ => hle _)
  rw [primeConv_paraKer_eq hp hlam hR μ s x] at hmono
  set v := paraKer lam R
    (μ + besselRatio (lam / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ))
    (s + (1 - besselRatio (lam / Real.sqrt (p : ℝ)) / (lam / Real.sqrt (p : ℝ)) -
      (besselRatio (lam / Real.sqrt (p : ℝ))) ^ 2) / ((p : ℝ) * (R / 2) ^ 2)) x
  by_cases hv : 0 ≤ v
  · exact le_trans (le_mul_of_one_le_left hv (besselI0_ge_one _)) hmono
  · exact le_trans (le_of_lt (lt_of_not_ge hv)) ((primeConv_bounds hm (by norm_num) h0 h1 p x).1)

/-- Tilted shell mean `∑_{p ∈ ps} besselRatio(lam/√p) / √p`. -/
def shellTiltMean (lam : ℝ) : List ℕ → ℝ
  | [] => 0
  | p :: ps => besselRatio (lam / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ) + shellTiltMean lam ps

/-- Tilted shell variance `∑_{p ∈ ps} (1 - c/a - c^2) / p`. -/
def shellTiltVar (lam : ℝ) : List ℕ → ℝ
  | [] => 0
  | p :: ps =>
      (1 - besselRatio (lam / Real.sqrt (p : ℝ)) / (lam / Real.sqrt (p : ℝ)) -
        (besselRatio (lam / Real.sqrt (p : ℝ))) ^ 2) / (p : ℝ) + shellTiltVar lam ps

def cumTiltMean (lam : ℝ) (shells : ℕ → List ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, shellTiltMean lam (shells j)

def cumTiltVar (lam : ℝ) (shells : ℕ → List ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, shellTiltVar lam (shells j)

lemma paraKer_shellConv_le (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) {lam R : ℝ} (hlam : 0 < lam)
    (hR : 0 < R) {u : ℝ → ℝ} (hm : Measurable u) (h0 : ∀ y, 0 ≤ u y) (h1 : ∀ y, u y ≤ 1)
    {μ s : ℝ} (hle : ∀ y, paraKer lam R μ s y ≤ u y) (x : ℝ) :
    paraKer lam R (μ + shellTiltMean lam ps) (s + shellTiltVar lam ps / (R / 2) ^ 2) x ≤
      shellConv ps u x := by
  induction ps generalizing x with
  | nil => simp [shellConv, shellTiltMean, shellTiltVar]; exact hle x
  | cons p ps ih =>
    have hp : 2 ≤ p := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, 2 ≤ q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hsc := shellConv_props ps (by norm_num : (0 : ℝ) ≤ 1) hm h0 h1
    have hstep := paraKer_primeConv_le hp hlam hR hsc.1 hsc.2.1 hsc.2.2 (ih hps') x
    have hμ : μ + shellTiltMean lam (p :: ps) =
        (μ + shellTiltMean lam ps) + besselRatio (lam / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ) := by
      simp [shellTiltMean]; ring
    have hs : s + shellTiltVar lam (p :: ps) / (R / 2) ^ 2 =
        (s + shellTiltVar lam ps / (R / 2) ^ 2) +
          (1 - besselRatio (lam / Real.sqrt (p : ℝ)) / (lam / Real.sqrt (p : ℝ)) -
            (besselRatio (lam / Real.sqrt (p : ℝ))) ^ 2) / ((p : ℝ) * (R / 2) ^ 2) := by
      simp [shellTiltVar]; ring
    rw [hμ, hs]; exact hstep

lemma paraKer_uPrime_le (shells : ℕ → List ℕ) (hge2 : ∀ k, ∀ p ∈ shells k, 2 ≤ p)
    {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) (n : ℕ) (x : ℝ) :
    paraKer lam R (cumTiltMean lam shells n) (cumTiltVar lam shells n / (R / 2) ^ 2) x ≤
      uPrime shells n x := by
  induction n generalizing x with
  | zero =>
    simp only [cumTiltMean, cumTiltVar, Finset.range_zero, Finset.sum_empty, zero_div]
    exact paraKer_le_u0 hlam hR x
  | succ n ih =>
    have ⟨hm, h0, h1⟩ := uPrime_props shells n
    have hsc := shellConv_props (shells n) (by norm_num : (0 : ℝ) ≤ 1) hm h0 h1
    have hstep := paraKer_shellConv_le (shells n) (hge2 n) hlam hR hm h0 h1 ih x
    have hq0 := hsc.2.1 x
    have hq1 := hsc.2.2 x
    have hmit : shellConv (shells n) (uPrime shells n) x ≤
        mitosisShell (shells n) (uPrime shells n) x := by
      unfold mitosisShell; dsimp only; nlinarith only [hq0, hq1]
    have hμ : cumTiltMean lam shells (n + 1) =
        cumTiltMean lam shells n + shellTiltMean lam (shells n) := by
      unfold cumTiltMean; rw [Finset.sum_range_succ]
    have hs : cumTiltVar lam shells (n + 1) / (R / 2) ^ 2 =
        cumTiltVar lam shells n / (R / 2) ^ 2 + shellTiltVar lam (shells n) / (R / 2) ^ 2 := by
      unfold cumTiltVar; rw [Finset.sum_range_succ, add_div]
    rw [hμ, hs]; exact le_trans hstep hmit

/-- Single-prime tilt bounds for `lam = 20` (used for the `n = 145` base case). -/
lemma tilt_bounds_20 {p : ℕ} (hp : 2 ≤ p) :
    5 * (1 / (2 * (p : ℝ))) - 25 / (p : ℝ) ^ 2 ≤ besselRatio (20 / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ) ∧
    besselRatio (20 / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ) ≤ 20 * (1 / (2 * (p : ℝ))) ∧
    (1 - besselRatio (20 / Real.sqrt (p : ℝ)) / (20 / Real.sqrt (p : ℝ)) -
      (besselRatio (20 / Real.sqrt (p : ℝ))) ^ 2) / (p : ℝ) ≤ 2 * (1 / (2 * (p : ℝ))) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hrt_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hp_pos)
  set a := 20 / Real.sqrt (p : ℝ)
  have ha_pos : 0 < a := div_pos (by norm_num) hrt_pos
  have ha_sq : a ^ 2 = 400 / (p : ℝ) := by dsimp only [a]; rw [div_pow, hrt_sq]; norm_num
  have hrat := besselRatio_ge_rational (le_of_lt ha_pos)
  have hhalf := besselRatio_le_half (le_of_lt ha_pos)
  have hnn := besselRatio_nonneg (le_of_lt ha_pos)
  refine ⟨?_, ?_, ?_⟩
  · by_cases hp10 : 10 ≤ p
    · have hp10r : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
      have ha_le : a ≤ 64 / 10 := by
        have hsq : a ^ 2 ≤ (64 / 10 : ℝ) ^ 2 := by
          rw [ha_sq, div_le_iff₀ hp_pos]; nlinarith only [hp10r]
        nlinarith only [hsq, ha_pos]
      have hbr : a / 8 ≤ besselRatio a := by
        refine le_trans ?_ hrat
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith only [ha_pos, ha_le]
      have hdiv : a / 8 / Real.sqrt (p : ℝ) ≤ besselRatio a / Real.sqrt (p : ℝ) :=
        div_le_div_of_nonneg_right hbr (le_of_lt hrt_pos)
      have hrew : a / 8 / Real.sqrt (p : ℝ) = 5 * (1 / (2 * (p : ℝ))) := by
        dsimp only [a]; rw [div_div, div_div, show 8 * Real.sqrt (p : ℝ) = 8 * Real.sqrt (p : ℝ) by rfl]
        have : Real.sqrt (p : ℝ) * (8 * Real.sqrt (p : ℝ)) = 8 * (p : ℝ) := by
          nlinarith only [hrt_sq]
        field_simp [ne_of_gt hp_pos, ne_of_gt hrt_pos]; linarith [hrt_sq]
      have : 0 ≤ 25 / (p : ℝ) ^ 2 := by positivity
      linarith
    · have hp9 : (p : ℝ) ≤ 9 := by exact_mod_cast (by omega : p ≤ 9)
      have h1 : 5 * (1 / (2 * (p : ℝ))) ≤ 25 / (p : ℝ) ^ 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hp_pos, hp9]
      have h2 : 0 ≤ besselRatio a / Real.sqrt (p : ℝ) := div_nonneg hnn (le_of_lt hrt_pos)
      linarith
  · have h1 := div_le_div_of_nonneg_right hhalf (le_of_lt hrt_pos)
    have hrew : a / 2 / Real.sqrt (p : ℝ) = 20 * (1 / (2 * (p : ℝ))) := by
      dsimp only [a]; field_simp [ne_of_gt hp_pos, ne_of_gt hrt_pos]; linarith [hrt_sq]
    linarith
  · have h1 : 1 - besselRatio a / a - (besselRatio a) ^ 2 ≤ 1 := by
      have : 0 ≤ besselRatio a / a := div_nonneg hnn (le_of_lt ha_pos)
      have : 0 ≤ (besselRatio a) ^ 2 := sq_nonneg _
      linarith
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hp_pos)
    have hrew : 1 / (p : ℝ) = 2 * (1 / (2 * (p : ℝ))) := by field_simp [ne_of_gt hp_pos]
    linarith

lemma shellTilt_bounds_20 (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) :
    5 * shellVar ps - 25 * shellQuartic ps ≤ shellTiltMean 20 ps ∧
    shellTiltMean 20 ps ≤ 20 * shellVar ps ∧
    shellTiltVar 20 ps ≤ 2 * shellVar ps := by
  induction ps with
  | nil => simp [shellVar, shellQuartic, shellTiltMean, shellTiltVar]
  | cons p ps ih =>
    have ⟨h1, h2, h3⟩ := tilt_bounds_20 (hps p (List.mem_cons_self ..))
    have ⟨ih1, ih2, ih3⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
    simp only [shellVar, shellQuartic, shellTiltMean, shellTiltVar]
    refine ⟨?_, by linarith, by linarith⟩
    linarith [show 5 * (1 / (2 * (p : ℝ)) + shellVar ps) - 25 * (1 / (p : ℝ) ^ 2 + shellQuartic ps) =
      (5 * (1 / (2 * (p : ℝ))) - 25 / (p : ℝ) ^ 2) + (5 * shellVar ps - 25 * shellQuartic ps) by ring]

/-- Concrete Steinhaus subsolution amplitude `epsS := exp(-22000)`. -/
def epsS : ℝ := Real.exp (-22000)

lemma epsS_pos : 0 < epsS := Real.exp_pos _

lemma epsS_le_inv_100000 : epsS ≤ 1 / 100000 := by
  unfold epsS; rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
  have h2 : (100000 : ℝ) ≤ Real.exp 12 := by
    have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h12]
    have := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : (27 / 10 : ℝ) ≤ Real.exp 1) 12
    norm_num at this; linarith
  have h3 : Real.exp 12 ≤ Real.exp 22000 := Real.exp_le_exp.mpr (by norm_num)
  linarith

/-- **Base Case at `n = 145`:** `vSubS epsS t_{145} Δ_{145} Q_{145} (x - 2*V_{145}) ≤ uPrime shells 145 x`. -/
lemma base_case_145 (shells : ℕ → List ℕ) (hge2 : ∀ k, ∀ p ∈ shells k, 2 ≤ p)
    (hDelta : ∀ k, |cumPrimeDelta shells k| ≤ 1 / 4)
    (hQ : ∀ k, cumPrimeQuartic shells k ≤ 1 / 2) (x : ℝ) :
    vSubS epsS (cumPrimeVar shells 145 / sigma2) (cumPrimeDelta shells 145)
        (cumPrimeQuartic shells 145) (x - 2 * cumPrimeVar shells 145) ≤
      uPrime shells 145 x := by
  set V := cumPrimeVar shells 145
  set Δ := cumPrimeDelta shells 145
  set Q := cumPrimeQuartic shells 145
  set t := V / sigma2
  have hΔ_abs : |Δ| ≤ 1 / 4 := hDelta 145
  have hΔ_eq : Δ = V - 145 * sigma2 := by
    dsimp only [Δ, V, cumPrimeDelta, cumPrimeVar]; norm_num
  have hV_lo : 50 ≤ V := by
    have h1 := (abs_le.mp hΔ_abs).1
    have hs := sigma2_gt
    nlinarith only [h1, hΔ_eq, hs]
  have hV_hi : V ≤ 51 := by
    have h2 := (abs_le.mp hΔ_abs).2
    have hs := sigma2_lt
    nlinarith only [h2, hΔ_eq, hs]
  have ht_ge : 144 ≤ t := by
    dsimp only [t]; rw [le_div_iff₀ sigma2_pos]
    have h1 := (abs_le.mp hΔ_abs).1
    have hs := sigma2_gt
    nlinarith only [h1, hΔ_eq, hs]
  have ht_le : t ≤ 146 := by
    dsimp only [t]; rw [div_le_iff₀ sigma2_pos]
    have h2 := (abs_le.mp hΔ_abs).2
    have hs := sigma2_gt
    nlinarith only [h2, hΔ_eq, hs]
  have hQ0 : 0 ≤ Q := cumPrimeQuartic_nonneg shells 145
  have hQ_hi : Q ≤ 1 / 2 := hQ 145
  by_cases hx : x ≤ 200
  · -- Tilt lower bound: uPrime shells 145 200 ≥ (1/2) * exp(-21000) ≥ 3 * epsS ≥ vSubS!
    have hsum : 5 * V - 25 * Q ≤ cumTiltMean 20 shells 145 ∧
        cumTiltMean 20 shells 145 ≤ 20 * V ∧ cumTiltVar 20 shells 145 ≤ 2 * V := by
      have hall : ∀ j ∈ Finset.range 145,
          5 * shellVar (shells j) - 25 * shellQuartic (shells j) ≤ shellTiltMean 20 (shells j) ∧
          shellTiltMean 20 (shells j) ≤ 20 * shellVar (shells j) ∧
          shellTiltVar 20 (shells j) ≤ 2 * shellVar (shells j) :=
        fun j _ => shellTilt_bounds_20 (shells j) (hge2 j)
      refine ⟨?_, ?_, ?_⟩
      · have h1 := Finset.sum_le_sum (fun j hj => (hall j hj).1)
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
        exact h1
      · have h2 := Finset.sum_le_sum (fun j hj => (hall j hj).2.1)
        rw [← Finset.mul_sum] at h2; exact h2
      · have h3 := Finset.sum_le_sum (fun j hj => (hall j hj).2.2)
        rw [← Finset.mul_sum] at h3; exact h3
    set x_eval := cumTiltMean 20 shells 145 - 30
    have hx_eval_ge : 200 ≤ x_eval := by dsimp only [x_eval]; linarith [hsum.1]
    have hx_eval_le : x_eval ≤ 990 := by dsimp only [x_eval]; linarith [hsum.2.1]
    have hpara := paraKer_uPrime_le shells hge2 (by norm_num : (0 : ℝ) < 20)
      (by norm_num : (0 : ℝ) < 60) 145 x_eval
    have hanti : uPrime shells 145 x_eval ≤ uPrime shells 145 x :=
      uPrime_antitone shells 145 (le_trans hx hx_eval_ge)
    have hpara_lb : (1 / 2 : ℝ) * Real.exp (-21000) ≤
        paraKer 20 60 (cumTiltMean 20 shells 145) (cumTiltVar 20 shells 145 / (60 / 2) ^ 2) x_eval := by
      unfold paraKer
      have hzero : x_eval - cumTiltMean 20 shells 145 + 60 / 2 = 0 := by dsimp only [x_eval]; ring
      rw [hzero, zero_div, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
      have hvar_le : cumTiltVar 20 shells 145 / (60 / 2 : ℝ) ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by norm_num)]; linarith [hsum.2.2]
      have hexp_ge : Real.exp (-21000) ≤ Real.exp (-20 * (x_eval + 60)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hmul := mul_le_mul hexp_ge (by linarith : (1 / 2 : ℝ) ≤ 1 - cumTiltVar 20 shells 145 / (60 / 2 : ℝ) ^ 2)
        (by norm_num) (le_of_lt (Real.exp_pos _))
      linarith
    have hv_ub : vSubS epsS t Δ Q (x - 2 * V) ≤ 24 * epsS :=
      vSubS_le_const (le_of_lt epsS_pos) ht_ge hΔ_abs hQ0 _
    have h24eps : 24 * epsS ≤ (1 / 2 : ℝ) * Real.exp (-21000) := by
      unfold epsS
      have hrew : Real.exp (-21000) = Real.exp 1000 * Real.exp (-22000) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hrew]
      have h1 : (48 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-22000)))
      linarith
    linarith
  · -- x > 200 ⇒ z + bM t > 2 * vM (t - 1/4), so Fsub ≤ Gcut ⇒ vSubS = 0 ≤ uPrime!
    push Not at hx
    have hu_nn : 0 ≤ uPrime shells 145 x := (uPrime_props shells 145).2.1 x
    set z := x - 2 * V
    have hbM_pos : 0 < bM t := by
      unfold bM; have := sM_ge_132 ht_ge; have := Real.log_pos (by linarith : (1 : ℝ) < sM t); positivity
    have hX_gt : 2 * vM (t - 1 / 4) < z + bM t := by
      have hv_le : vM (t - 1 / 4) ≤ 47 := by
        unfold vM sM
        have hu11 : 11 ≤ Real.sqrt (t - 1 / 4) := by
          calc (11 : ℝ) = Real.sqrt 121 := by
                rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt (t - 1 / 4) := Real.sqrt_le_sqrt (by linarith)
        have hs := sigma2_lt
        have hdiff : t - 1 / 4 - Real.sqrt (t - 1 / 4) ≤ 135 := by linarith
        have hdiff_nn : 0 ≤ t - 1 / 4 - Real.sqrt (t - 1 / 4) := by
          have : Real.sqrt (t - 1 / 4) ≤ t - 1 / 4 := by
            have hsq : (Real.sqrt (t - 1 / 4)) ^ 2 = t - 1 / 4 := Real.sq_sqrt (by linarith)
            nlinarith only [hu11, hsq]
          linarith
        nlinarith only [hdiff, hdiff_nn, hs, sigma2_pos]
      dsimp only [z]; linarith
    have hFG : Fsub t Δ Q z ≤ Gcut t Δ z := by
      by_contra hlt; push Not at hlt
      have ht' : 144 ≤ t - 1 / 4 := by
        dsimp only [t]; rw [le_sub_iff_add_le, le_div_iff₀ sigma2_pos]
        have h1 := (abs_le.mp hΔ_abs).1
        have hs := sigma2_gt
        nlinarith only [h1, hΔ_eq, hs]
      have hrew : (t - 1 / 4) + 1 / 4 = t := by ring
      have hle := Fsub_gt_Gcut_imp_le_two_vM (z := z) ht' (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) hQ0 (by rw [hrew]; linarith [vM_pos (by linarith : 16 ≤ t - 1 / 4)])
        (by rw [hrew]; exact hlt)
      rw [hrew] at hle; linarith
    unfold vSubS
    split_ifs with hz
    · rw [max_eq_left (by linarith), mul_zero]; exact hu_nn
    · exact hu_nn

/-- Global inductive lower bound for ALL `n ≥ 145` and ALL `x : ℝ`. -/
lemma uPrime_ge_vSubS_all (shells : ℕ → List ℕ)
    (hge2 : ∀ k, ∀ p ∈ shells k, 2 ≤ p)
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ shellVar (shells k))
    (hhi : ∀ k, shellVar (shells k) ≤ (7 / 4) * sigma2)
    (hDelta : ∀ k, |cumPrimeDelta shells k| ≤ 1 / 4)
    (hQ : ∀ k, cumPrimeQuartic shells k ≤ 1 / 2)
    {n : ℕ} (hn : 145 ≤ n) (x : ℝ) :
    vSubS epsS (cumPrimeVar shells n / sigma2) (cumPrimeDelta shells n)
        (cumPrimeQuartic shells n) (x - 2 * cumPrimeVar shells n) ≤
      uPrime shells n x := by
  induction n, hn using Nat.le_induction generalizing x with
  | base => exact base_case_145 shells hge2 hDelta hQ x
  | succ k hk ih =>
    have ht_k : 144 ≤ cumPrimeVar shells k / sigma2 := by
      rw [le_div_iff₀ sigma2_pos]
      have h1 := (abs_le.mp (hDelta k)).1
      have hdeq : cumPrimeDelta shells k = cumPrimeVar shells k - (k : ℝ) * sigma2 := rfl
      have hk_r : (145 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hs := sigma2_gt
      nlinarith only [h1, hdeq, hk_r, hs]
    have hV_succ : cumPrimeVar shells (k + 1) = cumPrimeVar shells k + shellVar (shells k) :=
      cumPrimeVar_succ shells k
    have hD_succ : cumPrimeDelta shells (k + 1) =
        cumPrimeDelta shells k + shellVar (shells k) - sigma2 := by
      rw [cumPrimeDelta_succ shells k]; ring
    have hQ_succ : cumPrimeQuartic shells (k + 1) =
        cumPrimeQuartic shells k + shellQuartic (shells k) := cumPrimeQuartic_succ shells k
    have ht_succ : cumPrimeVar shells (k + 1) / sigma2 =
        cumPrimeVar shells k / sigma2 + shellVar (shells k) / sigma2 := by
      rw [hV_succ, add_div]
    set z := x - 2 * cumPrimeVar shells (k + 1)
    have hx_eq : 2 * (cumPrimeVar shells k + shellVar (shells k)) + z = x := by
      dsimp only [z]; rw [hV_succ]; ring
    have hstep := mitosisShell_vSubS_step_ge (shells k) (hge2 k)
      (V := cumPrimeVar shells k) (hlo k) (hhi k) ht_k (hDelta k)
      (by rw [← hD_succ]; exact hDelta (k + 1)) (cumPrimeQuartic_nonneg shells k)
      epsS_pos epsS_le_inv_100000 z
    rw [← ht_succ, ← hD_succ, ← hQ_succ, hx_eq] at hstep
    -- Monotonicity of `mitosisShell` from `ih`!
    have ⟨hm_u, h0_u, h1_u⟩ := uPrime_props shells k
    have hv_m : Measurable (fun y => vSubS epsS (cumPrimeVar shells k / sigma2)
        (cumPrimeDelta shells k) (cumPrimeQuartic shells k) (y - 2 * cumPrimeVar shells k)) :=
      (vSubS_measurable _ _ _ _).comp (measurable_id.sub measurable_const)
    have hv_0 : ∀ y, 0 ≤ vSubS epsS (cumPrimeVar shells k / sigma2)
        (cumPrimeDelta shells k) (cumPrimeQuartic shells k) (y - 2 * cumPrimeVar shells k) :=
      fun y => vSubS_nonneg (le_of_lt epsS_pos) _ _ _ _
    have hv_1 : ∀ y, vSubS epsS (cumPrimeVar shells k / sigma2)
        (cumPrimeDelta shells k) (cumPrimeQuartic shells k) (y - 2 * cumPrimeVar shells k) ≤ 1 :=
      fun y => le_trans (vSubS_le_const (le_of_lt epsS_pos) ht_k (hDelta k)
        (cumPrimeQuartic_nonneg shells k) _) (by linarith [epsS_le_inv_100000])
    have hsc_mono := shellConv_mono (shells k) (by norm_num : (0 : ℝ) ≤ 1)
      hv_m hv_0 hv_1 hm_u h0_u h1_u ih x
    have hsc_v := shellConv_props (shells k) (by norm_num : (0 : ℝ) ≤ 1) hv_m hv_0 hv_1
    have hsc_u := shellConv_props (shells k) (by norm_num : (0 : ℝ) ≤ 1) hm_u h0_u h1_u
    have hmit_mono : mitosisShell (shells k) (fun y => vSubS epsS (cumPrimeVar shells k / sigma2)
          (cumPrimeDelta shells k) (cumPrimeQuartic shells k) (y - 2 * cumPrimeVar shells k)) x ≤
        mitosisShell (shells k) (uPrime shells k) x := by
      unfold mitosisShell; dsimp only
      nlinarith only [hsc_mono, hsc_v.2.1 x, hsc_v.2.2 x, hsc_u.2.1 x, hsc_u.2.2 x]
    exact le_trans hstep hmit_mono

/-- Single-prime tilt bounds for `lam = 100000` (used for `1 ≤ n ≤ 144` uniform front bound). -/
lemma tilt_bounds_100000 {p : ℕ} (hp : 2 ≤ p) :
    (27 / 10 : ℝ) * (1 / (2 * (p : ℝ))) ≤
      besselRatio (100000 / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ) ∧
    besselRatio (100000 / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ) ≤ 100000 * (1 / (2 * (p : ℝ))) ∧
    (1 - besselRatio (100000 / Real.sqrt (p : ℝ)) / (100000 / Real.sqrt (p : ℝ)) -
      (besselRatio (100000 / Real.sqrt (p : ℝ))) ^ 2) / (p : ℝ) ≤
      (1 / 200) * (besselRatio (100000 / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ) -
        (49 / 20) * (1 / (2 * (p : ℝ)))) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hrt_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hp_pos)
  set a := 100000 / Real.sqrt (p : ℝ)
  set c := besselRatio a
  have ha_pos : 0 < a := div_pos (by norm_num) hrt_pos
  have hrat := besselRatio_ge_rational (le_of_lt ha_pos)
  have hhalf := besselRatio_le_half (le_of_lt ha_pos)
  have hnn := besselRatio_nonneg (le_of_lt ha_pos)
  have hrt2 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
    have hsq : (141 / 100 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 2]
  have hrt_p : Real.sqrt 2 ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hp_real
  have h1p_le : 1 / (p : ℝ) ≤ (1 / Real.sqrt 2) / Real.sqrt (p : ℝ) := by
    rw [div_div, one_div_le_one_div hp_pos (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hrt_p (le_of_lt hrt_pos)
    linarith [hrt_sq]
  have hvp_le : 1 / (2 * (p : ℝ)) ≤ (100 / 282) / Real.sqrt (p : ℝ) := by
    have h1 : 1 / Real.sqrt 2 ≤ 100 / 141 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
    have h2 : (1 / Real.sqrt 2) / Real.sqrt (p : ℝ) ≤ (100 / 141) / Real.sqrt (p : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hrt_pos)
    have h3 : 1 / (2 * (p : ℝ)) = (1 / 2) * (1 / (p : ℝ)) := by ring
    linarith [show (1 / 2 : ℝ) * ((100 / 141) / Real.sqrt (p : ℝ)) = (100 / 282) / Real.sqrt (p : ℝ) by ring]
  have h_ub : c / Real.sqrt (p : ℝ) ≤ 100000 * (1 / (2 * (p : ℝ))) := by
    have h1 := div_le_div_of_nonneg_right hhalf (le_of_lt hrt_pos)
    have hrew : a / 2 / Real.sqrt (p : ℝ) = 100000 * (1 / (2 * (p : ℝ))) := by
      dsimp only [a]; field_simp [ne_of_gt hp_pos, ne_of_gt hrt_pos]; linarith [hrt_sq]
    linarith
  by_cases ha400 : 400 ≤ a
  · have hc_ge : 1 - 2 / a ≤ c := by
      refine le_trans ?_ hrat
      rw [le_div_iff₀ (by positivity)]
      have h1 : (1 - 2 / a) * (a ^ 2 + 3 * a + 4) = a ^ 2 + a - 2 - 8 / a := by
        field_simp [ne_of_gt ha_pos]; ring
      rw [h1]
      have : 0 < 8 / a := by positivity
      linarith
    have hc_99 : (995 / 1000 : ℝ) ≤ c := by
      have : 2 / a ≤ 2 / 400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha400
      linarith
    have hlb : (27 / 10 : ℝ) * (1 / (2 * (p : ℝ))) ≤ c / Real.sqrt (p : ℝ) := by
      have h1 : (27 / 10 : ℝ) * ((100 / 282) / Real.sqrt (p : ℝ)) ≤ (995 / 1000) / Real.sqrt (p : ℝ) := by
        have hpos : (0 : ℝ) < 1 / Real.sqrt (p : ℝ) := by positivity
        have hrew1 : (27 / 10 : ℝ) * ((100 / 282) / Real.sqrt (p : ℝ)) = (270 / 282) * (1 / Real.sqrt (p : ℝ)) := by ring
        have hrew2 : (995 / 1000 : ℝ) / Real.sqrt (p : ℝ) = (995 / 1000) * (1 / Real.sqrt (p : ℝ)) := by ring
        rw [hrew1, hrew2]; nlinarith only [hpos]
      have h2 := div_le_div_of_nonneg_right hc_99 (le_of_lt hrt_pos)
      linarith
    have hvar : (1 - c / a - c ^ 2) / (p : ℝ) ≤
        (1 / 200) * (c / Real.sqrt (p : ℝ) - (49 / 20) * (1 / (2 * (p : ℝ)))) := by
      have h1 : 1 - c / a - c ^ 2 ≤ 4 / a := by
        have hca : 0 ≤ c / a := div_nonneg hnn (le_of_lt ha_pos)
        by_cases hc1 : c ≤ 1
        · have h1c : 0 ≤ 1 - c := by linarith
          have h2a : 1 - c ≤ 2 / a := by linarith
          have h1c2 : 1 - c ^ 2 ≤ 4 / a := by
            nlinarith only [h1c, h2a, hc1, hnn, show 2 * (2 / a) = 4 / a by ring]
          linarith
        · push Not at hc1
          have hsq : 1 < c ^ 2 := by nlinarith only [hc1]
          have : 0 < 4 / a := div_pos (by norm_num) ha_pos
          linarith
      have h2 : (1 - c / a - c ^ 2) / (p : ℝ) ≤ (4 / 100000) / Real.sqrt (p : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hp_pos)
        have hrew : (4 / a) / (p : ℝ) = (4 / 100000) * (Real.sqrt (p : ℝ) / (p : ℝ)) := by
          dsimp only [a]; field_simp [ne_of_gt hp_pos, ne_of_gt hrt_pos]
        have hrt_inv : Real.sqrt (p : ℝ) / (p : ℝ) = 1 / Real.sqrt (p : ℝ) := by
          field_simp [ne_of_gt hp_pos, ne_of_gt hrt_pos]; linarith [hrt_sq]
        rw [hrew, hrt_inv] at hdiv
        linarith [show (4 / 100000 : ℝ) * (1 / Real.sqrt (p : ℝ)) = (4 / 100000) / Real.sqrt (p : ℝ) by ring]
      have h3 : (1 / 200 : ℝ) * (c / Real.sqrt (p : ℝ) - (49 / 20) * (1 / (2 * (p : ℝ)))) ≥
          (1 / 200) * ((995 / 1000 - (49 / 20) * (100 / 282)) / Real.sqrt (p : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right hc_99 (le_of_lt hrt_pos)
        have hmul := mul_le_mul_of_nonneg_left hvp_le (by norm_num : (0 : ℝ) ≤ 49 / 20)
        have hrew : (995 / 1000 - (49 / 20) * (100 / 282)) / Real.sqrt (p : ℝ) =
            (995 / 1000) / Real.sqrt (p : ℝ) - (49 / 20) * ((100 / 282) / Real.sqrt (p : ℝ)) := by ring
        rw [hrew]; linarith
      have h4 : (4 / 100000 : ℝ) / Real.sqrt (p : ℝ) ≤
          (1 / 200) * ((995 / 1000 - (49 / 20) * (100 / 282)) / Real.sqrt (p : ℝ)) := by
        have hpos : (0 : ℝ) < 1 / Real.sqrt (p : ℝ) := by positivity
        have hrew1 : (4 / 100000 : ℝ) / Real.sqrt (p : ℝ) = (4 / 100000) * (1 / Real.sqrt (p : ℝ)) := by ring
        have hrew2 : (1 / 200 : ℝ) * ((995 / 1000 - (49 / 20) * (100 / 282)) / Real.sqrt (p : ℝ)) =
            ((1 / 200) * (995 / 1000 - (49 / 20) * (100 / 282))) * (1 / Real.sqrt (p : ℝ)) := by ring
        rw [hrew1, hrew2]; nlinarith only [hpos]
      linarith
    exact ⟨hlb, h_ub, hvar⟩
  · push Not at ha400
    have hc_ge : a / 405 ≤ c := by
      refine le_trans ?_ hrat
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [ha_pos, ha400]
    have hmu_ge : (100000 / 405 : ℝ) / (p : ℝ) ≤ c / Real.sqrt (p : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hc_ge (le_of_lt hrt_pos)
      have hrew : a / 405 / Real.sqrt (p : ℝ) = (100000 / 405) / (p : ℝ) := by
        dsimp only [a]; field_simp [ne_of_gt hp_pos, ne_of_gt hrt_pos]; linarith [hrt_sq]
      linarith
    have hlb : (27 / 10 : ℝ) * (1 / (2 * (p : ℝ))) ≤ c / Real.sqrt (p : ℝ) := by
      have : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      linarith [show (27 / 10 : ℝ) * (1 / (2 * (p : ℝ))) = (27 / 20) * (1 / (p : ℝ)) by ring,
        show (100000 / 405 : ℝ) / (p : ℝ) = (100000 / 405) * (1 / (p : ℝ)) by ring]
    have hvar : (1 - c / a - c ^ 2) / (p : ℝ) ≤
        (1 / 200) * (c / Real.sqrt (p : ℝ) - (49 / 20) * (1 / (2 * (p : ℝ)))) := by
      have h1 : (1 - c / a - c ^ 2) / (p : ℝ) ≤ 1 / (p : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hp_pos)
        have : 0 ≤ c / a := div_nonneg hnn (le_of_lt ha_pos)
        linarith [sq_nonneg c]
      have : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      linarith [show (49 / 20 : ℝ) * (1 / (2 * (p : ℝ))) = (49 / 40) * (1 / (p : ℝ)) by ring,
        show (100000 / 405 : ℝ) / (p : ℝ) = (100000 / 405) * (1 / (p : ℝ)) by ring]
    exact ⟨hlb, h_ub, hvar⟩

lemma shellTilt_bounds_100000 (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) :
    (27 / 10 : ℝ) * shellVar ps ≤ shellTiltMean 100000 ps ∧
    shellTiltMean 100000 ps ≤ 100000 * shellVar ps ∧
    shellTiltVar 100000 ps ≤
      (1 / 200) * (shellTiltMean 100000 ps - (49 / 20) * shellVar ps) := by
  induction ps with
  | nil => simp [shellVar, shellTiltMean, shellTiltVar]
  | cons p ps ih =>
    have ⟨h1, h2, h3⟩ := tilt_bounds_100000 (hps p (List.mem_cons_self ..))
    have ⟨ih1, ih2, ih3⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
    simp only [shellVar, shellTiltMean, shellTiltVar]
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ## Section 4: Main Theorems (Theorems 31, 32, Corollary 32b & Theorem 33) -/

/-- Uniform front lower bound constant `c0S := Real.exp (-800000000000)`. -/
def c0S : ℝ := Real.exp (-800000000000)

lemma c0S_pos : 0 < c0S := Real.exp_pos _

set_option maxHeartbeats 400000 in
/-- **Theorem 31 (Non-Gaussian Steinhaus Prime-Shell Bramson Lower Tail — Diffusive Bulk):**
For EVERY finite prime-shell sequence `shells` satisfying `p ≥ 2`, `(7/10)*sigma2 ≤ shellVar ≤ (7/4)*sigma2`,
`|cumPrimeDelta| ≤ 1/4`, and `cumPrimeQuartic ≤ 1/2`, EVERY `n ≥ 145`, and EVERY
`1 ≤ y ≤ √(V_n - √(sigma2 * V_n))`:
`uPrime shells n ((n / 2) * ln 2 + V_n - (3 / 4) * ln n + y) ≥`
  `(epsS / 200) * y * exp(-2 * y) * exp(-y^2 / (2 * (V_n - √(sigma2 * V_n))))`. -/
theorem steinhaus_prime_shell_bramson_lower_tail_diffusive
    (shells : ℕ → List ℕ)
    (hge2 : ∀ k, ∀ p ∈ shells k, 2 ≤ p)
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ shellVar (shells k))
    (hhi : ∀ k, shellVar (shells k) ≤ (7 / 4) * sigma2)
    (hDelta : ∀ k, |cumPrimeDelta shells k| ≤ 1 / 4)
    (hQ : ∀ k, cumPrimeQuartic shells k ≤ 1 / 2)
    {n : ℕ} (hn : 145 ≤ n) {y : ℝ}
    (hy_lo : 1 ≤ y)
    (hy_hi : y ≤ Real.sqrt (cumPrimeVar shells n - Real.sqrt (sigma2 * cumPrimeVar shells n))) :
    (epsS / 200) * y * Real.exp (-(2 * y)) *
        Real.exp (-(y ^ 2) / (2 * (cumPrimeVar shells n - Real.sqrt (sigma2 * cumPrimeVar shells n)))) ≤
      uPrime shells n ((n : ℝ) / 2 * Real.log 2 + cumPrimeVar shells n - (3 / 4) * Real.log n + y) := by
  set V := cumPrimeVar shells n
  set Δ := cumPrimeDelta shells n
  set Q := cumPrimeQuartic shells n
  set t := V / sigma2
  have hn_r : (145 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΔ_abs : |Δ| ≤ 1 / 4 := hDelta n
  have hΔ_eq : Δ = V - (n : ℝ) * sigma2 := rfl
  have hV_pos : 0 < V := by
    have h1 := (abs_le.mp hΔ_abs).1; have hs := sigma2_gt; nlinarith only [h1, hΔ_eq, hn_r, hs]
  have ht_ge : 144 ≤ t := by
    dsimp only [t]; rw [le_div_iff₀ sigma2_pos]
    have h1 := (abs_le.mp hΔ_abs).1; have hs := sigma2_gt; nlinarith only [h1, hΔ_eq, hn_r, hs]
  have hQ0 : 0 ≤ Q := cumPrimeQuartic_nonneg shells n
  have hQ_hi : Q ≤ 1 / 2 := hQ n
  have hvM_eq : vM t = V - Real.sqrt (sigma2 * V) := by
    unfold vM sM; dsimp only [t]
    have h1 : sigma2 * (V / sigma2) = V := mul_div_cancel₀ V (ne_of_gt sigma2_pos)
    have h2 : sigma2 * Real.sqrt (V / sigma2) = Real.sqrt (sigma2 * V) := by
      rw [Real.sqrt_div (le_of_lt hV_pos), mul_div_assoc',
          show sigma2 * Real.sqrt V / Real.sqrt sigma2 =
            (Real.sqrt sigma2 * Real.sqrt sigma2) * Real.sqrt V / Real.sqrt sigma2 by
            rw [Real.mul_self_sqrt (le_of_lt sigma2_pos)],
          mul_assoc, mul_div_cancel_left₀ _ (ne_of_gt (Real.sqrt_pos.mpr sigma2_pos)),
          ← Real.sqrt_mul (le_of_lt sigma2_pos)]
    linarith [show sigma2 * (V / sigma2 - Real.sqrt (V / sigma2)) =
      sigma2 * (V / sigma2) - sigma2 * Real.sqrt (V / sigma2) by ring]
  set x := (n : ℝ) / 2 * Real.log 2 + V - (3 / 4) * Real.log n + y
  set z := x - 2 * V
  have hz_eq : z = -Δ - (3 / 4) * Real.log n + y := by
    dsimp only [z, x, Δ, cumPrimeDelta, sigma2]; ring
  set X := z + bM t
  -- Compare `bM t` vs `(3/4) * log n`
  have hsM_lt_n : sM t < (n : ℝ) := by
    unfold sM
    have h1 := (abs_le.mp hΔ_abs).2
    have h2 : t ≤ (n : ℝ) + 1 := by
      dsimp only [t]; rw [div_le_iff₀ sigma2_pos]; have hs := sigma2_gt; nlinarith only [h1, hΔ_eq, hs]
    have hu12 : 12 ≤ Real.sqrt t := by
      calc (12 : ℝ) = Real.sqrt 144 := by
            rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht_ge
    linarith
  have hX_le_y : X ≤ y + 5 / 4 := by
    have hlog_le : bM t ≤ (3 / 4) * Real.log n + 1 := by
      unfold bM
      have := Real.log_le_log (sM_pos (by linarith : 16 ≤ t)) (le_of_lt hsM_lt_n)
      linarith
    have hΔ_lo := (abs_le.mp hΔ_abs).1
    dsimp only [X]; rw [hz_eq]; linarith
  have hX_ge_y : y + 1 / 2 ≤ X := by
    have hlog_ge : (3 / 4) * Real.log n + 3 / 4 ≤ bM t := by
      unfold bM
      have h1 : (n : ℝ) / sM t ≤ 12 / 10 := by
        rw [div_le_iff₀ (sM_pos (by linarith : 16 ≤ t))]
        have hlo_t : (n : ℝ) - 1 ≤ t := by
          dsimp only [t]; rw [le_div_iff₀ sigma2_pos]
          have h1 := (abs_le.mp hΔ_abs).1; have hs := sigma2_gt; nlinarith only [h1, hΔ_eq, hs]
        have hu_le : Real.sqrt t ≤ t / 12 := by
          have hu12 : 12 ≤ Real.sqrt t := by
            calc (12 : ℝ) = Real.sqrt 144 := by
                  rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht_ge
          have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (by linarith)
          nlinarith only [hu12, hsq]
        unfold sM; nlinarith only [hlo_t, hu_le, hn_r]
      have hlog_rat : Real.log ((n : ℝ) / sM t) ≤ 1 / 5 := by
        linarith [Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < n) (sM_pos (by linarith : 16 ≤ t)))]
      rw [Real.log_div (by linarith) (ne_of_gt (sM_pos (by linarith : 16 ≤ t)))] at hlog_rat
      linarith
    have hΔ_hi := (abs_le.mp hΔ_abs).2
    dsimp only [X]; rw [hz_eq]; linarith
  -- Since `y ≥ 1`, `X ≥ y + 1/2 ≥ 3/2 > 1` and `X ≤ y + 5/4 ≤ √(vM t) + 5/4` automatically!
  have hv_le := uPrime_ge_vSubS_all shells hge2 hlo hhi hDelta hQ hn x
  have hX_lo : 1 ≤ X := by linarith
  have hX_hi : X ≤ Real.sqrt (vM t) + 5 / 4 := by rw [hvM_eq]; linarith
  have hG_half : Gcut t Δ z ≤ (1 / 2) * Fsub t Δ Q z := by
    by_cases hrt : X ≤ Real.sqrt (vM t)
    · exact Gcut_le_half_Fsub_on_bulk ht_ge hQ0 hQ_hi hX_lo hrt
    · push Not at hrt
      set u := Real.sqrt t
      have hu12 : 12 ≤ u := by
        calc (12 : ℝ) = Real.sqrt 144 := by
              rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ u := Real.sqrt_le_sqrt ht_ge
      have hu_pos : 0 < u := by linarith
      have hu_sq : u ^ 2 = t := Real.sq_sqrt (by linarith)
      have hsM_pos : 0 < sM t := sM_pos (by linarith : 16 ≤ t)
      have hsP_pos : 0 < sP t := sP_pos (by linarith : 16 ≤ t)
      have hvM_pos : 0 < vM t := vM_pos (by linarith : 16 ≤ t)
      have hvP_pos : 0 < vP t := vP_pos (by linarith : 16 ≤ t)
      have ⟨hbPM_lo, hbPM_lt⟩ := bP_sub_bM_bounds ht_ge
      unfold Gcut phiP Fsub phiFS
      have hpre_pos : 0 < Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) := by positivity
      have hs_le : (sP t * Real.sqrt (sP t))⁻¹ ≤ (sM t * Real.sqrt (sM t))⁻¹ := by
        apply inv_anti₀ (by positivity)
        have h1 : sM t ≤ sP t := by unfold sM sP; linarith
        exact mul_le_mul h1 (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (le_of_lt hsP_pos)
      have hexp_le : Real.exp (-(6 / u)) ≤ 13 * Real.exp (6 / u - 5 * Q) := by
        have hrew : Real.exp (-(6 / u)) = Real.exp (5 * Q - 12 / u) * Real.exp (6 / u - 5 * Q) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hrew]
        have h1_thm : Real.exp (5 * Q - 12 / u) ≤ Real.exp (5 / 2) := by
          have h12u : 0 < 12 / u := div_pos (by norm_num) hu_pos
          exact Real.exp_le_exp.mpr (by linarith)
        have h2_thm : Real.exp (5 / 2 : ℝ) ≤ 13 := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by ring, Real.exp_add]
          have he2 : Real.exp 2 < 74 / 10 := exp_2_lt
          have heh : Real.exp (1 / 2 : ℝ) ≤ (1 - 1 / 8 : ℝ)⁻¹ ^ 4 := by
            rw [show (1 / 2 : ℝ) = (4 : ℕ) * (1 / 8) by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (exp_le_inv_one_sub (by norm_num)) 4
          norm_num at heh; nlinarith only [he2, heh, Real.exp_pos (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_right (le_trans h1_thm h2_thm) (le_of_lt (Real.exp_pos _))
      have hlin_le : X + (bP t - bM t) + 11 / 2 ≤ 3 * ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) := by
        have hrt6 : 6 ≤ Real.sqrt (vM t) := by
          calc (6 : ℝ) = Real.sqrt 36 := by
                rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt (vM t) := Real.sqrt_le_sqrt (by linarith [vM_ge_45 ht_ge])
        have : 0 < Real.exp (-X) := Real.exp_pos _
        linarith
      have hgauss_le : Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t)) ≤
          2 * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
        have h1 : (X - 5 / 4) ^ 2 / (2 * vM t) - (X + (bP t - bM t) + 11 / 2) ^ 2 / (2 * vP t) ≤ 1 / 2 := by
          have ha : (X - 5 / 4) ^ 2 ≤ vM t := by
            have hrt_sq : (Real.sqrt (vM t)) ^ 2 = vM t := Real.sq_sqrt (le_of_lt hvM_pos)
            have hpos_x : 0 ≤ X - 5 / 4 := by linarith
            nlinarith only [hX_hi, hpos_x, hrt_sq, Real.sqrt_nonneg (vM t)]
          have hpos_g : 0 ≤ (X + (bP t - bM t) + 11 / 2) ^ 2 / (2 * vP t) := by positivity
          have hd : (X - 5 / 4) ^ 2 / (2 * vM t) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have := exp_le_inv_one_sub (by norm_num : (1 / 2 : ℝ) < 1)
          norm_num at this; exact this
        have h3 : Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t)) ≤
            Real.exp (1 / 2) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; rw [neg_div, neg_div]; linarith
        linarith [mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (-((X - 5 / 4) ^ 2) / (2 * vM t))))]
      have hfac_nn_t : 0 ≤ (X - 1 / 4) + (1 / 4) * Real.exp (-X) := by linarith [Real.exp_pos (-X)]
      have h1 := mul_le_mul hs_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
      have h2 := mul_le_mul h1 hlin_le (by linarith) (by positivity)
      have h3 := mul_le_mul h2 hgauss_le (le_of_lt (Real.exp_pos _)) (by positivity)
      have hcoef : (1 / 250 : ℝ) * (13 * 3 * 2) ≤ 1 / 2 := by norm_num
      have hbody_nn : 0 ≤ (sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / u - 5 * Q) *
          ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
        have : 0 ≤ (X - 1 / 4) + (1 / 4) * Real.exp (-X) := by linarith [Real.exp_pos (-X)]
        positivity
      have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 250)
      have h5 := mul_le_mul_of_nonneg_right hcoef hbody_nn
      have h6 : (1 / 250 : ℝ) * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / u)) *
            (X + (bP t - bM t) + 11 / 2) *
            Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t)) ≤
          (1 / 2) * ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / u - 5 * Q) *
            ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) *
            Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))) := by
        linarith [show (1 / 250 : ℝ) * ((sM t * Real.sqrt (sM t))⁻¹ * (13 * Real.exp (6 / u - 5 * Q)) *
              (3 * ((X - 1 / 4) + (1 / 4) * Real.exp (-X))) *
              (2 * Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)))) =
            (1 / 250) * (13 * 3 * 2) * ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / u - 5 * Q) *
              ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) *
              Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t))) by ring,
          show (1 / 250 : ℝ) * ((sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / u)) *
              (X + (bP t - bM t) + 11 / 2) *
              Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t))) =
            (1 / 250) * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / u)) *
              (X + (bP t - bM t) + 11 / 2) *
              Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t)) by ring]
      have h7 := mul_le_mul_of_nonneg_left h6 (le_of_lt hpre_pos)
      have hrewL : (1 / 250 : ℝ) * Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
            (80000 * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / u)) *
              (z + 5 + bP t + 1 / 2) * Real.exp (-((z + 5 + bP t + 1 / 2) ^ 2) / (2 * vP t)) / 80000) =
          (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z))) *
            ((1 / 250 : ℝ) * (sP t * Real.sqrt (sP t))⁻¹ * Real.exp (-(6 / u)) *
              (X + (bP t - bM t) + 11 / 2) *
              Real.exp (-((X + (bP t - bM t) + 11 / 2) ^ 2) / (2 * vP t))) := by
        dsimp only [X, u]; ring
      have hrewR : (1 / 2 : ℝ) * (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
            ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / u - 5 * Q) *
              ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) *
              Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)))) =
          (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z))) *
            ((1 / 2 : ℝ) * ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / u - 5 * Q) *
              ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) *
              Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)))) := by ring
      dsimp only [X, u] at hrewL hrewR h7 ⊢; linarith
  -- Lower bound `vSubS epsS t Δ Q z ≥ (epsS / 2) * Fsub t Δ Q z ≥ (epsS / 200) * y * exp(-2*y) * exp(-y^2/(2*vM t))`!
  have hv_lb : (epsS / 2) * Fsub t Δ Q z ≤ vSubS epsS t Δ Q z := by
    unfold vSubS; rw [if_pos (by linarith : 0 < z + bM t)]
    have : (1 / 2) * Fsub t Δ Q z ≤ max 0 (Fsub t Δ Q z - Gcut t Δ z) :=
      le_trans (by linarith) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_left this (le_of_lt epsS_pos)
    linarith
  have hF_lb : (1 / 100 : ℝ) * y * Real.exp (-(2 * y)) * Real.exp (-(y ^ 2) / (2 * vM t)) ≤
      Fsub t Δ Q z := by
    have hcancel := exp_neg_two_z_mul_sM_inv (by linarith : 16 ≤ t) z
    have hF_eq : Fsub t Δ Q z = Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) *
        Real.exp (-(2 * X)) * ((X - 1 / 4) + (1 / 4) * Real.exp (-X)) *
        Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
      unfold Fsub phiFS; dsimp only [X]
      rw [show Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
            ((sM t * Real.sqrt (sM t))⁻¹ * Real.exp (6 / Real.sqrt t - 5 * Q) *
              ((z + bM t - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t))) *
              Real.exp (-((z + bM t - 5 / 4) ^ 2) / (2 * vM t))) =
          (Real.exp (-(2 * Δ)) * Real.exp (6 / Real.sqrt t - 5 * Q)) *
            (Real.exp (-(2 * z)) * (sM t * Real.sqrt (sM t))⁻¹) *
            ((z + bM t - 1 / 4) + (1 / 4) * Real.exp (-(z + bM t))) *
            Real.exp (-((z + bM t - 5 / 4) ^ 2) / (2 * vM t)) by ring]
      rw [hcancel]
      have he : Real.exp (-(2 * Δ)) * Real.exp (6 / Real.sqrt t - 5 * Q) *
          (Real.exp 2 * Real.exp (-(2 * (z + bM t)))) =
          Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) * Real.exp (-(2 * (z + bM t))) := by
        rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      rw [he]
    rw [hF_eq]
    have hE0_ge : Real.exp (-1) ≤ Real.exp (-(2 * Δ) + 6 / Real.sqrt t - 5 * Q + 2) := by
      apply Real.exp_le_exp.mpr
      have hΔ_hi := (abs_le.mp hΔ_abs).2
      have : 0 < 6 / Real.sqrt t := by positivity
      linarith
    have he2X_ge : Real.exp (-(5 / 2)) * Real.exp (-(2 * y)) ≤ Real.exp (-(2 * X)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have hlin_ge : (1 / 2) * y ≤ (X - 1 / 4) + (1 / 4) * Real.exp (-X) := by
      have : 0 < Real.exp (-X) := Real.exp_pos _
      linarith
    have hgauss_ge : Real.exp (-(y ^ 2) / (2 * vM t)) ≤ Real.exp (-((X - 5 / 4) ^ 2) / (2 * vM t)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      apply div_le_div_of_nonneg_right _ (by linarith [vM_pos (by linarith : 16 ≤ t)])
      nlinarith only [hX_ge_y, hX_le_y, hy_lo]
    have hexp35 : (1 / 50 : ℝ) ≤ Real.exp (-(7 / 2)) := by
      rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
      have h72 : Real.exp (7 / 2 : ℝ) = Real.exp 2 * Real.exp 1 * Real.exp (1 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [h72]
      have he2 : Real.exp 2 < 74 / 10 := exp_2_lt
      have he1 : Real.exp 1 < 28 / 10 := by linarith [exp_1_lt]
      have heh : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have := exp_le_inv_one_sub (by norm_num : (1 / 2 : ℝ) < 1)
        norm_num at this; exact this
      have h1 : Real.exp 2 * Real.exp 1 < (74 / 10) * (28 / 10) :=
        mul_lt_mul he2 (le_of_lt he1) (Real.exp_pos 1) (by norm_num)
      have h2 := mul_le_mul (le_of_lt h1) heh (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at h2; linarith
    have hlin_nn_t : 0 ≤ (X - 1 / 4) + (1 / 4) * Real.exp (-X) := by linarith [Real.exp_pos (-X)]
    have hy_pos : 0 < y := by linarith
    have h1 := mul_le_mul hE0_ge he2X_ge (by positivity) (le_of_lt (Real.exp_pos _))
    have h2 := mul_le_mul h1 hlin_ge (by linarith) (by positivity)
    have h3 := mul_le_mul h2 hgauss_ge (le_of_lt (Real.exp_pos _)) (by positivity)
    have hcomb_e : Real.exp (-1) * Real.exp (-(5 / 2)) = Real.exp (-(7 / 2)) := by
      rw [← Real.exp_add]; norm_num
    have h4 := mul_le_mul_of_nonneg_right hexp35
      (by positivity : 0 ≤ (1 / 2) * y * Real.exp (-(2 * y)) * Real.exp (-(y ^ 2) / (2 * vM t)))
    have hrew_prod : Real.exp (-1) * (Real.exp (-(5 / 2)) * Real.exp (-(2 * y))) * ((1 / 2) * y) *
          Real.exp (-(y ^ 2) / (2 * vM t)) =
        Real.exp (-(7 / 2)) * ((1 / 2) * y * Real.exp (-(2 * y)) * Real.exp (-(y ^ 2) / (2 * vM t))) := by
      rw [← hcomb_e]; ring
    have hrew_100 : (1 / 50 : ℝ) * ((1 / 2) * y * Real.exp (-(2 * y)) * Real.exp (-(y ^ 2) / (2 * vM t))) =
        (1 / 100) * y * Real.exp (-(2 * y)) * Real.exp (-(y ^ 2) / (2 * vM t)) := by ring
    exact le_trans (le_trans (le_of_eq hrew_100.symm) h4) (le_trans (le_of_eq hrew_prod.symm) h3)
  have hu_step := le_trans (le_trans (mul_le_mul_of_nonneg_left hF_lb (by linarith [epsS_pos] : 0 ≤ epsS / 2)) hv_lb) hv_le
  rw [← hvM_eq]
  linarith [show epsS / 2 * ((1 / 100 : ℝ) * y * Real.exp (-(2 * y)) * Real.exp (-(y ^ 2) / (2 * vM t))) =
    epsS / 200 * y * Real.exp (-(2 * y)) * Real.exp (-(y ^ 2) / (2 * vM t)) by ring]

/-- **Theorem 32 (Non-Gaussian Steinhaus Prime-Shell Uniform Front Lower Bound):**
For EVERY `n ≥ 1` and EVERY `y ≤ 0`:
`uPrime shells n ((n / 2) * ln 2 + V_n - (3 / 4) * ln n + y) ≥ c0S`. -/
theorem steinhaus_prime_shell_bramson_front_lower_bound
    (shells : ℕ → List ℕ)
    (hge2 : ∀ k, ∀ p ∈ shells k, 2 ≤ p)
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ shellVar (shells k))
    (hhi : ∀ k, shellVar (shells k) ≤ (7 / 4) * sigma2)
    (hDelta : ∀ k, |cumPrimeDelta shells k| ≤ 1 / 4)
    (hQ : ∀ k, cumPrimeQuartic shells k ≤ 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : y ≤ 0) :
    c0S ≤ uPrime shells n ((n : ℝ) / 2 * Real.log 2 + cumPrimeVar shells n - (3 / 4) * Real.log n + y) := by
  by_cases hn145 : 145 ≤ n
  · -- For n ≥ 145, evaluate Theorem 31 at y = 1 and apply `uPrime_antitone`!
    have ht_ge : 144 ≤ cumPrimeVar shells n / sigma2 := by
      rw [le_div_iff₀ sigma2_pos]
      have h1 := (abs_le.mp (hDelta n)).1
      have hdeq : cumPrimeDelta shells n = cumPrimeVar shells n - (n : ℝ) * sigma2 := rfl
      have hn_r : (145 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn145
      have hs := sigma2_gt
      nlinarith only [h1, hdeq, hn_r, hs]
    have hvM_eq : vM (cumPrimeVar shells n / sigma2) =
        cumPrimeVar shells n - Real.sqrt (sigma2 * cumPrimeVar shells n) := by
      set V := cumPrimeVar shells n
      have hV_pos : 0 < V := by
        have h1 := (abs_le.mp (hDelta n)).1
        have hdeq : cumPrimeDelta shells n = V - (n : ℝ) * sigma2 := rfl
        have hn_r : (145 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn145
        have hs := sigma2_gt; nlinarith only [h1, hdeq, hn_r, hs]
      unfold vM sM
      have h1 : sigma2 * (V / sigma2) = V := mul_div_cancel₀ V (ne_of_gt sigma2_pos)
      have h2 : sigma2 * Real.sqrt (V / sigma2) = Real.sqrt (sigma2 * V) := by
        rw [Real.sqrt_div (le_of_lt hV_pos), mul_div_assoc',
            show sigma2 * Real.sqrt V / Real.sqrt sigma2 =
              (Real.sqrt sigma2 * Real.sqrt sigma2) * Real.sqrt V / Real.sqrt sigma2 by
              rw [Real.mul_self_sqrt (le_of_lt sigma2_pos)],
            mul_assoc, mul_div_cancel_left₀ _ (ne_of_gt (Real.sqrt_pos.mpr sigma2_pos)),
            ← Real.sqrt_mul (le_of_lt sigma2_pos)]
      linarith [show sigma2 * (V / sigma2 - Real.sqrt (V / sigma2)) =
        sigma2 * (V / sigma2) - sigma2 * Real.sqrt (V / sigma2) by ring]
    have h1_le_rt : 1 ≤ Real.sqrt (cumPrimeVar shells n - Real.sqrt (sigma2 * cumPrimeVar shells n)) := by
      rw [← hvM_eq]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (vM (cumPrimeVar shells n / sigma2)) := Real.sqrt_le_sqrt (by linarith [vM_ge_45 ht_ge])
    have hthm31 := steinhaus_prime_shell_bramson_lower_tail_diffusive shells hge2 hlo hhi hDelta hQ
      hn145 le_rfl h1_le_rt
    have hanti := uPrime_antitone shells n (by linarith :
      (n : ℝ) / 2 * Real.log 2 + cumPrimeVar shells n - (3 / 4) * Real.log n + y ≤
      (n : ℝ) / 2 * Real.log 2 + cumPrimeVar shells n - (3 / 4) * Real.log n + 1)
    have hge_c0 : c0S ≤ (epsS / 200) * 1 * Real.exp (-(2 * 1)) *
        Real.exp (-(1 ^ 2) / (2 * (cumPrimeVar shells n - Real.sqrt (sigma2 * cumPrimeVar shells n)))) := by
      have hv45 : 45 ≤ cumPrimeVar shells n - Real.sqrt (sigma2 * cumPrimeVar shells n) := by
        rw [← hvM_eq]; exact vM_ge_45 ht_ge
      have hgauss : Real.exp (-1) ≤ Real.exp (-(1 ^ 2) / (2 * (cumPrimeVar shells n - Real.sqrt (sigma2 * cumPrimeVar shells n)))) := by
        apply Real.exp_le_exp.mpr; rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]; linarith
      have hc0_le : c0S ≤ (epsS / 200) * Real.exp (-2) * Real.exp (-1) := by
        unfold c0S epsS
        rw [mul_assoc, ← Real.exp_add, show (-2 : ℝ) + -1 = -3 by norm_num]
        have hrew : Real.exp (-22000) / 200 * Real.exp (-3) = Real.exp (-22003) / 200 := by
          rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; norm_num
        rw [hrew, le_div_iff₀ (by norm_num)]
        have h200 : (200 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
        have h1 : Real.exp (-800000000000) * 200 ≤ Real.exp (-800000000000) * Real.exp 1000 :=
          mul_le_mul_of_nonneg_left h200 (le_of_lt (Real.exp_pos _))
        rw [← Real.exp_add] at h1
        exact le_trans h1 (Real.exp_le_exp.mpr (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left hgauss
        (by linarith [mul_pos (div_pos epsS_pos (by norm_num : (0 : ℝ) < 200)) (Real.exp_pos (-2))] :
          0 ≤ (epsS / 200) * Real.exp (-2))
      linarith [show (epsS / 200) * 1 * Real.exp (-(2 * 1)) = (epsS / 200) * Real.exp (-2) by norm_num]
    linarith
  · -- For 1 ≤ n ≤ 144, use `paraKer_uPrime_le` with `lam = 100000` and `R = cumTiltMean - x_n`!
    push Not at hn145
    set V := cumPrimeVar shells n
    set x_n := (n : ℝ) / 2 * Real.log 2 + V - (3 / 4) * Real.log n
    have hsum : (27 / 10 : ℝ) * V ≤ cumTiltMean 100000 shells n ∧
        cumTiltMean 100000 shells n ≤ 100000 * V ∧
        cumTiltVar 100000 shells n ≤ (1 / 200) * (cumTiltMean 100000 shells n - (49 / 20) * V) := by
      have hall : ∀ j ∈ Finset.range n,
          (27 / 10 : ℝ) * shellVar (shells j) ≤ shellTiltMean 100000 (shells j) ∧
          shellTiltMean 100000 (shells j) ≤ 100000 * shellVar (shells j) ∧
          shellTiltVar 100000 (shells j) ≤
            (1 / 200) * (shellTiltMean 100000 (shells j) - (49 / 20) * shellVar (shells j)) :=
        fun j _ => shellTilt_bounds_100000 (shells j) (hge2 j)
      refine ⟨?_, ?_, ?_⟩
      · have h1 := Finset.sum_le_sum (fun j hj => (hall j hj).1)
        rw [← Finset.mul_sum] at h1; exact h1
      · have h2 := Finset.sum_le_sum (fun j hj => (hall j hj).2.1)
        rw [← Finset.mul_sum] at h2; exact h2
      · have h3 := Finset.sum_le_sum (fun j hj => (hall j hj).2.2)
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at h3
        exact h3
    have hV_lo : 24 / 100 ≤ V := by
      have h1 := Finset.sum_le_sum (s := Finset.range n) (fun j _ => hlo j)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hs := sigma2_gt
      change (n : ℝ) * ((7 / 10) * sigma2) ≤ V at h1
      nlinarith only [h1, hn1, hs]
    have hV_hi : V ≤ 51 := by
      have h1 := (abs_le.mp (hDelta n)).2
      have hdeq : cumPrimeDelta shells n = V - (n : ℝ) * sigma2 := rfl
      have hn144 : (n : ℝ) ≤ 144 := by exact_mod_cast (by omega : n ≤ 144)
      have hs := sigma2_lt
      nlinarith only [h1, hdeq, hn144, hs]
    have hxn_le : x_n ≤ (49 / 20 : ℝ) * V := by
      by_cases hn1 : n = 1
      · subst hn1
        have hV1 : (7 / 10) * sigma2 ≤ V := by
          dsimp only [V, cumPrimeVar]; simp only [Finset.sum_range_one]; exact hlo 0
        have hxn1 : x_n = sigma2 + V := by
          dsimp only [x_n, sigma2]; simp; ring
        rw [hxn1]; linarith
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        have hlog2 : (3 / 2 : ℝ) * sigma2 ≤ (3 / 4) * Real.log (n : ℝ) := by
          have : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
          unfold sigma2; linarith
        have h1 := (abs_le.mp (hDelta n)).1
        have hdeq : cumPrimeDelta shells n = V - (n : ℝ) * sigma2 := rfl
        have hs := sigma2_gt
        have hxn_eq : x_n = (n : ℝ) * sigma2 + V - (3 / 4) * Real.log n := by
          dsimp only [x_n, sigma2]; ring
        rw [hxn_eq]; nlinarith only [hlog2, h1, hdeq, hs, hV_lo]
    set R := cumTiltMean 100000 shells n - x_n
    have hR_ge : 1 / 20 ≤ R := by dsimp only [R]; linarith [hsum.1, hxn_le, hV_lo]
    have hR_pos : 0 < R := by linarith
    have hpara := paraKer_uPrime_le shells hge2 (by norm_num : (0 : ℝ) < 100000) hR_pos n (x_n + R / 2)
    have hanti : uPrime shells n (x_n + R / 2) ≤ uPrime shells n (x_n + y) :=
      uPrime_antitone shells n (by linarith)
    have hpara_lb : c0S ≤ paraKer 100000 R (cumTiltMean 100000 shells n)
        (cumTiltVar 100000 shells n / (R / 2) ^ 2) (x_n + R / 2) := by
      unfold paraKer
      have hzero : x_n + R / 2 - cumTiltMean 100000 shells n + R / 2 = 0 := by dsimp only [R]; ring
      rw [hzero, zero_div, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
      have hvar_le : cumTiltVar 100000 shells n / (R / 2) ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : cumTiltVar 100000 shells n ≤ (1 / 200) * R := by dsimp only [R]; linarith [hsum.2.2, hxn_le]
        nlinarith only [h1, hR_ge]
      have hexp_ge : 2 * c0S ≤ Real.exp (-100000 * (x_n + R / 2 + R)) := by
        have harg : x_n + R / 2 + R ≤ 7700000 := by
          have : x_n + R = cumTiltMean 100000 shells n := by dsimp only [R]; ring
          have hxn_nn : 0 ≤ x_n := by
            by_cases hn1 : n = 1
            · subst hn1; dsimp only [x_n]; simp; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), hV_lo]
            · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
              have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
                have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (n : ℝ) / 2)
                have hsp : Real.log (n : ℝ) = Real.log ((n : ℝ) / 2) + Real.log 2 := by
                  rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
                linarith [Real.log_two_lt_d9]
              have hxn_eq : x_n = (n : ℝ) * sigma2 + V - (3 / 4) * Real.log n := by
                dsimp only [x_n, sigma2]; ring
              have h1 := (abs_le.mp (hDelta n)).1
              have hdeq : cumPrimeDelta shells n = V - (n : ℝ) * sigma2 := rfl
              have hs := sigma2_gt
              rw [hxn_eq]; nlinarith only [hlog_n, h1, hdeq, hs, hn2]
          dsimp only [R] at *; linarith [hsum.2.1, hV_hi]
        unfold c0S
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h1 : 2 * Real.exp (-800000000000) ≤ Real.exp 1 * Real.exp (-800000000000) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
        rw [← Real.exp_add] at h1
        exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
      have hmul := mul_le_mul hexp_ge (by linarith : (1 / 2 : ℝ) ≤ 1 - cumTiltVar 100000 shells n / (R / 2) ^ 2)
        (by norm_num) (le_of_lt (Real.exp_pos _))
      linarith
    linarith

/-- **Corollary 32b (Complete Two-Sided Non-Gaussian Steinhaus Bramson Front):**
Combines Module 10 (Theorem 28 upper tail) with Theorems 31 and 32 to pin the exact
`(n/2)*ln 2 + V_n - (3/4)*ln n` non-Gaussian Steinhaus Bramson front from both above and below
for EVERY `n ≥ 1` and EVERY finite prime-shell sequence in the Mertens + quartic envelope. -/
theorem steinhaus_prime_shell_bramson_two_sided_front
    (shells : ℕ → List ℕ)
    (hge2 : ∀ k, ∀ p ∈ shells k, 2 ≤ p)
    (hlo : ∀ k, (7 / 10) * sigma2 ≤ shellVar (shells k))
    (hhi : ∀ k, shellVar (shells k) ≤ (7 / 4) * sigma2)
    (hDelta : ∀ k, |cumPrimeDelta shells k| ≤ 1 / 4)
    (hQ : ∀ k, cumPrimeQuartic shells k ≤ 1 / 2) :
    (∀ n ≥ 1, ∀ y ≥ 0,
      uPrime shells n ((n : ℝ) / 2 * Real.log 2 + cumPrimeVar shells n - (3 / 4) * Real.log n + y) ≤
        80000 * (1 + y) * Real.exp (-(2 * y))) ∧
    (∀ n ≥ 1, ∀ y ≤ 0,
      c0S ≤ uPrime shells n ((n : ℝ) / 2 * Real.log 2 + cumPrimeVar shells n - (3 / 4) * Real.log n + y)) ∧
    (∀ n ≥ 145, ∀ y, 1 ≤ y →
      y ≤ Real.sqrt (cumPrimeVar shells n - Real.sqrt (sigma2 * cumPrimeVar shells n)) →
      (epsS / 200) * y * Real.exp (-(2 * y)) *
          Real.exp (-(y ^ 2) / (2 * (cumPrimeVar shells n - Real.sqrt (sigma2 * cumPrimeVar shells n)))) ≤
        uPrime shells n ((n : ℝ) / 2 * Real.log 2 + cumPrimeVar shells n - (3 / 4) * Real.log n + y)) :=
  ⟨fun n hn y hy => steinhaus_prime_shell_bramson_upper_tail hge2 hhi hDelta n hn y hy,
   fun _ hn _ hy => steinhaus_prime_shell_bramson_front_lower_bound shells hge2 hlo hhi hDelta hQ hn hy,
   fun _ hn _ hy1 hy2 => steinhaus_prime_shell_bramson_lower_tail_diffusive shells hge2 hlo hhi hDelta hQ hn hy1 hy2⟩

/-- **Theorem 33 (Real Prime Shells `P_1 = [2,3,5,7]` and `P_2 = [11..53]` Quartic Verification):**
Certifies that the real dyadic prime shells `P_1` and `P_2` satisfy `shellQuartic P_1 + shellQuartic P_2 ≤ 1 / 2`. -/
theorem real_steinhaus_shells_1_2_verify_quartic :
    shellQuartic [2, 3, 5, 7] + shellQuartic [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] ≤ 1 / 2 := by
  simp only [shellQuartic]; norm_num

end

end ZetaZeroCertificates.SteinhausPrimeLowerTailFull
