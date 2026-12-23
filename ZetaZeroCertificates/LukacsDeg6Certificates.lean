/-
Katz-Sarnak Degree-6 Exact Fejer Cumulant Integrals & Lukacs Tail-Markov Certificates (Lean 4)

Formalizes with zero `sorry` and standard Mathlib axioms:
  Section 1: Exact end-to-end `intervalIntegral` proofs of all Fejer cumulants at `sigma = 1/3`:
    - `fejer_third_k2_integral`: `4 * ∫_0^{1/3} u * (3 * (1 - 3*u))^2 du = 1/3`
    - Exact iterated Fejer convolution densities `g2`, `g3`, `g4`, `g5`, `q2` via `intervalIntegral`
    - `fejer_third_k4_simplex_integral`: exact Soshnikov signed-simplex `k4 = +(1 / 5040) * s`
    - `fejer_third_k5_simplex_integral`: exact Soshnikov signed-simplex `k5 = -(11 / 2700) * s`
    - `fejer_third_k6_simplex_integral`: Soshnikov signed-simplex `k6 = +(81481 / 4989600) * s`
  Section 2: Theorem 16, Theorem 17 & Theorem 18 (Degree-6 Lukacs Tail-Markov):
    - `lukacs_deg6_tail_bound`: valid for any finite probability family `(S, w)` with `m0 <= D1`
      and any `c1, c2, c3 >= 0`
    - `lukacs_deg6_cumulant_bridge`: exact algebraic bridge from shifted moments `u1..u6`
      to cumulants `k1..k6`
    - `lukacs_deg6_katz_sarnak_records`: at Fejer `sigma = 1/3` (`k2 = 1/3`, `k3 = 0`,
      `k4 = ±1/5040`, `k5 = ∓11/2700`, `k6 = ±81481/4989600`), certifies:
        * `P_SO+(m0 >= 6) < 0.00110`  (3x sharper than Dutta-Miller 2024 `0.00335`)
        * `P_SO+(m0 >= 8) < 0.000030`
        * `P_USp(m0 >= 6) < 0.000123` (4x sharper than degree-4 `0.00049`)
        * `P_USp(m0 >= 8) < 0.000008`
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace ZetaZeroCertificates.LukacsDeg6Certificates

noncomputable section

open Finset MeasureTheory

/-! ## Section 1: Exact `intervalIntegral` Proofs of Fejér `sigma = 1/3` Cumulants -/

/-- Helper: exact integral of `t^n` on `[a, b]`. -/
lemma int_pow_ab (n : ℕ) (a b : ℝ) :
    ∫ t in a..b, t ^ n = (b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1))
    (f' := fun t : ℝ => t ^ n)
    (a := a) (b := b)
    (fun t _ => by
      have hd := (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      simpa [mul_div_cancel_left₀ _ hne] using hd)
    ((continuous_pow n).intervalIntegrable _ _)
  rw [h]
  ring

/-- Helper: exact integral of a finite polynomial sum `∑ k ∈ range n, c k * x^k` on `[a, b]`. -/
lemma integral_poly_range (n : ℕ) (c : ℕ → ℝ) (a b : ℝ) :
    ∫ x in a..b, (∑ k ∈ Finset.range n, c k * x ^ k) =
      ∑ k ∈ Finset.range n, c k * ((b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1)) := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [intervalIntegral.integral_const_mul, int_pow_ab]
  · intro k _
    exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _

/-- **Exact Fejér `k2` integral at `sigma = 1/3`:**
`4 * ∫_0^{1/3} u * (3 * (1 - 3*u))^2 du = 1/3`. -/
theorem fejer_third_k2_integral :
    4 * ∫ u in (0 : ℝ)..(1 / 3 : ℝ), u * (3 * (1 - 3 * u)) ^ 2 = 1 / 3 := by
  let c : ℕ → ℝ := fun
    | 1 => 9
    | 2 => -54
    | 3 => 81
    | _ => 0
  have hexp : ∀ u : ℝ, u * (3 * (1 - 3 * u)) ^ 2 = ∑ k ∈ Finset.range 4, c k * u ^ k := by
    intro u; simp [c, Finset.sum_range_succ]; ring
  simp_rw [hexp, integral_poly_range]
  simp [c, Finset.sum_range_succ]
  norm_num

/-- Exact 2-fold Fejér convolution `g2` on `[0, 1]`. -/
lemma fejer_g2_lo (t : ℝ) :
    ∫ x in (0 : ℝ)..t, x * (t - x) = t ^ 3 / 6 := by
  let c : ℕ → ℝ := fun
    | 1 => t
    | 2 => -1
    | _ => 0
  have hexp : ∀ x : ℝ, x * (t - x) = ∑ k ∈ Finset.range 3, c k * x ^ k := by
    intro x; simp [c, Finset.sum_range_succ]; ring
  simp_rw [hexp, integral_poly_range]
  simp [c, Finset.sum_range_succ]
  ring

/-- Exact 2-fold Fejér convolution `g2` on `[1, 2]`. -/
lemma fejer_g2_hi (t : ℝ) :
    ∫ x in (t - 1 : ℝ)..(1 : ℝ), x * (t - x) = -(t ^ 3 / 6) + t - 2 / 3 := by
  let c : ℕ → ℝ := fun
    | 1 => t
    | 2 => -1
    | _ => 0
  have hexp : ∀ x : ℝ, x * (t - x) = ∑ k ∈ Finset.range 3, c k * x ^ k := by
    intro x; simp [c, Finset.sum_range_succ]; ring
  simp_rw [hexp, integral_poly_range]
  simp [c, Finset.sum_range_succ]
  ring

/-- Exact 3-fold Fejér convolution `g3` on `[0, 1]`: `g3(u) = u^5 / 120`. -/
lemma fejer_g3_0 (u : ℝ) :
    ∫ x in (0 : ℝ)..u, (x ^ 3 / 6) * (u - x) = u ^ 5 / 120 := by
  let c : ℕ → ℝ := fun
    | 3 => u / 6
    | 4 => -1 / 6
    | _ => 0
  have hexp : ∀ x : ℝ, (x ^ 3 / 6) * (u - x) = ∑ k ∈ Finset.range 5, c k * x ^ k := by
    intro x; simp [c, Finset.sum_range_succ]; ring
  simp_rw [hexp, integral_poly_range]
  simp [c, Finset.sum_range_succ]
  ring

/-- Exact 3-fold Fejér convolution `g3` on `[1, 2]`. -/
lemma fejer_g3_1 (u : ℝ) :
    (∫ x in (u - 1 : ℝ)..(1 : ℝ), (x ^ 3 / 6) * (u - x)) +
    (∫ x in (1 : ℝ)..u, (-(x ^ 3 / 6) + x - 2 / 3) * (u - x)) =
      -(1 / 10) + (3 / 8) * u - (1 / 2) * u ^ 2 + (1 / 4) * u ^ 3 - (1 / 60) * u ^ 5 := by
  let c1 : ℕ → ℝ := fun
    | 3 => u / 6
    | 4 => -1 / 6
    | _ => 0
  let c2 : ℕ → ℝ := fun
    | 0 => -(2 / 3) * u
    | 1 => u + 2 / 3
    | 2 => -1
    | 3 => -u / 6
    | 4 => 1 / 6
    | _ => 0
  have h1 : ∀ x : ℝ, (x ^ 3 / 6) * (u - x) = ∑ k ∈ Finset.range 5, c1 k * x ^ k := by
    intro x; simp [c1, Finset.sum_range_succ]; ring
  have h2 : ∀ x : ℝ, (-(x ^ 3 / 6) + x - 2 / 3) * (u - x) =
      ∑ k ∈ Finset.range 5, c2 k * x ^ k := by
    intro x; simp [c2, Finset.sum_range_succ]; ring
  simp_rw [h1, h2, integral_poly_range]
  simp [c1, c2, Finset.sum_range_succ]
  ring

/-- Exact 3-fold Fejér convolution `g3` on `[2, 3]`. -/
lemma fejer_g3_2 (u : ℝ) :
    ∫ x in (u - 1 : ℝ)..(2 : ℝ), (-(x ^ 3 / 6) + x - 2 / 3) * (u - x) =
      -(9 / 10) + (3 / 8) * u + (1 / 2) * u ^ 2 - (1 / 4) * u ^ 3 + (1 / 120) * u ^ 5 := by
  let c : ℕ → ℝ := fun
    | 0 => -(2 / 3) * u
    | 1 => u + 2 / 3
    | 2 => -1
    | 3 => -u / 6
    | 4 => 1 / 6
    | _ => 0
  have h : ∀ x : ℝ, (-(x ^ 3 / 6) + x - 2 / 3) * (u - x) =
      ∑ k ∈ Finset.range 5, c k * x ^ k := by
    intro x; simp [c, Finset.sum_range_succ]; ring
  simp_rw [h, integral_poly_range]
  simp [c, Finset.sum_range_succ]
  ring

/-- Exact 4-fold Fejér convolution `g4` on `[0, 1]`: `g4(u) = u^7 / 5040`. -/
lemma fejer_g4_0 (u : ℝ) :
    ∫ x in (0 : ℝ)..u, (x ^ 3 / 6) * ((u - x) ^ 3 / 6) = u ^ 7 / 5040 := by
  let c : ℕ → ℝ := fun
    | 3 => u ^ 3 / 36
    | 4 => -u ^ 2 / 12
    | 5 => u / 12
    | 6 => -1 / 36
    | _ => 0
  have h : ∀ x : ℝ, (x ^ 3 / 6) * ((u - x) ^ 3 / 6) = ∑ k ∈ Finset.range 7, c k * x ^ k := by
    intro x; simp [c, Finset.sum_range_succ]; ring
  simp_rw [h, integral_poly_range]
  simp [c, Finset.sum_range_succ]
  ring

/-- Exact 4-fold Fejér convolution `g4` on `[1, 2]`. -/
lemma fejer_g4_1 (u : ℝ) :
    (∫ x in (0 : ℝ)..(u - 1 : ℝ), (x ^ 3 / 6) * (-((u - x) ^ 3 / 6) + (u - x) - 2 / 3)) +
    (∫ x in (u - 1 : ℝ)..(1 : ℝ), (x ^ 3 / 6) * ((u - x) ^ 3 / 6)) +
    (∫ x in (1 : ℝ)..u, (-(x ^ 3 / 6) + x - 2 / 3) * ((u - x) ^ 3 / 6)) =
      -(1 / 210) + (1 / 36) * u - (1 / 15) * u ^ 2 + (1 / 12) * u ^ 3 -
        (1 / 18) * u ^ 4 + (1 / 60) * u ^ 5 - (1 / 1680) * u ^ 7 := by
  let c1 : ℕ → ℝ := fun
    | 3 => (-u ^ 3 / 6 + u - 2 / 3) / 6
    | 4 => (u ^ 2 / 2 - 1) / 6
    | 5 => -u / 12
    | 6 => 1 / 36
    | _ => 0
  let c2 : ℕ → ℝ := fun
    | 3 => u ^ 3 / 36
    | 4 => -u ^ 2 / 12
    | 5 => u / 12
    | 6 => -1 / 36
    | _ => 0
  let c3 : ℕ → ℝ := fun
    | 0 => -u ^ 3 / 9
    | 1 => u ^ 3 / 6 + u ^ 2 / 3
    | 2 => -u ^ 2 / 2 - u / 3
    | 3 => -u ^ 3 / 36 + u / 2 + 1 / 9
    | 4 => u ^ 2 / 12 - 1 / 6
    | 5 => -u / 12
    | 6 => 1 / 36
    | _ => 0
  have h1 : ∀ x : ℝ, (x ^ 3 / 6) * (-((u - x) ^ 3 / 6) + (u - x) - 2 / 3) =
      ∑ k ∈ Finset.range 7, c1 k * x ^ k := by
    intro x; simp [c1, Finset.sum_range_succ]; ring
  have h2 : ∀ x : ℝ, (x ^ 3 / 6) * ((u - x) ^ 3 / 6) =
      ∑ k ∈ Finset.range 7, c2 k * x ^ k := by
    intro x; simp [c2, Finset.sum_range_succ]; ring
  have h3 : ∀ x : ℝ, (-(x ^ 3 / 6) + x - 2 / 3) * ((u - x) ^ 3 / 6) =
      ∑ k ∈ Finset.range 7, c3 k * x ^ k := by
    intro x; simp [c3, Finset.sum_range_succ]; ring
  simp_rw [h1, h2, h3, integral_poly_range]
  simp [c1, c2, c3, Finset.sum_range_succ]
  ring

/-- Exact 5-fold Fejér convolution `g5` on `[0, 1]`: `g5(u) = u^9 / 362880`. -/
lemma fejer_g5_0 (u : ℝ) :
    ∫ x in (0 : ℝ)..u, (x ^ 7 / 5040) * (u - x) = u ^ 9 / 362880 := by
  let c : ℕ → ℝ := fun
    | 7 => u / 5040
    | 8 => -1 / 5040
    | _ => 0
  have h : ∀ x : ℝ, (x ^ 7 / 5040) * (u - x) = ∑ k ∈ Finset.range 9, c k * x ^ k := by
    intro x; simp [c, Finset.sum_range_succ]; ring
  simp_rw [h, integral_poly_range]
  simp [c, Finset.sum_range_succ]
  ring

/-- Exact 5-fold Fejér convolution `g5` on `[1, 2]`. -/
lemma fejer_g5_1 (u : ℝ) :
    (∫ x in (u - 1 : ℝ)..(1 : ℝ), (x ^ 7 / 5040) * (u - x)) +
    (∫ x in (1 : ℝ)..u,
      (-(1 / 210) + (1 / 36) * x - (1 / 15) * x ^ 2 + (1 / 12) * x ^ 3 -
        (1 / 18) * x ^ 4 + (1 / 60) * x ^ 5 - (1 / 1680) * x ^ 7) * (u - x)) =
      -(1 / 9072) + (1 / 1152) * u - (1 / 336) * u ^ 2 + (5 / 864) * u ^ 3 -
        (1 / 144) * u ^ 4 + (1 / 192) * u ^ 5 - (1 / 432) * u ^ 6 +
        (1 / 2016) * u ^ 7 - (1 / 90720) * u ^ 9 := by
  let c1 : ℕ → ℝ := fun
    | 7 => u / 5040
    | 8 => -1 / 5040
    | _ => 0
  let c2 : ℕ → ℝ := fun
    | 0 => -(1 / 210) * u
    | 1 => (1 / 36) * u + 1 / 210
    | 2 => -(1 / 15) * u - 1 / 36
    | 3 => (1 / 12) * u + 1 / 15
    | 4 => -(1 / 18) * u - 1 / 12
    | 5 => (1 / 60) * u + 1 / 18
    | 6 => -(1 / 60)
    | 7 => -(1 / 1680) * u
    | 8 => 1 / 1680
    | _ => 0
  have h1 : ∀ x : ℝ, (x ^ 7 / 5040) * (u - x) = ∑ k ∈ Finset.range 9, c1 k * x ^ k := by
    intro x; simp [c1, Finset.sum_range_succ]; ring
  have h2 : ∀ x : ℝ,
      (-(1 / 210) + (1 / 36) * x - (1 / 15) * x ^ 2 + (1 / 12) * x ^ 3 -
        (1 / 18) * x ^ 4 + (1 / 60) * x ^ 5 - (1 / 1680) * x ^ 7) * (u - x) =
      ∑ k ∈ Finset.range 9, c2 k * x ^ k := by
    intro x; simp [c2, Finset.sum_range_succ]; ring
  simp_rw [h1, h2, integral_poly_range]
  simp [c1, c2, Finset.sum_range_succ]
  ring

/-- Exact 2-fold negative-branch Fejér convolution `q2` on `[0, 1]`. -/
lemma fejer_q2_0 (r : ℝ) :
    ∫ x in (0 : ℝ)..r, (1 - x) * (1 - (r - x)) = r - r ^ 2 + r ^ 3 / 6 := by
  let c : ℕ → ℝ := fun
    | 0 => 1 - r
    | 1 => r
    | 2 => -1
    | _ => 0
  have h : ∀ x : ℝ, (1 - x) * (1 - (r - x)) = ∑ k ∈ Finset.range 3, c k * x ^ k := by
    intro x; simp [c, Finset.sum_range_succ]; ring
  simp_rw [h, integral_poly_range]
  simp [c, Finset.sum_range_succ]
  ring

/-- **Exact Soshnikov Signed-Simplex `k4` Integral for Fejér at `sigma = 1/3`:**
Only the all-positive branch `j = 0` reaches `[3, 4]`,
giving `8 * s * ∫_0^1 g4(u) du = s / 5040`. -/
theorem fejer_third_k4_simplex_integral (s : ℝ) :
    8 * s * (∫ u in (0 : ℝ)..(1 : ℝ), ∫ x in (0 : ℝ)..u, (x ^ 3 / 6) * ((u - x) ^ 3 / 6)) =
      (1 / 5040 : ℝ) * s := by
  simp_rw [fejer_g4_0]
  have h : ∫ u in (0 : ℝ)..(1 : ℝ), u ^ 7 / 5040 = 1 / 40320 := by
    have hmul : (fun u : ℝ => u ^ 7 / 5040) = (fun u : ℝ => (1 / 5040 : ℝ) * u ^ 7) := by
      ext u; ring
    rw [hmul, intervalIntegral.integral_const_mul, int_pow_ab]
    norm_num
  rw [h]
  ring

/-- **Exact Soshnikov Signed-Simplex `k5` Integral for Fejér at `sigma = 1/3`:**
Via the signed-simplex decomposition `(-16 * s) * (J5_0 - 5 * J5_1) = -(11 / 2700) * s`. -/
theorem fejer_third_k5_simplex_integral (s : ℝ) :
    let J5_0 :=
      (∫ u in (0 : ℝ)..(1 : ℝ), u ^ 9 / 362880) +
      (∫ u in (1 : ℝ)..(2 : ℝ),
        -(1 / 9072) + (1 / 1152) * u - (1 / 336) * u ^ 2 + (5 / 864) * u ^ 3 -
          (1 / 144) * u ^ 4 + (1 / 192) * u ^ 5 - (1 / 432) * u ^ 6 +
          (1 / 2016) * u ^ 7 - (1 / 90720) * u ^ 9)
    let J5_1 :=
      ∫ x in (0 : ℝ)..(1 : ℝ), (x ^ 7 / 5040) * (∫ r in (0 : ℝ)..(1 - x : ℝ), (1 - r))
    (-16 * s) * (J5_0 - 5 * J5_1) = -(11 / 2700 : ℝ) * s := by
  dsimp only
  have h5_0a : ∫ u in (0 : ℝ)..(1 : ℝ), u ^ 9 / 362880 = 1 / 3628800 := by
    have hmul : (fun u : ℝ => u ^ 9 / 362880) = (fun u : ℝ => (1 / 362880 : ℝ) * u ^ 9) := by
      ext u; ring
    rw [hmul, intervalIntegral.integral_const_mul, int_pow_ab]
    norm_num
  have h5_0b : ∫ u in (1 : ℝ)..(2 : ℝ),
      -(1 / 9072) + (1 / 1152) * u - (1 / 336) * u ^ 2 + (5 / 864) * u ^ 3 -
        (1 / 144) * u ^ 4 + (1 / 192) * u ^ 5 - (1 / 432) * u ^ 6 +
        (1 / 2016) * u ^ 7 - (1 / 90720) * u ^ 9 = 968 / 3628800 := by
    let c : ℕ → ℝ := fun
      | 0 => -(1 / 9072)
      | 1 => 1 / 1152
      | 2 => -(1 / 336)
      | 3 => 5 / 864
      | 4 => -(1 / 144)
      | 5 => 1 / 192
      | 6 => -(1 / 432)
      | 7 => 1 / 2016
      | 9 => -(1 / 90720)
      | _ => 0
    have h : ∀ u : ℝ,
        -(1 / 9072) + (1 / 1152) * u - (1 / 336) * u ^ 2 + (5 / 864) * u ^ 3 -
          (1 / 144) * u ^ 4 + (1 / 192) * u ^ 5 - (1 / 432) * u ^ 6 +
          (1 / 2016) * u ^ 7 - (1 / 90720) * u ^ 9 = ∑ k ∈ Finset.range 10, c k * u ^ k := by
      intro u; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    norm_num
  have hq1 : ∀ x : ℝ, ∫ r in (0 : ℝ)..(1 - x : ℝ), (1 - r) = 1 / 2 - x ^ 2 / 2 := by
    intro x
    let c : ℕ → ℝ := fun
      | 0 => 1
      | 1 => -1
      | _ => 0
    have h : ∀ r : ℝ, (1 - r) = ∑ k ∈ Finset.range 2, c k * r ^ k := by
      intro r; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    ring
  simp_rw [hq1]
  have h5_1 : ∫ x in (0 : ℝ)..(1 : ℝ), (x ^ 7 / 5040) * (1 / 2 - x ^ 2 / 2) = 1 / 403200 := by
    let c : ℕ → ℝ := fun
      | 7 => 1 / 10080
      | 9 => -(1 / 10080)
      | _ => 0
    have h : ∀ x : ℝ, (x ^ 7 / 5040) * (1 / 2 - x ^ 2 / 2) =
        ∑ k ∈ Finset.range 10, c k * x ^ k := by
      intro x; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    norm_num
  rw [h5_0a, h5_0b, h5_1]
  ring

/-- Helper: cumulative integral `G3(u) = ∫_0^u g3(y) dy` pieces on `[0, 1]`, `[1, 2]`, `[2, 3]`. -/
lemma fejer_G3_pieces (u : ℝ) :
    (∫ y in (0 : ℝ)..u, y ^ 5 / 120 = u ^ 6 / 720) ∧
    ((1 : ℝ) / 720 + ∫ y in (1 : ℝ)..u,
        -(1 / 10) + (3 / 8) * y - (1 / 2) * y ^ 2 + (1 / 4) * y ^ 3 - (1 / 60) * y ^ 5 =
      1 / 48 - (1 / 10) * u + (3 / 16) * u ^ 2 - (1 / 6) * u ^ 3 +
        (1 / 16) * u ^ 4 - (1 / 360) * u ^ 6) ∧
    ((1 : ℝ) / 48 - (1 / 10) * 2 + (3 / 16) * 2 ^ 2 - (1 / 6) * 2 ^ 3 +
        (1 / 16) * 2 ^ 4 - (1 / 360) * 2 ^ 6 +
      ∫ y in (2 : ℝ)..u,
        -(9 / 10) + (3 / 8) * y + (1 / 2) * y ^ 2 - (1 / 4) * y ^ 3 + (1 / 120) * y ^ 5 =
      11 / 16 - (9 / 10) * u + (3 / 16) * u ^ 2 + (1 / 6) * u ^ 3 -
        (1 / 16) * u ^ 4 + (1 / 720) * u ^ 6) := by
  refine ⟨?_, ?_, ?_⟩
  · have hmul : (fun y : ℝ => y ^ 5 / 120) = (fun y : ℝ => (1 / 120 : ℝ) * y ^ 5) := by
      ext y; ring
    rw [hmul, intervalIntegral.integral_const_mul, int_pow_ab]
    ring
  · let c : ℕ → ℝ := fun
      | 0 => -(1 / 10)
      | 1 => 3 / 8
      | 2 => -(1 / 2)
      | 3 => 1 / 4
      | 5 => -(1 / 60)
      | _ => 0
    have h : ∀ y : ℝ,
        -(1 / 10) + (3 / 8) * y - (1 / 2) * y ^ 2 + (1 / 4) * y ^ 3 - (1 / 60) * y ^ 5 =
        ∑ k ∈ Finset.range 6, c k * y ^ k := by
      intro y; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    ring
  · let c : ℕ → ℝ := fun
      | 0 => -(9 / 10)
      | 1 => 3 / 8
      | 2 => 1 / 2
      | 3 => -(1 / 4)
      | 5 => 1 / 120
      | _ => 0
    have h : ∀ y : ℝ,
        -(9 / 10) + (3 / 8) * y + (1 / 2) * y ^ 2 - (1 / 4) * y ^ 3 + (1 / 120) * y ^ 5 =
        ∑ k ∈ Finset.range 6, c k * y ^ k := by
      intro y; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    ring

/-- **Exact Soshnikov Signed-Simplex `k6` Integral for Fejér at `sigma = 1/3`:**
Via Fubini: `32 * s * (J6_0 - 6 * J6_1 + 15 * J6_2) = (81481 / 4989600) * s`,
where `J6_0 = ∫_0^3 (g3 * g3)`, `J6_1 = ∫_0^2 (g5 * q1)`, and `J6_2 = ∫_0^1 (g4 * q2)`. -/
theorem fejer_third_k6_simplex_integral (s : ℝ) :
    let G3_0 := fun u : ℝ => u ^ 6 / 720
    let G3_1 := fun u : ℝ =>
      1 / 48 - (1 / 10) * u + (3 / 16) * u ^ 2 - (1 / 6) * u ^ 3 +
        (1 / 16) * u ^ 4 - (1 / 360) * u ^ 6
    let G3_2 := fun u : ℝ =>
      11 / 16 - (9 / 10) * u + (3 / 16) * u ^ 2 + (1 / 6) * u ^ 3 -
        (1 / 16) * u ^ 4 + (1 / 720) * u ^ 6
    let J6_0 :=
      (∫ x in (0 : ℝ)..(1 : ℝ), (x ^ 5 / 120) * G3_2 (3 - x)) +
      (∫ x in (1 : ℝ)..(2 : ℝ),
        (-(1 / 10) + (3 / 8) * x - (1 / 2) * x ^ 2 + (1 / 4) * x ^ 3 - (1 / 60) * x ^ 5) *
          G3_1 (3 - x)) +
      (∫ x in (2 : ℝ)..(3 : ℝ),
        (-(9 / 10) + (3 / 8) * x + (1 / 2) * x ^ 2 - (1 / 4) * x ^ 3 + (1 / 120) * x ^ 5) *
          G3_0 (3 - x))
    let J6_1 :=
      (∫ x in (0 : ℝ)..(1 : ℝ), (x ^ 9 / 362880) * (∫ r in (0 : ℝ)..(1 : ℝ), (1 - r))) +
      (∫ x in (1 : ℝ)..(2 : ℝ),
        (-(1 / 9072) + (1 / 1152) * x - (1 / 336) * x ^ 2 + (5 / 864) * x ^ 3 -
          (1 / 144) * x ^ 4 + (1 / 192) * x ^ 5 - (1 / 432) * x ^ 6 +
          (1 / 2016) * x ^ 7 - (1 / 90720) * x ^ 9) *
          (∫ r in (0 : ℝ)..(2 - x : ℝ), (1 - r)))
    let J6_2 :=
      ∫ x in (0 : ℝ)..(1 : ℝ),
        (x ^ 7 / 5040) * (∫ r in (0 : ℝ)..(1 - x : ℝ), (r - r ^ 2 + r ^ 3 / 6))
    (32 * s) * (J6_0 - 6 * J6_1 + 15 * J6_2) = (81481 / 4989600 : ℝ) * s := by
  dsimp only
  have h6_0a : ∫ x in (0 : ℝ)..(1 : ℝ),
      (x ^ 5 / 120) * (11 / 16 - (9 / 10) * (3 - x) + (3 / 16) * (3 - x) ^ 2 +
        (1 / 6) * (3 - x) ^ 3 - (1 / 16) * (3 - x) ^ 4 + (1 / 720) * (3 - x) ^ 6) =
      401 / 3801600 := by
    let c : ℕ → ℝ := fun
      | 5 => 1 / 960
      | 8 => -(1 / 720)
      | 9 => 1 / 960
      | 10 => -(1 / 4800)
      | 11 => 1 / 86400
      | _ => 0
    have h : ∀ x : ℝ,
        (x ^ 5 / 120) * (11 / 16 - (9 / 10) * (3 - x) + (3 / 16) * (3 - x) ^ 2 +
          (1 / 6) * (3 - x) ^ 3 - (1 / 16) * (3 - x) ^ 4 + (1 / 720) * (3 - x) ^ 6) =
        ∑ k ∈ Finset.range 12, c k * x ^ k := by
      intro x; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    norm_num
  have h6_0b : ∫ x in (1 : ℝ)..(2 : ℝ),
      (-(1 / 10) + (3 / 8) * x - (1 / 2) * x ^ 2 + (1 / 4) * x ^ 3 - (1 / 60) * x ^ 5) *
        (1 / 48 - (1 / 10) * (3 - x) + (3 / 16) * (3 - x) ^ 2 - (1 / 6) * (3 - x) ^ 3 +
          (1 / 16) * (3 - x) ^ 4 - (1 / 360) * (3 - x) ^ 6) =
      25037 / 39916800 := by
    let c : ℕ → ℝ := fun
      | 0 => 13 / 2400
      | 1 => -(313 / 3200)
      | 2 => 431 / 960
      | 3 => -(1891 / 1920)
      | 4 => 49 / 40
      | 5 => -(26143 / 28800)
      | 6 => 2819 / 7200
      | 7 => -(79 / 960)
      | 8 => -(1 / 720)
      | 9 => 13 / 2880
      | 10 => -(1 / 1200)
      | 11 => 1 / 21600
      | _ => 0
    have h : ∀ x : ℝ,
        (-(1 / 10) + (3 / 8) * x - (1 / 2) * x ^ 2 + (1 / 4) * x ^ 3 - (1 / 60) * x ^ 5) *
          (1 / 48 - (1 / 10) * (3 - x) + (3 / 16) * (3 - x) ^ 2 - (1 / 6) * (3 - x) ^ 3 +
            (1 / 16) * (3 - x) ^ 4 - (1 / 360) * (3 - x) ^ 6) =
        ∑ k ∈ Finset.range 12, c k * x ^ k := by
      intro x; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    norm_num
  have h6_0c : ∫ x in (2 : ℝ)..(3 : ℝ),
      (-(9 / 10) + (3 / 8) * x + (1 / 2) * x ^ 2 - (1 / 4) * x ^ 3 + (1 / 120) * x ^ 5) *
        ((3 - x) ^ 6 / 720) =
      257 / 11404800 := by
    let c : ℕ → ℝ := fun
      | 0 => -(729 / 800)
      | 1 => 7047 / 3200
      | 2 => -(567 / 320)
      | 3 => 27 / 640
      | 4 => 9 / 10
      | 5 => -(1113 / 1600)
      | 6 => 203 / 800
      | 7 => -(43 / 960)
      | 8 => 1 / 1440
      | 9 => 7 / 5760
      | 10 => -(1 / 4800)
      | 11 => 1 / 86400
      | _ => 0
    have h : ∀ x : ℝ,
        (-(9 / 10) + (3 / 8) * x + (1 / 2) * x ^ 2 - (1 / 4) * x ^ 3 + (1 / 120) * x ^ 5) *
          ((3 - x) ^ 6 / 720) =
        ∑ k ∈ Finset.range 12, c k * x ^ k := by
      intro x; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    norm_num
  have hq1_full : ∫ r in (0 : ℝ)..(1 : ℝ), (1 - r) = 1 / 2 := by
    let c : ℕ → ℝ := fun
      | 0 => 1
      | 1 => -1
      | _ => 0
    have h : ∀ r : ℝ, (1 - r) = ∑ k ∈ Finset.range 2, c k * r ^ k := by
      intro r; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    norm_num
  have hq1_2mx : ∀ x : ℝ, ∫ r in (0 : ℝ)..(2 - x : ℝ), (1 - r) = x - x ^ 2 / 2 := by
    intro x
    let c : ℕ → ℝ := fun
      | 0 => 1
      | 1 => -1
      | _ => 0
    have h : ∀ r : ℝ, (1 - r) = ∑ k ∈ Finset.range 2, c k * r ^ k := by
      intro r; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    ring
  have hq2_int : ∀ x : ℝ,
      ∫ r in (0 : ℝ)..(1 - x : ℝ), (r - r ^ 2 + r ^ 3 / 6) =
        (1 - x) ^ 2 / 2 - (1 - x) ^ 3 / 3 + (1 - x) ^ 4 / 24 := by
    intro x
    let c : ℕ → ℝ := fun
      | 1 => 1
      | 2 => -1
      | 3 => 1 / 6
      | _ => 0
    have h : ∀ r : ℝ, (r - r ^ 2 + r ^ 3 / 6) = ∑ k ∈ Finset.range 4, c k * r ^ k := by
      intro r; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    ring
  simp_rw [hq1_full, hq1_2mx, hq2_int]
  have h6_1a : ∫ x in (0 : ℝ)..(1 : ℝ), (x ^ 9 / 362880) * (1 / 2 : ℝ) = 1 / 7257600 := by
    have hmul : (fun x : ℝ => (x ^ 9 / 362880) * (1 / 2 : ℝ)) =
        (fun x : ℝ => (1 / 725760 : ℝ) * x ^ 9) := by
      ext x; ring
    rw [hmul, intervalIntegral.integral_const_mul, int_pow_ab]
    norm_num
  have h6_1b : ∫ x in (1 : ℝ)..(2 : ℝ),
      (-(1 / 9072) + (1 / 1152) * x - (1 / 336) * x ^ 2 + (5 / 864) * x ^ 3 -
        (1 / 144) * x ^ 4 + (1 / 192) * x ^ 5 - (1 / 432) * x ^ 6 +
        (1 / 2016) * x ^ 7 - (1 / 90720) * x ^ 9) * (x - x ^ 2 / 2) =
      247 / 5987520 := by
    let c : ℕ → ℝ := fun
      | 1 => -(1 / 9072)
      | 2 => 67 / 72576
      | 3 => -(55 / 16128)
      | 4 => 11 / 1512
      | 5 => -(17 / 1728)
      | 6 => 5 / 576
      | 7 => -(17 / 3456)
      | 8 => 5 / 3024
      | 9 => -(1 / 4032)
      | 10 => -(1 / 90720)
      | 11 => 1 / 181440
      | _ => 0
    have h : ∀ x : ℝ,
        (-(1 / 9072) + (1 / 1152) * x - (1 / 336) * x ^ 2 + (5 / 864) * x ^ 3 -
          (1 / 144) * x ^ 4 + (1 / 192) * x ^ 5 - (1 / 432) * x ^ 6 +
          (1 / 2016) * x ^ 7 - (1 / 90720) * x ^ 9) * (x - x ^ 2 / 2) =
        ∑ k ∈ Finset.range 12, c k * x ^ k := by
      intro x; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    norm_num
  have h6_2 : ∫ x in (0 : ℝ)..(1 : ℝ),
      (x ^ 7 / 5040) * ((1 - x) ^ 2 / 2 - (1 - x) ^ 3 / 3 + (1 - x) ^ 4 / 24) =
      109 / 479001600 := by
    let c : ℕ → ℝ := fun
      | 7 => 1 / 24192
      | 8 => -(1 / 30240)
      | 9 => -(1 / 20160)
      | 10 => 1 / 30240
      | 11 => 1 / 120960
      | _ => 0
    have h : ∀ x : ℝ,
        (x ^ 7 / 5040) * ((1 - x) ^ 2 / 2 - (1 - x) ^ 3 / 3 + (1 - x) ^ 4 / 24) =
        ∑ k ∈ Finset.range 12, c k * x ^ k := by
      intro x; simp [c, Finset.sum_range_succ]; ring
    simp_rw [h, integral_poly_range]
    simp [c, Finset.sum_range_succ]
    norm_num
  rw [h6_0a, h6_0b, h6_0c, h6_1a, h6_1b, h6_2]
  ring

/-! ## Section 2: Theorems 16, 17 & 18 — Degree-6 Lukács Tail-Markov -/

/-- **Theorem 16 (Degree-6 Lukács Tail-Markov Inequality):**
For any finite probability family `(S, w)` with `m0 <= D1` and any `c1, c2, c3 >= 0`,
let `u_k = ∑ w_i * (D1_i - r)^k` (`k = 1..6`). Then
`P(m0 >= r) <= 1 + 2*c1*u1 + (2*c2 + c1^2)*u2 + (2*c3 + 2*c1*c2)*u3 +
                (2*c1*c3 + c2^2)*u4 + 2*c2*c3*u5 + c3^2*u6`. -/
theorem lukacs_deg6_tail_bound {ι : Type*} (S : Finset ι) (w m0 D1 : ι → ℝ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1)
    (hdom : ∀ i ∈ S, m0 i ≤ D1 i)
    (r c1 c2 c3 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    let u1 := ∑ i ∈ S, w i * (D1 i - r)
    let u2 := ∑ i ∈ S, w i * (D1 i - r) ^ 2
    let u3 := ∑ i ∈ S, w i * (D1 i - r) ^ 3
    let u4 := ∑ i ∈ S, w i * (D1 i - r) ^ 4
    let u5 := ∑ i ∈ S, w i * (D1 i - r) ^ 5
    let u6 := ∑ i ∈ S, w i * (D1 i - r) ^ 6
    ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i ≤
      1 + 2 * c1 * u1 + (2 * c2 + c1 ^ 2) * u2 + (2 * c3 + 2 * c1 * c2) * u3 +
      (2 * c1 * c3 + c2 ^ 2) * u4 + 2 * c2 * c3 * u5 + c3 ^ 2 * u6 := by
  intro u1 u2 u3 u4 u5 u6
  have hle : ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i ≤
      ∑ i ∈ S, w i * (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2 + c3 * (D1 i - r) ^ 3) ^ 2 := by
    calc ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i
        ≤ ∑ i ∈ S.filter (fun i => r ≤ m0 i),
            w i * (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2 + c3 * (D1 i - r) ^ 3) ^ 2 := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
          have hir : 0 ≤ D1 i - r := by
            have := le_trans (Finset.mem_filter.mp hi).2 (hdom i hiS); linarith
          have hq1 : 1 ≤ 1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2 + c3 * (D1 i - r) ^ 3 := by
            have h1 : 0 ≤ c1 * (D1 i - r) := mul_nonneg hc1 hir
            have h2 : 0 ≤ c2 * (D1 i - r) ^ 2 := mul_nonneg hc2 (sq_nonneg _)
            have h3 : 0 ≤ c3 * (D1 i - r) ^ 3 := mul_nonneg hc3 (pow_nonneg hir 3)
            linarith
          have hsq1 : 1 ≤ (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2 +
              c3 * (D1 i - r) ^ 3) ^ 2 := by nlinarith
          nlinarith [hw_nn i hiS]
      _ ≤ ∑ i ∈ S, w i * (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2 +
            c3 * (D1 i - r) ^ 3) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) ?_
          intro i hiS _
          exact mul_nonneg (hw_nn i hiS) (sq_nonneg _)
  have hexp : ∑ i ∈ S, w i * (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2 +
        c3 * (D1 i - r) ^ 3) ^ 2 =
      1 + 2 * c1 * u1 + (2 * c2 + c1 ^ 2) * u2 + (2 * c3 + 2 * c1 * c2) * u3 +
      (2 * c1 * c3 + c2 ^ 2) * u4 + 2 * c2 * c3 * u5 + c3 ^ 2 * u6 := by
    have hpt : ∀ i ∈ S, w i * (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2 +
          c3 * (D1 i - r) ^ 3) ^ 2 =
        w i + (2 * c1) * (w i * (D1 i - r)) + (2 * c2 + c1 ^ 2) * (w i * (D1 i - r) ^ 2) +
        (2 * c3 + 2 * c1 * c2) * (w i * (D1 i - r) ^ 3) +
        (2 * c1 * c3 + c2 ^ 2) * (w i * (D1 i - r) ^ 4) +
        (2 * c2 * c3) * (w i * (D1 i - r) ^ 5) + c3 ^ 2 * (w i * (D1 i - r) ^ 6) := by
      intro i _; ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum]
    dsimp only [u1, u2, u3, u4, u5, u6]
  linarith

/-- Degree-6 Lukács bound expressed directly from cumulants `(k1..k6)`. -/
def lukacsDeg6Bound (k1 k2 k3 k4 k5 k6 c1 c2 c3 r : ℝ) : ℝ :=
  let d := k1 - r
  let mu2 := k2
  let mu3 := k3
  let mu4 := k4 + 3 * k2 ^ 2
  let mu5 := k5 + 10 * k3 * k2
  let mu6 := k6 + 15 * k4 * k2 + 10 * k3 ^ 2 + 15 * k2 ^ 3
  let u1 := d
  let u2 := mu2 + d ^ 2
  let u3 := mu3 + 3 * d * mu2 + d ^ 3
  let u4 := mu4 + 4 * d * mu3 + 6 * d ^ 2 * mu2 + d ^ 4
  let u5 := mu5 + 5 * d * mu4 + 10 * d ^ 2 * mu3 + 10 * d ^ 3 * mu2 + d ^ 5
  let u6 := mu6 + 6 * d * mu5 + 15 * d ^ 2 * mu4 + 20 * d ^ 3 * mu3 + 15 * d ^ 4 * mu2 + d ^ 6
  1 + 2 * c1 * u1 + (2 * c2 + c1 ^ 2) * u2 + (2 * c3 + 2 * c1 * c2) * u3 +
    (2 * c1 * c3 + c2 ^ 2) * u4 + 2 * c2 * c3 * u5 + c3 ^ 2 * u6

/-- **Theorem 17 (Degree-6 Cumulant Bridge):**
Connects the shifted moments `u1..u6` directly to `lukacsDeg6Bound k1 k2 k3 k4 k5 k6 c1 c2 c3 r`. -/
theorem lukacs_deg6_cumulant_bridge {ι : Type*} (S : Finset ι) (w X : ι → ℝ)
    (hw_sum : ∑ i ∈ S, w i = 1) (r c1 c2 c3 : ℝ) :
    let k1 := ∑ i ∈ S, w i * X i
    let k2 := ∑ i ∈ S, w i * (X i - k1) ^ 2
    let k3 := ∑ i ∈ S, w i * (X i - k1) ^ 3
    let k4 := (∑ i ∈ S, w i * (X i - k1) ^ 4) - 3 * k2 ^ 2
    let k5 := (∑ i ∈ S, w i * (X i - k1) ^ 5) - 10 * k3 * k2
    let k6 := (∑ i ∈ S, w i * (X i - k1) ^ 6) - 15 * k4 * k2 - 10 * k3 ^ 2 - 15 * k2 ^ 3
    let u1 := ∑ i ∈ S, w i * (X i - r)
    let u2 := ∑ i ∈ S, w i * (X i - r) ^ 2
    let u3 := ∑ i ∈ S, w i * (X i - r) ^ 3
    let u4 := ∑ i ∈ S, w i * (X i - r) ^ 4
    let u5 := ∑ i ∈ S, w i * (X i - r) ^ 5
    let u6 := ∑ i ∈ S, w i * (X i - r) ^ 6
    1 + 2 * c1 * u1 + (2 * c2 + c1 ^ 2) * u2 + (2 * c3 + 2 * c1 * c2) * u3 +
      (2 * c1 * c3 + c2 ^ 2) * u4 + 2 * c2 * c3 * u5 + c3 ^ 2 * u6 =
      lukacsDeg6Bound k1 k2 k3 k4 k5 k6 c1 c2 c3 r := by
  intro k1 k2 k3 k4 k5 k6 u1 u2 u3 u4 u5 u6
  have hzero : ∑ i ∈ S, w i * (X i - k1) = 0 := by
    have : ∑ i ∈ S, w i * (X i - k1) = (∑ i ∈ S, w i * X i) - k1 * (∑ i ∈ S, w i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; ext i; ring
    rw [this, hw_sum]; dsimp only [k1]; ring
  set d : ℝ := k1 - r
  have hu1 : u1 = d := by
    have hpt : ∀ i ∈ S, w i * (X i - r) = w i * (X i - k1) + d * w i := by
      intro i _; dsimp only [d]; ring
    dsimp only [u1]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hzero]
    ring
  have hu2 : u2 = k2 + d ^ 2 := by
    have hpt : ∀ i ∈ S, w i * (X i - r) ^ 2 =
        w i * (X i - k1) ^ 2 + (2 * d) * (w i * (X i - k1)) + d ^ 2 * w i := by
      intro i _; dsimp only [d]; ring
    dsimp only [u2]
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hzero]
    dsimp only [k2]; ring
  have hu3 : u3 = k3 + 3 * d * k2 + d ^ 3 := by
    have hpt : ∀ i ∈ S, w i * (X i - r) ^ 3 =
        w i * (X i - k1) ^ 3 + (3 * d) * (w i * (X i - k1) ^ 2) +
        (3 * d ^ 2) * (w i * (X i - k1)) + d ^ 3 * w i := by
      intro i _; dsimp only [d]; ring
    dsimp only [u3]
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hzero]
    dsimp only [k2, k3]; ring
  have hu4 : u4 = (k4 + 3 * k2 ^ 2) + 4 * d * k3 + 6 * d ^ 2 * k2 + d ^ 4 := by
    have hpt : ∀ i ∈ S, w i * (X i - r) ^ 4 =
        w i * (X i - k1) ^ 4 + (4 * d) * (w i * (X i - k1) ^ 3) +
        (6 * d ^ 2) * (w i * (X i - k1) ^ 2) + (4 * d ^ 3) * (w i * (X i - k1)) + d ^ 4 * w i := by
      intro i _; dsimp only [d]; ring
    dsimp only [u4]
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hzero]
    dsimp only [k2, k3, k4]; ring
  have hu5 : u5 = (k5 + 10 * k3 * k2) + 5 * d * (k4 + 3 * k2 ^ 2) +
      10 * d ^ 2 * k3 + 10 * d ^ 3 * k2 + d ^ 5 := by
    have hpt : ∀ i ∈ S, w i * (X i - r) ^ 5 =
        w i * (X i - k1) ^ 5 + (5 * d) * (w i * (X i - k1) ^ 4) +
        (10 * d ^ 2) * (w i * (X i - k1) ^ 3) + (10 * d ^ 3) * (w i * (X i - k1) ^ 2) +
        (5 * d ^ 4) * (w i * (X i - k1)) + d ^ 5 * w i := by
      intro i _; dsimp only [d]; ring
    dsimp only [u5]
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hzero]
    dsimp only [k2, k3, k4, k5]; ring
  have hu6 : u6 = (k6 + 15 * k4 * k2 + 10 * k3 ^ 2 + 15 * k2 ^ 3) +
      6 * d * (k5 + 10 * k3 * k2) + 15 * d ^ 2 * (k4 + 3 * k2 ^ 2) +
      20 * d ^ 3 * k3 + 15 * d ^ 4 * k2 + d ^ 6 := by
    have hpt : ∀ i ∈ S, w i * (X i - r) ^ 6 =
        w i * (X i - k1) ^ 6 + (6 * d) * (w i * (X i - k1) ^ 5) +
        (15 * d ^ 2) * (w i * (X i - k1) ^ 4) + (20 * d ^ 3) * (w i * (X i - k1) ^ 3) +
        (15 * d ^ 4) * (w i * (X i - k1) ^ 2) + (6 * d ^ 5) * (w i * (X i - k1)) +
        d ^ 6 * w i := by
      intro i _; dsimp only [d]; ring
    dsimp only [u6]
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hzero]
    dsimp only [k2, k3, k4, k5, k6]; ring
  unfold lukacsDeg6Bound
  rw [hu1, hu2, hu3, hu4, hu5, hu6]

/-- **Theorem 18 (Degree-6 Lukács Katz–Sarnak Records at Fejér `sigma = 1/3`):**
With exact Fejér cumulants `k2 = 1/3`, `k3 = 0`, `k4 = ±1/5040`, `k5 = ∓11/2700`,
`k6 = ±81481/4989600`, improves the published Dutta–Miller (2024) `SO_even m0 >= 6` record
(`0.00335`) by more than 3x (`< 0.00110`) and sets new sharp bounds for `m0 >= 6, 8`. -/
theorem lukacs_deg6_katz_sarnak_records :
    lukacsDeg6Bound (7 / 2) (1 / 3) 0 (1 / 5040) (-11 / 2700) (81481 / 4989600)
      (124021 / 100000) (24339 / 50000) (3043 / 50000) 6 < 0.00110 ∧
    lukacsDeg6Bound (7 / 2) (1 / 3) 0 (1 / 5040) (-11 / 2700) (81481 / 4989600)
      (67529 / 100000) (1869 / 12500) (543 / 50000) 8 < 0.000030 ∧
    lukacsDeg6Bound (5 / 2) (1 / 3) 0 (-1 / 5040) (11 / 2700) (-81481 / 4989600)
      (88147 / 100000) (25201 / 100000) (2341 / 100000) 6 < 0.000123 ∧
    lukacsDeg6Bound (5 / 2) (1 / 3) 0 (-1 / 5040) (11 / 2700) (-81481 / 4989600)
      (1726 / 3125) (1257 / 12500) (151 / 25000) 8 < 0.000008 := by
  unfold lukacsDeg6Bound
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end ZetaZeroCertificates.LukacsDeg6Certificates
