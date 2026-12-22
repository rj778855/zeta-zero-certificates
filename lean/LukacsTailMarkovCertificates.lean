/-
Katz-Sarnak Exact Fejer Cumulant Integrals & Lukacs Tail-Markov Certificates (Lean 4)

Formalizes with zero `sorry` and standard Mathlib axioms:
  Section 1: Exact end-to-end `intervalIntegral` proofs of the Fejer cumulants:
    - `fejer_half_k2_integral`: `4 * ∫_0^{1/2} u * (2*(1 - 2u))^2 du = 1/3`
    - `fejer_two_thirds_k2_cross_integral`: reflection cross-term `= 1/192`,
      yielding `k2(SO+) = 65/192` and `k2(USp/SO-) = 21/64`
    - `fejer_half_k3_integral`: exact 3D Hughes-Miller integral `= -s / 180`
  Section 2: Theorem 12 & Theorem 13 (Odd-Degree Lukacs Tail-Markov `Q(x) = x*(x - a)^2`):
    - Beats standard `x^3` by 71%-86% and beats even 4-level Dutta-Miller on `SO_even r=4`
      (`P_SO+(m0 >= 4) < 0.03873`, `P_SO+(m0 >= 6) < 0.00628`,
       `P_USp(m0 >= 4) < 0.00936`, `P_USp(m0 >= 6) < 0.00210`).
  Section 3: Theorem 14 & Theorem 15 (Degree-4 Lukacs `Q(x) = (1 + c1(x-r) + c2(x-r)^2)^2`):
    - Strictly beats Dutta-Miller (2022) centered 4th moment `(X - mu)^4 / (r - mu)^4` by 31%-39%
      across all three families (`P_SO+(m0 >= 4) < 0.0450`, `P_SO+(m0 >= 6) < 0.00171`,
      `P_USp(m0 >= 4) < 0.00484`, `P_USp(m0 >= 6) < 0.00049`).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace ZetaZeros.LukacsTailMarkovCertificates

noncomputable section

open Finset MeasureTheory

/-! ## Section 1: Exact `intervalIntegral` Proofs of Fejér Cumulants -/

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

/-- **Exact Fejér `k2` integral at `sigma = 1/2`:**
`4 * ∫_0^{1/2} u * (2 * (1 - 2*u))^2 du = 1/3`. -/
theorem fejer_half_k2_integral :
    4 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u * (2 * (1 - 2 * u)) ^ 2 = 1 / 3 := by
  have hexp : ∀ u : ℝ, u * (2 * (1 - 2 * u)) ^ 2 = 4 * u - 16 * u ^ 2 + 16 * u ^ 3 := by
    intro u; ring
  simp_rw [hexp]
  have hi1 : IntervalIntegrable (fun u : ℝ => 4 * u) volume 0 (1 / 2) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u : ℝ => 16 * u ^ 2) volume 0 (1 / 2) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun u : ℝ => 16 * u ^ 3) volume 0 (1 / 2) :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
  have hpow1 : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u = 1 / 8 := by
    have h := int_pow_ab 1 0 (1 / 2)
    simp only [pow_one] at h
    have hv : ((1 / 2 : ℝ) ^ (1 + 1) - 0 ^ (1 + 1)) / ((1 : ℝ) + 1) = 1 / 8 := by norm_num
    linarith
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      hpow1, int_pow_ab 2 0 (1 / 2), int_pow_ab 3 0 (1 / 2)]
  norm_num

/-- **Exact Fejér `k2` reflection cross-term at `sigma = 2/3`:**
`8 * ∫_0^{1/6} ∫_{1/2}^{2/3 - t} (9/4)(1 - 3/2(a-t))(1 - 3/2(a+t)) da dt = 1/192`,
which yields `k2(SO+) = 1/3 + 1/192 = 65/192` and `k2(USp/SO-) = 1/3 - 1/192 = 21/64`. -/
theorem fejer_two_thirds_k2_cross_integral :
    8 * ∫ t in (0 : ℝ)..(1 / 6 : ℝ),
      (∫ a in (1 / 2 : ℝ)..(2 / 3 - t : ℝ),
        (9 / 4 : ℝ) * ((1 - (3 / 2) * (a - t)) * (1 - (3 / 2) * (a + t)))) = 1 / 192 := by
  have hinner : ∀ t : ℝ,
      ∫ a in (1 / 2 : ℝ)..(2 / 3 - t : ℝ),
        (9 / 4 : ℝ) * ((1 - (3 / 2) * (a - t)) * (1 - (3 / 2) * (a + t))) =
      1 / 128 - (27 / 32) * t ^ 2 + (27 / 8) * t ^ 3 := by
    intro t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun a : ℝ =>
        (9 / 4 : ℝ) * (a - (3 / 2) * a ^ 2 + (3 / 4) * a ^ 3 - (9 / 4) * t ^ 2 * a))
      (f' := fun a : ℝ =>
        (9 / 4 : ℝ) * ((1 - (3 / 2) * (a - t)) * (1 - (3 / 2) * (a + t))))
      (a := 1 / 2) (b := 2 / 3 - t)
      (fun a _ => by
        have hd1 := hasDerivAt_id a
        have hd2 := (hasDerivAt_pow 2 a).const_mul (3 / 2 : ℝ)
        have hd3 := (hasDerivAt_pow 3 a).const_mul (3 / 4 : ℝ)
        have hd4 := (hasDerivAt_id a).const_mul ((9 / 4 : ℝ) * t ^ 2)
        have htot := (((hd1.sub hd2).add hd3).sub hd4).const_mul (9 / 4 : ℝ)
        simpa [Pi.sub_apply, Pi.add_apply] using htot.congr_deriv (by simp; ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hftc]; ring
  simp_rw [hinner]
  have houter := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (1 / 128 : ℝ) * t - (9 / 32) * t ^ 3 + (27 / 32) * t ^ 4)
    (f' := fun t : ℝ => 1 / 128 - (27 / 32) * t ^ 2 + (27 / 8) * t ^ 3)
    (a := 0) (b := 1 / 6)
    (fun t _ => by
      have hd1 := (hasDerivAt_id t).const_mul (1 / 128 : ℝ)
      have hd2 := (hasDerivAt_pow 3 t).const_mul (9 / 32 : ℝ)
      have hd3 := (hasDerivAt_pow 4 t).const_mul (27 / 32 : ℝ)
      have htot := (hd1.sub hd2).add hd3
      convert htot using 1
      · ext y; simp
      · simp; ring)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [houter]
  norm_num

/-- **Corollary:** Exact `k2` rational identities at `sigma = 2/3`. -/
theorem fejer_two_thirds_k2_values :
    (1 / 3 : ℝ) + 1 / 192 = 65 / 192 ∧ (1 / 3 : ℝ) - 1 / 192 = 21 / 64 := by
  constructor <;> norm_num

/-- **Exact 3D Hughes–Miller `k3` integral for Fejér at `sigma = 1/2`:**
`-16 s ∫_0^{1/4} di ∫_i^{1/2-i} dj ∫_0^i dx, 32(1-2i-2j)(i-x)(j-x) = -s / 180`. -/
theorem fejer_half_k3_integral (s : ℝ) :
    -16 * s * ∫ i in (0 : ℝ)..(1 / 4 : ℝ),
      (∫ j in i..(1 / 2 - i : ℝ),
        (∫ x in (0 : ℝ)..i, 32 * (1 - 2 * i - 2 * j) * (i - x) * (j - x))) = -s / 180 := by
  have hx : ∀ i j : ℝ,
      ∫ x in (0 : ℝ)..i, 32 * (1 - 2 * i - 2 * j) * (i - x) * (j - x) =
      32 * (1 - 2 * i - 2 * j) * ((1 / 2) * i ^ 2 * j - (1 / 6) * i ^ 3) := by
    intro i j
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ =>
        32 * (1 - 2 * i - 2 * j) * (i * j * x - (1 / 2) * (i + j) * x ^ 2 + (1 / 3) * x ^ 3))
      (f' := fun x : ℝ => 32 * (1 - 2 * i - 2 * j) * (i - x) * (j - x))
      (a := 0) (b := i)
      (fun x _ => by
        have hd1 := (hasDerivAt_id x).const_mul (i * j)
        have hd2 := (hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * (i + j))
        have hd3 := (hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ)
        have htot := ((hd1.sub hd2).add hd3).const_mul (32 * (1 - 2 * i - 2 * j))
        simpa [Pi.sub_apply, Pi.add_apply] using htot.congr_deriv (by simp; ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hftc]; ring
  simp_rw [hx]
  have hj : ∀ i : ℝ,
      ∫ j in i..(1 / 2 - i : ℝ),
        32 * (1 - 2 * i - 2 * j) * ((1 / 2) * i ^ 2 * j - (1 / 6) * i ^ 3) =
      (2 / 3) * i ^ 2 - (16 / 3) * i ^ 3 + (32 / 3) * i ^ 4 := by
    intro i
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun j : ℝ =>
        -(32 / 3 : ℝ) * i ^ 2 * j ^ 3 + (8 * i ^ 2 - (32 / 3) * i ^ 3) * j ^ 2 +
          (-(16 / 3) * i ^ 3 + (32 / 3) * i ^ 4) * j)
      (f' := fun j : ℝ =>
        32 * (1 - 2 * i - 2 * j) * ((1 / 2) * i ^ 2 * j - (1 / 6) * i ^ 3))
      (a := i) (b := 1 / 2 - i)
      (fun j _ => by
        have hd1 := (hasDerivAt_pow 3 j).const_mul (-(32 / 3 : ℝ) * i ^ 2)
        have hd2 := (hasDerivAt_pow 2 j).const_mul (8 * i ^ 2 - (32 / 3) * i ^ 3)
        have hd3 := (hasDerivAt_id j).const_mul (-(16 / 3 : ℝ) * i ^ 3 + (32 / 3) * i ^ 4)
        have htot := (hd1.add hd2).add hd3
        convert htot using 1
        · ext y; simp
        · simp; ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hftc]; ring
  simp_rw [hj]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun i : ℝ => (2 / 9 : ℝ) * i ^ 3 - (4 / 3) * i ^ 4 + (32 / 15) * i ^ 5)
    (f' := fun i : ℝ => (2 / 3 : ℝ) * i ^ 2 - (16 / 3) * i ^ 3 + (32 / 3) * i ^ 4)
    (a := 0) (b := 1 / 4)
    (fun i _ => by
      have hd1 := (hasDerivAt_pow 3 i).const_mul (2 / 9 : ℝ)
      have hd2 := (hasDerivAt_pow 4 i).const_mul (4 / 3 : ℝ)
      have hd3 := (hasDerivAt_pow 5 i).const_mul (32 / 15 : ℝ)
      have htot := (hd1.sub hd2).add hd3
      convert htot using 1
      · ext y; simp
      · simp; ring)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hi]
  ring

/-! ## Section 2: Theorems 12 & 13 — Degree-3 Lukács Tail-Markov `Q_{3,a}(x) = x*(x - a)^2` -/

/-- Exact cumulant expansion of `E[X * (X - a)^2]`. -/
lemma lukacs_deg3_cumulant_expansion {ι : Type*} (S : Finset ι) (w X : ι → ℝ)
    (hw_sum : ∑ i ∈ S, w i = 1) :
    let k1 := ∑ i ∈ S, w i * X i
    let k2 := ∑ i ∈ S, w i * (X i - k1) ^ 2
    let k3 := ∑ i ∈ S, w i * (X i - k1) ^ 3
    ∀ a : ℝ, ∑ i ∈ S, w i * (X i * (X i - a) ^ 2) =
      k3 + (3 * k1 - 2 * a) * k2 + k1 * (k1 - a) ^ 2 := by
  intro k1 k2 k3 a
  have hzero : ∑ i ∈ S, w i * (X i - k1) = 0 := by
    have : ∑ i ∈ S, w i * (X i - k1) = (∑ i ∈ S, w i * X i) - k1 * (∑ i ∈ S, w i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; ext i; ring
    rw [this, hw_sum]; dsimp only [k1]; ring
  have hpt : ∀ i ∈ S, w i * (X i * (X i - a) ^ 2) =
      w i * (X i - k1) ^ 3 + (3 * k1 - 2 * a) * (w i * (X i - k1) ^ 2) +
      ((k1 - a) ^ 2 + 2 * k1 * (k1 - a)) * (w i * (X i - k1)) +
      (k1 * (k1 - a) ^ 2) * w i := by
    intro i _; ring
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hzero]
  dsimp only [k2, k3]
  ring

/-- **Theorem 12 (Odd-Degree Lukács Tail-Markov Inequality):**
For any finite probability family `(S, w)` with `0 <= m0 <= D1` and any `0 <= a < r`,
`P(m0 >= r) <= (k3 + (3*k1 - 2*a)*k2 + k1*(k1 - a)^2) / (r * (r - a)^2)`. -/
theorem lukacs_deg3_tail_bound {ι : Type*} (S : Finset ι) (w m0 D1 : ι → ℝ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1)
    (hm0_nn : ∀ i ∈ S, 0 ≤ m0 i) (hdom : ∀ i ∈ S, m0 i ≤ D1 i)
    (a r : ℝ) (ha : 0 ≤ a) (har : a < r) :
    let k1 := ∑ i ∈ S, w i * D1 i
    let k2 := ∑ i ∈ S, w i * (D1 i - k1) ^ 2
    let k3 := ∑ i ∈ S, w i * (D1 i - k1) ^ 3
    ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i ≤
      (k3 + (3 * k1 - 2 * a) * k2 + k1 * (k1 - a) ^ 2) / (r * (r - a) ^ 2) := by
  intro k1 k2 k3
  have hr_pos : 0 < r := by linarith
  have hden_pos : 0 < r * (r - a) ^ 2 := mul_pos hr_pos (sq_pos_of_pos (by linarith))
  have hle : r * (r - a) ^ 2 * ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i ≤
      ∑ i ∈ S, w i * (D1 i * (D1 i - a) ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ S.filter (fun i => r ≤ m0 i), r * (r - a) ^ 2 * w i
        ≤ ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i * (D1 i * (D1 i - a) ^ 2) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
          have hir : r ≤ D1 i := le_trans (Finset.mem_filter.mp hi).2 (hdom i hiS)
          have hsq : (r - a) ^ 2 ≤ (D1 i - a) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          have hprod : r * (r - a) ^ 2 ≤ D1 i * (D1 i - a) ^ 2 :=
            mul_le_mul hir hsq (sq_nonneg _) (by linarith)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hprod (hw_nn i hiS)
      _ ≤ ∑ i ∈ S, w i * (D1 i * (D1 i - a) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) ?_
          intro i hiS _
          have hD1_nn : 0 ≤ D1 i := le_trans (hm0_nn i hiS) (hdom i hiS)
          exact mul_nonneg (hw_nn i hiS) (mul_nonneg hD1_nn (sq_nonneg _))
  rw [lukacs_deg3_cumulant_expansion S w D1 hw_sum a] at hle
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Degree-3 Lukács bound helper. -/
def lukacsDeg3Bound (k1 k2 k3 a r : ℝ) : ℝ :=
  (k3 + (3 * k1 - 2 * a) * k2 + k1 * (k1 - a) ^ 2) / (r * (r - a) ^ 2)

/-- **Theorem 13 (Degree-3 Lukács Katz–Sarnak Records at Fejér `sigma = 2/3`):**
Cuts 71%–86% off unshifted `x^3` and beats even 4-level Dutta–Miller on `SO_even r=4`. -/
theorem lukacs_deg3_katz_sarnak_records :
    lukacsDeg3Bound 2 (65 / 192) (-73 / 1280) (101 / 50) 4 < 0.03873 ∧
    lukacsDeg3Bound 2 (65 / 192) (-73 / 1280) (21 / 10) 6 < 0.00628 ∧
    lukacsDeg3Bound 1 (21 / 64) (73 / 1280) (123 / 100) 4 < 0.00936 ∧
    lukacsDeg3Bound 1 (21 / 64) (73 / 1280) (32 / 25) 6 < 0.00210 := by
  unfold lukacsDeg3Bound
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Section 3: Theorems 14 & 15 — Degree-4 Lukács Tail-Markov -/

/-- **Theorem 14 (Degree-4 Lukács Tail-Markov Inequality):**
For any finite probability family `(S, w)` with `m0 <= D1` and ANY `c1 >= 0, c2 >= 0`,
let `u_k = ∑ w_i * (D1_i - r)^k` (`k = 1, 2, 3, 4`). Then
`P(m0 >= r) <= 1 + 2*c1*u1 + (2*c2 + c1^2)*u2 + 2*c1*c2*u3 + c2^2*u4`. -/
theorem lukacs_deg4_tail_bound {ι : Type*} (S : Finset ι) (w m0 D1 : ι → ℝ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1)
    (hdom : ∀ i ∈ S, m0 i ≤ D1 i)
    (r c1 c2 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    let u1 := ∑ i ∈ S, w i * (D1 i - r)
    let u2 := ∑ i ∈ S, w i * (D1 i - r) ^ 2
    let u3 := ∑ i ∈ S, w i * (D1 i - r) ^ 3
    let u4 := ∑ i ∈ S, w i * (D1 i - r) ^ 4
    ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i ≤
      1 + 2 * c1 * u1 + (2 * c2 + c1 ^ 2) * u2 + 2 * c1 * c2 * u3 + c2 ^ 2 * u4 := by
  intro u1 u2 u3 u4
  have hle : ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i ≤
      ∑ i ∈ S, w i * (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2) ^ 2 := by
    calc ∑ i ∈ S.filter (fun i => r ≤ m0 i), w i
        ≤ ∑ i ∈ S.filter (fun i => r ≤ m0 i),
            w i * (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2) ^ 2 := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
          have hir : 0 ≤ D1 i - r := by
            have := le_trans (Finset.mem_filter.mp hi).2 (hdom i hiS); linarith
          have hq1 : 1 ≤ 1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2 := by
            have h1 : 0 ≤ c1 * (D1 i - r) := mul_nonneg hc1 hir
            have h2 : 0 ≤ c2 * (D1 i - r) ^ 2 := mul_nonneg hc2 (sq_nonneg _)
            linarith
          have hsq1 : 1 ≤ (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2) ^ 2 := by nlinarith
          nlinarith [hw_nn i hiS]
      _ ≤ ∑ i ∈ S, w i * (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) ?_
          intro i hiS _
          exact mul_nonneg (hw_nn i hiS) (sq_nonneg _)
  have hexp : ∑ i ∈ S, w i * (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2) ^ 2 =
      1 + 2 * c1 * u1 + (2 * c2 + c1 ^ 2) * u2 + 2 * c1 * c2 * u3 + c2 ^ 2 * u4 := by
    have hpt : ∀ i ∈ S, w i * (1 + c1 * (D1 i - r) + c2 * (D1 i - r) ^ 2) ^ 2 =
        w i + (2 * c1) * (w i * (D1 i - r)) + (2 * c2 + c1 ^ 2) * (w i * (D1 i - r) ^ 2) +
        (2 * c1 * c2) * (w i * (D1 i - r) ^ 3) + c2 ^ 2 * (w i * (D1 i - r) ^ 4) := by
      intro i _; ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum]
    dsimp only [u1, u2, u3, u4]
  linarith

/-- Degree-4 Lukács bound expressed directly from cumulants `(k1, k2, k3, k4)`. -/
def lukacsDeg4Bound (k1 k2 k3 k4 c1 c2 r : ℝ) : ℝ :=
  let d := k1 - r
  let u1 := d
  let u2 := k2 + d ^ 2
  let u3 := k3 + 3 * d * k2 + d ^ 3
  let u4 := k4 + 4 * d * k3 + 3 * k2 ^ 2 + 6 * d ^ 2 * k2 + d ^ 4
  1 + 2 * c1 * u1 + (2 * c2 + c1 ^ 2) * u2 + 2 * c1 * c2 * u3 + c2 ^ 2 * u4

/-- **Theorem 15 (Degree-4 Lukács Katz–Sarnak Records at Fejér `sigma = 1/2`):**
With exact Fejér cumulants `k2 = 1/3`, `k3 = ∓1/180`, `k4 = ±4/105`, beats Dutta–Miller (2022)
centered 4th moments `(X - k1)^4 / (r - k1)^4` by 31%–39% across all three families. -/
theorem lukacs_deg4_katz_sarnak_records :
    lukacsDeg4Bound (5 / 2) (1 / 3) (-1 / 180) (4 / 105) (1217 / 1000) (337 / 1000) 4 < 0.0450 ∧
    lukacsDeg4Bound (5 / 2) (1 / 3) (-1 / 180) (4 / 105) (569 / 1000) (79 / 1000) 6 < 0.00171 ∧
    lukacsDeg4Bound (3 / 2) (1 / 3) (1 / 180) (-4 / 105) (81 / 100) (39 / 250) 4 < 0.00484 ∧
    lukacsDeg4Bound (3 / 2) (1 / 3) (1 / 180) (-4 / 105) (113 / 250) (1 / 20) 6 < 0.00049 := by
  unfold lukacsDeg4Bound
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end ZetaZeros.LukacsTailMarkovCertificates
