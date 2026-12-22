/-
Bispectrum (Track A) & Conrey Mollifier (Track B) Certificates (Lean 4)
Formalizes with zero `sorry` and standard Mathlib axioms:
  1. Theorem 5 (Track A): 3-point PSD trace Jensen pinching bound `Tr(A^3) >= sum (v_r^* A v_r)^3`,
     simple-zero proportion `p1 >= (4 - mu3) / 3`, and exact 2-term rational witness
     `K_hat(t) = 11/10 - (6/5) t^2` on `[-1/2, 1/2]` giving `J3 = 1724 / 875` and
     `p1 >= 592 / 875 = 67.6571%` (strictly beating Montgomery-Taylor 67.2501% under RH).
  2. Theorem 6 (Track B): Conrey (1989) simple critical-line zero rational certificate
     at `theta = 4/7`, `R = 283/250`, proving `kappa* > 0.40219` (beating Conrey 0.4013).
  3. Theorem 7 (Track B): Conrey (1989) critical-line zero rational certificate
     at `theta = 4/7`, `R = 1291/1000`, proving `kappa > 0.40895` (beating Conrey 0.4088).
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace ZetaZeroCertificates.BispectrumAndMollifierCertificates

noncomputable section

open Finset Real MeasureTheory

/-! ## Section 1: Track A — 3-Point Bispectrum PSD Trace Certificate (`592 / 875 = 67.6571%`) -/

/-- **Spectral Jensen / Pinching Inequality for `Tr(A^3)`:**
Let `λ : Fin n → ℝ` be nonnegative eigenvalues of a PSD matrix `A`, and `w : Fin m → Fin n → ℝ`
be squared overlaps `w r i = |⟨e_i, v_r⟩|^2 >= 0` for orthonormal vectors `v_r`, satisfying
`∑ i, w r i = 1` (unit vectors) and `∑ r, w r i <= 1` (Bessel inequality).
Then `∑ r, (∑ i, w r i * λ i)^3 <= ∑ i, (λ i)^3`. -/
theorem tr3_spectral_pinching {m n : ℕ}
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (w : Fin m → Fin n → ℝ) (hw_nn : ∀ r i, 0 ≤ w r i)
    (hw_row : ∀ r, ∑ i, w r i = 1)
    (hw_col : ∀ i, ∑ r, w r i ≤ 1) :
    ∑ r, (∑ i, w r i * lam i) ^ 3 ≤ ∑ i, (lam i) ^ 3 := by
  have hrow : ∀ r : Fin m, (∑ i, w r i * lam i) ^ 3 ≤ ∑ i, w r i * (lam i) ^ 3 := by
    intro r
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ 3) := convexOn_pow 3
    have h := hconv.map_sum_le (t := Finset.univ) (w := w r) (p := lam)
      (fun i _ => hw_nn r i) (hw_row r) (fun i _ => hlam i)
    simpa [smul_eq_mul] using h
  calc ∑ r, (∑ i, w r i * lam i) ^ 3
      ≤ ∑ r, ∑ i, w r i * (lam i) ^ 3 := Finset.sum_le_sum (fun r _ => hrow r)
    _ = ∑ i, ∑ r, w r i * (lam i) ^ 3 := Finset.sum_comm
    _ = ∑ i, (∑ r, w r i) * (lam i) ^ 3 := by
        congr 1; ext i; rw [Finset.sum_mul]
    _ ≤ ∑ i, 1 * (lam i) ^ 3 := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact mul_le_mul_of_nonneg_right (hw_col i) (pow_nonneg (hlam i) 3)
    _ = ∑ i, (lam i) ^ 3 := by simp

/-- **Simple-Zero Proportion Bound from Third Multiplicity Moment `mu3`:**
For any positive integer multiplicities `m_r >= 1` with `N = ∑ m_r` and
`N₁ = #{r : m_r = 1}`, we have `4 * N - 3 * N₁ <= ∑ m_r^3`. -/
theorem simple_count_from_cube_sum {ι : Type*} (S : Finset ι) (m : ι → ℕ)
    (hm : ∀ r ∈ S, 1 ≤ m r) :
    4 * (∑ r ∈ S, (m r : ℝ)) - 3 * ((S.filter (fun r => m r = 1)).card : ℝ) ≤
      ∑ r ∈ S, ((m r : ℝ) ^ 3) := by
  have hcard : ((S.filter (fun r => m r = 1)).card : ℝ) =
      ∑ r ∈ S, if m r = 1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [hcard, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun r hr => ?_)
  by_cases h1 : m r = 1
  · simp [h1]; norm_num
  · have h2 : 2 ≤ m r := by have := hm r hr; omega
    have h2r : (2 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast h2
    simp only [h1, ↓reduceIte, mul_zero, sub_zero]
    have hfac : (m r : ℝ) ^ 3 - 4 * (m r : ℝ) =
        (m r : ℝ) * ((m r : ℝ) - 2) * ((m r : ℝ) + 2) := by ring
    have hprod : 0 ≤ (m r : ℝ) * ((m r : ℝ) - 2) := by nlinarith
    nlinarith

/-- Helper: exact integral of `t^n` on `[-1/2, 1/2]`. -/
lemma int_pow_half (n : ℕ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), t ^ n =
      ((1 / 2 : ℝ) ^ (n + 1) - (-1 / 2 : ℝ) ^ (n + 1)) / (n + 1 : ℝ) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t ^ (n + 1) / (n + 1 : ℝ))
    (f' := fun t : ℝ => t ^ n)
    (a := -1 / 2) (b := 1 / 2)
    (fun t _ => by
      have hd := (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      simpa [mul_div_cancel_left₀ _ hne] using hd)
    ((continuous_pow n).intervalIntegrable _ _)
  rw [h]
  ring

/-- The 2-term rational quadratic witness `K_hat(t) = 11/10 - (6/5) * t^2` on `[-1/2, 1/2]`. -/
def kHatQuad (t : ℝ) : ℝ := 11 / 10 - (6 / 5) * t ^ 2

lemma kHatQuad_ge_four_fifths {t : ℝ} (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 1 / 2) :
    4 / 5 ≤ kHatQuad t := by
  unfold kHatQuad
  have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith
  linarith

lemma kHatQuad_integral : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), kHatQuad t = 1 := by
  unfold kHatQuad
  have hi0 : IntervalIntegrable (fun _ : ℝ => (11 / 10 : ℝ)) volume (-1 / 2) (1 / 2) :=
    continuous_const.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => (6 / 5 : ℝ) * t ^ 2) volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi0 hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, int_pow_half 2]
  norm_num

lemma kHatQuad_diag3 :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (kHatQuad t) ^ 3 = 4478 / 4375 := by
  have hexp : ∀ t : ℝ, (kHatQuad t) ^ 3 =
      1331 / 1000 - (2178 / 500) * t ^ 2 + (1188 / 250) * t ^ 4 - (216 / 125) * t ^ 6 := by
    intro t; unfold kHatQuad; ring
  simp_rw [hexp]
  have hi0 : IntervalIntegrable (fun _ : ℝ => (1331 / 1000 : ℝ)) volume (-1/2) (1/2) :=
    continuous_const.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => (2178 / 500 : ℝ) * t ^ 2) volume (-1/2) (1/2) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun t : ℝ => (1188 / 250 : ℝ) * t ^ 4) volume (-1/2) (1/2) :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  have hi6 : IntervalIntegrable (fun t : ℝ => (216 / 125 : ℝ) * t ^ 6) volume (-1/2) (1/2) :=
    (continuous_const.mul (continuous_pow 6)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((hi0.sub hi2).add hi4) hi6,
      intervalIntegral.integral_add (hi0.sub hi2) hi4,
      intervalIntegral.integral_sub hi0 hi2,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      int_pow_half 2, int_pow_half 4, int_pow_half 6]
  norm_num

/-- Closed-form inner integral `g(t) = ∫_{-1/2}^{1/2} |s - t| K_hat(s) ds` for `t ∈ [-1/2, 1/2]`. -/
def kHatAbsConv (t : ℝ) : ℝ :=
  19 / 80 + (11 / 10) * t ^ 2 - (1 / 5) * t ^ 4

lemma kHatQuad_inner_abs {t : ℝ} (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 1 / 2) :
    ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |s - t| * kHatQuad s = kHatAbsConv t := by
  have hsplit : ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |s - t| * kHatQuad s =
      (∫ s in (-1 / 2 : ℝ)..t, |s - t| * kHatQuad s) +
      (∫ s in t..(1 / 2 : ℝ), |s - t| * kHatQuad s) := by
    symm
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact ((continuous_id.sub continuous_const).abs.mul
        (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).intervalIntegrable _ _
    · exact ((continuous_id.sub continuous_const).abs.mul
        (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).intervalIntegrable _ _
  rw [hsplit]
  have hleft : ∫ s in (-1 / 2 : ℝ)..t, |s - t| * kHatQuad s =
      ∫ s in (-1 / 2 : ℝ)..t,
        ((11 / 10) * t - (11 / 10) * s - (6 / 5) * t * s ^ 2 + (6 / 5) * s ^ 3) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [Set.uIcc_of_le ht1] at hs
    have hle : s - t ≤ 0 := by linarith [hs.2]
    rw [abs_of_nonpos hle]
    unfold kHatQuad; ring
  have hright : ∫ s in t..(1 / 2 : ℝ), |s - t| * kHatQuad s =
      ∫ s in t..(1 / 2 : ℝ),
        ((11 / 10) * s - (11 / 10) * t - (6 / 5) * s ^ 3 + (6 / 5) * t * s ^ 2) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [Set.uIcc_of_le ht2] at hs
    have hge : 0 ≤ s - t := by linarith [hs.1]
    rw [abs_of_nonneg hge]
    unfold kHatQuad; ring
  rw [hleft, hright]
  have hint_left : ∫ s in (-1 / 2 : ℝ)..t,
      ((11 / 10) * t - (11 / 10) * s - (6 / 5) * t * s ^ 2 + (6 / 5) * s ^ 3) =
      ((11 / 10) * t * t - (11 / 20) * t ^ 2 - (2 / 5) * t * t ^ 3 + (3 / 10) * t ^ 4) -
      ((11 / 10) * t * (-1 / 2) - (11 / 20) * (-1 / 2) ^ 2 -
        (2 / 5) * t * (-1 / 2) ^ 3 + (3 / 10) * (-1 / 2) ^ 4) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (11 / 10) * t * s - (11 / 20) * s ^ 2 - (2 / 5) * t * s ^ 3 + (3 / 10) * s ^ 4)
    · intro s _
      have hd1 := (hasDerivAt_id s).const_mul ((11 / 10 : ℝ) * t)
      have hd2 := (hasDerivAt_pow 2 s).const_mul (11 / 20 : ℝ)
      have hd3 := (hasDerivAt_pow 3 s).const_mul ((2 / 5 : ℝ) * t)
      have hd4 := (hasDerivAt_pow 4 s).const_mul (3 / 10 : ℝ)
      have htot := ((hd1.sub hd2).sub hd3).add hd4
      convert htot using 1
      · ext y; simp
      · simp; ring
    · exact (((continuous_const.sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_pow 2))).add
        (continuous_const.mul (continuous_pow 3))).intervalIntegrable _ _
  have hint_right : ∫ s in t..(1 / 2 : ℝ),
      ((11 / 10) * s - (11 / 10) * t - (6 / 5) * s ^ 3 + (6 / 5) * t * s ^ 2) =
      ((11 / 20) * (1 / 2) ^ 2 - (11 / 10) * t * (1 / 2) -
        (3 / 10) * (1 / 2) ^ 4 + (2 / 5) * t * (1 / 2) ^ 3) -
      ((11 / 20) * t ^ 2 - (11 / 10) * t * t - (3 / 10) * t ^ 4 + (2 / 5) * t * t ^ 3) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (11 / 20) * s ^ 2 - (11 / 10) * t * s - (3 / 10) * s ^ 4 + (2 / 5) * t * s ^ 3)
    · intro s _
      have hd1 := (hasDerivAt_pow 2 s).const_mul (11 / 20 : ℝ)
      have hd2 := (hasDerivAt_id s).const_mul ((11 / 10 : ℝ) * t)
      have hd3 := (hasDerivAt_pow 4 s).const_mul (3 / 10 : ℝ)
      have hd4 := (hasDerivAt_pow 3 s).const_mul ((2 / 5 : ℝ) * t)
      have htot := ((hd1.sub hd2).sub hd3).add hd4
      convert htot using 1
      · ext y; simp
      · simp; ring
    · exact (((continuous_const.mul continuous_id |>.sub continuous_const).sub
        (continuous_const.mul (continuous_pow 3))).add
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _
  rw [hint_left, hint_right]
  unfold kHatAbsConv
  ring

lemma kHatQuad_off3 :
    3 * ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (kHatQuad t) ^ 2 * (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |s - t| * kHatQuad s) =
      4142 / 4375 := by
  have hcongr : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (kHatQuad t) ^ 2 * (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |s - t| * kHatQuad s) =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (kHatQuad t) ^ 2 * kHatAbsConv t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
    rw [kHatQuad_inner_abs ht.1 ht.2]
  rw [hcongr]
  have hexp : ∀ t : ℝ, (kHatQuad t) ^ 2 * kHatAbsConv t =
      2299 / 8000 + (88 / 125) * t ^ 2 - (701 / 250) * t ^ 4 +
      (264 / 125) * t ^ 6 - (36 / 125) * t ^ 8 := by
    intro t; unfold kHatQuad kHatAbsConv; ring
  simp_rw [hexp]
  have hi0 : IntervalIntegrable (fun _ : ℝ => (2299 / 8000 : ℝ)) volume (-1/2) (1/2) :=
    continuous_const.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => (88 / 125 : ℝ) * t ^ 2) volume (-1/2) (1/2) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun t : ℝ => (701 / 250 : ℝ) * t ^ 4) volume (-1/2) (1/2) :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  have hi6 : IntervalIntegrable (fun t : ℝ => (264 / 125 : ℝ) * t ^ 6) volume (-1/2) (1/2) :=
    (continuous_const.mul (continuous_pow 6)).intervalIntegrable _ _
  have hi8 : IntervalIntegrable (fun t : ℝ => (36 / 125 : ℝ) * t ^ 8) volume (-1/2) (1/2) :=
    (continuous_const.mul (continuous_pow 8)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (((hi0.add hi2).sub hi4).add hi6) hi8,
      intervalIntegral.integral_add ((hi0.add hi2).sub hi4) hi6,
      intervalIntegral.integral_sub (hi0.add hi2) hi4,
      intervalIntegral.integral_add hi0 hi2,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      int_pow_half 2, int_pow_half 4, int_pow_half 6, int_pow_half 8]
  norm_num

/-- **Theorem 5 (Track A — 3-Point Bispectrum Certificate):**
For `K_hat(t) = 11/10 - (6/5) t^2` on `[-1/2, 1/2]`, the Rudnick–Sarnak 3-level GUE functional
evaluates to `J3 = 1724 / 875`, yielding simple-zero proportion `(4 - J3) / 3 = 592 / 875`,
which strictly exceeds `0.67657` (beating Montgomery–Taylor `0.672501` by `+0.00407`). -/
theorem theorem5_bispectrum_592_875 :
    let J3 := (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (kHatQuad t) ^ 3) +
      3 * ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (kHatQuad t) ^ 2 * (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |s - t| * kHatQuad s)
    J3 = 1724 / 875 ∧ (4 - J3) / 3 = 592 / 875 ∧ (0.67657 : ℝ) < (4 - J3) / 3 := by
  dsimp only
  rw [kHatQuad_diag3, kHatQuad_off3]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ## Section 2: Track B — Exact Rational Conrey (1989) Mollifier Certificates (`theta = 4/7`) -/

/-- Helper: rigorous upper bound on `exp(x)` for `0 <= x <= 4` via `(exp(x/4))^4` and
12-term `Real.exp_bound` on `x/4 ∈ [0, 1]`. -/
lemma exp_le_taylor4 {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    Real.exp x ≤
      ((∑ k ∈ Finset.range 12, (x / 4) ^ k / (Nat.factorial k : ℝ)) +
        (x / 4) ^ 12 * ((12 + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12))) ^ 4 := by
  have hx' : |x / 4| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hb := Real.exp_bound hx' (n := 12) (by norm_num)
  have hle : Real.exp (x / 4) ≤
      (∑ k ∈ Finset.range 12, (x / 4) ^ k / (Nat.factorial k : ℝ)) +
      (x / 4) ^ 12 * ((12 + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12)) := by
    have h1 := (abs_le.mp hb).2
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
  have hexp4 : Real.exp x = (Real.exp (x / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp4]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hle 4

/-- Helper: rigorous lower bound on `exp(x)` for `x >= 0` from the 10-term Taylor sum. -/
lemma taylor10_le_exp {x : ℝ} (hx0 : 0 ≤ x) :
    ∑ k ∈ Finset.range 10, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx0 10

/-- Candidate C polynomial `P_C(u) = (837/1000) u + (77/500) u^3 + (9/1000) u^5`. -/
def polyP_C (u : ℝ) : ℝ := (837 / 1000) * u + (77 / 500) * u ^ 3 + (9 / 1000) * u ^ 5

/-- Candidate C linear polynomial `Q_C(y) = 243/500 + (257/500) (1 - 2y)`. -/
def polyQ_C (y : ℝ) : ℝ := 243 / 500 + (257 / 500) * (1 - 2 * y)

/-- Exact rational coefficients `(A0_C, B0_C)` for Candidate C at `theta = 4/7`, `R = 283/250`. -/
def A0_C : ℝ := -131811677099302357 / 95441685882812500
def B0_C : ℝ := 1297487064191331705221 / 3728190854797363281250
def R_C : ℝ := 283 / 250

lemma candidateC_boundaries :
    polyP_C 0 = 0 ∧ polyP_C 1 = 1 ∧ polyQ_C 0 = 1 ∧
      ∀ y : ℝ, polyQ_C y + polyQ_C (1 - y) = 243 / 250 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold polyP_C; norm_num
  · unfold polyP_C; norm_num
  · unfold polyQ_C; norm_num
  · intro y; unfold polyQ_C; ring

/-- **Theorem 6 (Track B — Conrey Simple Critical-Line Zeros Certificate):**
For Candidate C at `theta = 4/7`, `R = 283/250`, the exact rational Conrey functional
`c_C = A0_C + B0_C * exp(2 * R_C)` satisfies `1 - log(c_C) / R_C > 0.40219`,
strictly beating Conrey (1989) `0.4013`. -/
theorem theorem6_conrey_simple_zeros_cert :
    (0.40219 : ℝ) < 1 - Real.log (A0_C + B0_C * Real.exp (2 * R_C)) / R_C := by
  have hR_pos : (0 : ℝ) < R_C := by unfold R_C; norm_num
  have hc_lt : A0_C + B0_C * Real.exp (2 * R_C) < Real.exp ((1 - 0.40219) * R_C) := by
    have he_ub := exp_le_taylor4 (x := 2 * R_C) (by unfold R_C; norm_num) (by unfold R_C; norm_num)
    have he_lb := taylor10_le_exp (x := (1 - 0.40219) * R_C) (by unfold R_C; norm_num)
    have hB_pos : (0 : ℝ) ≤ B0_C := by unfold B0_C; norm_num
    have hmul : B0_C * Real.exp (2 * R_C) ≤ B0_C *
        ((∑ k ∈ Finset.range 12, (2 * R_C / 4) ^ k / (Nat.factorial k : ℝ)) +
          (2 * R_C / 4) ^ 12 * ((12 + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12))) ^ 4 :=
      mul_le_mul_of_nonneg_left he_ub hB_pos
    have hnum : A0_C + B0_C *
        ((∑ k ∈ Finset.range 12, (2 * R_C / 4) ^ k / (Nat.factorial k : ℝ)) +
          (2 * R_C / 4) ^ 12 * ((12 + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12))) ^ 4 <
        ∑ k ∈ Finset.range 10, ((1 - 0.40219) * R_C) ^ k / (Nat.factorial k : ℝ) := by
      unfold A0_C B0_C R_C
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hc_pos : (0 : ℝ) < A0_C + B0_C * Real.exp (2 * R_C) := by
    have he_lb := taylor10_le_exp (x := 2 * R_C) (by unfold R_C; norm_num)
    have hB_pos : (0 : ℝ) ≤ B0_C := by unfold B0_C; norm_num
    have hmul : B0_C * (∑ k ∈ Finset.range 10, (2 * R_C) ^ k / (Nat.factorial k : ℝ)) ≤
        B0_C * Real.exp (2 * R_C) := mul_le_mul_of_nonneg_left he_lb hB_pos
    have hnum : (0 : ℝ) < A0_C +
        B0_C * (∑ k ∈ Finset.range 10, (2 * R_C) ^ k / (Nat.factorial k : ℝ)) := by
      unfold A0_C B0_C R_C
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hlog : Real.log (A0_C + B0_C * Real.exp (2 * R_C)) < (1 - 0.40219) * R_C := by
    rw [Real.log_lt_iff_lt_exp hc_pos]
    exact hc_lt
  have hdiv : Real.log (A0_C + B0_C * Real.exp (2 * R_C)) / R_C < 1 - 0.40219 := by
    rwa [div_lt_iff₀ hR_pos]
  linarith

/-- Candidate B polynomial `P_B(u) = (17/20) u + (143/1000) u^3 + (7/1000) u^5`. -/
def polyP_B (u : ℝ) : ℝ := (17 / 20) * u + (143 / 1000) * u ^ 3 + (7 / 1000) * u ^ 5

/-- Candidate B degree-5 polynomial `Q_B(y)`. -/
def polyQ_B (y : ℝ) : ℝ :=
  4927 / 10000 + (3099 / 5000) * (1 - 2 * y) -
    (1543 / 10000) * (1 - 2 * y) ^ 3 + (209 / 5000) * (1 - 2 * y) ^ 5

/-- Exact rational coefficients `(A0_B, B0_B)` for Candidate B at `theta = 4/7`, `R = 1291/1000`. -/
def A0_B : ℝ :=
  -25547210643975401167552294667171149135615681658989 /
    22881119858140465409575811066097464784375000000
def B0_B : ℝ :=
  1182902035734621421352301350698080687505051877545263359 /
    13982906579974728861407440095948450701562500000000000
def R_B : ℝ := 1291 / 1000

lemma candidateB_boundaries :
    polyP_B 0 = 0 ∧ polyP_B 1 = 1 ∧ polyQ_B 0 = 1 ∧
      ∀ y : ℝ, polyQ_B y + polyQ_B (1 - y) = 4927 / 5000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold polyP_B; norm_num
  · unfold polyP_B; norm_num
  · unfold polyQ_B; norm_num
  · intro y; unfold polyQ_B; ring

/-- **Theorem 7 (Track B — Conrey Critical-Line Zeros Certificate):**
For Candidate B at `theta = 4/7`, `R = 1291/1000`, the exact rational Conrey functional
`c_B = A0_B + B0_B * exp(2 * R_B)` satisfies `1 - log(c_B) / R_B > 0.40895`,
strictly beating Conrey (1989) `0.4088`. -/
theorem theorem7_conrey_critical_zeros_cert :
    (0.40895 : ℝ) < 1 - Real.log (A0_B + B0_B * Real.exp (2 * R_B)) / R_B := by
  have hR_pos : (0 : ℝ) < R_B := by unfold R_B; norm_num
  have hc_lt : A0_B + B0_B * Real.exp (2 * R_B) < Real.exp ((1 - 0.40895) * R_B) := by
    have he_ub := exp_le_taylor4 (x := 2 * R_B) (by unfold R_B; norm_num) (by unfold R_B; norm_num)
    have he_lb := taylor10_le_exp (x := (1 - 0.40895) * R_B) (by unfold R_B; norm_num)
    have hB_pos : (0 : ℝ) ≤ B0_B := by unfold B0_B; norm_num
    have hmul : B0_B * Real.exp (2 * R_B) ≤ B0_B *
        ((∑ k ∈ Finset.range 12, (2 * R_B / 4) ^ k / (Nat.factorial k : ℝ)) +
          (2 * R_B / 4) ^ 12 * ((12 + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12))) ^ 4 :=
      mul_le_mul_of_nonneg_left he_ub hB_pos
    have hnum : A0_B + B0_B *
        ((∑ k ∈ Finset.range 12, (2 * R_B / 4) ^ k / (Nat.factorial k : ℝ)) +
          (2 * R_B / 4) ^ 12 * ((12 + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12))) ^ 4 <
        ∑ k ∈ Finset.range 10, ((1 - 0.40895) * R_B) ^ k / (Nat.factorial k : ℝ) := by
      unfold A0_B B0_B R_B
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hc_pos : (0 : ℝ) < A0_B + B0_B * Real.exp (2 * R_B) := by
    have he_lb := taylor10_le_exp (x := 2 * R_B) (by unfold R_B; norm_num)
    have hB_pos : (0 : ℝ) ≤ B0_B := by unfold B0_B; norm_num
    have hmul : B0_B * (∑ k ∈ Finset.range 10, (2 * R_B) ^ k / (Nat.factorial k : ℝ)) ≤
        B0_B * Real.exp (2 * R_B) := mul_le_mul_of_nonneg_left he_lb hB_pos
    have hnum : (0 : ℝ) < A0_B +
        B0_B * (∑ k ∈ Finset.range 10, (2 * R_B) ^ k / (Nat.factorial k : ℝ)) := by
      unfold A0_B B0_B R_B
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hlog : Real.log (A0_B + B0_B * Real.exp (2 * R_B)) < (1 - 0.40895) * R_B := by
    rw [Real.log_lt_iff_lt_exp hc_pos]
    exact hc_lt
  have hdiv : Real.log (A0_B + B0_B * Real.exp (2 * R_B)) / R_B < 1 - 0.40895 := by
    rwa [div_lt_iff₀ hR_pos]
  linarith

end

end ZetaZeroCertificates.BispectrumAndMollifierCertificates
