/-
Exact Non-Gaussian Steinhaus Prime-Cosine Binary Mitosis BRW: Bramson Upper Tail (Lean 4)

Formalizes with zero `sorry` and standard Mathlib axioms:
  For ANY sequence of finite prime shells `shells : ℕ → List ℕ` (with `p ≥ 2` for every prime
  in every shell), define the EXACT non-Gaussian Steinhaus prime-cosine convolution:
      `(primeConv p u)(x) = (2 * π)⁻¹ * ∫ θ in 0..(2*π), u (x - cos θ / √p)`
      `shellConv ps u     = ps.foldr primeConv u`
  and the exact non-Gaussian Steinhaus binary mitosis branching random walk:
      `u_0(x) = 1_{x < 0}`,
      `u_{n+1}(x) = 1 - (1 - shellConv (shells n) u_n x)^2`.
  No Gaussian approximation is assumed in the recursion.

  - Theorem 27 (`steinhaus_single_prime_gauss_deriv_le`):
      Exact pointwise single-prime Steinhaus domination on the exponentially-tilted
      Gaussian-derivative kernel: for EVERY `p ≥ 2`, `v ≥ 9`, `c : ℝ`, and `x` with
      `9 / 2 ≤ x + c`,
        `primeConv p (y ↦ exp(-2*y) * (y + c) * exp(-(y+c)^2 / (2*v))) x ≤`
        `  convVar (1 / (2 * p)) (y ↦ exp(-2*y) * (y + c) * exp(-(y+c)^2 / (2*v))) x`.
      Proved from first principles (zero Bessel libraries) via a 3-point convexity chord
      in `cos² θ` (Padé hyperbolic bound) and monotone 1D ratio decay.

  - Theorem 28 (`steinhaus_prime_shell_bramson_upper_tail`) & Corollary 28b:
      For ANY finite prime-shell sequence satisfying the real-prime Mertens envelope
      `shellVar (shells k) ≤ (7/4) * sigma2` and `|cumPrimeDelta shells k| ≤ 1/4`,
      for EVERY `n ≥ 1` and EVERY `y ≥ 0`:
        `uPrime shells n ((n/2)*ln 2 + V_n - (3/4)*ln n + y) ≤ 80000 * (1 + y) * exp(-2*y)`
      and in the standard Bramson frame:
        `uPrime shells n (n*ln 2 - (3/4)*ln n + y) ≤ 140000 * (1 + y) * exp(-2*y)`.

  - Theorem 29 (`real_steinhaus_shells_1_2_verify_envelope`):
      Certifies that the actual first two dyadic prime shells `[2, 3, 5, 7]` and
      `[11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]` satisfy every hypothesis
      of Theorem 28.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic
public import ZetaZeroCertificates.InhomogeneousPrimeMitosis

@[expose] public section

namespace ZetaZeroCertificates.SteinhausPrimeMitosis

noncomputable section

open MeasureTheory Set Filter Finset
open ZetaZeroCertificates.InhomogeneousPrimeMitosis

/-! ## Section 1: Exact Non-Gaussian Steinhaus Prime-Cosine Mitosis Recursion -/

/-- Exact 1D Steinhaus prime-cosine convolution for a single prime `p`:
`(primeConv p u)(x) = (2 * π)⁻¹ * ∫ θ in 0..(2*π), u (x - cos θ / √p)`. -/
def primeConv (p : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), u (x - Real.cos θ / Real.sqrt (p : ℝ))

/-- Exact independent prime-shell convolution by iterating `primeConv` over `ps : List ℕ`. -/
def shellConv : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], u => u
  | p :: ps, u => primeConv p (shellConv ps u)

/-- Exact shell variance `V(ps) = ∑_{p ∈ ps} 1 / (2 * p)`. -/
def shellVar : List ℕ → ℝ
  | [] => 0
  | p :: ps => 1 / (2 * (p : ℝ)) + shellVar ps

/-- Exact non-Gaussian Steinhaus binary mitosis operator `1 - (1 - shellConv ps u x)^2`. -/
def mitosisShell (ps : List ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  let q := shellConv ps u x
  1 - (1 - q) ^ 2

/-- Exact non-Gaussian Steinhaus prime-shell binary mitosis BRW recursion. -/
def uPrime (shells : ℕ → List ℕ) : ℕ → ℝ → ℝ
  | 0, x => if x < 0 then 1 else 0
  | n + 1, x => mitosisShell (shells n) (uPrime shells n) x

/-- Cumulative Steinhaus prime-shell variance `V_n = ∑_{k < n} shellVar (shells k)`. -/
def cumPrimeVar (shells : ℕ → List ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, shellVar (shells k)

/-- Cumulative Mertens variance deviation `Δ_n = V_n - n * sigma2`. -/
def cumPrimeDelta (shells : ℕ → List ℕ) (n : ℕ) : ℝ :=
  cumPrimeVar shells n - (n : ℝ) * sigma2

lemma cumPrimeVar_succ (shells : ℕ → List ℕ) (n : ℕ) :
    cumPrimeVar shells (n + 1) = cumPrimeVar shells n + shellVar (shells n) := by
  unfold cumPrimeVar; rw [Finset.sum_range_succ]

lemma cumPrimeDelta_succ (shells : ℕ → List ℕ) (n : ℕ) :
    cumPrimeDelta shells (n + 1) =
      cumPrimeDelta shells n + (shellVar (shells n) - sigma2) := by
  unfold cumPrimeDelta; rw [cumPrimeVar_succ]; push_cast; ring

lemma shellVar_nonneg (ps : List ℕ) : 0 ≤ shellVar ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => unfold shellVar; positivity

lemma intervalIntegrable_prime {u : ℝ → ℝ} (hm : Measurable u) {M : ℝ} (_hM : 0 ≤ M)
    (h0 : ∀ y, 0 ≤ u y) (h1 : ∀ y, u y ≤ M) (p : ℕ) (x : ℝ) :
    IntervalIntegrable (fun θ : ℝ => u (x - Real.cos θ / Real.sqrt (p : ℝ)))
      volume 0 (2 * Real.pi) := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  have hconst : IntegrableOn (fun _ : ℝ => M) (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  refine hconst.mono' ?_ (ae_of_all _ fun θ => ?_)
  · have hmeas : Measurable (fun θ : ℝ => u (x - Real.cos θ / Real.sqrt (p : ℝ))) :=
      hm.comp (measurable_const.sub ((Real.continuous_cos.measurable).div_const _))
    exact hmeas.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    exact h1 _

lemma primeConv_bounds {u : ℝ → ℝ} (hm : Measurable u) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ y, 0 ≤ u y) (h1 : ∀ y, u y ≤ M) (p : ℕ) (x : ℝ) :
    0 ≤ primeConv p u x ∧ primeConv p u x ≤ M := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold primeConv
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hle)
      (intervalIntegral.integral_nonneg hle (fun θ _ => h0 _))
  · have hint := intervalIntegrable_prime hm hM h0 h1 p x
    have hmono := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
      (fun θ _ => h1 _)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hle)
    have hsimp : (2 * Real.pi)⁻¹ * (2 * Real.pi * M) = M := by
      field_simp [ne_of_gt hpi]
    linarith

lemma primeConv_measurable (p : ℕ) {u : ℝ → ℝ} (hm : Measurable u) :
    Measurable (primeConv p u) := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have heq : primeConv p u = fun x : ℝ =>
      (2 * Real.pi)⁻¹ *
        ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), u (x - Real.cos θ / Real.sqrt (p : ℝ)) := by
    ext x; unfold primeConv; rw [intervalIntegral.integral_of_le hle]
  rw [heq]
  have hprod : StronglyMeasurable
      (fun q : ℝ × ℝ => u (q.1 - Real.cos q.2 / Real.sqrt (p : ℝ))) :=
    (hm.comp (measurable_fst.sub
      ((Real.continuous_cos.measurable.comp measurable_snd).div_const _))).stronglyMeasurable
  exact measurable_const.mul (hprod.integral_prod_right'.measurable)

lemma primeConv_mono {u w : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hmu : Measurable u) (hu0 : ∀ y, 0 ≤ u y) (hu1 : ∀ y, u y ≤ M)
    (hmw : Measurable w) (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∀ y, w y ≤ M)
    (hle : ∀ y, u y ≤ w y) (p : ℕ) (x : ℝ) :
    primeConv p u x ≤ primeConv p w x := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold primeConv
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpi)
  exact intervalIntegral.integral_mono_on hpi
    (intervalIntegrable_prime hmu hM hu0 hu1 p x)
    (intervalIntegrable_prime hmw hM hw0 hw1 p x)
    (fun θ _ => hle _)

lemma primeConv_const_mul (p : ℕ) (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    primeConv p (fun y => c * u y) x = c * primeConv p u x := by
  unfold primeConv; rw [intervalIntegral.integral_const_mul]; ring

lemma primeConv_translate (p : ℕ) (u : ℝ → ℝ) (c x : ℝ) :
    primeConv p (fun y => u (y - c)) (x + c) = primeConv p u x := by
  unfold primeConv
  congr 1; apply intervalIntegral.integral_congr; intro θ _; dsimp only; congr 1; ring

lemma shellConv_props (ps : List ℕ) {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hm : Measurable u) (h0 : ∀ y, 0 ≤ u y) (h1 : ∀ y, u y ≤ M) :
    Measurable (shellConv ps u) ∧ (∀ y, 0 ≤ shellConv ps u y) ∧ (∀ y, shellConv ps u y ≤ M) := by
  induction ps with
  | nil => exact ⟨hm, h0, h1⟩
  | cons p ps ih =>
    rcases ih with ⟨hm', h0', h1'⟩
    exact ⟨primeConv_measurable p hm',
      fun y => (primeConv_bounds hm' hM h0' h1' p y).1,
      fun y => (primeConv_bounds hm' hM h0' h1' p y).2⟩

lemma shellConv_mono (ps : List ℕ) {u w : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hmu : Measurable u) (hu0 : ∀ y, 0 ≤ u y) (hu1 : ∀ y, u y ≤ M)
    (hmw : Measurable w) (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∀ y, w y ≤ M)
    (hle : ∀ y, u y ≤ w y) (x : ℝ) :
    shellConv ps u x ≤ shellConv ps w x := by
  induction ps generalizing x with
  | nil => exact hle x
  | cons p ps ih =>
    have ⟨hmu', hu0', hu1'⟩ := shellConv_props ps hM hmu hu0 hu1
    have ⟨hmw', hw0', hw1'⟩ := shellConv_props ps hM hmw hw0 hw1
    exact primeConv_mono hM hmu' hu0' hu1' hmw' hw0' hw1' ih p x

lemma shellConv_translate (ps : List ℕ) (u : ℝ → ℝ) (c x : ℝ) :
    shellConv ps (fun y => u (y - c)) (x + c) = shellConv ps u x := by
  induction ps generalizing x with
  | nil => simp [shellConv]
  | cons p ps ih =>
    change primeConv p (shellConv ps (fun y => u (y - c))) (x + c) =
      primeConv p (shellConv ps u) x
    have hfn : shellConv ps (fun y => u (y - c)) = fun y => shellConv ps u (y - c) := by
      ext y
      have := ih (y - c)
      rwa [sub_add_cancel] at this
    rw [hfn, primeConv_translate]

lemma uPrime_props (shells : ℕ → List ℕ) (n : ℕ) :
    Measurable (uPrime shells n) ∧
      (∀ x, 0 ≤ uPrime shells n x) ∧ (∀ x, uPrime shells n x ≤ 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    · intro x; unfold uPrime; split_ifs <;> norm_num
    · intro x; unfold uPrime; split_ifs <;> norm_num
  | succ n ih =>
    rcases ih with ⟨hm, h0, h1⟩
    have ⟨hcm, hc0, hc1⟩ := shellConv_props (shells n) (by norm_num) hm h0 h1
    refine ⟨?_, ?_, ?_⟩
    · change Measurable (fun x => mitosisShell (shells n) (uPrime shells n) x)
      unfold mitosisShell
      exact measurable_const.sub ((measurable_const.sub hcm).pow_const 2)
    · intro x; unfold uPrime mitosisShell; dsimp only
      have hq0 := hc0 x; have hq1 := hc1 x; nlinarith
    · intro x; unfold uPrime mitosisShell; dsimp only
      have hq0 := hc0 x; have hq1 := hc1 x; nlinarith

lemma mitosisShell_le_min_two_conv (ps : List ℕ) {u : ℝ → ℝ}
    (hm : Measurable u) (h0 : ∀ y, 0 ≤ u y) (h1 : ∀ y, u y ≤ 1) (x : ℝ) :
    mitosisShell ps u x ≤ min 1 (2 * shellConv ps u x) := by
  have ⟨_, hc0, hc1⟩ := shellConv_props ps (by norm_num) hm h0 h1
  unfold mitosisShell; dsimp only
  have hq0 := hc0 x; have hq1 := hc1 x
  exact le_min (by nlinarith) (by nlinarith)

/-! ## Section 2: Hyperbolic Padé Bound & Lemma A (3-Point Convexity in `cos² θ`) -/

lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  have hd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ => Real.sinh s - s * Real.cosh s) (-(s * Real.sinh s)) s := by
    intro s _
    have hd1 := Real.hasDerivAt_sinh s
    have hd2 := (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
    exact ((hd1.sub hd2).congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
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
  simp at h0; linarith

/-- Elementary Padé `[3/2]` upper bound on `sinh u / cosh u` for ALL `u ≥ 0`:
`(15 + 6 * u^2) * sinh u ≤ u * (15 + u^2) * cosh u`. -/
lemma pade_sinh_le_cosh {u : ℝ} (hu : 0 ≤ u) :
    (15 + 6 * u ^ 2) * Real.sinh u ≤ u * (15 + u ^ 2) * Real.cosh u := by
  -- Step 1: Q(t) = (3 + t^2)*sinh t - 3*t*cosh t ≥ 0 (since Q'(t) = t*(t*cosh t - sinh t) ≥ 0).
  have hQ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ (3 + t ^ 2) * Real.sinh t - 3 * t * Real.cosh t := by
    intro t ht
    have hdQ : ∀ s ∈ Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ => (3 + s ^ 2) * Real.sinh s - 3 * s * Real.cosh s)
          (s * (s * Real.cosh s - Real.sinh s)) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => 3 + s ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).const_add 3
      have h2 := h1.mul (Real.hasDerivAt_sinh s)
      have h3 : HasDerivAt (fun s : ℝ => 3 * s) 3 s := by
        simpa using (hasDerivAt_id s).const_mul 3
      have h4 := h3.mul (Real.hasDerivAt_cosh s)
      exact ((h2.sub h4).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Continuous.continuousOn
        (f := fun s : ℝ => (3 + s ^ 2) * Real.sinh s - 3 * s * Real.cosh s) (by fun_prop))
      (fun s hs => by
        rw [interior_Ici] at hs
        exact (hdQ s (Set.mem_Ici.mpr (le_of_lt hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hdQ s (Set.mem_Ici.mpr (le_of_lt hs))).deriv]
        have hs0 : 0 ≤ s := le_of_lt hs
        have hle := sinh_le_mul_cosh hs0
        nlinarith)
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp at h0; linarith
  -- Step 2: P(t) = t*(15 + t^2)*cosh t - (15 + 6*t^2)*sinh t ≥ 0 (since P'(t) = t * Q(t) ≥ 0).
  have hdP : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ => s * (15 + s ^ 2) * Real.cosh s - (15 + 6 * s ^ 2) * Real.sinh s)
        (s * ((3 + s ^ 2) * Real.sinh s - 3 * s * Real.cosh s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => s * (15 + s ^ 2)) (15 + 3 * s ^ 2) s := by
      have ha : HasDerivAt (fun s : ℝ => 15 * s + s ^ 3) (15 + 3 * s ^ 2) s := by
        have := ((hasDerivAt_id s).const_mul 15).add (hasDerivAt_pow 3 s)
        exact this.congr_deriv (by norm_num)
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun x => by ring)
    have h2 := h1.mul (Real.hasDerivAt_cosh s)
    have h3 : HasDerivAt (fun s : ℝ => 15 + 6 * s ^ 2) (12 * s) s := by
      have := ((hasDerivAt_pow 2 s).const_mul 6).const_add 15
      simpa using this.congr_deriv (by ring)
    have h4 := h3.mul (Real.hasDerivAt_sinh s)
    exact ((h2.sub h4).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  have hmonoP := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (Continuous.continuousOn
      (f := fun s : ℝ => s * (15 + s ^ 2) * Real.cosh s - (15 + 6 * s ^ 2) * Real.sinh s)
      (by fun_prop))
    (fun s hs => by
      rw [interior_Ici] at hs
      exact (hdP s (Set.mem_Ici.mpr (le_of_lt hs))).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Ici] at hs
      rw [(hdP s (Set.mem_Ici.mpr (le_of_lt hs))).deriv]
      exact mul_nonneg (le_of_lt hs) (hQ_nn s (le_of_lt hs)))
  have h0 := hmonoP (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp at h0; linarith

/-- Half-angle Padé bound for ALL `t ≥ 0`:
`(120 + 12 * t^2) * sinh t ≤ t * (60 + t^2) * (1 + cosh t)`. -/
lemma pade_sinh_le_one_add_cosh {t : ℝ} (ht : 0 ≤ t) :
    (120 + 12 * t ^ 2) * Real.sinh t ≤ t * (60 + t ^ 2) * (1 + Real.cosh t) := by
  have hp := pade_sinh_le_cosh (show 0 ≤ t / 2 by linarith)
  have hm := mul_le_mul_of_nonneg_right hp (le_of_lt (Real.cosh_pos (t / 2)))
  have hs2 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
    have := Real.sinh_two_mul (t / 2)
    rwa [show 2 * (t / 2) = t by ring] at this
  have hc2 : 1 + Real.cosh t = 2 * (Real.cosh (t / 2)) ^ 2 := by
    have h1 := Real.cosh_two_mul (t / 2)
    have h2 := Real.cosh_sq_sub_sinh_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1
    linarith
  rw [hs2, hc2]
  nlinarith only [hm]

/-- Symmetrized even single-prime kernel (after factoring `exp(-x^2/(2*v))`):
`evenPrime x v z = exp(-(z^2) / (2*v)) * (x * cosh((2 + x/v)*z) - z * sinh((2 + x/v)*z))`. -/
def evenPrime (x v z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) / (2 * v)) *
    (x * Real.cosh ((2 + x / v) * z) - z * Real.sinh ((2 + x / v) * z))

lemma evenPrime_neg (x v z : ℝ) : evenPrime x v (-z) = evenPrime x v z := by
  unfold evenPrime; simp [Real.cosh_neg, Real.sinh_neg]

lemma evenPrime_zero (x v : ℝ) : evenPrime x v 0 = x := by
  unfold evenPrime; simp

lemma evenPrime_deriv (x v : ℝ) {_hv : 0 < v} (z : ℝ) :
    HasDerivAt (evenPrime x v)
      (Real.exp (-(z ^ 2) / (2 * v)) *
        ((((2 + x / v) * x - 1) + 2 * (1 / (2 * v)) * z ^ 2) * Real.sinh ((2 + x / v) * z) -
          ((2 + x / v) + 2 * (1 / (2 * v)) * x) * z * Real.cosh ((2 + x / v) * z))) z := by
  set a : ℝ := 1 / (2 * v)
  set lam : ℝ := 2 + x / v
  have hd_e : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2) / (2 * v)))
      (Real.exp (-(z ^ 2) / (2 * v)) * (-(2 * a * z))) z := by
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2) / (2 * v)) (-(2 * a * z)) z := by
      have ha : HasDerivAt (fun s : ℝ => (-a) * s ^ 2) (-(2 * a * z)) z := by
        simpa using ((hasDerivAt_pow 2 z).const_mul (-a)).congr_deriv (by ring)
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp only [a]; ring)
    simpa [mul_comm] using h1.exp
  have hlin : HasDerivAt (fun s : ℝ => lam * s) lam z := by
    simpa using (hasDerivAt_id z).const_mul lam
  have hd_ch : HasDerivAt (fun s : ℝ => x * Real.cosh (lam * s))
      (x * lam * Real.sinh (lam * z)) z := by
    have hc := (Real.hasDerivAt_cosh (lam * z)).comp z hlin
    exact ((hc.const_mul x).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  have hd_sh : HasDerivAt (fun s : ℝ => s * Real.sinh (lam * s))
      (Real.sinh (lam * z) + z * lam * Real.cosh (lam * z)) z := by
    have hs := (Real.hasDerivAt_sinh (lam * z)).comp z hlin
    exact (((hasDerivAt_id z).mul hs).congr_deriv
      (by simp only [Function.comp_apply, id_eq]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  have hd_A := hd_ch.sub hd_sh
  have htot := hd_e.mul hd_A
  refine (htot.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by
    unfold evenPrime; rfl)
  simp only [Pi.sub_apply]; dsimp only [a, lam]; ring

lemma evenPrime_deriv_div_hasDerivAt (x v : ℝ) {hv : 0 < v} {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt
      (fun s : ℝ =>
        Real.exp (-(s ^ 2) / (2 * v)) *
          ((((2 + x / v) * x - 1) + 2 * (1 / (2 * v)) * s ^ 2) * Real.sinh ((2 + x / v) * s) -
            ((2 + x / v) + 2 * (1 / (2 * v)) * x) * s * Real.cosh ((2 + x / v) * s)) / s)
      (Real.exp (-(z ^ 2) / (2 * v)) *
        (((2 + x / v) * ((2 + x / v) * x - 1) * z +
            4 * (1 / (2 * v)) * ((2 + x / v) + (1 / (2 * v)) * x) * z ^ 3) *
            Real.cosh ((2 + x / v) * z) -
          (((2 + x / v) * x - 1) +
            ((2 + x / v) ^ 2 + 4 * (1 / (2 * v)) * ((2 + x / v) * x - 1)) * z ^ 2 +
            4 * (1 / (2 * v)) ^ 2 * z ^ 4) * Real.sinh ((2 + x / v) * z)) / z ^ 2) z := by
  set a : ℝ := 1 / (2 * v)
  set lam : ℝ := 2 + x / v
  have hd_e : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2) / (2 * v)))
      (Real.exp (-(z ^ 2) / (2 * v)) * (-(2 * a * z))) z := by
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2) / (2 * v)) (-(2 * a * z)) z := by
      have ha : HasDerivAt (fun s : ℝ => (-a) * s ^ 2) (-(2 * a * z)) z := by
        simpa using ((hasDerivAt_pow 2 z).const_mul (-a)).congr_deriv (by ring)
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp only [a]; ring)
    simpa [mul_comm] using h1.exp
  have hlin : HasDerivAt (fun s : ℝ => lam * s) lam z := by
    simpa using (hasDerivAt_id z).const_mul lam
  have hsh : HasDerivAt (fun s : ℝ => Real.sinh (lam * s)) (lam * Real.cosh (lam * z)) z := by
    have := (Real.hasDerivAt_sinh (lam * z)).comp z hlin
    exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hch : HasDerivAt (fun s : ℝ => Real.cosh (lam * s)) (lam * Real.sinh (lam * z)) z := by
    have := (Real.hasDerivAt_cosh (lam * z)).comp z hlin
    exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hB1 : HasDerivAt (fun s : ℝ => ((lam * x - 1) + 2 * a * s ^ 2) * Real.sinh (lam * s))
      ((4 * a * z) * Real.sinh (lam * z) +
        ((lam * x - 1) + 2 * a * z ^ 2) * (lam * Real.cosh (lam * z))) z := by
    have hc : HasDerivAt (fun s : ℝ => (lam * x - 1) + 2 * a * s ^ 2) (4 * a * z) z := by
      have := ((hasDerivAt_pow 2 z).const_mul (2 * a)).const_add (lam * x - 1)
      simpa using this.congr_deriv (by ring)
    exact (hc.mul hsh).congr_deriv (by ring)
  have hB2 : HasDerivAt (fun s : ℝ => (lam + 2 * a * x) * s * Real.cosh (lam * s))
      ((lam + 2 * a * x) * Real.cosh (lam * z) +
        ((lam + 2 * a * x) * z) * (lam * Real.sinh (lam * z))) z := by
    have hc : HasDerivAt (fun s : ℝ => (lam + 2 * a * x) * s) (lam + 2 * a * x) z := by
      simpa using (hasDerivAt_id z).const_mul (lam + 2 * a * x)
    exact (hc.mul hch).congr_deriv (by ring)
  have hnum := hd_e.mul (hB1.sub hB2)
  have hdiv := hnum.div (hasDerivAt_id z) hz
  refine (hdiv.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; dsimp only [a, lam]; field_simp [hz]; ring

/-- **Lemma A Algebraic Certificate (`[CERT A]`):**
For `v ≥ 9`, `x ≥ 9 / 2`, and `0 < z`, `z ^ 2 ≤ 1 / 2`:
the numerator of `(E'(z) / z)'` is nonnegative! -/
lemma lemmaA_numer_nonneg {v x z : ℝ} (hv : 9 ≤ v) (hx : 9 / 2 ≤ x)
    (hz : 0 < z) (hz2 : z ^ 2 ≤ 1 / 2) :
    0 ≤ ((2 + x / v) * ((2 + x / v) * x - 1) * z +
          4 * (1 / (2 * v)) * ((2 + x / v) + (1 / (2 * v)) * x) * z ^ 3) *
          Real.cosh ((2 + x / v) * z) -
        (((2 + x / v) * x - 1) +
          ((2 + x / v) ^ 2 + 4 * (1 / (2 * v)) * ((2 + x / v) * x - 1)) * z ^ 2 +
          4 * (1 / (2 * v)) ^ 2 * z ^ 4) * Real.sinh ((2 + x / v) * z) := by
  set a : ℝ := 1 / (2 * v)
  set lam : ℝ := 2 + x / v
  set u : ℝ := lam * z
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_le : a ≤ 1 / 18 := by dsimp only [a]; rw [div_le_iff₀ (by linarith)]; linarith
  have hlam_eq : lam = 2 + 2 * a * x := by
    dsimp only [lam, a]; field_simp [ne_of_gt (by linarith : 0 < v)]
  have hlam_ge2 : 2 ≤ lam := by rw [hlam_eq]; nlinarith only [ha_pos, hx]
  have hu_pos : 0 < u := mul_pos (by linarith) hz
  set Cch : ℝ := lam * (lam * x - 1) * z + 4 * a * (lam + a * x) * z ^ 3
  set Csh : ℝ := (lam * x - 1) + (lam ^ 2 + 4 * a * (lam * x - 1)) * z ^ 2 + 4 * a ^ 2 * z ^ 4
  have hCsh_pos : 0 < Csh := by
    dsimp only [Csh]; have : 0 < lam * x - 1 := by nlinarith only [hlam_ge2, hx]
    positivity
  have hch_pos : 0 < Real.cosh u := Real.cosh_pos u
  by_cases hu2 : u ≤ 2
  · -- Case u ≤ 2: use Padé bound (15 + 6*u^2)*sinh u ≤ u*(15 + u^2)*cosh u!
    have hp := pade_sinh_le_cosh (le_of_lt hu_pos)
    have hpoly : Csh * (u * (15 + u ^ 2)) ≤ Cch * (15 + 6 * u ^ 2) := by
      -- Factor out u * z^2 > 0!
      have hdiff : Cch * (15 + 6 * u ^ 2) - Csh * (u * (15 + u ^ 2)) =
          u * z ^ 2 * (lam ^ 2 * (5 * (lam * x - 4) - u ^ 2) -
            a * (lam * x - 1) * (60 + 4 * u ^ 2) +
            4 * a * (1 + a * x / lam) * (15 + 6 * u ^ 2) - 4 * a ^ 2 * z ^ 2 * (15 + u ^ 2)) := by
        dsimp only [Cch, Csh, u]
        field_simp [ne_of_gt (by linarith : 0 < lam)]; ring
      have hu2_le4 : u ^ 2 ≤ 4 := by nlinarith only [hu_pos, hu2]
      have hterm1 : 5 * (lam * x - 4) - u ^ 2 ≥ 5 * (lam * x) - 24 := by linarith
      have h1 : lam ^ 2 * (5 * (lam * x) - 24) ≤ lam ^ 2 * (5 * (lam * x - 4) - u ^ 2) :=
        mul_le_mul_of_nonneg_left hterm1 (sq_nonneg lam)
      have h2 : a * (lam * x - 1) * (60 + 4 * u ^ 2) ≤ (76 / 18) * (lam * x) := by
        have h1' : lam * x - 1 ≤ lam * x := by linarith
        have h2' : 0 ≤ lam * x - 1 := by nlinarith only [hlam_ge2, hx]
        have h3' : 60 + 4 * u ^ 2 ≤ 76 := by linarith
        have hm1 := mul_le_mul ha_le h1' h2' (by norm_num)
        have hm2 := mul_le_mul hm1 h3' (by positivity) (by positivity)
        nlinarith only [hm2]
      have h3 : 0 ≤ 4 * a * (1 + a * x / lam) * (15 + 6 * u ^ 2) := by positivity
      have h4 : 4 * a ^ 2 * z ^ 2 * (15 + u ^ 2) ≤ 1 := by
        have ha2 : a ^ 2 ≤ (1 / 18) ^ 2 := by nlinarith only [ha_pos, ha_le]
        have hm1 := mul_le_mul ha2 hz2 (sq_nonneg z) (by norm_num)
        nlinarith only [hm1, hu2_le4]
      have hlamx_ge9 : 9 ≤ lam * x := by nlinarith only [hlam_ge2, hx]
      have hcore : 0 ≤ lam ^ 2 * (5 * (lam * x) - 24) - (76 / 18) * (lam * x) - 1 := by
        have h4lam : 4 ≤ lam ^ 2 := by nlinarith only [hlam_ge2]
        have hpos_m : 0 ≤ 5 * (lam * x) - 24 := by linarith
        have hm := mul_le_mul_of_nonneg_right h4lam hpos_m
        linarith
      have hbrack : 0 ≤ lam ^ 2 * (5 * (lam * x - 4) - u ^ 2) -
          a * (lam * x - 1) * (60 + 4 * u ^ 2) +
          4 * a * (1 + a * x / lam) * (15 + 6 * u ^ 2) - 4 * a ^ 2 * z ^ 2 * (15 + u ^ 2) := by
        linarith
      have hnn := mul_nonneg (by positivity : 0 ≤ u * z ^ 2) hbrack
      linarith
    have hmul1 := mul_le_mul_of_nonneg_right hpoly (le_of_lt hch_pos)
    have hmul2 := mul_le_mul_of_nonneg_left hp (le_of_lt hCsh_pos)
    have hden_pos : 0 < 15 + 6 * u ^ 2 := by positivity
    nlinarith only [hmul1, hmul2, hden_pos]
  · -- Case u ≥ 2: use sinh u ≤ cosh u and Csh ≤ Cch!
    have hu_ge2 : 2 ≤ u := le_of_not_ge hu2
    have hsh_le_ch : Real.sinh u ≤ Real.cosh u := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-u)]
    have hCsh_le_Cch : Csh ≤ Cch := by
      have hz_34 : z ≤ 3 / 4 := by nlinarith only [hz, hz2]
      have hlam_x1 : 0 ≤ lam * x - 1 := by nlinarith only [hlam_ge2, hx]
      have hterm_main : 2 * (lam * x - 1) ≤ lam * (lam * x - 1) * z := by
        have : lam * (lam * x - 1) * z = u * (lam * x - 1) := by dsimp only [u]; ring
        rw [this]; nlinarith only [hu_ge2, hlam_x1]
      have h_az : 4 * a * (lam * x - 1) * z ^ 2 ≤ (1 / 9) * (lam * x - 1) := by
        have hm := mul_le_mul ha_le hz2 (sq_nonneg z) (by norm_num)
        nlinarith only [hm, hlam_x1]
      have h_l2z2 : lam ^ 2 * z ^ 2 ≤ (1 / 4) * (lam * (lam * x - 1) * z) := by
        have h1 : 4 * lam * z ≤ lam * x - 1 := by nlinarith only [hlam_ge2, hx, hz_34]
        have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hu_pos)
        dsimp only [u] at hm; nlinarith only [hm]
      have h_a2z4 : 4 * a ^ 2 * z ^ 4 ≤ 1 := by
        have ha2 : a ^ 2 ≤ (1 / 18) ^ 2 := by nlinarith only [ha_pos, ha_le]
        have hz4 : z ^ 4 ≤ 1 / 4 := by nlinarith only [hz2, sq_nonneg z]
        nlinarith only [ha2, hz4, sq_nonneg a, sq_nonneg (z ^ 2)]
      have h_extra : 0 ≤ 4 * a * (lam + a * x) * z ^ 3 := by positivity
      have h_lx_ge8 : 8 ≤ lam * x - 1 := by nlinarith only [hlam_ge2, hx]
      dsimp only [Csh, Cch]
      linarith
    have h1 := mul_le_mul_of_nonneg_right hCsh_le_Cch (le_of_lt hch_pos)
    have h2 := mul_le_mul_of_nonneg_left hsh_le_ch (le_of_lt hCsh_pos)
    linarith

/-- **Lemma A (3-Point Convexity in `u^2`):**
For `v ≥ 9`, `x ≥ 9 / 2`, `0 < r`, `r^2 ≤ 1/2`, and ALL `|u| ≤ 1`:
`evenPrime x v (r * u) ≤ evenPrime x v 0 + u^2 * (evenPrime x v r - evenPrime x v 0)`. -/
lemma prime_even_le_quad_chord {v x r u : ℝ} (hv : 9 ≤ v) (hx : 9 / 2 ≤ x)
    (hr : 0 < r) (hr2 : r ^ 2 ≤ 1 / 2) (hu : |u| ≤ 1) :
    evenPrime x v (r * u) ≤
      evenPrime x v 0 + u ^ 2 * (evenPrime x v r - evenPrime x v 0) := by
  suffices hpos : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      evenPrime x v (r * w) ≤ evenPrime x v 0 + w ^ 2 * (evenPrime x v r - evenPrime x v 0) by
    have h1 := hpos |u| (abs_nonneg u) hu
    rw [sq_abs] at h1
    rcases abs_cases u with ⟨habs, _⟩ | ⟨habs, _⟩
    · rwa [habs] at h1
    · rw [habs, mul_neg, evenPrime_neg] at h1; exact h1
  intro w hw0 hw1
  by_cases hwend : w = 0 ∨ w = 1
  · rcases hwend with rfl | rfl <;> simp
  have hw_gt : 0 < w := lt_of_le_of_ne hw0 (fun h => hwend (Or.inl h.symm))
  have hw_lt : w < 1 := lt_of_le_of_ne hw1 (fun h => hwend (Or.inr h))
  have hv_pos : 0 < v := by linarith
  -- Define q(s) = E(0) + s^2 * (E(r) - E(0)) - E(r * s).
  set E' : ℝ → ℝ := fun z =>
    Real.exp (-(z ^ 2) / (2 * v)) *
      ((((2 + x / v) * x - 1) + 2 * (1 / (2 * v)) * z ^ 2) * Real.sinh ((2 + x / v) * z) -
        ((2 + x / v) + 2 * (1 / (2 * v)) * x) * z * Real.cosh ((2 + x / v) * z))
  set q : ℝ → ℝ := fun s => evenPrime x v 0 + s ^ 2 * (evenPrime x v r - evenPrime x v 0) -
    evenPrime x v (r * s)
  set q' : ℝ → ℝ := fun s => 2 * s * (evenPrime x v r - evenPrime x v 0) - r * E' (r * s)
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (q' s) s := by
    intro s
    have hd1 : HasDerivAt (fun s : ℝ => evenPrime x v 0 +
        s ^ 2 * (evenPrime x v r - evenPrime x v 0))
        (2 * s * (evenPrime x v r - evenPrime x v 0)) s := by
      have := ((hasDerivAt_pow 2 s).mul_const (evenPrime x v r - evenPrime x v 0)).const_add
        (evenPrime x v 0)
      simpa using this.congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ => r * s) r s := by
      simpa using (hasDerivAt_id s).const_mul r
    have hd2 : HasDerivAt (fun s : ℝ => evenPrime x v (r * s)) (r * E' (r * s)) s := by
      have hc := (evenPrime_deriv x v (_hv := hv_pos) (r * s)).comp s hlin
      exact (hc.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    exact hd1.sub hd2
  -- Monotonicity of z ↦ E'(z) / z on (0, r] via lemmaA_numer_nonneg!
  have hslope_mono : MonotoneOn (fun z : ℝ => E' z / z) (Ioc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 r) ?_ ?_ ?_
    · refine ContinuousOn.div (Continuous.continuousOn (by dsimp only [E']; fun_prop))
        continuousOn_id (fun z hz => ne_of_gt hz.1)
    · intro z hz
      rw [interior_Ioc] at hz
      exact (evenPrime_deriv_div_hasDerivAt x v (hv := hv_pos)
        (ne_of_gt hz.1)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ioc] at hz
      rw [(evenPrime_deriv_div_hasDerivAt x v (hv := hv_pos) (ne_of_gt hz.1)).deriv]
      have hz2 : z ^ 2 ≤ 1 / 2 := by
        have h1 : z ^ 2 ≤ r ^ 2 := by nlinarith only [hz.1, hz.2]
        linarith
      have hnum := lemmaA_numer_nonneg hv hx hz.1 hz2
      exact div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hnum) (sq_nonneg z)
  by_contra hlt_neg
  have hqw_neg : q w < 0 := by dsimp only [q]; linarith
  have hq0 : q 0 = 0 := by dsimp only [q]; simp
  have hq1 : q 1 = 0 := by dsimp only [q]; simp
  -- MVT on [0, w] gives c1 ∈ (0, w) with q'(c1) < 0
  have ⟨c1, ⟨hc1_lo, hc1_hi⟩, hc1_eq⟩ := exists_hasDerivAt_eq_slope q q' hw_gt
    (fun s _ => (hq_deriv s).continuousAt.continuousWithinAt)
    (fun s _ => hq_deriv s)
  have hq'c1_neg : q' c1 < 0 := by
    rw [hc1_eq, hq0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hqw_neg hw_gt
  -- MVT on [w, 1] gives c2 ∈ (w, 1) with q'(c2) > 0
  have ⟨c2, ⟨hc2_lo, hc2_hi⟩, hc2_eq⟩ := exists_hasDerivAt_eq_slope q q' hw_lt
    (fun s _ => (hq_deriv s).continuousAt.continuousWithinAt)
    (fun s _ => hq_deriv s)
  have hq'c2_pos : 0 < q' c2 := by
    rw [hc2_eq, hq1, zero_sub]
    exact div_pos (by linarith) (by linarith)
  have hc12 : c1 < c2 := lt_trans hc1_hi hc2_lo
  have hrc1_mem : r * c1 ∈ Ioc 0 r := ⟨mul_pos hr hc1_lo, by nlinarith only [hr, hc1_hi, hw_lt]⟩
  have hrc2_mem : r * c2 ∈ Ioc 0 r := ⟨mul_pos hr (by linarith), by nlinarith only [hr, hc2_hi]⟩
  have hle_slope := hslope_mono hrc1_mem hrc2_mem (by nlinarith only [hr, hc12])
  have hgt1 : 2 * (evenPrime x v r - evenPrime x v 0) / r ^ 2 < E' (r * c1) / (r * c1) := by
    rw [div_lt_div_iff₀ (by positivity) (mul_pos hr hc1_lo)]
    dsimp only [q'] at hq'c1_neg; nlinarith only [hq'c1_neg, hr]
  have hlt2 : E' (r * c2) / (r * c2) < 2 * (evenPrime x v r - evenPrime x v 0) / r ^ 2 := by
    rw [div_lt_div_iff₀ (mul_pos hr (by linarith)) (by positivity)]
    dsimp only [q'] at hq'c2_pos; nlinarith only [hq'c2_pos, hr]
  linarith

/-! ## Section 3: Lemma B (3-Point ≤ Gaussian) & Theorem 27 (Single-Prime Domination) -/

/-- Univariate polynomial positivity for Lemma B (`t ≤ 4`, `v ≥ 19/2`, `x ≥ 9/2`). -/
lemma lemmaB_poly_t_le4 {a x r : ℝ} (ha0 : 0 < a) (ha_le : a ≤ 1 / 19)
    (hx : 9 / 2 ≤ x) (hr : 0 < r) (hr2 : r ^ 2 ≤ 1 / 2)
    (ht4 : (2 + 2 * a * x) * r ≤ 4) :
    let lam := 2 + 2 * a * x
    let t := lam * r
    let alpha := a * r ^ 2
    let Rlb := (lam ^ 2 / 2) * (1 - 2 * alpha) - 3 * a - 2 / (x - r ^ 2)
    (lam * x - 1 + 2 * alpha + Rlb * r ^ 2) * lam * (60 + t ^ 2) ≤
      (Rlb * x + (lam + 2 * a * x) / 2) * (120 + 12 * t ^ 2) := by
  dsimp only
  set lam : ℝ := 2 + 2 * a * x
  set t : ℝ := lam * r
  set alpha : ℝ := a * r ^ 2
  set Rlb : ℝ := (lam ^ 2 / 2) * (1 - 2 * alpha) - 3 * a - 2 / (x - r ^ 2)
  have hlam_ge2 : 2 ≤ lam := by dsimp only [lam]; nlinarith only [ha0, hx]
  have hxr_pos : 0 < x - r ^ 2 := by linarith
  have hxr_lb : (8 / 9) * x ≤ x - r ^ 2 := by linarith
  have hxr_inv : 1 / (x - r ^ 2) ≤ 9 / (8 * x) := by
    rw [div_le_div_iff₀ hxr_pos (by linarith)]; linarith
  have hRlb_ub : Rlb ≤ lam ^ 2 / 2 - 2 / x := by
    have h1 : 2 / x ≤ 2 / (x - r ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hxr_pos (by nlinarith only [sq_nonneg r])
    have h2 : 0 ≤ (lam ^ 2 / 2) * (2 * alpha) := by dsimp only [alpha]; positivity
    dsimp only [Rlb]; linarith
  -- Exact algebraic identity factoring out r^2 > 0!
  have hfac : (Rlb * x + (lam + 2 * a * x) / 2) * (120 + 12 * t ^ 2) -
      (lam * x - 1 + 2 * alpha + Rlb * r ^ 2) * lam * (60 + t ^ 2) =
      r ^ 2 * (5 * lam ^ 4 * x + 7 * lam ^ 3 - a * lam ^ 2 * x * (144 + 12 * t ^ 2) -
        a * lam * (120 + 2 * t ^ 2) - lam * (60 + t ^ 2) * Rlb -
        (240 + 24 * lam ^ 2 * x) / (x - r ^ 2)) := by
    dsimp only [Rlb, alpha, t, lam]
    field_simp [ne_of_gt hxr_pos]
    ring
  -- Lower bound the r^2-quotient using Rlb ≤ lam^2/2 - 2/x and 1/(x - r^2) ≤ 9/(8*x)!
  have hq_lb : 5 * lam ^ 4 * x + 7 * lam ^ 3 - (lam - 2) * lam ^ 2 * (72 + 6 * t ^ 2) -
        (1 / 19) * lam * (120 + 2 * t ^ 2) - lam * (60 + t ^ 2) * (lam ^ 2 / 2) -
        27 * lam ^ 2 - 7 ≤
      5 * lam ^ 4 * x + 7 * lam ^ 3 - a * lam ^ 2 * x * (144 + 12 * t ^ 2) -
        a * lam * (120 + 2 * t ^ 2) - lam * (60 + t ^ 2) * Rlb -
        (240 + 24 * lam ^ 2 * x) / (x - r ^ 2) := by
    have hax_eq : a * lam ^ 2 * x * (144 + 12 * t ^ 2) =
        (lam - 2) * lam ^ 2 * (72 + 6 * t ^ 2) := by
      have : 2 * a * x = lam - 2 := by dsimp only [lam]; ring
      nlinarith only [this]
    have h_alam : a * lam * (120 + 2 * t ^ 2) ≤ (1 / 19) * lam * (120 + 2 * t ^ 2) := by
      have hnn : 0 ≤ lam * (120 + 2 * t ^ 2) := by positivity
      nlinarith only [ha_le, hnn]
    have h_R : lam * (60 + t ^ 2) * Rlb ≤ lam * (60 + t ^ 2) * (lam ^ 2 / 2 - 2 / x) :=
      mul_le_mul_of_nonneg_left hRlb_ub (by positivity)
    have h_pole : (240 + 24 * lam ^ 2 * x) / (x - r ^ 2) ≤ 270 / x + 27 * lam ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hxr_inv (by positivity : 0 ≤ 240 + 24 * lam ^ 2 * x)
      have hrew1 : (240 + 24 * lam ^ 2 * x) * (1 / (x - r ^ 2)) =
          (240 + 24 * lam ^ 2 * x) / (x - r ^ 2) := by ring
      have hrew2 : (240 + 24 * lam ^ 2 * x) * (9 / (8 * x)) = 270 / x + 27 * lam ^ 2 := by
        field_simp [ne_of_gt (by linarith : 0 < x)]; ring
      linarith
    have h_xfrac : lam * (60 + t ^ 2) * (2 / x) - 270 / x ≥ -7 := by
      have h1 : 240 / x ≤ lam * (60 + t ^ 2) * (2 / x) := by
        have h120 : 120 ≤ lam * (60 + t ^ 2) := by nlinarith only [hlam_ge2, sq_nonneg t]
        have hm := mul_le_mul_of_nonneg_right h120 (by positivity : 0 ≤ 2 / x)
        linarith [show 120 * (2 / x) = 240 / x by ring]
      have h2 : 30 / x ≤ 7 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h3 : 240 / x - 270 / x = -(30 / x) := by ring
      linarith
    have hR_exp : lam * (60 + t ^ 2) * (lam ^ 2 / 2 - 2 / x) =
        lam * (60 + t ^ 2) * (lam ^ 2 / 2) - lam * (60 + t ^ 2) * (2 / x) := by ring
    linarith
  -- Now prove LHS of hq_lb ≥ 0 via our 3 exact shifted-Taylor polynomials P1, P2, P3!
  have hx_9lam : 9 * (lam - 2) ≤ x := by
    have hax : 2 * a * x = lam - 2 := by dsimp only [lam]; ring
    nlinarith only [hax, ha_le, hx]
  have ht2_lam : t ^ 2 ≤ lam ^ 2 / 2 := by
    dsimp only [t]; rw [mul_pow]; nlinarith only [hr2, sq_nonneg lam]
  have ht2_16 : t ^ 2 ≤ 16 := by
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    nlinarith only [ht0, ht4]
  have hpoly_nn : 0 ≤ 5 * lam ^ 4 * x + 7 * lam ^ 3 - (lam - 2) * lam ^ 2 * (72 + 6 * t ^ 2) -
      (1 / 19) * lam * (120 + 2 * t ^ 2) - lam * (60 + t ^ 2) * (lam ^ 2 / 2) -
      27 * lam ^ 2 - 7 := by
    by_cases h4 : lam ≤ 4
    · -- Replace t^2 ≤ lam^2 / 2 (all t^2 coefficients are nonpositive!)
      have ht_step : 5 * lam ^ 4 * x + 7 * lam ^ 3 -
            (lam - 2) * lam ^ 2 * (72 + 3 * lam ^ 2) -
            (1 / 19) * lam * (120 + lam ^ 2) -
            lam * (60 + lam ^ 2 / 2) * (lam ^ 2 / 2) - 27 * lam ^ 2 - 7 ≤
          5 * lam ^ 4 * x + 7 * lam ^ 3 - (lam - 2) * lam ^ 2 * (72 + 6 * t ^ 2) -
            (1 / 19) * lam * (120 + 2 * t ^ 2) - lam * (60 + t ^ 2) * (lam ^ 2 / 2) -
            27 * lam ^ 2 - 7 := by
        have hc1 : 0 ≤ (lam - 2) * lam ^ 2 := by nlinarith only [hlam_ge2, sq_nonneg lam]
        have hc2 : 0 ≤ (1 / 19 : ℝ) * lam := by linarith
        have hc3 : 0 ≤ lam * (lam ^ 2 / 2) := by positivity
        nlinarith only [ht2_lam, hc1, hc2, hc3]
      by_cases h52 : lam ≤ 5 / 2
      · -- Subcase 1a: 2 ≤ lam ≤ 5/2, use x ≥ 9/2 and P1(2 + s) for s ∈ [0, 1/2]!
        set s : ℝ := lam - 2
        have hs0 : 0 ≤ s := by dsimp only [s]; linarith
        have hs_le : s ≤ 1 / 2 := by dsimp only [s]; linarith
        have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith only [hs0, hs_le]
        have hs3 : 0 ≤ s ^ 3 := by positivity
        have hs4 : s ^ 4 ≤ 1 / 16 := by nlinarith only [hs2, sq_nonneg s]
        have hs5 : s ^ 5 ≤ 1 / 32 := by nlinarith only [hs4, hs_le, hs0]
        have hP1 : 0 ≤ 5 * lam ^ 4 * (9 / 2) + 7 * lam ^ 3 -
            (lam - 2) * lam ^ 2 * (72 + 3 * lam ^ 2) -
            (1 / 19) * lam * (120 + lam ^ 2) -
            lam * (60 + lam ^ 2 / 2) * (lam ^ 2 / 2) - 27 * lam ^ 2 - 7 := by
          have hid : 5 * lam ^ 4 * (9 / 2) + 7 * lam ^ 3 -
              (lam - 2) * lam ^ 2 * (72 + 3 * lam ^ 2) -
              (1 / 19) * lam * (120 + lam ^ 2) -
              lam * (60 + lam ^ 2 / 2) * (lam ^ 2 / 2) - 27 * lam ^ 2 - 7 =
              759 / 19 - (512 / 19) * s - (557 / 19) * s ^ 2 + (56 / 19) * s ^ 3 -
                4 * s ^ 4 - (13 / 4) * s ^ 5 := by dsimp only [s]; ring
          rw [hid]; linarith
        have hx_step : 5 * lam ^ 4 * (9 / 2) ≤ 5 * lam ^ 4 * x :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        linarith
      · -- Subcase 1b: 5/2 ≤ lam ≤ 4, use x ≥ 9*(lam - 2) and P2(5/2 + s) ≥ 0 (all coeffs > 0)!
        set s : ℝ := lam - 5 / 2
        have hs0 : 0 ≤ s := by dsimp only [s]; linarith
        have hP2 : 0 ≤ 5 * lam ^ 4 * (9 * (lam - 2)) + 7 * lam ^ 3 -
            (lam - 2) * lam ^ 2 * (72 + 3 * lam ^ 2) -
            (1 / 19) * lam * (120 + lam ^ 2) -
            lam * (60 + lam ^ 2 / 2) * (lam ^ 2 / 2) - 27 * lam ^ 2 - 7 := by
          have hid : 5 * lam ^ 4 * (9 * (lam - 2)) + 7 * lam ^ 3 -
              (lam - 2) * lam ^ 2 * (72 + 3 * lam ^ 2) -
              (1 / 19) * lam * (120 + lam ^ 2) -
              lam * (60 + lam ^ 2 / 2) * (lam ^ 2 / 2) - 27 * lam ^ 2 - 7 =
              46601 / 2432 + (2068105 / 1216) * s + (844373 / 304) * s ^ 2 +
                (254497 / 152) * s ^ 3 + (3503 / 8) * s ^ 4 + (167 / 4) * s ^ 5 := by
            dsimp only [s]; ring
          rw [hid]; positivity
        have hx_step : 5 * lam ^ 4 * (9 * (lam - 2)) ≤ 5 * lam ^ 4 * x :=
          mul_le_mul_of_nonneg_left hx_9lam (by positivity)
        linarith
    · -- Case 2: 4 ≤ lam, use t^2 ≤ 16, x ≥ 9*(lam - 2), and P3(4 + s) ≥ 0 (all coeffs > 0)!
      have hlam4 : 4 ≤ lam := le_of_not_ge h4
      set s : ℝ := lam - 4
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have ht_step : 5 * lam ^ 4 * (9 * (lam - 2)) + 7 * lam ^ 3 -
            (lam - 2) * lam ^ 2 * 168 - (1 / 19) * lam * 152 - 38 * lam ^ 3 -
            27 * lam ^ 2 - 7 ≤
          5 * lam ^ 4 * x + 7 * lam ^ 3 - (lam - 2) * lam ^ 2 * (72 + 6 * t ^ 2) -
            (1 / 19) * lam * (120 + 2 * t ^ 2) - lam * (60 + t ^ 2) * (lam ^ 2 / 2) -
            27 * lam ^ 2 - 7 := by
        have hc1 : 0 ≤ (lam - 2) * lam ^ 2 := by nlinarith only [hlam4, sq_nonneg lam]
        have hc2 : 0 ≤ (1 / 19 : ℝ) * lam := by linarith
        have hc3 : 0 ≤ lam * (lam ^ 2 / 2) := by positivity
        have hx_step : 5 * lam ^ 4 * (9 * (lam - 2)) ≤ 5 * lam ^ 4 * x :=
          mul_le_mul_of_nonneg_left hx_9lam (by positivity)
        nlinarith only [ht2_16, hc1, hc2, hc3, hx_step]
      have hP3 : 0 ≤ 5 * lam ^ 4 * (9 * (lam - 2)) + 7 * lam ^ 3 -
          (lam - 2) * lam ^ 2 * 168 - (1 / 19) * lam * 152 - 38 * lam ^ 3 -
          27 * lam ^ 2 - 7 := by
        have hid : 5 * lam ^ 4 * (9 * (lam - 2)) + 7 * lam ^ 3 -
            (lam - 2) * lam ^ 2 * 168 - (1 / 19) * lam * 152 - 38 * lam ^ 3 -
            27 * lam ^ 2 - 7 =
            15209 + 27472 * s + 18081 * s ^ 2 + 5561 * s ^ 3 + 810 * s ^ 4 + 45 * s ^ 5 := by
          dsimp only [s]; ring
        rw [hid]; positivity
      linarith
  have htot := mul_nonneg (sq_nonneg r) (le_trans hpoly_nn hq_lb)
  linarith

/-- **Lemma B Derivative Sign (`[CERT B]`):**
For `v ≥ 19/2`, `x ≥ 9/2`, `0 < z`, `z^2 ≤ 1/2`:
`E'(z) ≤ R_rate(z) * z * (x + evenPrime x v z)`. -/
lemma lemmaB_deriv_le {v x z : ℝ} (hv : 19 / 2 ≤ v) (hx : 9 / 2 ≤ x)
    (hz : 0 < z) (hz2 : z ^ 2 ≤ 1 / 2) :
    let a := 1 / (2 * v)
    let lam := 2 + x / v
    let alpha := a * z ^ 2
    let Rrate := lam ^ 2 / (2 * (1 + alpha) ^ 2) - 3 * a / (1 + alpha) - 2 / (x - z ^ 2)
    Real.exp (-(z ^ 2) / (2 * v)) *
        (((lam * x - 1) + 2 * a * z ^ 2) * Real.sinh (lam * z) -
          (lam + 2 * a * x) * z * Real.cosh (lam * z)) ≤
      Rrate * z * (x + evenPrime x v z) := by
  dsimp only
  set a : ℝ := 1 / (2 * v)
  set lam : ℝ := 2 + x / v
  set alpha : ℝ := a * z ^ 2
  set t : ℝ := lam * z
  set Rrate : ℝ := lam ^ 2 / (2 * (1 + alpha) ^ 2) - 3 * a / (1 + alpha) - 2 / (x - z ^ 2)
  set Rlb : ℝ := (lam ^ 2 / 2) * (1 - 2 * alpha) - 3 * a - 2 / (x - z ^ 2)
  have hv_pos : 0 < v := by linarith
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have ha_le : a ≤ 1 / 19 := by dsimp only [a]; rw [div_le_iff₀ (by linarith)]; linarith
  have hlam_eq : lam = 2 + 2 * a * x := by dsimp only [lam, a]; field_simp [ne_of_gt hv_pos]
  have hlam_ge2 : 2 ≤ lam := by rw [hlam_eq]; nlinarith only [ha0, hx]
  have hα0 : 0 < alpha := by dsimp only [alpha]; positivity
  have hα_le : alpha ≤ 1 / 38 := by dsimp only [alpha]; nlinarith only [ha0, ha_le, hz2]
  have ht0 : 0 < t := mul_pos (by linarith) hz
  have hxr_pos : 0 < x - z ^ 2 := by linarith
  have hRlb_le : Rlb ≤ Rrate := by
    have h1 : (lam ^ 2 / 2) * (1 - 2 * alpha) ≤ lam ^ 2 / (2 * (1 + alpha) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have : (1 - 2 * alpha) * (1 + alpha) ^ 2 ≤ 1 := by
        nlinarith only [hα0, sq_nonneg alpha]
      have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
      nlinarith only [this, hlam2]
    have h2 : 3 * a / (1 + alpha) ≤ 3 * a := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [ha0, hα0]
    dsimp only [Rlb, Rrate]; linarith
  have hRlb_pos : 0 < Rlb := by
    have h1 : 2 / (x - z ^ 2) ≤ 1 / 2 := by rw [div_le_iff₀ hxr_pos]; linarith
    have h2 : (lam ^ 2 / 2) * (1 - 2 * alpha) ≥ 2 * (1 - 1 / 19) := by
      have : 4 ≤ lam ^ 2 := by nlinarith only [hlam_ge2]
      nlinarith only [this, hα_le]
    dsimp only [Rlb]; linarith
  have hRrate_pos : 0 < Rrate := by linarith
  -- Multiply by exp(alpha) > 0: since exp(alpha) ≥ 1, x * exp(alpha) ≥ x!
  have hem_pos : 0 < Real.exp (-alpha) := Real.exp_pos _
  have hrew_em : Real.exp (-(z ^ 2) / (2 * v)) = Real.exp (-alpha) := by
    dsimp only [alpha, a]; congr 1; ring
  rw [hrew_em]; unfold evenPrime; rw [hrew_em]
  have hexp_ge1 : x * Real.exp (-alpha) ≤ x := by
    have : Real.exp (-alpha) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith only [this, hx]
  suffices hgoal : ((lam * x - 1) + 2 * alpha) * Real.sinh t - (lam + 2 * a * x) * z * Real.cosh t ≤
      Rrate * z * (x + (x * Real.cosh t - z * Real.sinh t)) by
    have h1 := mul_le_mul_of_nonneg_left hgoal (le_of_lt hem_pos)
    have h2 : Rrate * z * (Real.exp (-alpha) * x) ≤ Rrate * z * x :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : Real.exp (-alpha) * (Rrate * z * (x + (x * Real.cosh t - z * Real.sinh t))) =
        Rrate * z * (Real.exp (-alpha) * x) +
          Rrate * z * (Real.exp (-alpha) * (x * Real.cosh t - z * Real.sinh t)) := by ring
    dsimp only [t, alpha] at h1 h3 ⊢
    linarith
  by_cases ht4 : t ≤ 4
  · -- Case t ≤ 4: use Padé half-angle bound + lemmaB_poly_t_le4!
    have hch1 : (1 + Real.cosh t) / 2 ≤ Real.cosh t := by
      have : 1 ≤ Real.cosh t := Real.one_le_cosh t; linarith
    have hp := pade_sinh_le_one_add_cosh (le_of_lt ht0)
    have hpoly := lemmaB_poly_t_le4 ha0 ha_le hx hz hz2 (by rwa [← hlam_eq])
    dsimp only at hpoly
    rw [← hlam_eq] at hpoly
    -- Notice Rrate ≥ Rlb and x*(120+12*t^2) - z^2*lam*(60+t^2) ≥ 0!
    have hRcoeff_nn : 0 ≤ x * (120 + 12 * t ^ 2) - z ^ 2 * lam * (60 + t ^ 2) := by
      have hzl : z ^ 2 * lam ≤ 4 := by
        have hz1 : z ≤ 1 := by nlinarith only [hz, hz2]
        have : z ^ 2 * lam = z * t := by dsimp only [t]; ring
        rw [this]; nlinarith only [hz1, ht0, ht4]
      have hm := mul_le_mul_of_nonneg_right hzl (by positivity : 0 ≤ 60 + t ^ 2)
      nlinarith only [hx, hm, sq_nonneg t]
    have hpoly_R : (lam * x - 1 + 2 * alpha + Rrate * z ^ 2) * lam * (60 + t ^ 2) ≤
        (Rrate * x + (lam + 2 * a * x) / 2) * (120 + 12 * t ^ 2) := by
      have hdiff : ((Rrate * x + (lam + 2 * a * x) / 2) * (120 + 12 * t ^ 2) -
            (lam * x - 1 + 2 * alpha + Rrate * z ^ 2) * lam * (60 + t ^ 2)) -
          ((Rlb * x + (lam + 2 * a * x) / 2) * (120 + 12 * t ^ 2) -
            (lam * x - 1 + 2 * alpha + Rlb * z ^ 2) * lam * (60 + t ^ 2)) =
          (Rrate - Rlb) * (x * (120 + 12 * t ^ 2) - z ^ 2 * lam * (60 + t ^ 2)) := by ring
      have hnn := mul_nonneg (by linarith : 0 ≤ Rrate - Rlb) hRcoeff_nn
      have hpoly' : (lam * x - 1 + 2 * alpha + Rlb * z ^ 2) * lam * (60 + t ^ 2) ≤
          (Rlb * x + (lam + 2 * a * x) / 2) * (120 + 12 * t ^ 2) := hpoly
      linarith
    have hcoef_pos : 0 < lam * x - 1 + 2 * alpha + Rrate * z ^ 2 := by
      nlinarith only [hlam_ge2, hx, hα0, hRrate_pos, sq_nonneg z]
    have hmul_p := mul_le_mul_of_nonneg_left hp (le_of_lt hcoef_pos)
    have hmul_poly := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly_R (le_of_lt hz))
      (by linarith [Real.cosh_pos t] : 0 ≤ 1 + Real.cosh t)
    have hden_pos : 0 < 120 + 12 * t ^ 2 := by positivity
    have hstep_ch : z * ((Rrate * x + (lam + 2 * a * x) / 2) * (1 + Real.cosh t)) ≤
        Rrate * z * x * (1 + Real.cosh t) + (lam + 2 * a * x) * z * Real.cosh t := by
      have h1 := mul_le_mul_of_nonneg_left hch1 (by positivity : 0 ≤ (lam + 2 * a * x) * z)
      linarith
    have halg1 : z * ((lam * x - 1 + 2 * alpha + Rrate * z ^ 2) * lam * (60 + t ^ 2)) *
          (1 + Real.cosh t) =
        (lam * x - 1 + 2 * alpha + Rrate * z ^ 2) * (t * (60 + t ^ 2) * (1 + Real.cosh t)) := by
      dsimp only [t]; ring
    have halg2 : z * ((Rrate * x + (lam + 2 * a * x) / 2) * (120 + 12 * t ^ 2)) *
          (1 + Real.cosh t) =
        (120 + 12 * t ^ 2) * (z * ((Rrate * x + (lam + 2 * a * x) / 2) * (1 + Real.cosh t))) := by
      ring
    have hmain : (lam * x - 1 + 2 * alpha + Rrate * z ^ 2) * Real.sinh t ≤
        z * ((Rrate * x + (lam + 2 * a * x) / 2) * (1 + Real.cosh t)) := by
      nlinarith only [hmul_p, hmul_poly, halg1, halg2, hden_pos]
    linarith
  · -- Case t ≥ 4: use sinh t ≤ cosh t!
    have ht_ge4 : 4 ≤ t := le_of_not_ge ht4
    have hsh_le : Real.sinh t ≤ Real.cosh t := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    have hch_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hRrate_lb2 : (2 / 5) * lam ^ 2 ≤ Rrate := by
      -- Since t = lam * z ≥ 4 and z ≤ 1/√2: lam ≥ 4*√2, so lam^2 ≥ 32!
      have hlam2_ge32 : 32 ≤ lam ^ 2 := by
        have ht2 : 16 ≤ lam ^ 2 * z ^ 2 := by
          have : t ^ 2 = lam ^ 2 * z ^ 2 := by dsimp only [t]; ring
          nlinarith only [ht_ge4, this]
        nlinarith only [ht2, hz2, sq_nonneg lam]
      have h1 : (lam ^ 2 / 2) * (1 - 2 * alpha) ≥ (lam ^ 2 / 2) * (18 / 19) := by
        nlinarith only [hα_le, sq_nonneg lam]
      have h2 : 3 * a ≤ 3 / 19 := by linarith
      have h3 : 2 / (x - z ^ 2) ≤ 1 / 2 := by rw [div_le_iff₀ hxr_pos]; linarith
      dsimp only [Rlb] at hRlb_le
      nlinarith only [hRlb_le, h1, h2, h3, hlam2_ge32]
    have hcoef_cmp : lam * x - 1 + 2 * alpha + Rrate * z ^ 2 ≤
        z * (Rrate * x + lam + 2 * a * x) := by
      have hxz : (5 / 6) * x ≤ x - z := by
        have hz34 : z ≤ 3 / 4 := by nlinarith only [hz, hz2]
        linarith
      have hmain : (4 / 3) * (lam * x) ≤ Rrate * z * (x - z) := by
        have h1' : (2 / 5) * lam ^ 2 * (z * ((5 / 6) * x)) ≤ Rrate * (z * (x - z)) := by
          have hm1 := mul_le_mul_of_nonneg_left hxz (le_of_lt hz)
          exact mul_le_mul hRrate_lb2 hm1 (by positivity) (by positivity)
        have hrew : (2 / 5 : ℝ) * lam ^ 2 * (z * ((5 / 6) * x)) = (1 / 3) * t * (lam * x) := by
          dsimp only [t]; ring
        rw [hrew] at h1'
        have h43 : (4 / 3 : ℝ) * (lam * x) ≤ (1 / 3) * t * (lam * x) := by
          have : 0 ≤ lam * x := by positivity
          nlinarith only [ht_ge4, this]
        linarith [show Rrate * (z * (x - z)) = Rrate * z * (x - z) by ring]
      have h2a : 2 * alpha ≤ 1 := by linarith
      have hlx_nn : 0 ≤ lam * x := by positivity
      have hpos_extra : 0 ≤ z * (lam + 2 * a * x) := by positivity
      have hsplit : z * (Rrate * x + lam + 2 * a * x) - Rrate * z ^ 2 =
          Rrate * z * (x - z) + z * (lam + 2 * a * x) := by ring
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcoef_cmp (le_of_lt hch_pos)
    have h2 := mul_le_mul_of_nonneg_left hsh_le
      (by nlinarith only [hlam_ge2, hx, hα0, hRrate_pos, sq_nonneg z] :
        0 ≤ lam * x - 1 + 2 * alpha + Rrate * z ^ 2)
    have h3 : 0 ≤ Rrate * z * x := by positivity
    linarith

/-- **Lemma B (3-Point Average ≤ Gaussian Convolution RHS):**
For `v ≥ 19/2`, `x ≥ 9/2`, `0 < r`, `r^2 ≤ 1/2`:
`(evenPrime x v 0 + evenPrime x v r) / 2 ≤`
`  ((1+r^2/(2*v))*√(1+r^2/(2*v)))⁻¹ * (x - r^2) * exp((2+x/v)^2*r^2 / (4*(1+r^2/(2*v))))`. -/
lemma prime_3pt_le_gauss {v x r : ℝ} (hv : 19 / 2 ≤ v) (hx : 9 / 2 ≤ x)
    (hr : 0 < r) (hr2 : r ^ 2 ≤ 1 / 2) :
    (evenPrime x v 0 + evenPrime x v r) / 2 ≤
      ((1 + r ^ 2 / (2 * v)) * Real.sqrt (1 + r ^ 2 / (2 * v)))⁻¹ * (x - r ^ 2) *
        Real.exp ((2 + x / v) ^ 2 * r ^ 2 / (4 * (1 + r ^ 2 / (2 * v)))) := by
  have hv_pos : 0 < v := by linarith
  set a : ℝ := 1 / (2 * v)
  set lam : ℝ := 2 + x / v
  set rhs : ℝ → ℝ := fun z =>
    ((1 + a * z ^ 2) * Real.sqrt (1 + a * z ^ 2))⁻¹ * (x - z ^ 2) *
      Real.exp (lam ^ 2 * z ^ 2 / (4 * (1 + a * z ^ 2)))
  set Q : ℝ → ℝ := fun z => (x + evenPrime x v z) / (2 * rhs z)
  have hrhs_pos : ∀ z ∈ Icc (0 : ℝ) r, 0 < rhs z := by
    intro z hz
    have h1a : 0 < 1 + a * z ^ 2 := by dsimp only [a]; positivity
    have hxz : 0 < x - z ^ 2 := by
      have : z ^ 2 ≤ r ^ 2 := by nlinarith only [hz.1, hz.2]
      linarith
    dsimp only [rhs]; positivity
  have hrhs_deriv : ∀ z ∈ Ioo (0 : ℝ) r,
      HasDerivAt rhs
        ((lam ^ 2 / (2 * (1 + a * z ^ 2) ^ 2) - 3 * a / (1 + a * z ^ 2) - 2 / (x - z ^ 2)) *
          z * rhs z) z := by
    intro z hz
    have h1a : 0 < 1 + a * z ^ 2 := by dsimp only [a]; positivity
    have hxz : 0 < x - z ^ 2 := by
      have : z ^ 2 ≤ r ^ 2 := by nlinarith only [hz.1, hz.2]
      linarith
    have h1a_d : HasDerivAt (fun s : ℝ => 1 + a * s ^ 2) (2 * a * z) z := by
      have := ((hasDerivAt_pow 2 z).const_mul a).const_add 1
      simpa using this.congr_deriv (by ring)
    have hrt_d : HasDerivAt (fun s : ℝ => Real.sqrt (1 + a * s ^ 2))
        (a * z / Real.sqrt (1 + a * z ^ 2)) z := by
      have hc := (Real.hasDerivAt_sqrt (ne_of_gt h1a)).comp z h1a_d
      refine (hc.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      field_simp [ne_of_gt (Real.sqrt_pos.mpr h1a)]
    have h32_d : HasDerivAt (fun s : ℝ => (1 + a * s ^ 2) * Real.sqrt (1 + a * s ^ 2))
        (3 * a * z * Real.sqrt (1 + a * z ^ 2)) z := by
      refine ((h1a_d.mul hrt_d).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
      have hsq : Real.sqrt (1 + a * z ^ 2) ^ 2 = 1 + a * z ^ 2 := Real.sq_sqrt (le_of_lt h1a)
      field_simp [ne_of_gt (Real.sqrt_pos.mpr h1a)]
      rw [hsq]; ring
    have hinv_d : HasDerivAt (fun s : ℝ => ((1 + a * s ^ 2) * Real.sqrt (1 + a * s ^ 2))⁻¹)
        (-(3 * a * z * Real.sqrt (1 + a * z ^ 2)) /
          ((1 + a * z ^ 2) * Real.sqrt (1 + a * z ^ 2)) ^ 2) z :=
      h32_d.inv (by positivity)
    have hlin_d : HasDerivAt (fun s : ℝ => x - s ^ 2) (-(2 * z)) z := by
      have := (hasDerivAt_const z x).sub (hasDerivAt_pow 2 z)
      exact this.congr_deriv (by norm_num)
    have hexp_arg_d : HasDerivAt (fun s : ℝ => lam ^ 2 * s ^ 2 / (4 * (1 + a * s ^ 2)))
        (lam ^ 2 * z / (2 * (1 + a * z ^ 2) ^ 2)) z := by
      have hn_d : HasDerivAt (fun s : ℝ => lam ^ 2 * s ^ 2) (2 * lam ^ 2 * z) z := by
        have := (hasDerivAt_pow 2 z).const_mul (lam ^ 2)
        simpa using this.congr_deriv (by ring)
      have hd_d : HasDerivAt (fun s : ℝ => 4 * (1 + a * s ^ 2)) (8 * a * z) z := by
        simpa using (h1a_d.const_mul 4).congr_deriv (by ring)
      refine ((hn_d.div hd_d (by positivity)).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
      field_simp [ne_of_gt h1a]; ring
    have hexp_d := hexp_arg_d.exp
    have htot := (hinv_d.mul hlin_d).mul hexp_d
    refine (htot.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    dsimp only [rhs]
    simp only [Pi.mul_apply]
    have hrt_ne : Real.sqrt (1 + a * z ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1a)
    have hsq : Real.sqrt (1 + a * z ^ 2) ^ 2 = 1 + a * z ^ 2 := Real.sq_sqrt (le_of_lt h1a)
    have hpow : ((1 + a * z ^ 2) * Real.sqrt (1 + a * z ^ 2)) ^ 2 = (1 + a * z ^ 2) ^ 3 := by
      rw [mul_pow, hsq]; ring
    rw [hpow]
    field_simp [ne_of_gt h1a, hrt_ne, ne_of_gt hxz]
    rw [hsq]; ring
  have hQ_deriv : ∀ z ∈ Ioo (0 : ℝ) r,
      HasDerivAt Q
        ((Real.exp (-(z ^ 2) / (2 * v)) *
            (((lam * x - 1) + 2 * a * z ^ 2) * Real.sinh (lam * z) -
              (lam + 2 * a * x) * z * Real.cosh (lam * z)) -
          (lam ^ 2 / (2 * (1 + a * z ^ 2) ^ 2) - 3 * a / (1 + a * z ^ 2) - 2 / (x - z ^ 2)) *
            z * (x + evenPrime x v z)) / (2 * rhs z)) z := by
    intro z hz
    have hnum_d := (hasDerivAt_const z x).add (evenPrime_deriv x v (_hv := hv_pos) z)
    have hden_d := (hrhs_deriv z hz).const_mul 2
    have hne : 2 * rhs z ≠ 0 := by linarith [hrhs_pos z ⟨le_of_lt hz.1, le_of_lt hz.2⟩]
    refine ((hnum_d.div hden_d hne).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
    have hrhs_ne : rhs z ≠ 0 := ne_of_gt (hrhs_pos z ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
    have ha_eq : 1 / (2 * v) = a := rfl
    have hlam_eq : 2 + x / v = lam := rfl
    simp only [Pi.add_apply]
    rw [ha_eq, hlam_eq]
    field_simp [hrhs_ne]; ring
  have hQ_cont : ContinuousOn Q (Icc 0 r) := by
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have h1a_pos : ∀ z : ℝ, 0 < 1 + a * z ^ 2 := fun z => by nlinarith only [ha_pos, sq_nonneg z]
    have hrhs_cont : Continuous (fun z : ℝ => 2 * rhs z) := by
      dsimp only [rhs]
      refine continuous_const.mul ((Continuous.mul ?_ ?_).mul ?_)
      · exact ((continuous_const.add (continuous_const.mul (continuous_pow 2))).mul
          ((continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt)).inv₀
          (fun z => mul_ne_zero (ne_of_gt (h1a_pos z)) (ne_of_gt (Real.sqrt_pos.mpr (h1a_pos z))))
      · exact continuous_const.sub (continuous_pow 2)
      · exact Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).div
          (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_pow 2))))
          (fun z => mul_ne_zero (by norm_num) (ne_of_gt (h1a_pos z))))
    refine ContinuousOn.div (Continuous.continuousOn (by unfold evenPrime; fun_prop))
      hrhs_cont.continuousOn (fun z hz => ne_of_gt (by linarith [hrhs_pos z hz]))
  have hQ_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hQ_cont
    (fun z hz => by
      rw [interior_Icc] at hz
      exact (hQ_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [interior_Icc] at hz
      rw [(hQ_deriv z hz).deriv]
      have hz2 : z ^ 2 ≤ 1 / 2 := by
        have : z ^ 2 ≤ r ^ 2 := by nlinarith only [hz.1, hz.2]
        linarith
      have hle := lemmaB_deriv_le hv hx hz.1 hz2
      have hden : 0 < 2 * rhs z := by linarith [hrhs_pos z ⟨le_of_lt hz.1, le_of_lt hz.2⟩]
      exact div_nonpos_of_nonpos_of_nonneg (by dsimp only [a, lam] at hle ⊢; linarith)
        (le_of_lt hden))
  have hQr := hQ_anti ⟨le_rfl, le_of_lt hr⟩ ⟨le_of_lt hr, le_rfl⟩ (le_of_lt hr)
  have hQ0 : Q 0 = 1 := by
    dsimp only [Q, rhs]; rw [evenPrime_zero]
    have hx_ne : x ≠ 0 := by linarith
    simp; field_simp [hx_ne]; ring
  rw [hQ0] at hQr
  have hrhs_r_pos : 0 < rhs r := hrhs_pos r ⟨le_of_lt hr, le_rfl⟩
  have hdiv := (div_le_one (by linarith : 0 < 2 * rhs r)).mp hQr
  have hrhs_eq : rhs r =
      ((1 + r ^ 2 / (2 * v)) * Real.sqrt (1 + r ^ 2 / (2 * v)))⁻¹ * (x - r ^ 2) *
        Real.exp ((2 + x / v) ^ 2 * r ^ 2 / (4 * (1 + r ^ 2 / (2 * v)))) := by
    dsimp only [rhs, a, lam]
    have h1 : 1 + 1 / (2 * v) * r ^ 2 = 1 + r ^ 2 / (2 * v) := by ring
    rw [h1]
  rw [evenPrime_zero, ← hrhs_eq]; linarith

/-- **Theorem 27 (Exact Single-Prime Steinhaus Domination on the Gaussian-Derivative Kernel):**
For EVERY prime (or integer) `p ≥ 2`, EVERY `v ≥ 19/2`, EVERY shift `c : ℝ`, and EVERY `x : ℝ`
with `9 / 2 ≤ x + c`:
  `primeConv p (y ↦ exp(-2*y) * (y + c) * exp(-(y+c)^2 / (2*v))) x ≤`
  `  convVar (1 / (2 * p)) (y ↦ exp(-2*y) * (y + c) * exp(-(y+c)^2 / (2*v))) x`. -/
theorem steinhaus_single_prime_gauss_deriv_le {p : ℕ} (hp : 2 ≤ p)
    {v : ℝ} (hv : 19 / 2 ≤ v) (c x : ℝ) (hxc : 9 / 2 ≤ x + c) :
    primeConv p (fun y => Real.exp (-(2 * y)) * (y + c) * Real.exp (-((y + c) ^ 2) / (2 * v))) x ≤
      convVar (1 / (2 * (p : ℝ)))
        (fun y => Real.exp (-(2 * y)) * (y + c) * Real.exp (-((y + c) ^ 2) / (2 * v))) x := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hv_pos : 0 < v := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  set r : ℝ := 1 / Real.sqrt (p : ℝ)
  set vp : ℝ := 1 / (2 * (p : ℝ))
  set X : ℝ := x + c
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_sq : r ^ 2 = 1 / (p : ℝ) := by
    dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hp_pos)]
  have hr2_le : r ^ 2 ≤ 1 / 2 := by rw [hr_sq]; exact one_div_le_one_div_of_le (by norm_num) hp_real
  have hvp_pos : 0 < vp := by dsimp only [vp]; positivity
  have hvp_eq : vp = r ^ 2 / 2 := by rw [hr_sq]; dsimp only [vp]; ring
  -- Step 1: Evaluate the RHS Gaussian convolution in exact closed form!
  have hrhs_eval : convVar vp
      (fun y => Real.exp (-(2 * y)) * (y + c) * Real.exp (-((y + c) ^ 2) / (2 * v))) x =
      Real.exp (-(2 * x)) * Real.exp (-(X ^ 2) / (2 * v)) *
        (((1 + r ^ 2 / (2 * v)) * Real.sqrt (1 + r ^ 2 / (2 * v)))⁻¹ * (X - r ^ 2) *
          Real.exp ((2 + X / v) ^ 2 * r ^ 2 / (4 * (1 + r ^ 2 / (2 * v))))) := by
    have htilt := tilted_convVar_eq hvp_pos
      (fun y => Real.exp (-(2 * y)) * (y + c) * Real.exp (-((y + c) ^ 2) / (2 * v))) (x - 2 * vp)
    have harg : x - 2 * vp + 2 * vp = x := by ring
    rw [harg] at htilt
    have hbody : (fun s : ℝ =>
          (Real.exp (2 * (x - 2 * vp - s)) *
            (Real.exp (-(2 * (x - 2 * vp - s))) * (x - 2 * vp - s + c) *
              Real.exp (-((x - 2 * vp - s + c) ^ 2) / (2 * v)))) * phiVar vp s) =
        fun s : ℝ =>
          ((X - 2 * vp) - s) * Real.exp (-(((X - 2 * vp) - s) ^ 2) / (2 * v)) * phiVar vp s := by
      ext s
      have hcancel : Real.exp (2 * (x - 2 * vp - s)) * Real.exp (-(2 * (x - 2 * vp - s))) = 1 := by
        rw [← Real.exp_add]; simp
      have hX_eq : x - 2 * vp - s + c = (X - 2 * vp) - s := by dsimp only [X]; ring
      rw [hX_eq]
      calc Real.exp (2 * (x - 2 * vp - s)) *
              (Real.exp (-(2 * (x - 2 * vp - s))) * ((X - 2 * vp) - s) *
                Real.exp (-(((X - 2 * vp) - s) ^ 2) / (2 * v))) * phiVar vp s
          = (Real.exp (2 * (x - 2 * vp - s)) * Real.exp (-(2 * (x - 2 * vp - s)))) *
              (((X - 2 * vp) - s) * Real.exp (-(((X - 2 * vp) - s) ^ 2) / (2 * v)) *
                phiVar vp s) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [hbody, gaussian_deriv_convVar hv_pos hvp_pos (X - 2 * vp)] at htilt
    -- Simplify 2 * convVar = ... by dividing by 2 = exp(2*sigma2) and matching exponents!
    have h2eq : (2 : ℝ) = Real.exp (2 * sigma2) := by
      unfold sigma2; rw [show 2 * (Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log two_pos]
    have hsum_pos : 0 < v + vp := by linarith
    have h1a_eq : 1 + r ^ 2 / (2 * v) = (v + vp) / v := by
      rw [hvp_eq]; field_simp [ne_of_gt hv_pos]
    have hpref_eq : (v / (v + vp)) * Real.sqrt (v / (v + vp)) =
        ((1 + r ^ 2 / (2 * v)) * Real.sqrt (1 + r ^ 2 / (2 * v)))⁻¹ := by
      rw [h1a_eq, mul_inv, Real.sqrt_div (le_of_lt hv_pos), Real.sqrt_div (le_of_lt hsum_pos)]
      field_simp [ne_of_gt hv_pos, ne_of_gt hsum_pos,
        ne_of_gt (Real.sqrt_pos.mpr hv_pos), ne_of_gt (Real.sqrt_pos.mpr hsum_pos)]
    have hexp_eq : Real.exp (-(2 * sigma2)) * Real.exp (-(2 * (vp - sigma2))) *
          Real.exp (-(2 * (x - 2 * vp))) * Real.exp (-((X - 2 * vp) ^ 2) / (2 * (v + vp))) =
        Real.exp (-(2 * x)) * Real.exp (-(X ^ 2) / (2 * v)) *
          Real.exp ((2 + X / v) ^ 2 * r ^ 2 / (4 * (1 + r ^ 2 / (2 * v)))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; rw [h1a_eq, hvp_eq]
      field_simp [ne_of_gt hv_pos, ne_of_gt (by linarith [hvp_eq] : 0 < v + r ^ 2 / 2)]
      ring
    have h2vp : 2 * vp = r ^ 2 := by rw [hvp_eq]; ring
    have h2inv : Real.exp (-(2 * sigma2)) * 2 = 1 := by
      unfold sigma2
      rw [show -(2 * (Real.log 2 / 2)) = -Real.log 2 by ring, Real.exp_neg, Real.exp_log two_pos]
      norm_num
    have hdiv2 : convVar vp
        (fun y => Real.exp (-(2 * y)) * (y + c) * Real.exp (-((y + c) ^ 2) / (2 * v))) x =
        Real.exp (-(2 * sigma2)) *
          (2 * convVar vp
            (fun y => Real.exp (-(2 * y)) * (y + c) * Real.exp (-((y + c) ^ 2) / (2 * v))) x) := by
      rw [← mul_assoc, h2inv, one_mul]
    rw [hdiv2, htilt, hpref_eq, h2vp]
    calc Real.exp (-(2 * sigma2)) *
            (Real.exp (-(2 * (vp - sigma2))) * Real.exp (-(2 * (x - r ^ 2))) *
              (((1 + r ^ 2 / (2 * v)) * Real.sqrt (1 + r ^ 2 / (2 * v)))⁻¹ * (X - r ^ 2) *
                Real.exp (-((X - r ^ 2) ^ 2) / (2 * (v + vp)))))
        = (Real.exp (-(2 * sigma2)) * Real.exp (-(2 * (vp - sigma2))) *
            Real.exp (-(2 * (x - 2 * vp))) * Real.exp (-((X - 2 * vp) ^ 2) / (2 * (v + vp)))) *
          (((1 + r ^ 2 / (2 * v)) * Real.sqrt (1 + r ^ 2 / (2 * v)))⁻¹ * (X - r ^ 2)) := by
          rw [h2vp]; ring
      _ = _ := by rw [hexp_eq]; ring
  -- Step 2: Symmetrize the LHS primeConv over θ and θ + π into evenPrime x v (r * cos θ)!
  have hlhs_sym : primeConv p
      (fun y => Real.exp (-(2 * y)) * (y + c) * Real.exp (-((y + c) ^ 2) / (2 * v))) x =
      Real.exp (-(2 * x)) * Real.exp (-(X ^ 2) / (2 * v)) *
        ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), evenPrime X v (r * Real.cos θ)) := by
    set g : ℝ → ℝ := fun θ =>
      Real.exp (-(2 * (x - r * Real.cos θ))) * (X - r * Real.cos θ) *
        Real.exp (-((X - r * Real.cos θ) ^ 2) / (2 * v))
    have hg_eq : ∀ θ : ℝ,
        Real.exp (-(2 * (x - Real.cos θ / Real.sqrt (p : ℝ)))) *
          (x - Real.cos θ / Real.sqrt (p : ℝ) + c) *
          Real.exp (-((x - Real.cos θ / Real.sqrt (p : ℝ) + c) ^ 2) / (2 * v)) = g θ := by
      intro θ; dsimp only [g, r, X]
      have h1 : Real.cos θ / Real.sqrt (p : ℝ) = 1 / Real.sqrt (p : ℝ) * Real.cos θ := by ring
      have h2 : x - 1 / Real.sqrt (p : ℝ) * Real.cos θ + c =
          x + c - 1 / Real.sqrt (p : ℝ) * Real.cos θ := by ring
      rw [h1, h2]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) := by
      have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := 2 * Real.pi)
      rw [zero_add, show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring] at hcomp
      have hper : Function.Periodic g (2 * Real.pi) := by
        intro θ; dsimp only [g]; simp [Real.cos_add_two_pi]
      have hper_eq := hper.intervalIntegral_add_eq Real.pi 0
      rw [zero_add] at hper_eq
      linarith
    have hpair : ∀ θ : ℝ, (g θ + g (θ + Real.pi)) / 2 =
        Real.exp (-(2 * x)) * Real.exp (-(X ^ 2) / (2 * v)) * evenPrime X v (r * Real.cos θ) := by
      intro θ
      dsimp only [g]; rw [Real.cos_add_pi]; unfold evenPrime
      set z := r * Real.cos θ
      have hexp_pos : Real.exp (-(2 * (x - z))) * Real.exp (-((X - z) ^ 2) / (2 * v)) =
          Real.exp (-(2 * x)) * Real.exp (-(X ^ 2) / (2 * v)) * Real.exp (-(z ^ 2) / (2 * v)) *
            Real.exp ((2 + X / v) * z) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; field_simp [ne_of_gt hv_pos]; ring
      have hexp_neg : Real.exp (-(2 * (x - r * -Real.cos θ))) *
            Real.exp (-((X - r * -Real.cos θ) ^ 2) / (2 * v)) =
          Real.exp (-(2 * x)) * Real.exp (-(X ^ 2) / (2 * v)) * Real.exp (-(z ^ 2) / (2 * v)) *
            Real.exp (-((2 + X / v) * z)) := by
        have hz : r * -Real.cos θ = -z := by dsimp only [z]; ring
        rw [hz, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; field_simp [ne_of_gt hv_pos]; ring
      have hz' : r * -Real.cos θ = -z := by dsimp only [z]; ring
      rw [Real.cosh_eq, Real.sinh_eq]
      calc (Real.exp (-(2 * (x - z))) * (X - z) * Real.exp (-((X - z) ^ 2) / (2 * v)) +
              Real.exp (-(2 * (x - r * -Real.cos θ))) * (X - r * -Real.cos θ) *
                Real.exp (-((X - r * -Real.cos θ) ^ 2) / (2 * v))) / 2
          = ((Real.exp (-(2 * (x - z))) * Real.exp (-((X - z) ^ 2) / (2 * v))) * (X - z) +
              (Real.exp (-(2 * (x - r * -Real.cos θ))) *
                Real.exp (-((X - r * -Real.cos θ) ^ 2) / (2 * v))) * (X + z)) / 2 := by
            rw [hz']; ring
        _ = ((Real.exp (-(2 * x)) * Real.exp (-(X ^ 2) / (2 * v)) * Real.exp (-(z ^ 2) / (2 * v)) *
              Real.exp ((2 + X / v) * z)) * (X - z) +
            (Real.exp (-(2 * x)) * Real.exp (-(X ^ 2) / (2 * v)) * Real.exp (-(z ^ 2) / (2 * v)) *
              Real.exp (-((2 + X / v) * z))) * (X + z)) / 2 := by rw [hexp_pos, hexp_neg]
        _ = _ := by ring
    unfold primeConv; simp_rw [hg_eq]
    have hi1 : IntervalIntegrable g volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) _ _
    have hi2 : IntervalIntegrable (fun θ => g (θ + Real.pi)) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) _ _
    have havg : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + g (θ + Real.pi)) / 2 := by
      simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, ← hshift]
      ring
    rw [havg]; simp_rw [hpair]; rw [intervalIntegral.integral_const_mul]; ring
  -- Step 3: Integrate Lemma A over [0, 2π] and apply Lemma B!
  rw [hlhs_sym, hrhs_eval]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcos2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 = Real.pi := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ => θ / 2 + Real.sin (2 * θ) / 4)
      (f' := fun θ : ℝ => (Real.cos θ) ^ 2)
      (a := 0) (b := 2 * Real.pi)
      (fun θ _ => by
        have hd1 : HasDerivAt (fun θ : ℝ => θ / 2) (1 / 2) θ := by
          simpa using (hasDerivAt_id θ).div_const 2
        have hd2 : HasDerivAt (fun θ : ℝ => Real.sin (2 * θ) / 4) (Real.cos (2 * θ) / 2) θ := by
          have hlin : HasDerivAt (fun θ : ℝ => 2 * θ) 2 θ := by
            simpa using (hasDerivAt_id θ).const_mul 2
          have hc := ((Real.hasDerivAt_sin (2 * θ)).comp θ hlin).div_const 4
          simpa using hc.congr_deriv (by ring)
        refine (hd1.add hd2).congr_deriv ?_
        linarith [Real.cos_two_mul θ])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hftc]
    have hs1 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_two_pi]
    rw [hs1]; simp
  have hquad_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (evenPrime X v 0 + (Real.cos θ) ^ 2 * (evenPrime X v r - evenPrime X v 0)) =
      Real.pi * (evenPrime X v 0 + evenPrime X v r) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, hcos2]
    simp only [sub_zero, smul_eq_mul]; ring
  have hle_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), evenPrime X v (r * Real.cos θ) ≤
      Real.pi * (evenPrime X v 0 + evenPrime X v r) := by
    rw [← hquad_int]
    exact intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by unfold evenPrime; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun θ _ => prime_even_le_quad_chord (by linarith) hxc hr_pos hr2_le
        (Real.abs_cos_le_one θ))
  have h3pt_avg : (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), evenPrime X v (r * Real.cos θ) ≤
      (evenPrime X v 0 + evenPrime X v r) / 2 := by
    have hm := mul_le_mul_of_nonneg_left hle_int
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    have hsimp : (2 * Real.pi)⁻¹ * (Real.pi * (evenPrime X v 0 + evenPrime X v r)) =
        (evenPrime X v 0 + evenPrime X v r) / 2 := by field_simp [ne_of_gt hpi]
    linarith
  exact le_trans h3pt_avg (prime_3pt_le_gauss hv hxc hr_pos hr2_le)

/-! ## Section 4: Smooth Gaussian Step (`τ ≥ 16`, `A = 6`, `C = 80000`) & Linear Supersolution -/

/-- Scale function `sP(τ) = τ + 3 * √τ` (`sP(16) = 28`). -/
def sP (τ : ℝ) : ℝ := τ + 3 * Real.sqrt τ

/-- Variance envelope `vP(τ) = sigma2 * sP(τ)` (`vP(16) = 28 * sigma2 > 9.7 > 19/2`). -/
def vP (τ : ℝ) : ℝ := sigma2 * sP τ

/-- Moving Bramson shift `bP(τ) = (3 / 4) * log(sP(τ))`. -/
def bP (τ : ℝ) : ℝ := (3 / 4) * Real.log (sP τ)

/-- Variance clock starting at `τ_0 = 16`: `16 + cumPrimeVar shells n / sigma2`. -/
def tauPrime (shells : ℕ → List ℕ) (n : ℕ) : ℝ := 16 + cumPrimeVar shells n / sigma2

/-- Smooth tilted profile `phiP τ z` with `(C, A, B, y0) = (80000, 6, 3, 1/2)`. -/
def phiP (τ z : ℝ) : ℝ :=
  let s := sP τ
  let x := z + bP τ + 1 / 2
  80000 * (s * Real.sqrt s)⁻¹ * Real.exp (-(6 / Real.sqrt τ)) * x *
    Real.exp (-(x ^ 2) / (2 * vP τ))

/-- Linearly-capped supersolution `Wlin τ Δ κ z` for single-prime iteration across a shell. -/
def Wlin (τ Δ κ z : ℝ) : ℝ :=
  if z + bP τ + 1 / 2 ≤ 1 / 20 then κ
  else min κ (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * phiP τ z)

lemma sP_ge_28 {τ : ℝ} (hτ : 16 ≤ τ) : 28 ≤ sP τ := by
  unfold sP
  have hu : 4 ≤ Real.sqrt τ := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ
  linarith

lemma sP_pos {τ : ℝ} (hτ : 16 ≤ τ) : 0 < sP τ := by linarith [sP_ge_28 hτ]

lemma vP_ge {τ : ℝ} (hτ : 16 ≤ τ) : 97 / 10 < vP τ := by
  unfold vP; have hs := sigma2_gt; have hs28 := sP_ge_28 hτ; nlinarith only [hs, hs28]

lemma vP_pos {τ : ℝ} (hτ : 16 ≤ τ) : 0 < vP τ := by linarith [vP_ge hτ]

lemma Wlin_measurable (τ Δ κ : ℝ) : Measurable (Wlin τ Δ κ) := by
  unfold Wlin phiP
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_le ((measurable_id.add measurable_const).add measurable_const)
      measurable_const
  · exact measurable_const.min (Continuous.measurable (by fun_prop))

lemma Wlin_bounds {τ Δ κ : ℝ} (hτ : 16 ≤ τ) (hκ : 0 ≤ κ) (z : ℝ) :
    0 ≤ Wlin τ Δ κ z ∧ Wlin τ Δ κ z ≤ κ := by
  unfold Wlin
  split_ifs with hx
  · exact ⟨hκ, le_rfl⟩
  · constructor
    · refine le_min hκ ?_
      unfold phiP; have hs := sP_pos hτ
      have hx_pos : 0 < z + bP τ + 1 / 2 := by linarith
      positivity
    · exact min_le_left _ _

lemma exp_10_lt : Real.exp 10 < 22100 := by
  have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h10]
  have hp := pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num : 10 ≠ 0)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 10 < 22100 := by norm_num
  linarith

lemma exp_8_lt : Real.exp 8 < 3000 := by
  have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h8]
  have hp := pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num : 8 ≠ 0)
  have hnum : (27182818286 / 10000000000 : ℝ) ^ 8 < 3000 := by norm_num
  linarith

/-- Cap domination (`[CERT C]`): for `τ ≥ 16`, `|Δ| ≤ 1/4`, `κ ≤ 4`, and `1/20 ≤ x ≤ 9/2`:
`κ ≤ exp(-2*Δ) * exp(-2*z) * phiP τ z`, so `Wlin τ Δ κ z = κ` on the entire cap `x ≤ 9/2`. -/
lemma cap_dom_le {τ Δ κ z : ℝ} (hτ : 16 ≤ τ) (hΔ : |Δ| ≤ 1 / 4) (hκ : κ ≤ 4)
    (hx_lo : 1 / 20 ≤ z + bP τ + 1 / 2) (hx_hi : z + bP τ + 1 / 2 ≤ 9 / 2) :
    κ ≤ Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * phiP τ z := by
  set x : ℝ := z + bP τ + 1 / 2
  have hs_pos : 0 < sP τ := sP_pos hτ
  have hv_gt : 97 / 10 < vP τ := vP_ge hτ
  have hD_hi : Δ ≤ 1 / 4 := (abs_le.mp hΔ).2
  have hu4 : 4 ≤ Real.sqrt τ := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ
  -- Exact identity exp(-2*z) * (sP τ * √(sP τ))⁻¹ = exp(-2*(x - 1/2))!
  have hz_cancel : Real.exp (-(2 * z)) * (sP τ * Real.sqrt (sP τ))⁻¹ =
      Real.exp (-(2 * (x - 1 / 2))) := by
    have hb : (sP τ * Real.sqrt (sP τ))⁻¹ = Real.exp (-(2 * bP τ)) := by
      unfold bP
      have h1 : -(2 * ((3 / 4) * Real.log (sP τ))) =
          -(Real.log (sP τ) + (1 / 2) * Real.log (sP τ)) := by ring
      rw [h1, Real.exp_neg, Real.exp_add, Real.exp_log hs_pos]
      congr 1; congr 1
      have hsq : (Real.exp ((1 / 2) * Real.log (sP τ))) ^ 2 = sP τ := by
        rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hs_pos
      exact (by rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq] :
        Real.exp ((1 / 2) * Real.log (sP τ)) = Real.sqrt (sP τ)).symm
    rw [hb, ← Real.exp_add]; congr 1; dsimp only [x]; ring
  -- Need 12000 * x ≥ exp(2 * x + x^2 / (194/10) + 1/2) on [1/20, 9/2]!
  have hkey : Real.exp (2 * x + x ^ 2 / (194 / 10) + 1 / 2) ≤ 12000 * x := by
    by_cases h1 : x ≤ 1
    · have hexp : 2 * x + x ^ 2 / (194 / 10) + 1 / 2 ≤ 3 := by nlinarith only [hx_lo, h1]
      have h3 : Real.exp 3 < 25 := by
        have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have := pow_lt_pow_left₀ exp_1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num : 3 ≠ 0)
        have hnum : (27182818286 / 10000000000 : ℝ) ^ 3 < 25 := by norm_num
        linarith
      linarith [Real.exp_le_exp.mpr hexp]
    · by_cases h2 : x ≤ 2
      · have hexp : 2 * x + x ^ 2 / (194 / 10) + 1 / 2 ≤ 5 := by nlinarith only [h1, h2]
        linarith [Real.exp_le_exp.mpr hexp, exp_5_lt]
      · by_cases h35 : x ≤ 7 / 2
        · have hexp : 2 * x + x ^ 2 / (194 / 10) + 1 / 2 ≤ 8 + 1 / 2 := by nlinarith only [h2, h35]
          have h85 : Real.exp (8 + 1 / 2 : ℝ) < 5000 := by
            rw [Real.exp_add]
            have := mul_lt_mul'' exp_8_lt exp_half_lt (le_of_lt (Real.exp_pos 8))
              (le_of_lt (Real.exp_pos _))
            linarith
          linarith [Real.exp_le_exp.mpr hexp]
        · by_cases h4 : x ≤ 4
          · have hexp : 2 * x + x ^ 2 / (194 / 10) + 1 / 2 ≤ 10 := by nlinarith only [h35, h4]
            linarith [Real.exp_le_exp.mpr hexp, exp_10_lt]
          · -- 4 < x ≤ 9/2: exponent ≤ 10 + 1/2 + 1/20, exp ≤ 22100*(5/3)*(20/19) < 38800 < 48000!
            have hexp : 2 * x + x ^ 2 / (194 / 10) + 1 / 2 ≤ 10 + 1 / 2 + 1 / 20 := by
              nlinarith only [h4, hx_hi]
            have h1055 : Real.exp (10 + 1 / 2 + 1 / 20 : ℝ) < 40000 := by
              rw [Real.exp_add, Real.exp_add]
              have h20 : Real.exp (1 / 20 : ℝ) ≤ (1 - 1 / 20 : ℝ)⁻¹ :=
                exp_le_inv_one_sub (by norm_num)
              have h1' := mul_lt_mul'' exp_10_lt exp_half_lt (le_of_lt (Real.exp_pos 10))
                (le_of_lt (Real.exp_pos _))
              have h2' := mul_le_mul (le_of_lt h1') h20 (le_of_lt (Real.exp_pos _)) (by norm_num)
              norm_num at h2'; linarith
            linarith [Real.exp_le_exp.mpr hexp]
  -- Translate hkey back to κ ≤ exp(-2*Δ) * exp(-2*z) * phiP τ z!
  have hD_le : Real.exp (2 * Δ) ≤ 5 / 3 := by
    have : Real.exp (2 * Δ) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith [exp_half_lt]
  have h6_le : 6 / Real.sqrt τ ≤ 3 / 2 := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) < 4) hu4
    linarith
  have hv_le : x ^ 2 / (2 * vP τ) ≤ x ^ 2 / (194 / 10) :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)
  have hexp_tot : Real.exp (2 * (x - 1 / 2) + 6 / Real.sqrt τ + x ^ 2 / (2 * vP τ)) ≤
      Real.exp (2 * x + x ^ 2 / (194 / 10) + 1 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hprod : κ * Real.exp (2 * Δ) *
      Real.exp (2 * (x - 1 / 2) + 6 / Real.sqrt τ + x ^ 2 / (2 * vP τ)) ≤ 80000 * x := by
    have h1 : κ * Real.exp (2 * Δ) ≤ 20 / 3 := by
      have hm := mul_le_mul_of_nonneg_right hκ (le_of_lt (Real.exp_pos (2 * Δ)))
      linarith
    have h2 : Real.exp (2 * (x - 1 / 2) + 6 / Real.sqrt τ + x ^ 2 / (2 * vP τ)) ≤ 12000 * x :=
      le_trans hexp_tot hkey
    have h3 := mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) (by norm_num)
    linarith
  have hneg := mul_le_mul_of_nonneg_right hprod
    (le_of_lt (Real.exp_pos (-(2 * Δ) - 2 * (x - 1 / 2) - 6 / Real.sqrt τ - x ^ 2 / (2 * vP τ))))
  have hcancel_lhs : κ * Real.exp (2 * Δ) *
        Real.exp (2 * (x - 1 / 2) + 6 / Real.sqrt τ + x ^ 2 / (2 * vP τ)) *
        Real.exp (-(2 * Δ) - 2 * (x - 1 / 2) - 6 / Real.sqrt τ - x ^ 2 / (2 * vP τ)) = κ := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    have : 2 * Δ + (2 * (x - 1 / 2) + 6 / Real.sqrt τ + x ^ 2 / (2 * vP τ) +
        (-(2 * Δ) - 2 * (x - 1 / 2) - 6 / Real.sqrt τ - x ^ 2 / (2 * vP τ))) = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have hrew_rhs : 80000 * x *
        Real.exp (-(2 * Δ) - 2 * (x - 1 / 2) - 6 / Real.sqrt τ - x ^ 2 / (2 * vP τ)) =
      Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * phiP τ z := by
    unfold phiP; dsimp only
    change 80000 * x *
        Real.exp (-(2 * Δ) - 2 * (x - 1 / 2) - 6 / Real.sqrt τ - x ^ 2 / (2 * vP τ)) =
      Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) *
        (80000 * (sP τ * Real.sqrt (sP τ))⁻¹ * Real.exp (-(6 / Real.sqrt τ)) * x *
          Real.exp (-(x ^ 2) / (2 * vP τ)))
    have hsp : Real.exp (-(2 * Δ) - 2 * (x - 1 / 2) - 6 / Real.sqrt τ - x ^ 2 / (2 * vP τ)) =
        Real.exp (-(2 * Δ)) * Real.exp (-(2 * (x - 1 / 2))) * Real.exp (-(6 / Real.sqrt τ)) *
          Real.exp (-(x ^ 2) / (2 * vP τ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hsp, ← hz_cancel]; ring
  linarith

/-- Smooth Gaussian step (`[CERT D]`): for ALL `τ ≥ 16`, ALL `0 < r ≤ 3/4`, and ALL `z` with
`0 < z + bP (τ + r) + 1/2`:
`convVar (r * sigma2) (y ↦ exp(-2*y) * phiP τ y) (z + 2*r*sigma2) ≤`
`  exp(-(2*r*sigma2)) * exp(-2*z) * phiP (τ + r) z`. -/
lemma smooth_gauss_step_le {τ r : ℝ} (hτ : 16 ≤ τ) (hr0 : 0 < r) (hr_hi : r ≤ 3 / 4) (z : ℝ)
    (hx : 0 < z + bP (τ + r) + 1 / 2) :
    convVar (r * sigma2) (fun y => Real.exp (-(2 * y)) * phiP τ y) (z + 2 * (r * sigma2)) ≤
      Real.exp (-(2 * (r * sigma2))) * Real.exp (-(2 * z)) * phiP (τ + r) z := by
  set vs : ℝ := r * sigma2
  have hvs_pos : 0 < vs := mul_pos hr0 sigma2_pos
  set u := Real.sqrt τ
  set w := Real.sqrt (τ + r)
  have hu4 : 4 ≤ u := by
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ u := Real.sqrt_le_sqrt hτ
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = τ := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 = τ + r := Real.sq_sqrt (by linarith)
  have hwu_prod : (w - u) * (w + u) = r := by nlinarith only [hu_sq, hw_sq]
  have hwu_pos : 0 < w - u := by nlinarith only [hwu_prod, hu_pos, hw_pos, hr0]
  have hw_le : w ≤ (25 / 24) * u := by
    have hsq : w ^ 2 ≤ ((25 / 24) * u) ^ 2 := by nlinarith only [hu_sq, hw_sq, hr_hi, hu4]
    nlinarith only [hsq, hu_pos, hw_pos]
  set s0 := sP τ
  set s1 := sP (τ + r)
  set sp := s0 + r
  set v0 := vP τ
  set v1 := vP (τ + r)
  set vp := v0 + vs
  set delta := bP (τ + r) - bP τ
  set x1 : ℝ := z + bP (τ + r) + 1 / 2
  have hs0_pos : 0 < s0 := sP_pos hτ
  have hs1_pos : 0 < s1 := sP_pos (by linarith)
  have hsp_pos : 0 < sp := by linarith
  have hv0_pos : 0 < v0 := vP_pos hτ
  have hv1_pos : 0 < v1 := vP_pos (by linarith)
  have hvp_pos : 0 < vp := by linarith
  have hvp_eq : vp = sigma2 * sp := by dsimp only [vp, v0, vP, vs, sp, s0]; ring
  have hs1_sub_sp : s1 - sp = 3 * (w - u) := by dsimp only [s1, sp, s0, sP, u, w]; ring
  have hv1_sub_vp : v1 - vp = 3 * sigma2 * (w - u) := by
    have hv1_eq : v1 = sigma2 * s1 := rfl
    rw [hv1_eq, hvp_eq, ← mul_sub, hs1_sub_sp]; ring
  have hv1_gt_vp : vp < v1 := by
    have : 0 < 3 * sigma2 * (w - u) := mul_pos (mul_pos (by norm_num) sigma2_pos) hwu_pos
    linarith
  -- Step 1: Evaluate LHS exactly via tilted_convVar_eq + gaussian_deriv_convVar!
  have hlhs_eq : convVar vs (fun y => Real.exp (-(2 * y)) * phiP τ y) (z + 2 * vs) =
      Real.exp (-(2 * vs)) * Real.exp (-(2 * z)) *
        (80000 * (sp * Real.sqrt sp)⁻¹ * Real.exp (-(6 / u)) * (x1 - delta) *
          Real.exp (-((x1 - delta) ^ 2) / (2 * vp))) := by
    have htilt := tilted_convVar_eq hvs_pos (fun y => Real.exp (-(2 * y)) * phiP τ y) z
    have hbody : (fun s : ℝ =>
          (Real.exp (2 * (z - s)) * (Real.exp (-(2 * (z - s))) * phiP τ (z - s))) * phiVar vs s) =
        fun s : ℝ => (80000 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(6 / u))) *
          (((x1 - delta) - s) * Real.exp (-(((x1 - delta) - s) ^ 2) / (2 * v0)) * phiVar vs s) := by
      ext s; unfold phiP
      have hcancel : Real.exp (2 * (z - s)) * Real.exp (-(2 * (z - s))) = 1 := by
        rw [← Real.exp_add]; simp
      have harg : z - s + bP τ + 1 / 2 = (x1 - delta) - s := by dsimp only [x1, delta]; ring
      dsimp only; rw [harg]
      calc Real.exp (2 * (z - s)) * (Real.exp (-(2 * (z - s))) *
              (80000 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(6 / u)) * ((x1 - delta) - s) *
                Real.exp (-(((x1 - delta) - s) ^ 2) / (2 * v0)))) * phiVar vs s
          = (Real.exp (2 * (z - s)) * Real.exp (-(2 * (z - s)))) *
              ((80000 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(6 / u))) *
                (((x1 - delta) - s) * Real.exp (-(((x1 - delta) - s) ^ 2) / (2 * v0)) *
                  phiVar vs s)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [hbody, MeasureTheory.integral_const_mul,
        gaussian_deriv_convVar hv0_pos hvs_pos (x1 - delta)] at htilt
    have hcancel_s : (s0 * Real.sqrt s0)⁻¹ * ((v0 / vp) * Real.sqrt (v0 / vp)) =
        (sp * Real.sqrt sp)⁻¹ := by
      have hrat : v0 / vp = s0 / sp := by
        rw [hvp_eq]; dsimp only [v0, vP, s0]; field_simp [ne_of_gt sigma2_pos, ne_of_gt hsp_pos]
      rw [hrat, Real.sqrt_div (le_of_lt hs0_pos)]
      field_simp [ne_of_gt hs0_pos, ne_of_gt (Real.sqrt_pos.mpr hs0_pos),
        ne_of_gt hsp_pos, ne_of_gt (Real.sqrt_pos.mpr hsp_pos)]
    have h2inv : Real.exp (-(2 * sigma2)) * 2 = 1 := by
      unfold sigma2
      rw [show -(2 * (Real.log 2 / 2)) = -Real.log 2 by ring, Real.exp_neg, Real.exp_log two_pos]
      norm_num
    have hdiv2 : convVar vs (fun y => Real.exp (-(2 * y)) * phiP τ y) (z + 2 * vs) =
        Real.exp (-(2 * sigma2)) *
          (2 * convVar vs (fun y => Real.exp (-(2 * y)) * phiP τ y) (z + 2 * vs)) := by
      symm
      calc Real.exp (-(2 * sigma2)) *
              (2 * convVar vs (fun y => Real.exp (-(2 * y)) * phiP τ y) (z + 2 * vs))
          = (Real.exp (-(2 * sigma2)) * 2) *
              convVar vs (fun y => Real.exp (-(2 * y)) * phiP τ y) (z + 2 * vs) := by ring
        _ = _ := by rw [h2inv, one_mul]
    have hexp_s : Real.exp (-(2 * sigma2)) * Real.exp (-(2 * (vs - sigma2))) =
        Real.exp (-(2 * vs)) := by rw [← Real.exp_add]; congr 1; ring
    rw [hdiv2, htilt]
    calc Real.exp (-(2 * sigma2)) *
            (Real.exp (-(2 * (vs - sigma2))) * Real.exp (-(2 * z)) *
              (80000 * (s0 * Real.sqrt s0)⁻¹ * Real.exp (-(6 / u)) *
                ((v0 / vp) * Real.sqrt (v0 / vp) * (x1 - delta) *
                  Real.exp (-((x1 - delta) ^ 2) / (2 * vp)))))
        = (Real.exp (-(2 * sigma2)) * Real.exp (-(2 * (vs - sigma2)))) * Real.exp (-(2 * z)) *
            (80000 * ((s0 * Real.sqrt s0)⁻¹ * ((v0 / vp) * Real.sqrt (v0 / vp))) *
              Real.exp (-(6 / u)) * (x1 - delta) * Real.exp (-((x1 - delta) ^ 2) / (2 * vp))) := by
          ring
      _ = _ := by rw [hexp_s, hcancel_s]
  rw [hlhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold phiP; dsimp only
  change 80000 * (sp * Real.sqrt sp)⁻¹ * Real.exp (-(6 / u)) * (x1 - delta) *
        Real.exp (-((x1 - delta) ^ 2) / (2 * vp)) ≤
      80000 * (s1 * Real.sqrt s1)⁻¹ * Real.exp (-(6 / w)) * x1 *
        Real.exp (-(x1 ^ 2) / (2 * v1))
  -- Step 2: Check delta > 0 (so x1 - delta ≤ x1) and bound exponent via 1-line complete square!
  have hs_diff : s1 - s0 = r + 3 * (w - u) := by dsimp only [s1, s0, sP, u, w]; ring
  have hd_eq : delta = (3 / 4) * Real.log (s1 / s0) := by
    dsimp only [delta, bP]; rw [Real.log_div (ne_of_gt hs1_pos) (ne_of_gt hs0_pos)]; ring
  have hd_pos : 0 < delta := by
    rw [hd_eq]; exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hs0_pos).mpr (by linarith)))
  by_cases hx1d : x1 - delta ≤ 0
  · have h1 : 80000 * (sp * Real.sqrt sp)⁻¹ * Real.exp (-(6 / u)) * (x1 - delta) *
        Real.exp (-((x1 - delta) ^ 2) / (2 * vp)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx1d) (le_of_lt (Real.exp_pos _))
    have h2 : 0 ≤ 80000 * (s1 * Real.sqrt s1)⁻¹ * Real.exp (-(6 / w)) * x1 *
        Real.exp (-(x1 ^ 2) / (2 * v1)) := by positivity
    linarith
  · have hx1d_pos : 0 < x1 - delta := lt_of_not_ge hx1d
    -- Exact 1-line complete square: x1^2/(2*v1) - (x1 - delta)^2/(2*vp) ≤ delta^2 / (2*(v1 - vp))!
    have hsq_cap : x1 ^ 2 / (2 * v1) - (x1 - delta) ^ 2 / (2 * vp) ≤
        delta ^ 2 / (2 * (v1 - vp)) := by
      have hid : delta ^ 2 / (2 * (v1 - vp)) - (x1 ^ 2 / (2 * v1) - (x1 - delta) ^ 2 / (2 * vp)) =
          ((v1 - vp) * x1 - v1 * delta) ^ 2 / (2 * v1 * vp * (v1 - vp)) := by
        field_simp [ne_of_gt hv1_pos, ne_of_gt hvp_pos, ne_of_gt (by linarith : 0 < v1 - vp)]
        ring
      have hnn : 0 ≤ ((v1 - vp) * x1 - v1 * delta) ^ 2 / (2 * v1 * vp * (v1 - vp)) := by
        have : 0 < v1 - vp := by linarith
        positivity
      linarith
    -- Key exponent inequality: (3/2)*log(s1/sp) + delta^2/(2*(v1 - vp)) ≤ 6*(1/u - 1/w)!
    have hexp_margin : (3 / 2) * Real.log (s1 / sp) + delta ^ 2 / (2 * (v1 - vp)) ≤
        6 * (1 / u - 1 / w) := by
      have hterm1 : (3 / 2) * Real.log (s1 / sp) ≤ (9 / 2) * (w - u) / u ^ 2 := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hs1_pos hsp_pos)
        have hsub : s1 / sp - 1 = 3 * (w - u) / sp := by
          rw [← hs1_sub_sp]; field_simp [ne_of_gt hsp_pos]
        have hsp_ge : u ^ 2 ≤ sp := by
          have : sp = τ + 3 * u + r := rfl
          linarith [hu_sq, hu_pos, hr0]
        have h1 : 3 * (w - u) / sp ≤ 3 * (w - u) / u ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsp_ge
        have hrew : (3 / 2 : ℝ) * (3 * (w - u) / u ^ 2) = (9 / 2) * (w - u) / u ^ 2 := by ring
        linarith
      have hd_ub : delta ≤ (49 / 32) * (w - u) / u := by
        rw [hd_eq]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
        have hsub : s1 / s0 - 1 = (w + u + 3) * (w - u) / s0 := by
          have : s1 - s0 = (w + u + 3) * (w - u) := by linarith [hs_diff, hwu_prod]
          rw [← this]; field_simp [ne_of_gt hs0_pos]
        have hs0_eq : s0 = u * (u + 3) := by dsimp only [s0, sP, u]; nlinarith only [hu_sq]
        have hrat : (w + u + 3) / s0 ≤ (49 / 24) / u := by
          rw [hs0_eq, div_le_div_iff₀ (by positivity) hu_pos]
          nlinarith only [hw_le, hu_pos]
        have hm := mul_le_mul_of_nonneg_right hrat (le_of_lt hwu_pos)
        have hrew : (49 / 24) / u * (w - u) = (49 / 24) * (w - u) / u := by ring
        have hrew2 : (w + u + 3) / s0 * (w - u) = (w + u + 3) * (w - u) / s0 := by ring
        have hrew3 : (3 / 4 : ℝ) * ((49 / 24) * (w - u) / u) = (49 / 32) * (w - u) / u := by ring
        linarith
      have hterm2 : delta ^ 2 / (2 * (v1 - vp)) ≤ (6 / 5) * (w - u) / u ^ 2 := by
        have hd2 : delta ^ 2 ≤ ((49 / 32) * (w - u) / u) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hd_pos) hd_ub 2
        have hden_lb : 2 * (w - u) ≤ 2 * (v1 - vp) := by
          rw [hv1_sub_vp]; have hs := sigma2_gt; nlinarith only [hs, hwu_pos]
        have h1 : delta ^ 2 / (2 * (v1 - vp)) ≤
            ((49 / 32) * (w - u) / u) ^ 2 / (2 * (w - u)) := by
          calc delta ^ 2 / (2 * (v1 - vp))
              ≤ ((49 / 32) * (w - u) / u) ^ 2 / (2 * (v1 - vp)) :=
                div_le_div_of_nonneg_right hd2 (by linarith)
            _ ≤ ((49 / 32) * (w - u) / u) ^ 2 / (2 * (w - u)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
        have h2 : ((49 / 32) * (w - u) / u) ^ 2 / (2 * (w - u)) =
            (2401 / 2048) * (w - u) / u ^ 2 := by
          field_simp [ne_of_gt hu_pos, ne_of_gt hwu_pos]; ring
        have hnn : 0 ≤ (w - u) / u ^ 2 := by positivity
        linarith [
          show (2401 / 2048 : ℝ) * (w - u) / u ^ 2 = (2401 / 2048) * ((w - u) / u ^ 2) by ring,
          show (6 / 5 : ℝ) * (w - u) / u ^ 2 = (6 / 5) * ((w - u) / u ^ 2) by ring,
          show (2401 / 2048 : ℝ) * ((w - u) / u ^ 2) ≤ (6 / 5) * ((w - u) / u ^ 2) by
            nlinarith only [hnn]]
      have hrhs_lb : (144 / 25) * (w - u) / u ^ 2 ≤ 6 * (1 / u - 1 / w) := by
        have heq : 6 * (1 / u - 1 / w) = 6 * (w - u) / (u * w) := by
          field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
        rw [heq]
        have hden : u * w ≤ (25 / 24) * u ^ 2 := by nlinarith only [hw_le, hu_pos]
        have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 6 * (w - u))
          (by positivity : 0 < u * w) hden
        have hsimp : 6 * (w - u) / ((25 / 24) * u ^ 2) = (144 / 25) * (w - u) / u ^ 2 := by
          field_simp [ne_of_gt hu_pos]; ring
        linarith
      have hnn : 0 ≤ (w - u) / u ^ 2 := by positivity
      have hnum : (9 / 2 : ℝ) * ((w - u) / u ^ 2) + (6 / 5) * ((w - u) / u ^ 2) ≤
          (144 / 25) * ((w - u) / u ^ 2) := by nlinarith only [hnn]
      linarith [show (9 / 2 : ℝ) * (w - u) / u ^ 2 = (9 / 2) * ((w - u) / u ^ 2) by ring,
        show (6 / 5 : ℝ) * (w - u) / u ^ 2 = (6 / 5) * ((w - u) / u ^ 2) by ring,
        show (144 / 25 : ℝ) * (w - u) / u ^ 2 = (144 / 25) * ((w - u) / u ^ 2) by ring]
    -- Convert (sp*√sp)⁻¹ = (s1*√s1)⁻¹ * exp((3/2)*log(s1/sp)) and conclude!
    have hsp_s1 : (sp * Real.sqrt sp)⁻¹ =
        (s1 * Real.sqrt s1)⁻¹ * Real.exp ((3 / 2) * Real.log (s1 / sp)) := by
      have h1 : Real.exp ((3 / 2) * Real.log (s1 / sp)) =
          (s1 * Real.sqrt s1) / (sp * Real.sqrt sp) := by
        have ha : Real.exp ((3 / 2) * Real.log (s1 / sp)) =
            Real.exp (Real.log (s1 / sp)) * Real.exp ((1 / 2) * Real.log (s1 / sp)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hb : Real.exp (Real.log (s1 / sp)) = s1 / sp := Real.exp_log (div_pos hs1_pos hsp_pos)
        have hc : Real.exp ((1 / 2) * Real.log (s1 / sp)) = Real.sqrt (s1 / sp) := by
          have hsq : (Real.exp ((1 / 2) * Real.log (s1 / sp))) ^ 2 = s1 / sp := by
            rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log (div_pos hs1_pos hsp_pos)
          rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq]
        rw [ha, hb, hc, Real.sqrt_div (le_of_lt hs1_pos)]
        field_simp [ne_of_gt hsp_pos, ne_of_gt (Real.sqrt_pos.mpr hsp_pos)]
      rw [h1]; field_simp [ne_of_gt hs1_pos, ne_of_gt (Real.sqrt_pos.mpr hs1_pos)]
    have hexp_comb : Real.exp ((3 / 2) * Real.log (s1 / sp)) * Real.exp (-(6 / u)) *
          Real.exp (-((x1 - delta) ^ 2) / (2 * vp)) ≤
        Real.exp (-(6 / w)) * Real.exp (-(x1 ^ 2) / (2 * v1)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hrew_uw : -(6 / u) + 6 / w = -(6 * (1 / u - 1 / w)) := by ring
      rw [neg_div, neg_div]; linarith
    have hmul := mul_le_mul hexp_comb (by linarith : x1 - delta ≤ x1) (le_of_lt hx1d_pos)
      (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul
      (by positivity : 0 ≤ 80000 * (s1 * Real.sqrt s1)⁻¹)
    rw [hsp_s1]
    linarith [show 80000 * ((s1 * Real.sqrt s1)⁻¹ * Real.exp ((3 / 2) * Real.log (s1 / sp))) *
          Real.exp (-(6 / u)) * (x1 - delta) * Real.exp (-((x1 - delta) ^ 2) / (2 * vp)) =
        80000 * (s1 * Real.sqrt s1)⁻¹ *
          (Real.exp ((3 / 2) * Real.log (s1 / sp)) * Real.exp (-(6 / u)) *
            Real.exp (-((x1 - delta) ^ 2) / (2 * vp)) * (x1 - delta)) by ring,
      show 80000 * (s1 * Real.sqrt s1)⁻¹ *
          (Real.exp (-(6 / w)) * Real.exp (-(x1 ^ 2) / (2 * v1)) * x1) =
        80000 * (s1 * Real.sqrt s1)⁻¹ * Real.exp (-(6 / w)) * x1 *
          Real.exp (-(x1 ^ 2) / (2 * v1)) by ring]

/-- **Single-Prime Supersolution Step on `Wlin`:**
For EVERY `p ≥ 2`, `τ ≥ 16`, `|Δ| ≤ 1/4`, `0 < κ` with `exp(1/p) * κ ≤ 4`, and ALL `z : ℝ`:
`primeConv p (Wlin τ Δ κ) (z+1/p) ≤ exp(-1/p) * Wlin (τ+1/(2*p*sigma2)) Δ (exp(1/p)*κ) z`. -/
lemma single_prime_Wlin_step_le {p : ℕ} (hp : 2 ≤ p) {τ Δ κ : ℝ} (hτ : 16 ≤ τ)
    (hΔ : |Δ| ≤ 1 / 4) (hκ0 : 0 < κ) (hκ_hi : Real.exp (1 / (p : ℝ)) * κ ≤ 4) (z : ℝ) :
    primeConv p (Wlin τ Δ κ) (z + 1 / (p : ℝ)) ≤
      Real.exp (-(1 / (p : ℝ))) *
        Wlin (τ + 1 / (2 * (p : ℝ)) / sigma2) Δ (Real.exp (1 / (p : ℝ)) * κ) z := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set vp : ℝ := 1 / (2 * (p : ℝ))
  set r : ℝ := vp / sigma2
  have hvp_pos : 0 < vp := by dsimp only [vp]; positivity
  have hr0 : 0 < r := div_pos hvp_pos sigma2_pos
  have hr_hi : r ≤ 3 / 4 := by
    dsimp only [r, vp]; rw [div_le_iff₀ sigma2_pos]
    have h1 : 1 / (2 * (p : ℝ)) ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hs := sigma2_gt
    nlinarith only [h1, hs]
  have h2vp : 2 * vp = 1 / (p : ℝ) := by dsimp only [vp]; field_simp [ne_of_gt hp_pos]
  have hr_s2 : r * sigma2 = vp := div_mul_cancel₀ vp (ne_of_gt sigma2_pos)
  set τ1 : ℝ := τ + r
  set κ1 : ℝ := Real.exp (1 / (p : ℝ)) * κ
  have hκ1_cancel : Real.exp (-(1 / (p : ℝ))) * κ1 = κ := by
    dsimp only [κ1]; rw [← mul_assoc, ← Real.exp_add]; simp
  have hcap_le : primeConv p (Wlin τ Δ κ) (z + 1 / (p : ℝ)) ≤ κ :=
    (primeConv_bounds (Wlin_measurable τ Δ κ) (le_of_lt hκ0)
      (fun y => (Wlin_bounds hτ (le_of_lt hκ0) y).1)
      (fun y => (Wlin_bounds hτ (le_of_lt hκ0) y).2) p _).2
  set x1 : ℝ := z + bP τ1 + 1 / 2
  by_cases hx_cap : x1 ≤ 9 / 2
  · -- Case 1: x1 ≤ 9/2 => Wlin τ1 Δ κ1 z = κ1 by cap_dom_le!
    have hW1 : Wlin τ1 Δ κ1 z = κ1 := by
      unfold Wlin
      split_ifs with hsmall
      · rfl
      · exact min_eq_left (cap_dom_le (by linarith) hΔ hκ_hi (by linarith) hx_cap)
    change primeConv p (Wlin τ Δ κ) (z + 1 / (p : ℝ)) ≤ Real.exp (-(1 / (p : ℝ))) * Wlin τ1 Δ κ1 z
    rw [hW1, hκ1_cancel]; exact hcap_le
  · -- Case 2: x1 > 9/2 => every θ satisfies x0 > 1/20, so Theorem 27 + smooth_gauss_step_le apply!
    have hx1_gt : 9 / 2 < x1 := lt_of_not_ge hx_cap
    change primeConv p (Wlin τ Δ κ) (z + 1 / (p : ℝ)) ≤ Real.exp (-(1 / (p : ℝ))) * Wlin τ1 Δ κ1 z
    conv_rhs => unfold Wlin
    rw [ite_eq_right_iff.mpr (fun h => by dsimp only [x1] at hx1_gt; linarith),
        mul_min_of_nonneg _ _ (le_of_lt (Real.exp_pos _)), hκ1_cancel]
    refine le_min hcap_le ?_
    -- Compute delta = bP τ1 - bP τ ≤ 1/10!
    set delta : ℝ := bP τ1 - bP τ
    have hwu_le : Real.sqrt τ1 - Real.sqrt τ ≤ r / 8 := by
      have hu4 : 4 ≤ Real.sqrt τ := by
        calc (4 : ℝ) = Real.sqrt 16 := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ
      have hprod : (Real.sqrt τ1 - Real.sqrt τ) * (Real.sqrt τ1 + Real.sqrt τ) = r := by
        have h1 : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt (by linarith)
        have h2 : (Real.sqrt τ1) ^ 2 = τ + r := Real.sq_sqrt (by linarith)
        nlinarith only [h1, h2]
      have hw_ge : 4 ≤ Real.sqrt τ1 := le_trans hu4 (Real.sqrt_le_sqrt (by linarith))
      have hsub_nn : 0 ≤ Real.sqrt τ1 - Real.sqrt τ :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      nlinarith only [hprod, hu4, hw_ge, hsub_nn]
    have hdelta_le : delta ≤ 1 / 10 := by
      have hs0_ge : 28 ≤ sP τ := sP_ge_28 hτ
      have hs0_pos : 0 < sP τ := by linarith
      have hs1_pos : 0 < sP τ1 := sP_pos (by linarith)
      have hdiff : sP τ1 - sP τ ≤ r + 3 * (r / 8) := by
        unfold sP; dsimp only [τ1]; linarith
      have hd_eq : delta = (3 / 4) * Real.log (sP τ1 / sP τ) := by
        dsimp only [delta, bP]; rw [Real.log_div (ne_of_gt hs1_pos) (ne_of_gt hs0_pos)]; ring
      rw [hd_eq]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
      have hsub : sP τ1 / sP τ - 1 = (sP τ1 - sP τ) / sP τ := by field_simp [ne_of_gt hs0_pos]
      have h1 : (sP τ1 - sP τ) / sP τ ≤ (11 / 8 * (3 / 4)) / 28 := by
        calc (sP τ1 - sP τ) / sP τ ≤ (11 / 8 * (3 / 4)) / sP τ :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hs0_pos)
          _ ≤ (11 / 8 * (3 / 4)) / 28 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs0_ge
      linarith
    -- Every angle θ hits x0 > 1/20, so Wlin τ Δ κ (y) ≤ exp(-2*Δ) * exp(-2*y) * phiP τ y!
    have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        Wlin τ Δ κ (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)) ≤
          Real.exp (-(2 * Δ)) *
            Real.exp (-(2 * (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)))) *
            phiP τ (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)) := by
      intro θ _
      have hcos_le : Real.cos θ / Real.sqrt (p : ℝ) ≤ 1 := by
        have hrt : 1 ≤ Real.sqrt (p : ℝ) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
        rw [div_le_one (by linarith)]
        exact le_trans (Real.cos_le_one θ) hrt
      have hx0_gt : 1 / 20 < (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)) + bP τ + 1 / 2 := by
        have : (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)) + bP τ + 1 / 2 =
            x1 - delta + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ) := by
          dsimp only [x1, delta]; ring
        rw [this]; have : 0 < 1 / (p : ℝ) := by positivity
        linarith
      unfold Wlin; rw [ite_eq_right_iff.mpr (fun h => by linarith)]
      exact min_le_right _ _
    have hstep1 : primeConv p (Wlin τ Δ κ) (z + 1 / (p : ℝ)) ≤
        Real.exp (-(2 * Δ)) *
          primeConv p (fun y => Real.exp (-(2 * y)) * phiP τ y) (z + 1 / (p : ℝ)) := by
      rw [← primeConv_const_mul]
      unfold primeConv
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      refine intervalIntegral.integral_mono_on (by positivity)
        (intervalIntegrable_prime (Wlin_measurable τ Δ κ) (le_of_lt hκ0)
          (fun y => (Wlin_bounds hτ (le_of_lt hκ0) y).1)
          (fun y => (Wlin_bounds hτ (le_of_lt hκ0) y).2) p _)
        (Continuous.intervalIntegrable (by unfold phiP; fun_prop) _ _)
        (fun θ hθ => by
          have := hpt θ hθ
          linarith [show Real.exp (-(2 * Δ)) *
              (Real.exp (-(2 * (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)))) *
                phiP τ (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ))) =
            Real.exp (-(2 * Δ)) *
              Real.exp (-(2 * (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)))) *
              phiP τ (z + 1 / (p : ℝ) - Real.cos θ / Real.sqrt (p : ℝ)) by ring])
    -- Apply Theorem 27 (single-prime Steinhaus ≤ Gaussian) at x_eval = z + 1/p, c = bP τ + 1/2!
    have hxc : 9 / 2 ≤ (z + 1 / (p : ℝ)) + (bP τ + 1 / 2) := by
      have hdiff_pos : delta ≤ 1 / (p : ℝ) := by
        have hs0_ge : 28 ≤ sP τ := sP_ge_28 hτ
        have hs0_pos : 0 < sP τ := by linarith
        have hs1_pos : 0 < sP τ1 := sP_pos (by linarith)
        have hdiff : sP τ1 - sP τ ≤ (11 / 8) * r := by unfold sP; dsimp only [τ1]; linarith
        have hd_eq : delta = (3 / 4) * Real.log (sP τ1 / sP τ) := by
          dsimp only [delta, bP]; rw [Real.log_div (ne_of_gt hs1_pos) (ne_of_gt hs0_pos)]; ring
        rw [hd_eq]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
        have hsub : sP τ1 / sP τ - 1 = (sP τ1 - sP τ) / sP τ := by field_simp [ne_of_gt hs0_pos]
        have h1 : (sP τ1 - sP τ) / sP τ ≤ (11 / 8) * r / 28 := by
          calc (sP τ1 - sP τ) / sP τ ≤ ((11 / 8) * r) / sP τ :=
                div_le_div_of_nonneg_right hdiff (le_of_lt hs0_pos)
            _ ≤ ((11 / 8) * r) / 28 :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) hs0_ge
        have h2 : 1 / (p : ℝ) = 2 * r * sigma2 := by rw [← h2vp, ← hr_s2]; ring
        have hs := sigma2_gt
        nlinarith only [hlog, hsub, h1, h2, hs, hr0]
      have : (z + 1 / (p : ℝ)) + (bP τ + 1 / 2) = x1 + (1 / (p : ℝ) - delta) := by
        dsimp only [x1, delta]; ring
      linarith
    have hstep2 : primeConv p (fun y => Real.exp (-(2 * y)) * phiP τ y) (z + 1 / (p : ℝ)) ≤
        convVar vp (fun y => Real.exp (-(2 * y)) * phiP τ y) (z + 1 / (p : ℝ)) := by
      set K : ℝ := 80000 * (sP τ * Real.sqrt (sP τ))⁻¹ * Real.exp (-(6 / Real.sqrt τ))
      have hK_nn : 0 ≤ K := by dsimp only [K]; have := sP_pos hτ; positivity
      have hfn_eq : (fun y : ℝ => Real.exp (-(2 * y)) * phiP τ y) =
          fun y : ℝ => K * (Real.exp (-(2 * y)) * (y + (bP τ + 1 / 2)) *
            Real.exp (-((y + (bP τ + 1 / 2)) ^ 2) / (2 * vP τ))) := by
        ext y; unfold phiP; dsimp only [K]
        have hy : y + bP τ + 1 / 2 = y + (bP τ + 1 / 2) := by ring
        rw [hy]; ring
      rw [hfn_eq, primeConv_const_mul]
      have hconv_mul : convVar vp (fun y => K * (Real.exp (-(2 * y)) * (y + (bP τ + 1 / 2)) *
            Real.exp (-((y + (bP τ + 1 / 2)) ^ 2) / (2 * vP τ)))) (z + 1 / (p : ℝ)) =
          K * convVar vp (fun y => Real.exp (-(2 * y)) * (y + (bP τ + 1 / 2)) *
            Real.exp (-((y + (bP τ + 1 / 2)) ^ 2) / (2 * vP τ))) (z + 1 / (p : ℝ)) := by
        unfold convVar; simp_rw [mul_assoc]; rw [MeasureTheory.integral_const_mul]
      rw [hconv_mul]
      exact mul_le_mul_of_nonneg_left
        (steinhaus_single_prime_gauss_deriv_le hp (by linarith [vP_ge hτ]) (bP τ + 1 / 2)
          (z + 1 / (p : ℝ)) hxc) hK_nn
    have hstep3 := smooth_gauss_step_le hτ hr0 hr_hi z (by dsimp only [x1, τ1] at hx1_gt; linarith)
    rw [hr_s2, h2vp] at hstep3
    have hcomb := le_trans hstep1 (mul_le_mul_of_nonneg_left (le_trans hstep2 hstep3)
      (le_of_lt (Real.exp_pos _)))
    have hrew : Real.exp (-(2 * Δ)) *
          (Real.exp (-(1 / (p : ℝ))) * Real.exp (-(2 * z)) * phiP (τ + r) z) =
        Real.exp (-(1 / (p : ℝ))) * (Real.exp (-(2 * Δ)) * Real.exp (-(2 * z)) * phiP τ1 z) := by
      dsimp only [τ1]; ring
    linarith

/-- **Full Finite Prime-Shell Supersolution Step (by list induction on `ps`):**
For ANY finite list `ps` of primes `p ≥ 2` with `exp(2 * shellVar ps) * κ ≤ 4`:
`shellConv ps (Wlin τ Δ κ) (z + 2 * shellVar ps) ≤`
`  exp(-(2 * shellVar ps)) * Wlin (τ + shellVar ps / sigma2) Δ (exp(2 * shellVar ps) * κ) z`. -/
lemma shell_Wlin_step_le (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) {τ Δ κ : ℝ} (hτ : 16 ≤ τ)
    (hΔ : |Δ| ≤ 1 / 4) (hκ0 : 0 < κ) (hκ_hi : Real.exp (2 * shellVar ps) * κ ≤ 4) (z : ℝ) :
    shellConv ps (Wlin τ Δ κ) (z + 2 * shellVar ps) ≤
      Real.exp (-(2 * shellVar ps)) *
        Wlin (τ + shellVar ps / sigma2) Δ (Real.exp (2 * shellVar ps) * κ) z := by
  induction ps generalizing z with
  | nil => simp [shellConv, shellVar]
  | cons p ps ih =>
    have hp : 2 ≤ p := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, 2 ≤ q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have h2vp : 2 * (1 / (2 * (p : ℝ))) = 1 / (p : ℝ) := by field_simp [ne_of_gt hp_pos]
    have hV_cons : 2 * shellVar (p :: ps) = 1 / (p : ℝ) + 2 * shellVar ps := by
      simp only [shellVar]; rw [mul_add, h2vp]
    have hκ_sub : Real.exp (2 * shellVar ps) * κ ≤ 4 := by
      have h1 : Real.exp (2 * shellVar ps) ≤ Real.exp (2 * shellVar (p :: ps)) :=
        Real.exp_le_exp.mpr (by rw [hV_cons]; linarith [show (0 : ℝ) < 1 / (p : ℝ) by positivity])
      nlinarith only [h1, hκ0, hκ_hi]
    set τ' : ℝ := τ + shellVar ps / sigma2
    set κ' : ℝ := Real.exp (2 * shellVar ps) * κ
    have hτ' : 16 ≤ τ' := by
      dsimp only [τ']; linarith [div_nonneg (shellVar_nonneg ps) (le_of_lt sigma2_pos)]
    have hκ'0 : 0 < κ' := by dsimp only [κ']; positivity
    have hκ'_hi : Real.exp (1 / (p : ℝ)) * κ' ≤ 4 := by
      dsimp only [κ']; rw [← mul_assoc, ← Real.exp_add, ← hV_cons]; exact hκ_hi
    -- Apply IH on ps, then monotone primeConv p, then single_prime_Wlin_step_le!
    have hih_pt : ∀ y : ℝ, shellConv ps (Wlin τ Δ κ) y ≤
        Real.exp (-(2 * shellVar ps)) * Wlin τ' Δ κ' (y - 2 * shellVar ps) := by
      intro y
      have := ih hps' hκ_sub (y - 2 * shellVar ps)
      rwa [sub_add_cancel] at this
    have hbound_rhs : ∀ y : ℝ,
        Real.exp (-(2 * shellVar ps)) * Wlin τ' Δ κ' (y - 2 * shellVar ps) ≤ κ := by
      intro y
      have h1 := (Wlin_bounds (Δ := Δ) hτ' (le_of_lt hκ'0) (y - 2 * shellVar ps)).2
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-(2 * shellVar ps))))
      have hcancel : Real.exp (-(2 * shellVar ps)) * κ' = κ := by
        dsimp only [κ']; rw [← mul_assoc, ← Real.exp_add]; simp
      linarith
    have ⟨hmu, hu0, hu1⟩ := shellConv_props ps (le_of_lt hκ0) (Wlin_measurable τ Δ κ)
      (fun y => (Wlin_bounds (Δ := Δ) hτ (le_of_lt hκ0) y).1)
      (fun y => (Wlin_bounds (Δ := Δ) hτ (le_of_lt hκ0) y).2)
    have hmono := primeConv_mono
      (w := fun y => Real.exp (-(2 * shellVar ps)) * Wlin τ' Δ κ' (y - 2 * shellVar ps))
      (le_of_lt hκ0) hmu hu0 hu1
      (measurable_const.mul ((Wlin_measurable τ' Δ κ').comp (measurable_id.sub measurable_const)))
      (fun y => mul_nonneg (le_of_lt (Real.exp_pos _))
        (Wlin_bounds (Δ := Δ) hτ' (le_of_lt hκ'0) _).1)
      hbound_rhs hih_pt p (z + 2 * shellVar (p :: ps))
    rw [primeConv_const_mul,
        show z + 2 * shellVar (p :: ps) = (z + 1 / (p : ℝ)) + 2 * shellVar ps by
          rw [hV_cons]; ring,
        primeConv_translate] at hmono
    have hstep := single_prime_Wlin_step_le hp hτ' hΔ hκ'0 hκ'_hi z
    have hcomb := le_trans hmono (mul_le_mul_of_nonneg_left hstep (le_of_lt (Real.exp_pos _)))
    have hτ_eq : τ' + 1 / (2 * (p : ℝ)) / sigma2 = τ + shellVar (p :: ps) / sigma2 := by
      dsimp only [τ']; simp only [shellVar]; rw [add_div]; ring
    have hκ_eq : Real.exp (1 / (p : ℝ)) * κ' = Real.exp (2 * shellVar (p :: ps)) * κ := by
      dsimp only [κ']; rw [← mul_assoc, ← Real.exp_add, ← hV_cons]
    have hexp_eq : Real.exp (-(2 * shellVar ps)) * Real.exp (-(1 / (p : ℝ))) =
        Real.exp (-(2 * shellVar (p :: ps))) := by
      rw [← Real.exp_add, hV_cons]; congr 1; ring
    change primeConv p (shellConv ps (Wlin τ Δ κ)) (z + 2 * shellVar (p :: ps)) ≤ _
    rw [show z + 2 * shellVar (p :: ps) = z + 1 / (p : ℝ) + 2 * shellVar ps by rw [hV_cons]; ring]
    rw [hτ_eq, hκ_eq, ← mul_assoc, hexp_eq] at hcomb
    exact hcomb

/-! ## Section 5: Main Theorems 28, Corollary 28b & Theorem 29 -/

lemma exp_7_4_ln2_le_four : Real.exp (2 * ((7 / 4) * sigma2)) ≤ 4 := by
  have h1 : 2 * ((7 / 4) * sigma2) ≤ 2 * Real.log 2 := by
    unfold sigma2; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  have h2 : Real.exp (2 * Real.log 2) = 4 := by
    rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log two_pos]
    norm_num
  linarith [Real.exp_le_exp.mpr h1]

lemma log_28_lt_seven_halves : Real.log 28 < 7 / 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 28)]
  have h3 : (27182818283 / 10000000000 : ℝ) ^ 3 < Real.exp 3 := by
    have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ exp_1_gt (by norm_num) (by norm_num)
  have hf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hsp : Real.exp (7 / 2 : ℝ) = Real.exp 3 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  rw [hsp]
  have h1 := mul_lt_mul_of_pos_right h3 (by norm_num : (0 : ℝ) < 3 / 2)
  have h2 := mul_le_mul_of_nonneg_left hf (le_of_lt (Real.exp_pos 3))
  have hnum : (28 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 3 * (3 / 2) := by norm_num
  linarith

/-- Global induction:
`uPrime shells n (2 * cumPrimeVar shells n + z) ≤ Wlin (tauPrime n) Δ_n 1 z`. -/
lemma uPrime_le_Wlin {shells : ℕ → List ℕ}
    (hge2 : ∀ k, ∀ p ∈ shells k, 2 ≤ p)
    (hhi : ∀ k, shellVar (shells k) ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumPrimeDelta shells k| ≤ 1 / 4)
    (n : ℕ) (z : ℝ) :
    uPrime shells n (2 * cumPrimeVar shells n + z) ≤
      Wlin (tauPrime shells n) (cumPrimeDelta shells n) 1 z := by
  induction n generalizing z with
  | zero =>
    have hV0 : cumPrimeVar shells 0 = 0 := by unfold cumPrimeVar; simp
    have hD0 : cumPrimeDelta shells 0 = 0 := by unfold cumPrimeDelta; rw [hV0]; simp
    have hT0 : tauPrime shells 0 = 16 := by unfold tauPrime; rw [hV0]; simp
    rw [hV0, hD0, hT0]; simp only [mul_zero, zero_add]
    unfold uPrime
    split_ifs with hz
    · -- z < 0 => z + bP 16 + 1/2 < (3/4)*log 28 + 1/2 < 9/2 => Wlin = 1!
      have hs16 : sP 16 = 28 := by
        unfold sP; rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      have hx_hi : z + bP 16 + 1 / 2 ≤ 9 / 2 := by
        unfold bP; rw [hs16]; linarith [log_28_lt_seven_halves]
      unfold Wlin; split_ifs with hsm
      · exact le_rfl
      · exact le_min le_rfl (cap_dom_le le_rfl (by simp) (by norm_num) (by linarith) hx_hi)
    · exact (Wlin_bounds le_rfl (by norm_num) z).1
  | succ n ih =>
    have hτn : 16 ≤ tauPrime shells n := by
      unfold tauPrime
      have hV : 0 ≤ cumPrimeVar shells n :=
        Finset.sum_nonneg (fun k _ => shellVar_nonneg (shells k))
      linarith [div_nonneg hV (le_of_lt sigma2_pos)]
    have hκ_hi : Real.exp (2 * shellVar (shells n)) * 1 ≤ 4 := by
      rw [mul_one]
      exact le_trans (Real.exp_le_exp.mpr (by linarith [hhi n])) exp_7_4_ln2_le_four
    have ⟨hm, h0, h1⟩ := uPrime_props shells n
    have hmit := mitosisShell_le_min_two_conv (shells n) hm h0 h1
      (2 * cumPrimeVar shells (n + 1) + z)
    have hmono : shellConv (shells n) (uPrime shells n) (2 * cumPrimeVar shells (n + 1) + z) ≤
        shellConv (shells n)
          (fun y => Wlin (tauPrime shells n) (cumPrimeDelta shells n) 1
            (y - 2 * cumPrimeVar shells n))
          (2 * cumPrimeVar shells (n + 1) + z) := by
      refine shellConv_mono (shells n) (by norm_num) hm h0 h1
        ((Wlin_measurable _ _ _).comp (measurable_id.sub measurable_const))
        (fun y => (Wlin_bounds hτn (by norm_num) _).1)
        (fun y => (Wlin_bounds hτn (by norm_num) _).2) (fun y => ?_) _
      have hy : y = 2 * cumPrimeVar shells n + (y - 2 * cumPrimeVar shells n) := by ring
      conv_lhs => rw [hy]
      exact ih (y - 2 * cumPrimeVar shells n)
    have harg : 2 * cumPrimeVar shells (n + 1) + z =
        (z + 2 * shellVar (shells n)) + 2 * cumPrimeVar shells n := by
      rw [cumPrimeVar_succ]; ring
    rw [harg, shellConv_translate] at hmono
    have hstep := shell_Wlin_step_le (shells n) (hge2 n) hτn (hdel n) (by norm_num) hκ_hi z
    have hτ_succ : tauPrime shells n + shellVar (shells n) / sigma2 = tauPrime shells (n + 1) := by
      unfold tauPrime; rw [cumPrimeVar_succ, add_div]; ring
    rw [hτ_succ] at hstep
    have hconv_le := le_trans hmono hstep
    -- Multiply by 2 = exp(2 * sigma2) and absorb into min 1 (...) = Wlin (n+1) Δ_{n+1} 1 z!
    have h2exp : 2 * Real.exp (-(2 * shellVar (shells n))) =
        Real.exp (-(2 * (shellVar (shells n) - sigma2))) := by
      have h2 : (2 : ℝ) = Real.exp (2 * sigma2) := by
        unfold sigma2; rw [show 2 * (Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log two_pos]
      calc (2 : ℝ) * Real.exp (-(2 * shellVar (shells n)))
          = Real.exp (2 * sigma2) * Real.exp (-(2 * shellVar (shells n))) := by rw [← h2]
        _ = Real.exp (-(2 * (shellVar (shells n) - sigma2))) := by
              rw [← Real.exp_add]; congr 1; ring
    have hD_comb : Real.exp (-(2 * (shellVar (shells n) - sigma2))) *
          Real.exp (-(2 * cumPrimeDelta shells n)) =
        Real.exp (-(2 * cumPrimeDelta shells (n + 1))) := by
      rw [← Real.exp_add, cumPrimeDelta_succ]; congr 1; ring
    change mitosisShell (shells n) (uPrime shells n) (2 * cumPrimeVar shells (n + 1) + z) ≤ _
    refine le_trans hmit ?_
    unfold Wlin at hconv_le ⊢
    split_ifs at hconv_le ⊢ with hsm
    · exact min_le_left _ _
    · refine le_min (min_le_left _ _) ?_
      have h2le : 2 * shellConv (shells n) (uPrime shells n)
            (2 * cumPrimeVar shells (n + 1) + z) ≤
          2 * (Real.exp (-(2 * shellVar (shells n))) *
            (Real.exp (-(2 * cumPrimeDelta shells n)) * Real.exp (-(2 * z)) *
              phiP (tauPrime shells (n + 1)) z)) := by
        have hminr := le_trans hconv_le
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt (Real.exp_pos _)))
        rw [harg]; linarith
      have hrew : 2 * (Real.exp (-(2 * shellVar (shells n))) *
            (Real.exp (-(2 * cumPrimeDelta shells n)) * Real.exp (-(2 * z)) *
              phiP (tauPrime shells (n + 1)) z)) =
          Real.exp (-(2 * cumPrimeDelta shells (n + 1))) * Real.exp (-(2 * z)) *
            phiP (tauPrime shells (n + 1)) z := by
        calc 2 * (Real.exp (-(2 * shellVar (shells n))) *
                (Real.exp (-(2 * cumPrimeDelta shells n)) * Real.exp (-(2 * z)) *
                  phiP (tauPrime shells (n + 1)) z))
            = (2 * Real.exp (-(2 * shellVar (shells n))) *
                Real.exp (-(2 * cumPrimeDelta shells n))) *
              Real.exp (-(2 * z)) * phiP (tauPrime shells (n + 1)) z := by ring
          _ = _ := by rw [h2exp, hD_comb]
      exact le_trans (min_le_right _ _) (by linarith)

/-- **Theorem 28 (Exact Non-Gaussian Steinhaus Prime-Shell Bramson Upper Tail):**
For ANY sequence of finite prime shells `shells : ℕ → List ℕ` with `∀ k, ∀ p ∈ shells k, 2 ≤ p`,
`shellVar (shells k) ≤ (7/4)*sigma2`, and `|cumPrimeDelta shells k| ≤ 1/4`,
for EVERY `n ≥ 1` and EVERY `y ≥ 0`:
`uPrime shells n ((n/2)*ln 2 + cumPrimeVar shells n - (3/4)*ln n + y) ≤ 80000*(1+y)*exp(-2*y)`. -/
theorem steinhaus_prime_shell_bramson_upper_tail {shells : ℕ → List ℕ}
    (hge2 : ∀ k, ∀ p ∈ shells k, 2 ≤ p)
    (hhi : ∀ k, shellVar (shells k) ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumPrimeDelta shells k| ≤ 1 / 4)
    (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    uPrime shells n
        (((n : ℝ) / 2) * Real.log 2 + cumPrimeVar shells n - (3 / 4) * Real.log (n : ℝ) + y) ≤
      80000 * (1 + y) * Real.exp (-(2 * y)) := by
  set z : ℝ := -cumPrimeDelta shells n - (3 / 4) * Real.log (n : ℝ) + y
  have hx_eq : ((n : ℝ) / 2) * Real.log 2 + cumPrimeVar shells n - (3 / 4) * Real.log (n : ℝ) + y =
      2 * cumPrimeVar shells n + z := by
    dsimp only [z, cumPrimeDelta]; unfold sigma2; ring
  rw [hx_eq]
  refine le_trans (uPrime_le_Wlin hge2 hhi hdel n z) ?_
  set τ : ℝ := tauPrime shells n
  have hDel_lo : -(1 / 4 : ℝ) ≤ cumPrimeDelta shells n := (abs_le.mp (hdel n)).1
  have hDel_hi : cumPrimeDelta shells n ≤ 1 / 4 := (abs_le.mp (hdel n)).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hτ16 : 16 ≤ τ := by
    unfold τ tauPrime
    have hV : 0 ≤ cumPrimeVar shells n :=
      Finset.sum_nonneg (fun k _ => shellVar_nonneg (shells k))
    linarith [div_nonneg hV (le_of_lt sigma2_pos)]
  have hτ_ge_n : (n : ℝ) ≤ τ := by
    unfold τ tauPrime
    have hV : cumPrimeVar shells n = (n : ℝ) * sigma2 + cumPrimeDelta shells n := by
      unfold cumPrimeDelta; ring
    rw [hV, add_div, mul_div_cancel_right₀ _ (ne_of_gt sigma2_pos)]
    have hdiv : -(1 : ℝ) ≤ cumPrimeDelta shells n / sigma2 := by
      rw [le_div_iff₀ sigma2_pos]; linarith [sigma2_gt]
    linarith
  have hs_ge_n : (n : ℝ) ≤ sP τ := by unfold sP; linarith [Real.sqrt_nonneg τ]
  have hd_nn : 0 ≤ bP τ - (3 / 4) * Real.log (n : ℝ) := by
    unfold bP; linarith [Real.log_le_log hn_pos hs_ge_n]
  set yFam : ℝ := y + (bP τ - (3 / 4) * Real.log (n : ℝ))
  have hyFam_ge : y ≤ yFam := by dsimp only [yFam]; linarith
  have hx_rel : z + bP τ + 1 / 2 = yFam + 1 / 2 - cumPrimeDelta shells n := by
    dsimp only [z, yFam]; ring
  by_cases hcap : z + bP τ + 1 / 2 ≤ 9 / 2
  · -- Cap branch: y ≤ 17/4 => exp(2*y) ≤ exp(17/2) < 5000 ≤ 80000*(1+y)!
    have hy_le : y ≤ 17 / 4 := by linarith
    have hW1 : Wlin τ (cumPrimeDelta shells n) 1 z ≤ 1 := (Wlin_bounds hτ16 (by norm_num) z).2
    have h85 : Real.exp (2 * y) < 5000 := by
      have h1 : Real.exp (2 * y) ≤ Real.exp (8 + 1 / 2) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add] at h1
      have h2 := mul_lt_mul'' exp_8_lt exp_half_lt (le_of_lt (Real.exp_pos 8))
        (le_of_lt (Real.exp_pos _))
      linarith
    have hprod : Real.exp (2 * y) ≤ 80000 * (1 + y) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos (-(2 * y))))
    have heq : Real.exp (2 * y) * Real.exp (-(2 * y)) = 1 := by rw [← Real.exp_add]; simp
    linarith
  · -- Tail branch: z + bP τ + 1/2 > 9/2 > 1/20
    unfold Wlin
    rw [ite_eq_right_iff.mpr (fun h => by linarith)]
    refine le_trans (min_le_right _ _) ?_
    unfold phiP
    have hs0_pos : 0 < sP τ := sP_pos hτ16
    have hexp_b : Real.exp (-(2 * z)) * Real.exp (-(2 * cumPrimeDelta shells n)) *
        (sP τ * Real.sqrt (sP τ))⁻¹ = Real.exp (-(2 * yFam)) := by
      have hb : (sP τ * Real.sqrt (sP τ))⁻¹ = Real.exp (-(2 * bP τ)) := by
        unfold bP
        have h1 : -(2 * ((3 / 4) * Real.log (sP τ))) =
            -(Real.log (sP τ) + (1 / 2) * Real.log (sP τ)) := by ring
        rw [h1, Real.exp_neg, Real.exp_add, Real.exp_log hs0_pos]
        congr 1; congr 1
        have hsq : (Real.exp ((1 / 2) * Real.log (sP τ))) ^ 2 = sP τ := by
          rw [← Real.exp_nat_mul]; ring_nf; exact Real.exp_log hs0_pos
        exact (by rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), hsq] :
          Real.exp ((1 / 2) * Real.log (sP τ)) = Real.sqrt (sP τ)).symm
      rw [hb, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [z, yFam]; ring
    have he_amp : Real.exp (-(6 / Real.sqrt τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Real.sqrt_nonneg τ)])
    have he_g : Real.exp (-((z + bP τ + 1 / 2) ^ 2) / (2 * vP τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (le_of_lt (mul_pos two_pos (vP_pos hτ16))))
    have hprod_le : Real.exp (-(6 / Real.sqrt τ)) *
        Real.exp (-((z + bP τ + 1 / 2) ^ 2) / (2 * vP τ)) ≤ 1 := by
      linarith [mul_le_mul he_amp he_g (le_of_lt (Real.exp_pos _)) (by norm_num)]
    have hx_le34 : z + bP τ + 1 / 2 ≤ yFam + 3 / 4 := by linarith
    have hx_nn : 0 ≤ z + bP τ + 1 / 2 := by linarith
    have hstep1 : Real.exp (-(2 * cumPrimeDelta shells n)) * Real.exp (-(2 * z)) *
          (80000 * (sP τ * Real.sqrt (sP τ))⁻¹ * Real.exp (-(6 / Real.sqrt τ)) *
            (z + bP τ + 1 / 2) * Real.exp (-((z + bP τ + 1 / 2) ^ 2) / (2 * vP τ))) ≤
        80000 * ((z + bP τ + 1 / 2) * Real.exp (-(2 * yFam))) := by
      have hrew : Real.exp (-(2 * cumPrimeDelta shells n)) * Real.exp (-(2 * z)) *
            (80000 * (sP τ * Real.sqrt (sP τ))⁻¹ * Real.exp (-(6 / Real.sqrt τ)) *
              (z + bP τ + 1 / 2) * Real.exp (-((z + bP τ + 1 / 2) ^ 2) / (2 * vP τ))) =
          (80000 * ((z + bP τ + 1 / 2) * (Real.exp (-(2 * z)) *
              Real.exp (-(2 * cumPrimeDelta shells n)) * (sP τ * Real.sqrt (sP τ))⁻¹))) *
            (Real.exp (-(6 / Real.sqrt τ)) *
              Real.exp (-((z + bP τ + 1 / 2) ^ 2) / (2 * vP τ))) := by ring
      rw [hrew, hexp_b]
      exact mul_le_of_le_one_right (by have := Real.exp_pos (-(2 * yFam)); positivity) hprod_le
    have hstep2 : (z + bP τ + 1 / 2) * Real.exp (-(2 * yFam)) ≤
        (yFam + 3 / 4) * Real.exp (-(2 * yFam)) :=
      mul_le_mul_of_nonneg_right hx_le34 (le_of_lt (Real.exp_pos _))
    have hstep3 := linear34_exp_antitone hy hyFam_ge
    have hstep4 : (y + 3 / 4) * Real.exp (-(2 * y)) ≤ (1 + y) * Real.exp (-(2 * y)) := by
      have := Real.exp_pos (-(2 * y)); nlinarith
    linarith

/-- **Corollary 28b (Standard Bramson Frame for Exact Non-Gaussian Steinhaus Prime-Shell BRW):**
`uPrime shells n (n * ln 2 - (3 / 4) * ln n + y) ≤ 140000 * (1 + y) * exp(-2 * y)`. -/
theorem steinhaus_prime_shell_bramson_standard_frame {shells : ℕ → List ℕ}
    (hge2 : ∀ k, ∀ p ∈ shells k, 2 ≤ p)
    (hhi : ∀ k, shellVar (shells k) ≤ (7 / 4) * sigma2)
    (hdel : ∀ k, |cumPrimeDelta shells k| ≤ 1 / 4)
    (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    uPrime shells n ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y) ≤
      140000 * (1 + y) * Real.exp (-(2 * y)) := by
  have hDel_lo : -(1 / 4 : ℝ) ≤ cumPrimeDelta shells n := (abs_le.mp (hdel n)).1
  have hDel_hi : cumPrimeDelta shells n ≤ 1 / 4 := (abs_le.mp (hdel n)).2
  by_cases hy_small : y < cumPrimeDelta shells n
  · have hu1 := (uPrime_props shells n).2.2
      ((n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y)
    have he : Real.exp (2 * y) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    have hprod : Real.exp (2 * y) ≤ 140000 * (1 + y) := by linarith [exp_half_lt]
    have hmul := mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos (-(2 * y))))
    have heq : Real.exp (2 * y) * Real.exp (-(2 * y)) = 1 := by rw [← Real.exp_add]; simp
    linarith
  · set y' : ℝ := y - cumPrimeDelta shells n
    have hy' : 0 ≤ y' := by dsimp only [y']; linarith
    have hx_eq : (n : ℝ) * Real.log 2 - (3 / 4) * Real.log (n : ℝ) + y =
        ((n : ℝ) / 2) * Real.log 2 + cumPrimeVar shells n - (3 / 4) * Real.log (n : ℝ) + y' := by
      dsimp only [y', cumPrimeDelta]; unfold sigma2; ring
    rw [hx_eq]
    refine le_trans (steinhaus_prime_shell_bramson_upper_tail hge2 hhi hdel n hn y' hy') ?_
    have hexp_shift : Real.exp (-(2 * y')) =
        Real.exp (2 * cumPrimeDelta shells n) * Real.exp (-(2 * y)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [y']; ring
    rw [hexp_shift]
    by_cases hDpos : 0 ≤ cumPrimeDelta shells n
    · have heD : Real.exp (2 * cumPrimeDelta shells n) ≤ 5 / 3 :=
        le_trans (Real.exp_le_exp.mpr (by linarith)) (le_of_lt exp_half_lt)
      have h1 : 80000 * (1 + y') * Real.exp (2 * cumPrimeDelta shells n) ≤ 140000 * (1 + y) := by
        have hy_le : 1 + y' ≤ 1 + y := by dsimp only [y']; linarith
        have hm := mul_le_mul hy_le heD (le_of_lt (Real.exp_pos _)) (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(2 * y))))
      linarith
    · have hDneg : cumPrimeDelta shells n < 0 := lt_of_not_ge hDpos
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

/-- Actual first two dyadic prime shells of the Riemann Euler product
(`e^0 < p ≤ e^2` and `e^2 < p ≤ e^4`). -/
def realPrimeShell1 : List ℕ := [2, 3, 5, 7]
def realPrimeShell2 : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

/-- **Theorem 29 (Real Dyadic Prime Shells `P_1, P_2` Satisfy Theorem 28's Steinhaus Envelope):**
Certifies that the actual lists `realPrimeShell1` and `realPrimeShell2` have all elements `≥ 2`,
satisfy `shellVar ≤ (7/4)*sigma2`, and satisfy cumulative Mertens deviation `|Δ_k| ≤ 1/4`. -/
theorem real_steinhaus_shells_1_2_verify_envelope :
    (∀ p ∈ realPrimeShell1, 2 ≤ p) ∧
    (∀ p ∈ realPrimeShell2, 2 ≤ p) ∧
    shellVar realPrimeShell1 = 247 / 420 ∧
    shellVar realPrimeShell1 ≤ (7 / 4) * sigma2 ∧
    shellVar realPrimeShell2 ≤ (7 / 4) * sigma2 ∧
    |shellVar realPrimeShell1 - sigma2| ≤ 1 / 4 ∧
    |(shellVar realPrimeShell1 + shellVar realPrimeShell2) - 2 * sigma2| ≤ 1 / 4 := by
  have h1 : shellVar realPrimeShell1 = primeShell1Var := by
    simp only [realPrimeShell1, shellVar, primeShell1Var]; norm_num
  have h2 : shellVar realPrimeShell2 = primeShell2Var := by
    simp only [realPrimeShell2, shellVar, primeShell2Var]; norm_num
  have hreal := real_prime_shells_1_2_verify_envelope
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact hreal.1
  · rw [h1]; exact hreal.2.2.1
  · rw [h2]; exact hreal.2.2.2.2.1
  · rw [h1]; exact hreal.2.2.2.2.2.1
  · rw [h1, h2]; exact hreal.2.2.2.2.2.2

end

end ZetaZeroCertificates.SteinhausPrimeMitosis
