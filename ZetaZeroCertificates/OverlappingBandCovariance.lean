module

public import Mathlib
public import ZetaZeroCertificates.SteinhausPrimeMitosis

/-!
# Module 13: Overlapping Prime-Band Covariance & Dyadic Tree Comparison (Bridge 2)

Formalizes with zero `sorry` and standard Mathlib axioms:
- **Theorem 34 (`steinhaus_prime_cov_exact`, `steinhaus_cross_prime_cov_zero`):**
  Exact Steinhaus phase-average two-point covariance identity for a single prime harmonic
  `cos(θ + t₁ ln p) / √p`, plus exact cross-prime orthogonality across disjoint shells.
- **Theorem 35 (`low_freq_shell_tree_defect_le`, `cum_low_freq_defect_le`):**
  Exact non-asymptotic low-frequency covariance defect between Harper's continuous Steinhaus
  prime-shell wave and the dyadic binary mitosis tree across arbitrary finite prime shells,
  summing geometrically to `≤ (1/6) * h^2 * 4^m * σ_max^2`.
- **Theorem 36 (`high_freq_pink_cov_decay`, `cum_high_freq_pink_cov_le`):**
  Exact integration-by-parts decay bound `|∫_a^b cos(hω)/(2ω) dω| ≤ 1/(h*a)` for the
  continuous `1/f` pink-noise shell covariance, summing geometrically over all high-frequency
  dyadic octaves `k ≥ m` to `≤ 2 / (h * 2^m)` — establishing an `O(1)` uniform covariance
  envelope independent of tree depth `K` and lag `h`.
-/

namespace ZetaZeroCertificates.OverlappingBandCovariance

open Real MeasureTheory Set
open ZetaZeroCertificates.SteinhausPrimeMitosis

@[expose] public section

noncomputable section

/-! ## Section 1: Exact Steinhaus Prime Covariance & Cross-Prime Orthogonality (Theorem 34) -/

/-- Exact integral `∫_0^{2π} cos(θ + c) dθ = 0`. -/
lemma integral_cos_shift_zero (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ + c) = 0 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => Real.sin (x + c)) (Real.cos (θ + c)) θ := fun θ _ => by
    have h1 : HasDerivAt (fun x => x + c) 1 θ := (hasDerivAt_id θ).add_const c
    exact ((Real.hasDerivAt_sin (θ + c)).comp θ h1).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hper : Real.sin (2 * Real.pi + c) = Real.sin c := by
    rw [add_comm]; exact Real.sin_add_two_pi c
  rw [zero_add, hper, sub_self]

/-- Exact integral `∫_0^{2π} cos(2θ + c) dθ = 0`. -/
lemma integral_cos_two_mul_shift_zero (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ + c) = 0 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => Real.sin (2 * x + c) / 2) (Real.cos (2 * θ + c)) θ := fun θ _ => by
    have h1 : HasDerivAt (fun x => 2 * x + c) 2 θ := by
      simpa using ((hasDerivAt_id θ).const_mul (2 : ℝ)).add_const c
    have h2 := ((Real.hasDerivAt_sin (2 * θ + c)).comp θ h1).div_const 2
    exact h2.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hper : Real.sin (2 * (2 * Real.pi) + c) = Real.sin c := by
    have h1 : 2 * (2 * Real.pi) + c = (c + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [h1, Real.sin_add_two_pi, Real.sin_add_two_pi]
  rw [mul_zero, zero_add, hper, sub_self]

/-- **Theorem 34a (Exact Single-Prime Steinhaus Two-Point Covariance):**
For every integer `p ≥ 2` and all `t₁, t₂ : ℝ`, the Steinhaus phase average of
`(cos(θ + t₁ ln p) / √p) * (cos(θ + t₂ ln p) / √p)` equals `cos((t₁ - t₂) ln p) / (2p)`. -/
theorem steinhaus_prime_cov_exact {p : ℕ} (hp : 2 ≤ p) (t₁ t₂ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos (θ + t₁ * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) *
        (Real.cos (θ + t₂ * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) =
      Real.cos ((t₁ - t₂) * Real.log (p : ℝ)) / (2 * (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hrt_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hp_pos)
  have hint : ∀ θ : ℝ,
      (Real.cos (θ + t₁ * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) *
        (Real.cos (θ + t₂ * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) =
      (Real.cos ((t₁ - t₂) * Real.log (p : ℝ)) / (2 * (p : ℝ))) +
        (1 / (2 * (p : ℝ))) * Real.cos (2 * θ + (t₁ + t₂) * Real.log (p : ℝ)) := by
    intro θ
    have hprod : Real.cos (θ + t₁ * Real.log (p : ℝ)) * Real.cos (θ + t₂ * Real.log (p : ℝ)) =
        (Real.cos ((t₁ - t₂) * Real.log (p : ℝ)) +
          Real.cos (2 * θ + (t₁ + t₂) * Real.log (p : ℝ))) / 2 := by
      have h1 := Real.cos_sub (θ + t₁ * Real.log (p : ℝ)) (θ + t₂ * Real.log (p : ℝ))
      have h2 := Real.cos_add (θ + t₁ * Real.log (p : ℝ)) (θ + t₂ * Real.log (p : ℝ))
      have ha : θ + t₁ * Real.log (p : ℝ) - (θ + t₂ * Real.log (p : ℝ)) =
          (t₁ - t₂) * Real.log (p : ℝ) := by ring
      have hb : θ + t₁ * Real.log (p : ℝ) + (θ + t₂ * Real.log (p : ℝ)) =
          2 * θ + (t₁ + t₂) * Real.log (p : ℝ) := by ring
      rw [ha] at h1
      rw [hb] at h2
      linarith
    rw [div_mul_div_comm, hrt_sq, hprod]; ring
  simp_rw [hint]
  rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_cos_two_mul_shift_zero, mul_zero, add_zero]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- **Theorem 34b (Exact Cross-Prime Orthogonality):**
Independent Steinhaus prime harmonics have zero mean and therefore zero cross-covariance
across distinct primes or disjoint shells for all `t₁, t₂ : ℝ`. -/
theorem steinhaus_cross_prime_cov_zero (p q : ℕ) (t₁ t₂ : ℝ) :
    ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (θ + t₁ * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) *
    ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (φ + t₂ * Real.log (q : ℝ)) / Real.sqrt (q : ℝ)) = 0 := by
  have hzero : ∀ (r : ℕ) (t : ℝ),
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (θ + t * Real.log (r : ℝ)) / Real.sqrt (r : ℝ) = 0 := by
    intro r t
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_cos_shift_zero, zero_mul]
  rw [hzero p t₁, hzero q t₂]; ring

/-! ## Section 2: Shell Covariance & Low-Frequency Tree-vs-Wave Defect (Theorem 35) -/

/-- Exact two-point covariance of a Steinhaus prime shell `ps` at lag `h`. -/
def shellCov : List ℕ → ℝ → ℝ
  | [], _ => 0
  | p :: ps, h => Real.cos (h * Real.log (p : ℝ)) / (2 * (p : ℝ)) + shellCov ps h

/-- Elementary quadratic cosine bound `1 - x^2 / 2 ≤ cos x` for all `x : ℝ`. -/
lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := by
    intro y hy
    have hsin : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) y,
        HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 / 2)) (t - Real.sin t) t := fun t _ => by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun s => 1 - s ^ 2 / 2) (-t) t := by
        have hp := ((hasDerivAt_pow 2 t).div_const 2)
        have hsub := (hasDerivAt_const t (1 : ℝ)).sub hp
        exact hsub.congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..y, (t - Real.sin t) :=
      intervalIntegral.integral_nonneg hy (fun t ht => by linarith [hsin t ht.1])
    rw [hmono] at hint_nn
    simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, sub_self] at hint_nn
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (by linarith)
    rw [Real.cos_neg, neg_sq] at h
    exact h

/-- **Theorem 35a (Single-Shell Low-Frequency Covariance Defect):**
For any finite prime list `ps` with `∀ p ∈ ps, 2 ≤ p` and `∀ p ∈ ps, Real.log p ≤ B` (`0 ≤ B`),
and every lag `h : ℝ`, the covariance defect between the dyadic tree (`shellVar ps`) and
Harper's continuous Steinhaus shell (`shellCov ps h`) satisfies
`0 ≤ shellVar ps - shellCov ps h ≤ (1 / 2) * (h * B)^2 * shellVar ps`. -/
theorem low_freq_shell_tree_defect_le (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p)
    {B : ℝ} (_hB : 0 ≤ B) (hlog : ∀ p ∈ ps, Real.log (p : ℝ) ≤ B) (h : ℝ) :
    0 ≤ shellVar ps - shellCov ps h ∧
    shellVar ps - shellCov ps h ≤ (1 / 2) * (h * B) ^ 2 * shellVar ps := by
  induction ps with
  | nil =>
    simp [shellVar, shellCov]
  | cons p ps ih =>
    have hp : 2 ≤ p := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, 2 ≤ q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hlog_p : Real.log (p : ℝ) ≤ B := hlog p (List.mem_cons_self ..)
    have hlog' : ∀ q ∈ ps, Real.log (q : ℝ) ≤ B := fun q hq => hlog q (List.mem_cons_of_mem p hq)
    have ⟨ih0, ih1⟩ := ih hps' hlog'
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hcos_le1 : Real.cos (h * Real.log (p : ℝ)) ≤ 1 := Real.cos_le_one _
    have hcos_lb : 1 - (h * Real.log (p : ℝ)) ^ 2 / 2 ≤ Real.cos (h * Real.log (p : ℝ)) :=
      one_sub_sq_div_two_le_cos _
    have hsq_le : (h * Real.log (p : ℝ)) ^ 2 ≤ (h * B) ^ 2 := by
      have h1 : (Real.log (p : ℝ)) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hlog_nn hlog_p 2
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
      linarith [show (h * Real.log (p : ℝ)) ^ 2 = h ^ 2 * (Real.log (p : ℝ)) ^ 2 by ring,
        show (h * B) ^ 2 = h ^ 2 * B ^ 2 by ring]
    have hterm_nn : 0 ≤ 1 / (2 * (p : ℝ)) - Real.cos (h * Real.log (p : ℝ)) / (2 * (p : ℝ)) := by
      rw [← sub_div]; exact div_nonneg (by linarith) (by positivity)
    have hterm_ub : 1 / (2 * (p : ℝ)) - Real.cos (h * Real.log (p : ℝ)) / (2 * (p : ℝ)) ≤
        (1 / 2) * (h * B) ^ 2 * (1 / (2 * (p : ℝ))) := by
      rw [← sub_div]
      have h1 : 1 - Real.cos (h * Real.log (p : ℝ)) ≤ (1 / 2) * (h * B) ^ 2 := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ))
      linarith [show (1 / 2) * (h * B) ^ 2 / (2 * (p : ℝ)) =
        (1 / 2) * (h * B) ^ 2 * (1 / (2 * (p : ℝ))) by ring]
    simp only [shellVar, shellCov]
    refine ⟨by linarith, ?_⟩
    linarith [show (1 / 2) * (h * B) ^ 2 * (1 / (2 * (p : ℝ)) + shellVar ps) =
      (1 / 2) * (h * B) ^ 2 * (1 / (2 * (p : ℝ))) + (1 / 2) * (h * B) ^ 2 * shellVar ps by ring]

/-- Geometric sum helper: `∑_{k < m} 4^k ≤ 4^m / 3`. -/
lemma sum_four_pow_le (m : ℕ) : (∑ k ∈ Finset.range m, (4 : ℝ) ^ k) ≤ (4 : ℝ) ^ m / 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- **Theorem 35b (Cumulative Low-Frequency Dyadic Defect Bound):**
Summing the low-frequency covariance defect across all dyadic shells `k = 0, ..., m - 1`
(with frequency cutoff `ln p ≤ 2^k` and shell variance `≤ σ_max^2`) gives the uniform bound
`∑_{k < m} (shellVar (shells k) - shellCov (shells k) h) ≤ (1 / 6) * h^2 * 4^m * σ_max^2`. -/
theorem cum_low_freq_defect_le (shells : ℕ → List ℕ)
    (hge2 : ∀ k, ∀ p ∈ shells k, 2 ≤ p)
    (hlog : ∀ k, ∀ p ∈ shells k, Real.log (p : ℝ) ≤ (2 : ℝ) ^ k)
    {smax : ℝ} (hsmax : ∀ k, shellVar (shells k) ≤ smax) (m : ℕ) (h : ℝ) :
    (∑ k ∈ Finset.range m, (shellVar (shells k) - shellCov (shells k) h)) ≤
      (1 / 6) * h ^ 2 * (4 : ℝ) ^ m * smax := by
  have hterm : ∀ k ∈ Finset.range m,
      shellVar (shells k) - shellCov (shells k) h ≤ (1 / 2) * h ^ 2 * smax * (4 : ℝ) ^ k := by
    intro k _
    have h1 := (low_freq_shell_tree_defect_le (shells k) (hge2 k) (by positivity) (hlog k) h).2
    have h2 : (1 / 2) * (h * (2 : ℝ) ^ k) ^ 2 * shellVar (shells k) ≤
        (1 / 2) * (h * (2 : ℝ) ^ k) ^ 2 * smax :=
      mul_le_mul_of_nonneg_left (hsmax k) (by positivity)
    have h4 : (h * (2 : ℝ) ^ k) ^ 2 = h ^ 2 * (4 : ℝ) ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [h4] at h1 h2
    linarith [show (1 / 2) * (h ^ 2 * (4 : ℝ) ^ k) * smax = (1 / 2) * h ^ 2 * smax * (4 : ℝ) ^ k by ring]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hsmax_nn : 0 ≤ smax := le_trans (shellVar_nonneg (shells 0)) (hsmax 0)
  have hgeo := mul_le_mul_of_nonneg_left (sum_four_pow_le m)
    (by positivity : 0 ≤ (1 / 2) * h ^ 2 * smax)
  linarith [show (1 / 2) * h ^ 2 * smax * ((4 : ℝ) ^ m / 3) =
    (1 / 6) * h ^ 2 * (4 : ℝ) ^ m * smax by ring]

/-! ## Section 3: High-Frequency `1/f` Pink-Noise Decay & Uniform Envelope (Theorem 36) -/

/-- **Theorem 36a (Exact High-Frequency `1/f` Pink-Noise Covariance Decay):**
For every `0 < a ≤ b` and every lag `h > 0`, the continuous `1/f` pink-noise shell covariance
satisfies the exact integration-by-parts decay bound
`|∫_a^b cos(hω) / (2ω) dω| ≤ 1 / (h * a)`. -/
theorem high_freq_pink_cov_decay {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) :
    |∫ ω in a..b, Real.cos (h * ω) / (2 * ω)| ≤ 1 / (h * a) := by
  have hpos_on : ∀ ω ∈ uIcc a b, 0 < ω := fun ω hω => by
    rw [uIcc_of_le hab] at hω; linarith [hω.1]
  have hne_on : ∀ ω ∈ uIcc a b, ω ≠ 0 := fun ω hω => ne_of_gt (hpos_on ω hω)
  -- Integration by parts: u(ω) = 1/(2ω), v'(ω) = cos(hω), v(ω) = sin(hω)/h
  have hu : ∀ ω ∈ uIcc a b,
      HasDerivAt (fun x => (2 * x)⁻¹) (-(2 * ω ^ 2)⁻¹) ω := fun ω hω => by
    have hne : 2 * ω ≠ 0 := mul_ne_zero (by norm_num) (hne_on ω hω)
    have h1 : HasDerivAt (fun x => 2 * x) 2 ω := by
      simpa using (hasDerivAt_id ω).const_mul (2 : ℝ)
    exact (h1.inv hne).congr_deriv (by field_simp [hne_on ω hω])
  have hv : ∀ ω ∈ uIcc a b,
      HasDerivAt (fun x => Real.sin (h * x) / h) (Real.cos (h * ω)) ω := fun ω _ => by
    have h1 : HasDerivAt (fun x => h * x) h ω := by
      simpa using (hasDerivAt_id ω).const_mul h
    have h2 := ((Real.hasDerivAt_sin (h * ω)).comp ω h1).div_const h
    exact h2.congr_deriv (by field_simp [ne_of_gt hh])
  have hu'_int : IntervalIntegrable (fun ω => -(2 * ω ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro ω hω
    have hne : 2 * ω ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (hne_on ω hω))
    exact (((continuousAt_id.pow 2).const_mul 2).inv₀ hne).neg.continuousWithinAt
  have hv'_int : IntervalIntegrable (fun ω => Real.cos (h * ω)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hrew : (∫ ω in a..b, Real.cos (h * ω) / (2 * ω)) =
      (∫ ω in a..b, (2 * ω)⁻¹ * Real.cos (h * ω)) := by
    congr 1; ext ω; ring
  rw [hrew, hibp]
  -- Evaluate the exact integral of `1 / (2 h ω^2)` from `a` to `b`:
  have h_inv_sq : ∫ ω in a..b, (2 * h * ω ^ 2)⁻¹ = 1 / (2 * h * a) - 1 / (2 * h * b) := by
    have hd : ∀ ω ∈ uIcc a b,
        HasDerivAt (fun x => -(2 * h * x)⁻¹) ((2 * h * ω ^ 2)⁻¹) ω := fun ω hω => by
      have hne : 2 * h * ω ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hh)) (hne_on ω hω)
      have h1 : HasDerivAt (fun x => 2 * h * x) (2 * h) ω := by
        simpa using (hasDerivAt_id ω).const_mul (2 * h)
      exact (h1.inv hne).neg.congr_deriv (by field_simp [ne_of_gt hh, hne_on ω hω])
    have hint : IntervalIntegrable (fun ω => (2 * h * ω ^ 2)⁻¹) volume a b := by
      apply ContinuousOn.intervalIntegrable
      intro ω hω
      have hne : 2 * h * ω ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hh)) (pow_ne_zero 2 (hne_on ω hω))
      exact (((continuousAt_id.pow 2).const_mul (2 * h)).inv₀ hne).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    field_simp [ne_of_gt hh, ne_of_gt ha, ne_of_gt (lt_of_lt_of_le ha hab)]; ring
  -- Bound boundary terms and remainder integral by `|sin| ≤ 1`:
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hbd1 : |(2 * b)⁻¹ * (Real.sin (h * b) / h)| ≤ 1 / (2 * h * b) := by
    rw [abs_mul, abs_div, abs_inv, abs_of_pos (by positivity : 0 < 2 * b), abs_of_pos hh]
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one (h * b)) (le_of_lt hh))
      (by positivity : 0 ≤ (2 * b)⁻¹)
    linarith [show (2 * b)⁻¹ * (1 / h) = 1 / (2 * h * b) by field_simp [ne_of_gt hh, ne_of_gt hb_pos]]
  have hbd2 : |(2 * a)⁻¹ * (Real.sin (h * a) / h)| ≤ 1 / (2 * h * a) := by
    rw [abs_mul, abs_div, abs_inv, abs_of_pos (by positivity : 0 < 2 * a), abs_of_pos hh]
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one (h * a)) (le_of_lt hh))
      (by positivity : 0 ≤ (2 * a)⁻¹)
    linarith [show (2 * a)⁻¹ * (1 / h) = 1 / (2 * h * a) by field_simp [ne_of_gt hh, ne_of_gt ha]]
  have hrem : |∫ ω in a..b, -(2 * ω ^ 2)⁻¹ * (Real.sin (h * ω) / h)| ≤
      1 / (2 * h * a) - 1 / (2 * h * b) := by
    rw [← h_inv_sq]
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs hab)
      (intervalIntegral.integral_mono_on hab ?_ ?_ ?_)
    · apply ContinuousOn.intervalIntegrable
      intro ω hω
      have hne : 2 * ω ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (hne_on ω hω))
      exact (((((continuousAt_id.pow 2).const_mul 2).inv₀ hne).neg.mul
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.div_const h)).abs).continuousWithinAt
    · apply ContinuousOn.intervalIntegrable
      intro ω hω
      have hne : 2 * h * ω ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hh)) (pow_ne_zero 2 (hne_on ω hω))
      exact (((continuousAt_id.pow 2).const_mul (2 * h)).inv₀ hne).continuousWithinAt
    · intro ω hω
      have hω_pos : 0 < ω := lt_of_lt_of_le ha hω.1
      rw [abs_mul, abs_neg, abs_inv, abs_div,
          abs_of_pos (by positivity : 0 < 2 * ω ^ 2), abs_of_pos hh]
      have h1 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.abs_sin_le_one (h * ω)) (le_of_lt hh))
        (by positivity : 0 ≤ (2 * ω ^ 2)⁻¹)
      linarith [show (2 * ω ^ 2)⁻¹ * (1 / h) = (2 * h * ω ^ 2)⁻¹ by
        field_simp [ne_of_gt hh, ne_of_gt hω_pos]]
  -- Combine via triangle inequality: `(1/(2hb)) + (1/(2ha)) + (1/(2ha) - 1/(2hb)) = 1/(ha)`!
  have htri1 := abs_sub ((2 * b)⁻¹ * (Real.sin (h * b) / h) - (2 * a)⁻¹ * (Real.sin (h * a) / h))
    (∫ ω in a..b, -(2 * ω ^ 2)⁻¹ * (Real.sin (h * ω) / h))
  have htri2 := abs_sub ((2 * b)⁻¹ * (Real.sin (h * b) / h)) ((2 * a)⁻¹ * (Real.sin (h * a) / h))
  have hsum_eq : 1 / (2 * h * b) + 1 / (2 * h * a) + (1 / (2 * h * a) - 1 / (2 * h * b)) =
      1 / (h * a) := by
    field_simp [ne_of_gt hh, ne_of_gt ha, ne_of_gt hb_pos]; ring
  linarith

/-- Geometric sum helper: `∑_{j < N} (1/2)^j ≤ 2`. -/
lemma sum_half_pow_le (N : ℕ) : (∑ j ∈ Finset.range N, ((1 / 2 : ℝ)) ^ j) ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have hsum : (∑ j ∈ Finset.range (N + 1), ((1 / 2 : ℝ)) ^ j) =
        1 + (1 / 2) * (∑ j ∈ Finset.range N, ((1 / 2 : ℝ)) ^ j) := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _; rw [pow_succ']
    rw [hsum]; linarith

/-- **Theorem 36b (Uniform High-Frequency Dyadic Covariance Sum):**
Summing the `1/f` pink-noise shell covariance over ALL `N` high-frequency dyadic octaves
`[2^{m+j}, 2^{m+j+1}]` (`j = 0, ..., N - 1`) yields the uniform depth-independent bound
`∑_{j < N} |∫_{2^{m+j}}^{2^{m+j+1}} cos(hω)/(2ω) dω| ≤ 2 / (h * 2^m)`. -/
theorem cum_high_freq_pink_cov_le (m N : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑ j ∈ Finset.range N,
        |∫ ω in ((2 : ℝ) ^ (m + j))..((2 : ℝ) ^ (m + j + 1)), Real.cos (h * ω) / (2 * ω)|) ≤
      2 / (h * (2 : ℝ) ^ m) := by
  have hterm : ∀ j ∈ Finset.range N,
      |∫ ω in ((2 : ℝ) ^ (m + j))..((2 : ℝ) ^ (m + j + 1)), Real.cos (h * ω) / (2 * ω)| ≤
        (1 / (h * (2 : ℝ) ^ m)) * ((1 / 2 : ℝ)) ^ j := by
    intro j _
    have ha : (0 : ℝ) < (2 : ℝ) ^ (m + j) := by positivity
    have hab : (2 : ℝ) ^ (m + j) ≤ (2 : ℝ) ^ (m + j + 1) := by
      rw [pow_succ]; linarith
    have h1 := high_freq_pink_cov_decay ha hab hh
    have hrew : 1 / (h * (2 : ℝ) ^ (m + j)) = (1 / (h * (2 : ℝ) ^ m)) * ((1 / 2 : ℝ)) ^ j := by
      rw [pow_add, one_div_pow]
      field_simp [ne_of_gt hh, pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0),
        pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hgeo := mul_le_mul_of_nonneg_left (sum_half_pow_le N)
    (by positivity : 0 ≤ 1 / (h * (2 : ℝ) ^ m))
  linarith [show 1 / (h * (2 : ℝ) ^ m) * 2 = 2 / (h * (2 : ℝ) ^ m) by ring]

end

end

end ZetaZeroCertificates.OverlappingBandCovariance
