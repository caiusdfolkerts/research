module

public import HeineShephard.Curvature.Concentration
public import HeineShephard.Curvature.Differential
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform approximation by positive rotation averages

The square of a weighted mean is at most the mean of the square,
by integrating the tangent-line bound for x². The Frobenius displacement
then gives the exact square root in Lemma 4.1.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Metric Filter Matrix.OrthogonalGroup
open scoped Topology

variable {d : ℕ} {f g : Rotation d → ℝ}

def mean (k : ℕ) (f : Rotation d → ℝ) : ℝ :=
  (mass d k)⁻¹ * ∫ U : Rotation d, peak U ^ k * f U ∂haar d

theorem mean_const (hd : 0 < d) (k : ℕ) (c : ℝ) :
    mean k (fun _ : Rotation d => c) = c := by
  rw [mean, integral_mul_const]
  exact inv_mul_cancel_left₀ (mass_pos hd k).ne' c

theorem mean_const_mul (k : ℕ) (c : ℝ) (f : Rotation d → ℝ) :
    mean k (fun U => c * f U) = c * mean k f := by
  simp only [mean, mul_left_comm _ c, integral_const_mul]

theorem mean_sub (k : ℕ) (hf : Continuous f) (hg : Continuous g) :
    mean k (fun U => f U - g U) = mean k f - mean k g := by
  simp only [mean, mul_sub]
  rw [integral_sub (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)), mul_sub]

theorem mean_add (k : ℕ) (hf : Continuous f) (hg : Continuous g) :
    mean k (fun U => f U + g U) = mean k f + mean k g := by
  simp only [mean, mul_add]
  rw [integral_add (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)), mul_add]

theorem mean_mono (hd : 0 < d) (k : ℕ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U, f U ≤ g U) : mean k f ≤ mean k g := by
  unfold mean
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mass_pos hd k).le)
  exact integral_mono (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop))
    fun U => mul_le_mul_of_nonneg_left (h U) (pow_nonneg (peak_bounds hd U).1 _)

theorem mean_sq (hd : 0 < d) (k : ℕ) (hf : Continuous f) :
    mean k f ^ 2 ≤ mean k (fun U => f U ^ 2) := by
  have h := mean_mono hd k (f := fun U => (2 * mean k f) * f U - mean k f ^ 2)
    (g := fun U => f U ^ 2) (by fun_prop) (by fun_prop)
    (fun U => by nlinarith [sq_nonneg (f U - mean k f)])
  rw [mean_sub k (f := fun U => (2 * mean k f) * f U) (g := fun _ => mean k f ^ 2)
    (by fun_prop) continuous_const, mean_const_mul,
    mean_const hd] at h
  linarith

theorem mean_peak (d k : ℕ) : mean k (peak (d := d)) = mass d (k + 1) / mass d k := by
  simp only [mean, mass, pow_succ, div_eq_inv_mul]

theorem mean_frobenius (hd : 0 < d) (k : ℕ) :
    mean k (fun U : Rotation d => 2 * (d : ℝ) * (2 - peak U)) = errorSq d k := by
  rw [mean_const_mul, mean_sub k continuous_const (continuous_peak d), mean_const hd, mean_peak]
  rfl

theorem average_error (hd : 0 < d) (k : ℕ) {h : Sphere d → ℝ} (hc : Continuous h)
    {R : ℝ} (hR : 0 ≤ R)
    (hl : ∀ u v, |h u - h v| ≤ R * ‖u.val - v.val‖) (u : Sphere d) :
    |average k h u - h u| ≤ R * Real.sqrt (errorSq d k) := by
  let e := fun U : Rotation d => h (actSphere U u) - h u
  have he : Continuous e := (hc.comp (continuous_actSphere_left u)).sub continuous_const
  have ha : average k h u - h u = mean k e := by
    rw [show mean k e = _ from mean_sub k (hc.comp (continuous_actSphere_left u))
      (continuous_const (y := h u)), mean_const hd]
    rfl
  have hb (U : Rotation d) : e U ^ 2 ≤ R ^ 2 * (2 * (d : ℝ) * (2 - peak U)) := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hl (actSphere U u) u) 2
    rw [sq_abs, mul_pow] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (displacement hd U u) (sq_nonneg R))
  rw [ha]
  have ht := (mean_sq hd k he).trans (mean_mono hd k (by fun_prop) (by fun_prop) hb)
  rw [mean_const_mul, mean_frobenius hd] at ht
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  exact Real.sqrt_le_sqrt ht

theorem tendsto_average_polynomial (hd : 0 < d) (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) :
    Tendsto (fun k => average k (fun v => MvPolynomial.eval v.val p) u)
      atTop (𝓝 (MvPolynomial.eval u.val p)) := by
  have hc := contDiff_eval (k := 1) p
  obtain ⟨R, hR⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Euclid d) 1) (isCompact_closedBall _ _)
  have hl (v w : Sphere d) :
      |MvPolynomial.eval v.val p - MvPolynomial.eval w.val p| ≤ (R : ℝ) * ‖v.val - w.val‖ := by
    rw [← Real.dist_eq, ← dist_eq_norm]
    exact hR.dist_le_mul _ (sphere_subset_closedBall v.property) _
      (sphere_subset_closedBall w.property)
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun k => (R : ℝ) * Real.sqrt (errorSq d k)) atTop (𝓝 0) := by
    simpa using (tendsto_errorSq hd).sqrt.const_mul (R : ℝ)
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) ht
  rw [Real.dist_eq]
  exact average_error hd k (hc.continuous.comp continuous_subtype_val) R.coe_nonneg hl u

end HeineShephard.Curvature
