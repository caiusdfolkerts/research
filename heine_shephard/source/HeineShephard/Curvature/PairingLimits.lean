module

public import HeineShephard.Curvature.Moments
public import HeineShephard.Curvature.Selection

/-!
# Limits of the support pairings

A uniform bound on the difference of support functions passes to the
pairing against every continuous function. This applies to Hausdorff
limits and to the rotation averages of an arbitrary body.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Metric Filter
open scoped Topology

variable {d : ℕ}

theorem tendsto_support_integral_of_bound (hd : 0 < d) {K : EBody d} {L : ℕ → EBody d}
    {δ : ℕ → ℝ} (ht : Tendsto δ atTop (𝓝 0))
    (h : ∀ k, ∀ u : Sphere d, |support (L k) u - support K u| ≤ δ k)
    {f : Sphere d → ℝ} (hf : Continuous f) :
    Tendsto (fun k => ∫ u, f u * support (L k) u ∂σ d)
      atTop (𝓝 (∫ u, f u * support K u ∂σ d)) := by
  have : NeZero d := ⟨hd.ne'⟩
  let F : C(Sphere d, ℝ) := ⟨f, hf⟩
  have hu : Tendsto (fun k => ‖F‖ * δ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul ‖F‖
  have hi (G : EBody d) : Integrable (fun u => f u * support G u) (σ d) :=
    (hf.mul (continuous_spherical_support G)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hu
  rw [dist_eq_norm, ← integral_sub (hi (L k)) (hi K)]
  have hb (u : Sphere d) : ‖f u * support (L k) u - f u * support K u‖ ≤ ‖F‖ * δ k := by
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (support (L k) u - _)]
    exact mul_le_mul (F.norm_coe_le_norm u) (h k u) (abs_nonneg _) (norm_nonneg _)
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := σ d)
      (f := fun u => f u * support (L k) u - f u * support K u) (ae_of_all _ hb))

theorem tendsto_support_integral (hd : 0 < d) {K : EBody d} {L : ℕ → EBody d}
    (ht : Tendsto L atTop (𝓝 K)) {f : Sphere d → ℝ} (hf : Continuous f) :
    Tendsto (fun k => ∫ u, f u * support (L k) u ∂σ d)
      atTop (𝓝 (∫ u, f u * support K u ∂σ d)) :=
  tendsto_support_integral_of_bound hd (tendsto_iff_dist_tendsto_zero.mp ht)
    (fun k => abs_support_dist_le (L k) K) hf

theorem support_uniform_smooth (hd : 0 < d) (K : EBody d) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ k, ∀ u : Sphere d, |support (smooth hd k K) u - support K u| ≤ δ k := by
  obtain ⟨R, hR⟩ := K.isBounded.subset_closedBall (0 : Euclid d)
  obtain ⟨x, hx⟩ := K.nonempty
  have hr := (norm_nonneg x).trans (mem_closedBall_zero_iff.mp (hR hx))
  refine ⟨fun k => R * Real.sqrt (errorSq d k), ?_, ?_⟩
  · simpa using (tendsto_errorSq hd).sqrt.const_mul R
  · intro k u
    rw [support, smooth_support]
    exact average_error hd k (continuous_spherical_support K) hr
      (fun v w => abs_support_sub_le hR v.val w.val) u

theorem tendsto_smooth_integral (hd : 0 < d) (K : EBody d)
    {f : Sphere d → ℝ} (hf : Continuous f) :
    Tendsto (fun k => ∫ u, f u * support (smooth hd k K) u ∂σ d)
      atTop (𝓝 (∫ u, f u * support K u ∂σ d)) := by
  obtain ⟨δ, ht, hb⟩ := support_uniform_smooth hd K
  exact tendsto_support_integral_of_bound hd ht hb hf

theorem tendsto_smooth_point (hd : 0 < d) (K : EBody d) (u : Sphere d) :
    Tendsto (fun k => support (smooth hd k K) u) atTop (𝓝 (support K u)) := by
  obtain ⟨δ, ht, hb⟩ := support_uniform_smooth hd K
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => by rw [Real.dist_eq]; exact hb k u) ht

theorem support_ext {K L : EBody d} (h : ∀ u, support K u = support L u) : K = L := by
  rw [ConvexBody.eq_iff_innerSupportFun_eq]
  funext x
  by_cases hx : x = 0
  · simp [hx, ConvexBody.innerSupportFun_zero]
  rw [support_direction K x, support_direction L x]
  exact congrArg _ (h (unitDir hx))

end HeineShephard.Curvature
