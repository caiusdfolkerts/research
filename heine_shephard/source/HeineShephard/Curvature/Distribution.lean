module

public import HeineShephard.Curvature.TraceSymmetry

/-!
# The distributional and mixed-volume descriptions of (4.2)

For every body the positive measure specified by (4.2) represents
the distribution Lh on all C² tests. Its pairing against any support
function is exactly the mixed volume with d − 2 ball arguments, with
the constants appropriate for spherical probability measure.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open Filter MeasureTheory MvPolynomial ConvexBody
open scoped Topology

variable {d : ℕ} {K : EBody d} {μ : FiniteMeasure (Sphere d)} {F : Euclid d → ℝ}

theorem IsCurvatureMeasure.distributional (hμ : IsCurvatureMeasure K μ) (hd : 2 ≤ d)
    (hc : ContDiffOn ℝ 2 F ({0}ᶜ : Set (Euclid d)))
    (hh : ∀ x (r : ℝ), 0 ≤ r → F (r • x) = r * F x) :
    (∫ u : Sphere d, F u.val ∂(μ : Measure (Sphere d))) =
      ∫ u : Sphere d, support K u * traceDensity F u ∂σ d := by
  obtain ⟨B, hB⟩ := Tables.exists_valid hd
  let f : C(Sphere d, ℝ) := ⟨fun u => F u.val,
    hc.continuousOn.comp_continuous continuous_subtype_val sphere_ne_zero⟩
  have h₁ := ((FiniteMeasure.continuous_integral_continuousMap f).tendsto μ).comp
    (hB.tendsto_measure hμ)
  have h₂ := tendsto_smooth_integral hB.pos K (continuous_traceDensity hd hc hh)
  simp_rw [mul_comm (traceDensity F _)] at h₂
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall fun k => ?_)
  change (∫ u : Sphere d, F u.val ∂(traceMeasure (B.fullCandidate K k) : Measure (Sphere d))) = _
  have hp := hB.fullCandidate_supports K k
  rw [integral_traceMeasure hp]
  simp_rw [← traceDensity_extension, support, (supports_iff _ _).mp hp]
  exact trace_symmetric hd hc hh (contDiffOn_extension _) (extension_hom _)

theorem isCurvatureMeasure_iff_distributional (hd : 2 ≤ d) :
    IsCurvatureMeasure K μ ↔
      ∀ F : Euclid d → ℝ, ContDiffOn ℝ 2 F ({0}ᶜ : Set (Euclid d)) →
        (∀ x (r : ℝ), 0 ≤ r → F (r • x) = r * F x) →
        (∫ u : Sphere d, F u.val ∂(μ : Measure (Sphere d))) =
          ∫ u : Sphere d, support K u * traceDensity F u ∂σ d := by
  refine ⟨fun h _ => h.distributional hd, ?_⟩
  intro h l p hp
  have ht := h (extension p) (contDiffOn_extension p) (extension_hom p)
  have he (u : Sphere d) : support K u * traceDensity (extension p) u =
      (traceFactor d l : ℝ) * (sphereEval p u * support K u) := by
    rw [traceDensity_extension, traceValue_harmonic hp, sphereEval_apply]
    ring
  simp_rw [he, integral_const_mul, extension_sphere, ← sphereEval_apply] at ht
  exact ht

theorem lipschitz_integral_support (μ : FiniteMeasure (Sphere d)) :
    LipschitzWith μ.mass (fun L : EBody d => ∫ u, support L u ∂(μ : Measure (Sphere d))) := by
  have hi (M : EBody d) := (continuous_spherical_support M).integrable_of_hasCompactSupport
    (μ := (μ : Measure (Sphere d))) (.of_compactSpace _)
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [dist_eq_norm, ← integral_sub (hi A) (hi B), mul_comm]
  apply norm_integral_le_of_norm_le_const
  refine ae_of_all _ fun u => ?_
  rw [Real.norm_eq_abs]
  exact abs_support_dist_le _ _ _

/-- Pairing with the first area measure, in the normalization of (4.2). -/
theorem IsCurvatureMeasure.mixedVolume_pairing (hμ : IsCurvatureMeasure K μ) (hd : 2 ≤ d)
    (L : EBody d) :
    (∫ u, support L u ∂(μ : Measure (Sphere d))) =
      ((d - 1 : ℕ) : ℝ) * ((kappa d)⁻¹ * mixedVolume (withBalls K L)) := by
  have h₁ := (lipschitz_integral_support μ).continuous
  have h₂ : Continuous fun M : EBody d =>
      ((d - 1 : ℕ) : ℝ) * ((kappa d)⁻¹ * mixedVolume (withBalls K M)) := by
    refine continuous_const.mul (continuous_const.mul (continuous_mixedVolume.comp ?_))
    refine continuous_pi fun i => ?_
    unfold withBalls
    split
    · exact continuous_const
    split
    · exact continuous_id
    · exact continuous_const
  have he : Set.EqOn (fun M => ∫ u, support M u ∂(μ : Measure (Sphere d)))
      (fun M => ((d - 1 : ℕ) : ℝ) * ((kappa d)⁻¹ * mixedVolume (withBalls K M)))
      {M | M.IsC2Plus} := by
    intro M hM
    exact (hμ.distributional hd (isC2Plus_iff.mp hM).1
      (fun x _ hr => M.innerSupportFun_smul_of_nonneg x hr)).trans (mixedVolume_trace hd K hM)
  apply he.closure h₁ h₂
  exact Metric.mem_closure_iff.mpr fun ε hε => by
    obtain ⟨M, hm, he⟩ := exists_isC2Plus_dist_lt L hε
    exact ⟨M, hm, (dist_comm _ _).trans_lt he⟩

end HeineShephard.Curvature
