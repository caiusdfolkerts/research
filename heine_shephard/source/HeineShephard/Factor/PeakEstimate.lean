module

public import HeineShephard.Factor.PeakGradient
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform quadratic deficit

Strict Fréchet differentiability of the scaled gradient at the origin
controls the difference of two gradients over the same z. Comparing
with a stationary point and integrating on the segment gives a
quadratic deficit uniform in z.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Peak

open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {B : ℝ × E → ℝ}

theorem Dgradient_vertical (ha : AnalyticAt ℝ B 0)
    (he : ∀ᶠ h : E in 𝓝 0, B (0,h) = 2 / (1 + ‖h‖^2)) (k : E) :
    fderiv ℝ (gradient B) 0 (0,k) = riesz k := by
  have h := ((gradient_analytic ha).differentiableAt.hasFDerivAt.comp (0 : E)
    (vertical (E := E)).hasFDerivAt).unique (gradient_deriv ha he)
  exact DFunLike.congr_fun h k

theorem gradient_control (ha : AnalyticAt ℝ B 0)
    (he : ∀ᶠ h : E in 𝓝 0, B (0,h) = 2 / (1 + ‖h‖^2)) :
    ∀ᶠ p : ℝ × E × E in 𝓝 0, ‖gradient B (p.1,p.2.1) - gradient B (p.1,p.2.2) -
      riesz (p.2.1 - p.2.2)‖ ≤ (1/2 : ℝ) * ‖p.2.1 - p.2.2‖ := by
  have hs := (gradient_analytic ha).hasStrictFDerivAt.isLittleO.def
    (by norm_num : (0 : ℝ) < 1/2)
  have ht : Tendsto (fun p : ℝ × E × E => ((p.1,p.2.1), (p.1,p.2.2)))
      (𝓝 0) (𝓝 ((0 : ℝ × E), (0 : ℝ × E))) :=
    (show Continuous (fun p : ℝ × E × E => ((p.1,p.2.1), (p.1,p.2.2))) by fun_prop).tendsto _
  filter_upwards [ht.eventually hs] with p hp
  have hx : (p.1,p.2.1) - (p.1,p.2.2) = ((0 : ℝ), p.2.1 - p.2.2) := by
    ext <;> simp
  simpa only [hx, Dgradient_vertical ha he, Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg _)] using hp

theorem partialH_neg {z : ℝ} {h k : E} (hh : ‖h‖ ≤ 1) (hk : gradient B (z,k) = 0)
    (hc : ‖gradient B (z,h) - gradient B (z,k) - riesz (h-k)‖ ≤ (1/2 : ℝ) * ‖h-k‖) :
    partialH B (z,h) (h-k) ≤ -(‖h-k‖^2) / 2 := by
  rw [hk, sub_zero] at hc
  have hs := (gradient B (z,h) - riesz (h-k)).le_of_opNorm_le hc (h-k)
  rw [sub_apply, gradient_apply, riesz_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs] at hs
  have hw : -1 ≤ weight h := by
    unfold weight
    have h1 := pow_le_pow_left₀ (norm_nonneg h) hh 2
    have h2 : 1 + ‖h‖^2 ≤ 2 := by linarith
    linarith [pow_le_pow_left₀ (by positivity) h2 2]
  have hn : weight h < 0 := by unfold weight; exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num)
  by_contra! hcontra
  nlinarith [(abs_le.mp hs).1, mul_lt_mul_of_neg_left hcontra hn,
    mul_le_mul_of_nonneg_right hw (sq_nonneg ‖h-k‖)]

theorem uniform_slope (ha : AnalyticAt ℝ B 0)
    (he : ∀ᶠ h : E in 𝓝 0, B (0,h) = 2 / (1 + ‖h‖^2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℝ) (h k : E), |z| < ε → ‖h‖ < ε → ‖k‖ < ε →
      DifferentiableAt ℝ B (z,h) ∧
      (gradient B (z,k) = 0 → partialH B (z,h) (h-k) ≤ -(‖h-k‖^2)/2) := by
  have ht : Tendsto (fun p : ℝ × E × E => (p.1,p.2.1)) (𝓝 0) (𝓝 (0 : ℝ × E)) :=
    (show Continuous (fun p : ℝ × E × E => (p.1,p.2.1)) by fun_prop).tendsto _
  obtain ⟨ε,hε,heps⟩ := Metric.mem_nhds_iff.mp
    ((gradient_control ha he).and (ht.eventually ha.eventually_analyticAt))
  refine ⟨min ε 1, by positivity, ?_⟩
  intro z h k hz hh hk
  have hmem : (z,h,k) ∈ Metric.ball (0 : ℝ × E × E) ε := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
    exact max_lt (lt_min_iff.mp hz).1 (max_lt (lt_min_iff.mp hh).1 (lt_min_iff.mp hk).1)
  obtain ⟨hc,hd⟩ := heps hmem
  exact ⟨hd.differentiableAt, fun hw => partialH_neg (lt_min_iff.mp hh).2.le hw hc⟩

end HeineShephard.Spectral.Peak
