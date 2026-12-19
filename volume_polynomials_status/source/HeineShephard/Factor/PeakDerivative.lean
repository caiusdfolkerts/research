module

public import HeineShephard.Factor.PeakEstimate
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The first derivative of the optimizing profile vanishes

The z derivative on the entire slice z = 0 is zero. Symmetry of
the Fréchet Hessian then kills the mixed term in the stationarity
equation. Its other coefficient is the Riesz isomorphism.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Peak

open Filter Set
open scoped Topology ContDiff

theorem axis_deriv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X → Y →L[ℝ] ℝ} (h : DifferentiableAt ℝ A 0) (v : X) (w : Y) :
    HasDerivAt (fun t : ℝ => A (t • v) w) (fderiv ℝ A 0 v w) 0 := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hd := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (zero_smul ℝ v).symm
  simpa using! hd.clm_apply (hasDerivAt_const (0 : ℝ) w)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B : ℝ × E → ℝ}

theorem mixed_zero (ha : AnalyticAt ℝ B 0)
    (hz : ∀ᶠ h : E in 𝓝 0, fderiv ℝ B (0,h) (1,0) = 0) (k : E) :
    fderiv ℝ (fderiv ℝ B) 0 (1,0) (0,k) = 0 := by
  rw [ha.contDiffAt.isSymmSndFDerivAt_of_omega.eq]
  have ht : Tendsto (fun t : ℝ => t • k) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • k) by fun_prop).tendsto 0
  have eq : (fun t : ℝ => fderiv ℝ B (t • ((0 : ℝ),k)) (1,0)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [ht.eventually hz] with t ht'
    simpa only [Prod.smul_mk, smul_zero] using ht'
  exact (axis_deriv ha.fderiv.differentiableAt (0,k) (1,0)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)

theorem Dgradient_horizontal (ha : AnalyticAt ℝ B 0)
    (hz : ∀ᶠ h : E in 𝓝 0, fderiv ℝ B (0,h) (1,0) = 0) :
    fderiv ℝ (gradient B) 0 (1,0) = 0 := by
  ext k
  have h := (axis_deriv ha.fderiv.differentiableAt (1,0) (0,k)).const_mul (weight (0 : E))
  rw [mixed_zero ha hz, mul_zero] at h
  have h' := axis_deriv (gradient_analytic ha).differentiableAt (1,0) k
  apply h'.unique
  simpa only [gradient_apply, partialH_apply, Prod.smul_mk, smul_zero] using! h

variable [CompleteSpace E]

theorem stationary_deriv (ha : AnalyticAt ℝ B 0)
    (he : ∀ᶠ h : E in 𝓝 0, B (0,h) = 2 / (1 + ‖h‖^2))
    (hz : ∀ᶠ h : E in 𝓝 0, fderiv ℝ B (0,h) (1,0) = 0) {g : ℝ → E}
    (h0 : g 0 = 0) (hg : AnalyticAt ℝ g 0)
    (hs : ∀ᶠ z in 𝓝 (0 : ℝ), gradient B (z,g z) = 0) : HasDerivAt g 0 0 := by
  have hd := (gradient_analytic ha).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk hg.differentiableAt.hasDerivAt) (by simp [h0]; rfl)
  have hvan : fderiv ℝ (gradient B) 0 (1, deriv g 0) = 0 :=
    hd.unique ((hasDerivAt_const (0 : ℝ) (0 : E →L[ℝ] ℝ)).congr_of_eventuallyEq hs)
  have eq : ((1 : ℝ), deriv g 0) = ((1 : ℝ),(0 : E)) + (0,deriv g 0) := by simp
  rw [eq, map_add, Dgradient_horizontal ha hz, zero_add, Dgradient_vertical ha he] at hvan
  have hv : deriv g 0 = 0 := riesz.injective (hvan.trans (map_zero _).symm)
  exact hv ▸ hg.differentiableAt.hasDerivAt

end HeineShephard.Spectral.Peak
