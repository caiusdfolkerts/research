module

public import HeineShephard.Curvature.Support
public import HeineShephard.Curvature.SphereMean
public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume

/-!
# Formula (4.1) and ordinary mixed coefficients

The rank-one term in the formal determinant restores the radial eigenvalue
to one. For positive tangential Hessian we use DeepMind's translation-free
volume formula. The general case follows by adding a Euclidean ball of
positive radius and taking the radius to zero.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial MeasureTheory Metric Filter Set
open scoped RealInnerProductSpace Matrix Topology

variable {n d : ℕ}

theorem det_curvature (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) :
    (curvatureAt p u.val + (eval u.val).mapMatrix (radial d ℝ)).det =
      LinearMap.det (ConvexBody.tangentialHessian (extension p) u.val) := by
  have hd : ContDiffOn ℝ 2 (extension p) ({0}ᶜ : Set (Euclid d)) := contDiffOn_extension p
  have he : Matrix.toEuclideanLin (curvatureAt p u.val +
      (eval u.val).mapMatrix (radial d ℝ)) =
      ((innerSL ℝ u.val).smulRight u.val +
        fderiv ℝ (gradient (extension p)) u.val).toLinearMap := by
    apply LinearMap.ext
    intro v
    change WithLp.toLp 2 ((curvatureAt p u.val +
        (eval u.val).mapMatrix (radial d ℝ)) *ᵥ v.ofLp) =
      ⟪u.val, v⟫ • u.val + fderiv ℝ (gradient (extension p)) u.val v
    rw [Matrix.add_mulVec, hessian_action, radial_action, add_comm]
    rfl
  rw [← LinearMap.det_toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal, he,
    ConvexBody.det_smulRight_add_eq_inner_mul_det_orth (norm_eq_of_mem_sphere u) _
      _ (ConvexBody.inner_fderiv_gradient_symm hd (sphere_ne_zero u))
      (ConvexBody.fderiv_gradient_self hd (extension_hom p) (sphere_ne_zero u)),
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, one_mul]
  rw [ConvexBody.tangentialHessian_def]

theorem total_surface (hd : 0 < d) :
    (volume : Measure (Euclid d)).toSphere.real univ = (d : ℝ) * kappa d := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    kappa, Measure.real, Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball]

theorem integral_normalize (hd : 0 < d) (f : Sphere d → ℝ) :
    (∫ u : Sphere d, f u ∂σ d) = (kappa d)⁻¹ *
      ((1 / (d : ℝ)) * ∫ u, f u ∂(volume : Measure (Euclid d)).toSphere) := by
  rw [σ, TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, ← Measure.real, total_surface hd, mul_inv_rev,
    one_div, mul_assoc]

theorem Supports.smooth_volume {K : EBody d} {p : MvPolynomial (Fin d) ℝ}
    (h : Supports K p) (hd : 0 < d) (hs : K.IsC2Plus) :
    determinantIntegral p = (kappa d)⁻¹ * volume.real (K : Set (Euclid d)) := by
  rw [determinantIntegral_eq hd, integral_normalize hd, hs.volume_real_eq_integral hd,
    (supports_iff _ _).mp h]
  simp only [det_curvature, extension_sphere]

theorem smul_unitBall {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    r • ConvexBody.unitBall d = ConvexBody.closedBall (0 : Euclid d) r hr := by
  rw [ConvexBody.eq_iff_innerSupportFun_eq]
  ext x
  rw [ConvexBody.innerSupportFun_smul hr, ConvexBody.innerSupportFun_unitBall,
    ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_closedBall]
  simp

theorem continuous_det_add (p : MvPolynomial (Fin d) ℝ) :
    Continuous fun r : ℝ => determinantIntegral (p + C r) := by
  let Q := MvPolynomial.map (C : ℝ →+* MvPolynomial Unit ℝ) p + C (X ())
  have he (r : ℝ) : eval (fun _ : Unit => r) (determinantIntegral Q) =
      determinantIntegral (p + C r) := by
    have hC : (eval (fun _ : Unit => r)).comp C = RingHom.id ℝ := RingHom.ext fun a => eval_C a
    simp only [Q, map_determinantIntegral, map_add, map_C, eval_X, MvPolynomial.map_map, hC, MvPolynomial.map_id]
  simp_rw [← he]
  exact (continuous_eval _).comp (continuous_pi fun _ => continuous_id)

theorem Supports.volume_eq {K : EBody d} {p : MvPolynomial (Fin d) ℝ}
    (h : Supports K p) (hd : 0 < d) :
    determinantIntegral p = (kappa d)⁻¹ * volume.real (K : Set (Euclid d)) := by
  have hcont : Continuous (fun r : ℝ => (kappa d)⁻¹ *
      volume.real ((K + r • ConvexBody.unitBall d : EBody d) : Set (Euclid d))) :=
    continuous_const.mul (ConvexBody.continuous_volume_real.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have he : (fun r : ℝ => determinantIntegral (p + C r)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun r => (kappa d)⁻¹ * volume.real ((K + r • ConvexBody.unitBall d : EBody d) :
        Set (Euclid d)) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hh : Supports (K + r • ConvexBody.unitBall d) (p + C r) := by
      intro u
      rw [ConvexBody.innerSupportFun_add, h, ConvexBody.innerSupportFun_smul hr.le,
        ConvexBody.innerSupportFun_unitBall, norm_eq_of_mem_sphere u, mul_one, map_add, eval_C]
    apply hh.smooth_volume hd
    rw [smul_unitBall hr.le]
    apply ConvexBody.IsC2Plus.add_closedBall_of_contDiffOn _ _ hr
    rw [(supports_iff _ _).mp h]
    exact contDiffOn_extension p
  have h₁ := (continuous_det_add p).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := 0) (s := Set.Ioi (0 : ℝ)))
  have h₂ := hcont.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := 0) (s := Set.Ioi (0 : ℝ)))
  simpa using tendsto_nhds_unique_of_eventuallyEq h₁ h₂ he

theorem supports_sum {K : Fin n → EBody d} {p : Fin n → MvPolynomial (Fin d) ℝ}
    (h : ∀ i, Supports (K i) (p i)) {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) :
    Supports (∑ i, t i • K i) (∑ i, C (t i) * p i) := by
  intro u
  rw [ConvexBody.innerSupportFun_finset_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ConvexBody.innerSupportFun_smul (ht i), h i, map_mul, eval_C]

theorem normalized_of_supports (hd : 0 < d) {K : Fin n → EBody d}
    {p : Fin n → MvPolynomial (Fin d) ℝ} (h : ∀ i, Supports (K i) (p i)) :
    normalized K = fun a => predicted p (VolumePolynomials.exponent a) :=
  normalized_eq_predicted fun _ ht => (supports_sum h ht).volume_eq hd

end HeineShephard.Curvature
