module

public import HeineShephard.Curvature.Volume

/-!
# The support criterion and (4.1) for arbitrary C² data

Here the variable is the positively one-homogeneous extension to Euclidean
space. Its tangential Hessian is the operator A on each unit tangent space.
We extend the volume identity to semidefinite curvature by Minkowski
addition of a small ball. DeepMind's mixed discriminant continuity theorem
keeps the limit argument independent of any frame on the sphere.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open ConvexBody Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {F : Euclid d → ℝ} {K : EBody d}

/-- Positive semidefiniteness on the tangent space at every unit vector. -/
def NonnegativeCurvature (F : Euclid d → ℝ) : Prop :=
  ∀ u : Sphere d, ∀ v : (ℝ ∙ u.val)ᗮ, 0 ≤ ⟪tangentialHessian F u.val v, v⟫

theorem nonnegativeCurvature_iff (hd : 2 ≤ d)
    (hc : ContDiffOn ℝ 2 F ({0}ᶜ : Set (Euclid d)))
    (hh : ∀ x (r : ℝ), 0 ≤ r → F (r • x) = r * F x) :
    NonnegativeCurvature F ↔ ∃! K : EBody d, K.innerSupportFun = F := by
  simp only [NonnegativeCurvature, inner_tangentialHessian_eq]
  constructor
  · intro h
    have hs := subadd_of_tangentialHessian_nonneg
      (by simpa [Euclid] using hd : 2 ≤ Module.finrank ℝ (Euclid d)) hc hh h
    refine ⟨ofInnerSupportFun F hh hs, innerSupportFun_ofInnerSupportFun _ _ _, ?_⟩
    intro L hL
    rw [eq_iff_innerSupportFun_eq, innerSupportFun_ofInnerSupportFun]
    exact hL
  · rintro ⟨L, rfl, _⟩ u v
    exact inner_fderiv_gradient_nonneg_of_subadd hc hh L.innerSupportFun_add_le
      (sphere_ne_zero u) v.val

theorem nonnegativeCurvature_iff_convex (hd : 2 ≤ d)
    (hc : ContDiffOn ℝ 2 F ({0}ᶜ : Set (Euclid d)))
    (hh : ∀ x (r : ℝ), 0 ≤ r → F (r • x) = r * F x) :
    NonnegativeCurvature F ↔ ConvexOn ℝ univ F := by
  constructor
  · intro h
    obtain ⟨L, rfl, _⟩ := (nonnegativeCurvature_iff hd hc hh).mp h
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simpa only [hh x a ha, hh y b hb, smul_eq_mul] using
      L.innerSupportFun_add_le (a • x) (b • y)
  · intro h
    have hs (x y : Euclid d) : F (x + y) ≤ F x + F y := by
      have h₀ := h.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
      rw [← smul_add, hh _ _ (by norm_num), smul_eq_mul, smul_eq_mul] at h₀
      linarith
    intro u v
    rw [inner_tangentialHessian_eq]
    exact inner_fderiv_gradient_nonneg_of_subadd hc hh hs (sphere_ne_zero u) v.val

private theorem continuous_det_shift (hd : 0 < d)
    (hc : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euclid d))) :
    Continuous fun x : ℝ × Sphere d =>
      LinearMap.det (tangentialHessian K.innerSupportFun x.2.val + x.1 • LinearMap.id) := by
  let H : Fin 2 → Euclid d → ℝ := fun b => if b = 0 then K.innerSupportFun
    else (unitBall d).innerSupportFun
  let a := fun t : ℝ => fun b : Fin 2 => if b = 0 then (1 : ℝ) else t
  have hH (b : Fin 2) : ContDiffOn ℝ 2 (H b) ({0}ᶜ : Set (Euclid d)) := by
    unfold H
    split
    · exact hc
    · exact (isC2Plus_iff.mp (isC2Plus_unitBall d)).1
  have hhom (b : Fin 2) (v : Euclid d) (r : ℝ) (hr : 0 ≤ r) :
      H b (r • v) = r * H b v := by
    unfold H
    split <;> exact innerSupportFun_smul_of_nonneg _ _ hr
  have hsum (x : ℝ × Sphere d) :
      tangentialHessian K.innerSupportFun x.2.val + x.1 • LinearMap.id =
        ∑ b, a x.1 b • tangentialHessian (H b) x.2.val := by
    rw [Fin.sum_univ_two]
    simp [a, H, tangentialHessian_unitBall]
  simp_rw [hsum, det_sum_smul_eq_sum_linearMap_mixedDiscriminant (finrank_orth_span_sphere hd _)]
  refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_
  · exact (continuous_mixedDiscriminant_tangentialHessian hd
      (F := fun i => H (j i)) (fun i => hH (j i)) (fun i => hhom (j i))).comp continuous_snd
  · apply continuous_finsetProd
    intro i _
    by_cases h : j i = 0
    · simpa only [a, h, ite_true] using (continuous_const (X := ℝ × Sphere d) (y := (1 : ℝ)))
    · simpa only [a, ite_eq_right h] using (continuous_fst : Continuous (@Prod.fst ℝ (Sphere d)))

private def shiftedIntegral (K : EBody d) (r : ℝ) : ℝ :=
  ∫ u : Sphere d, (K.innerSupportFun u.val + r) *
    LinearMap.det (tangentialHessian K.innerSupportFun u.val + r • LinearMap.id) ∂σ d

private theorem continuous_shiftedIntegral (hd : 0 < d)
    (hc : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euclid d))) :
    Continuous (shiftedIntegral K) := by
  let f := fun (r : ℝ) (u : Sphere d) => (K.innerSupportFun u.val + r) *
    LinearMap.det (tangentialHessian K.innerSupportFun u.val + r • LinearMap.id)
  have hf : Continuous (Function.uncurry f) :=
    (((continuous_support K).comp (continuous_subtype_val.comp continuous_snd)).add
      continuous_fst).mul (continuous_det_shift hd hc)
  change Continuous (fun r => ∫ u, f r u ∂σ d)
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := σ d) hf isCompact_univ)

theorem smooth_volume_formula (hd : 0 < d)
    (hc : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euclid d))) :
    (kappa d)⁻¹ * volume.real (K : Set (Euclid d)) =
      ∫ u : Sphere d, K.innerSupportFun u.val *
        LinearMap.det (tangentialHessian K.innerSupportFun u.val) ∂σ d := by
  have hv : Continuous fun r : ℝ => (kappa d)⁻¹ *
      volume.real ((K + r • unitBall d : EBody d) : Set (Euclid d)) :=
    continuous_const.mul (continuous_volume_real.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have he : (fun r : ℝ => (kappa d)⁻¹ *
      volume.real ((K + r • unitBall d : EBody d) : Set (Euclid d))) =ᶠ[𝓝[>] 0]
      shiftedIntegral K := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hs : (K + r • unitBall d).IsC2Plus := by
      rw [smul_unitBall hr.le]
      exact IsC2Plus.add_closedBall_of_contDiffOn hc _ hr
    have hB := (isC2Plus_iff.mp (isC2Plus_unitBall d)).1
    have hrB := (isC2Plus_iff.mp ((isC2Plus_unitBall d).smul hr)).1
    have hh (u : Sphere d) :
        tangentialHessian (K + r • unitBall d).innerSupportFun u.val =
          tangentialHessian K.innerSupportFun u.val + r • LinearMap.id := by
      rw [show (K + r • unitBall d).innerSupportFun =
        fun x => K.innerSupportFun x + (r • unitBall d).innerSupportFun x from
        funext (innerSupportFun_add _ _),
        tangentialHessian_add_of_contDiffOn hc hrB (sphere_ne_zero u),
        show (r • unitBall d).innerSupportFun = fun x => r * (unitBall d).innerSupportFun x from
          funext (innerSupportFun_smul hr.le _),
        tangentialHessian_const_mul_of_contDiffOn hB r (sphere_ne_zero u),
        tangentialHessian_unitBall u]
    rw [shiftedIntegral, integral_normalize hd, hs.volume_real_eq_integral hd]
    simp only [hh, innerSupportFun_add, innerSupportFun_smul hr.le, innerSupportFun_unitBall,
      norm_eq_of_mem_sphere, mul_one]
  have h₁ := hv.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  have h₂ := (continuous_shiftedIntegral hd hc).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  simpa [shiftedIntegral] using tendsto_nhds_unique_of_eventuallyEq h₁ h₂ he

/-- The positive semidefinite support criterion and the volume identity (4.1). -/
theorem classical_formula (hd : 2 ≤ d)
    (hc : ContDiffOn ℝ 2 F ({0}ᶜ : Set (Euclid d)))
    (hh : ∀ x (r : ℝ), 0 ≤ r → F (r • x) = r * F x) :
    NonnegativeCurvature F ↔ ∃! K : EBody d, K.innerSupportFun = F ∧
      (kappa d)⁻¹ * volume.real (K : Set (Euclid d)) =
        ∫ u : Sphere d, F u.val * LinearMap.det (tangentialHessian F u.val) ∂σ d := by
  rw [nonnegativeCurvature_iff hd hc hh]
  refine existsUnique_congr (fun K => ?_)
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  subst F
  exact smooth_volume_formula (by omega) hc

end HeineShephard.Curvature
