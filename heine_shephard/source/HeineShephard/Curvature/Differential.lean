module

public import HeineShephard.Curvature.Directions
public import HeineShephard.Curvature.FormalJacobian
public import TauCeti.Analysis.MvPolynomial.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Euclidean Hessian of the support candidate

The differentiation of the norm and the passage from gradients to their
coordinate derivatives adapt the corresponding arguments for homogeneous
polynomials in DeepMind's `MixedVolume.SphericalHarmonicTrace` (Apache 2.0).
The polynomial here can have arbitrarily many homogeneous pieces.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial Metric Filter Set ContinuousLinearMap Matrix
open scoped Topology RealInnerProductSpace Matrix

variable {d : ℕ}

theorem norm_deriv_sphere (u : Sphere d) :
    HasFDerivAt (fun y : Euclid d => ‖y‖) (innerSL ℝ u.val) u.val := by
  have hu := norm_eq_of_mem_sphere u
  have hpos := norm_pos_iff.mpr (sphere_ne_zero u)
  have h := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt u.val
    (hasStrictFDerivAt_norm_sq u.val).hasFDerivAt
  change HasFDerivAt (fun y : Euclid d => Real.sqrt (‖y‖ ^ 2)) _ u.val at h
  rw [show (fun y : Euclid d => Real.sqrt (‖y‖ ^ 2)) = fun y => ‖y‖ from
    funext fun y => Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le, hu] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

def tangentProjection (u : Sphere d) : Euclid d →L[ℝ] Euclid d :=
  ContinuousLinearMap.id ℝ (Euclid d) - (innerSL ℝ u.val).smulRight u.val

@[simp]
theorem tangentProjection_apply (u : Sphere d) (v : Euclid d) :
    tangentProjection u v = v - ⟪u.val, v⟫ • u.val := rfl

theorem direction_deriv (u : Sphere d) :
    HasFDerivAt direction (tangentProjection u) u.val := by
  have hinv := (hasDerivAt_inv (norm_ne_zero_iff.mpr (sphere_ne_zero u))).comp_hasFDerivAt
    u.val (norm_deriv_sphere u)
  refine (hinv.smul (hasFDerivAt_id u.val)).congr_fderiv ?_
  ext v
  simp [norm_eq_of_mem_sphere u, sub_eq_add_neg]

theorem contDiff_eval (p : MvPolynomial (Fin d) ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : Euclid d => eval x p) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap p).contDiff

theorem contDiffOn_extension (p : MvPolynomial (Fin d) ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (extension p) ({0}ᶜ : Set (Euclid d)) := by
  intro x hx
  have hn := contDiffAt_norm (𝕜 := ℝ) (n := k) (show x ≠ 0 from hx)
  exact (hn.mul ((contDiff_eval p).contDiffAt.comp x
    ((hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id))).contDiffWithinAt

theorem hasFDerivAt_eval (p : MvPolynomial (Fin d) ℝ) (x : Euclid d) :
    HasFDerivAt (fun y : Euclid d => eval y p)
      (fderiv ℝ (fun y : Euclid d => eval y p) x) x :=
  ((contDiff_eval (k := 1) p).differentiable one_ne_zero x).hasFDerivAt

theorem inner_single (x : Euclid d) (i : Fin d) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  simp [EuclideanSpace.inner_single_right]

theorem gradient_extension_sphere (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) (i : Fin d) :
    gradient (extension p) u.val i = eval u.val (gradientPoly p i) := by
  have h := (norm_deriv_sphere u).mul
    ((hasFDerivAt_eval p (direction u.val)).comp u.val (direction_deriv u))
  change HasFDerivAt (extension p) _ u.val at h
  rw [← inner_single, inner_gradient_left, h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply,
    Function.comp_apply, direction_sphere, norm_eq_of_mem_sphere u, inner_single,
    tangentProjection_apply, map_sub, map_smul, fderiv_eval_euclidean_single]
  simp only [
    fderiv_eval_euclidean_apply, gradientPoly, radialDeriv, map_sub, map_add, map_mul, map_sum, eval_X]
  conv_rhs => arg 2; arg 2; arg 2; arg 2; ext i; rw [mul_comm]
  ring

theorem gradient_extension (p : MvPolynomial (Fin d) ℝ) (x : Euclid d) (hx : x ≠ 0) (i : Fin d) :
    gradient (extension p) x i = eval (direction x) (gradientPoly p i) := by
  rw [← ConvexBody.gradient_smul_of_pos (contDiffOn_extension p) (extension_hom p)
    hx (inv_pos.mpr (norm_pos_iff.mpr hx))]
  exact gradient_extension_sphere p (unitDir hx) i

theorem differentiableAt_gradient_extension (p : MvPolynomial (Fin d) ℝ)
    (x : Euclid d) (hx : x ≠ 0) :
    DifferentiableAt ℝ (gradient (extension p)) x :=
  ((InnerProductSpace.toDual ℝ (Euclid d)).symm.toContinuousLinearEquiv
    |>.differentiableAt).comp x
    ((((contDiffOn_extension (k := 2) p).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right le_rfl).differentiableAt
      one_ne_zero)

theorem deriv_gradient_apply (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) (v : Euclid d)
    (i : Fin d) :
    fderiv ℝ (gradient (extension p)) u.val v i =
      ∑ j, eval u.val (pderiv j (gradientPoly p i)) * tangentProjection u v j := by
  have h₁ := (EuclideanSpace.proj i).hasFDerivAt.comp u.val
    (differentiableAt_gradient_extension p u.val (sphere_ne_zero u)).hasFDerivAt
  have h₂ := (hasFDerivAt_eval (gradientPoly p i) (direction u.val)).comp u.val (direction_deriv u)
  have he : (fun y : Euclid d => gradient (extension p) y i) =ᶠ[𝓝 u.val]
      fun y => eval (direction y) (gradientPoly p i) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (sphere_ne_zero u)] with y hy
    exact gradient_extension p y hy i
  have h := h₁.unique (h₂.congr_of_eventuallyEq he)
  rw [direction_sphere] at h
  simpa only [ContinuousLinearMap.comp_apply, fderiv_eval_euclidean_apply] using!
    congrArg (fun L => L v) h

theorem radial_action (u v : Euclid d) :
    (eval u).mapMatrix (radial d ℝ) *ᵥ v.ofLp = (⟪u, v⟫ • u).ofLp := by
  ext i
  simp only [radial, mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, of_apply,
    map_mul, eval_X, mul_assoc, ← Finset.mul_sum, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The formal curvature test is exactly the Euclidean second differential,
including the zero radial direction. -/
theorem hessian_action (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) (v : Euclid d) :
    curvatureAt p u.val *ᵥ v.ofLp = (fderiv ℝ (gradient (extension p)) u.val v).ofLp := by
  rw [curvatureAt_gradientJac, ← mulVec_mulVec, sub_mulVec, one_mulVec, radial_action]
  ext i
  rw [deriv_gradient_apply]
  rfl

theorem curvatureAt_iff_hessian (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) :
    (curvatureAt p u.val).PosSemidef ↔
      ∀ v : Euclid d, 0 ≤ ⟪fderiv ℝ (gradient (extension p)) u.val v, v⟫ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right (curvatureAt_isHermitian _ _)]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hessian_action p u]
  exact ⟨fun h v => h v.ofLp, fun h x => h (WithLp.toLp 2 x)⟩

theorem Supports.psd {K : EBody d} {p : MvPolynomial (Fin d) ℝ} (h : Supports K p)
    (u : Sphere d) : (curvatureAt p u.val).PosSemidef := by
  rw [curvatureAt_iff_hessian]
  exact ConvexBody.inner_fderiv_gradient_nonneg_of_subadd (contDiffOn_extension p)
    (extension_hom p) (by rw [← (supports_iff _ _).mp h]; exact K.innerSupportFun_add_le)
    (sphere_ne_zero u)

theorem admissible_iff (p : MvPolynomial (Fin d) ℝ) :
    Admissible p ↔ ∃ K : EBody d, WithinRadius K ∧ Supports K p := by
  constructor
  · intro h
    have hnonneg (u : Sphere d) : 0 ≤ extension p u.val := by
      rw [extension_sphere]
      exact (h u).1
    have hwidth : ∀ u : Sphere d, 0 ≤ extension p u.val + extension p (-u.val) := by
      intro u
      exact add_nonneg (hnonneg u) (hnonneg ⟨-u.val, by simp⟩)
    have hsub := ConvexBody.subadd_of_tangentialHessian_nonneg_of_width_nonneg
      (contDiffOn_extension p) (extension_hom p)
      (fun u v => (curvatureAt_iff_hessian p u).mp (h u).2.2 v.val) hwidth
    refine ⟨ConvexBody.ofInnerSupportFun _ (extension_hom p) hsub, ?_, ?_⟩
    · rw [withinRadius_iff, ConvexBody.innerSupportFun_ofInnerSupportFun]
      intro u
      rw [extension_sphere]
      exact ⟨(h u).1, (h u).2.1⟩
    · rw [supports_iff, ConvexBody.innerSupportFun_ofInnerSupportFun]
  · rintro ⟨K, hK, hs⟩ u
    exact ⟨(hs u) ▸ (hK.support u).1, (hs u) ▸ (hK.support u).2, hs.psd u⟩

end HeineShephard.Curvature
