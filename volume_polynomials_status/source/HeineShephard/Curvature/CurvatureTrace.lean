module

public import HeineShephard.Curvature.Differential
public import PaperLib.Geometry.Convex.MixedVolume.SphericalHarmonicTrace

/-!
# Trace of the polynomial curvature matrix

Identify the full matrix trace with the trace on the tangent space.
The latter has a known action on spherical harmonics.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial Metric
open scoped Matrix Gradient RealInnerProductSpace

variable {d l : ℕ}

def traceValue (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) : ℝ :=
  (curvatureAt p u.val).trace

theorem Supports.trace_nonneg {K : EBody d} {p : MvPolynomial (Fin d) ℝ} (hp : Supports K p)
    (u : Sphere d) : 0 ≤ traceValue p u := (hp.psd u).trace_nonneg

@[fun_prop]
theorem continuous_traceValue (p : MvPolynomial (Fin d) ℝ) : Continuous (traceValue p) := by
  unfold traceValue curvatureAt Matrix.trace
  apply continuous_finsetSum
  intro i _
  change Continuous fun u : Sphere d => eval u.val (curvature p i i)
  exact (contDiff_eval (k := 0) _).continuous.comp continuous_subtype_val

theorem curvature_add {A : Type} [CommRing A] (p q : MvPolynomial (Fin d) A) :
    curvature (p + q) = curvature p + curvature q := by
  have hh : hessian (p + q) = hessian p + hessian q := by
    ext i j : 2
    simp [hessian]
  have hr : radialDeriv (p + q) = radialDeriv p + radialDeriv q := by
    simp [radialDeriv, mul_add, Finset.sum_add_distrib]
  simp only [curvature, hh, hr, Matrix.mul_add, Matrix.add_mul, add_sub_add_comm,
    add_smul]
  abel

theorem traceValue_add (p q : MvPolynomial (Fin d) ℝ) (u : Sphere d) :
    traceValue (p + q) u = traceValue p u + traceValue q u := by
  rw [traceValue, curvatureAt, curvature_add, map_add, Matrix.trace_add]
  rfl

theorem traceValue_zero (u : Sphere d) : traceValue 0 u = 0 := by
  have he := traceValue_add 0 0 u
  rw [zero_add] at he
  linarith

private theorem diag_of_action (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (x : Euclid d) (h : A *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp = x.ofLp) :
    A i i = ⟪x, EuclideanSpace.single i 1⟫ := by
  rw [PiLp.ofLp_single, Matrix.mulVec_single_one] at h
  rw [inner_single]
  exact congrFun h i

theorem curvatureAt_diag (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) (i : Fin d) :
    curvatureAt p u.val i i =
      ⟪fderiv ℝ (gradient (extension p)) u.val (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫ := by
  exact diag_of_action _ i _ (hessian_action p u (EuclideanSpace.single i 1))

theorem traceValue_eq_trace (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) :
    traceValue p u = LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
      (ConvexBody.tangentialHessian (extension p) u.val) := by
  rw [ConvexBody.trace_tangentialHessian_eq_sum_inner (contDiffOn_extension p) (extension_hom p) u]
  unfold traceValue Matrix.trace
  exact Finset.sum_congr rfl fun i _ => curvatureAt_diag p u i

theorem extension_homogeneous {p : MvPolynomial (Fin d) ℝ} (hp : p.IsHomogeneous l) :
    extension p = homogPolyExt l p := by
  funext x
  by_cases hx : x = 0
  · simp [hx, homogPolyExt_def]
  have he := homogPolyExt_smul_of_nonneg hp (unitDir hx).val (norm_nonneg x)
  rw [homogPolyExt_sphere, sphereEval_apply] at he
  change homogPolyExt l p (‖x‖ • direction x) = _ at he
  rw [norm_mul_direction] at he
  exact he.symm

theorem traceValue_harmonic {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ harmonicSubmodule (Fin d) ℝ l) (u : Sphere d) :
    traceValue p u = (traceFactor d l : ℝ) * eval u.val p := by
  rw [traceValue_eq_trace, extension_homogeneous (mem_harmonicSubmodule_iff.mp hp).1,
    trace_tangentialHessian_homogPolyExt hp, sphereEval_apply, traceFactor]
  push_cast
  rfl

end HeineShephard.Curvature
