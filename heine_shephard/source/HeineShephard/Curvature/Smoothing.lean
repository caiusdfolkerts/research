module

public import HeineShephard.Curvature.Averages

/-!
# Geometric realization of the rotation average

The positive functional on O(d) preserves subadditivity and positive
homogeneity. Consequently the averaged support function is itself a
support function, even for lower-dimensional convex bodies.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Metric Matrix.OrthogonalGroup

variable {d : ℕ}

def support (K : EBody d) (u : Sphere d) : ℝ := K.innerSupportFun u.val

@[fun_prop]
theorem continuous_spherical_support (K : EBody d) : Continuous (support K) :=
  (continuous_support K).comp continuous_subtype_val

def rotationSupport (k : ℕ) (K : EBody d) (x : Euclid d) : ℝ :=
  mean k fun U : Rotation d => K.innerSupportFun (toLinearIsometryEquiv U x)

theorem rotationSupport_hom (k : ℕ) (K : EBody d) (x : Euclid d) (c : ℝ) (hc : 0 ≤ c) :
    rotationSupport k K (c • x) = c * rotationSupport k K x := by
  simp only [rotationSupport, map_smul, ConvexBody.innerSupportFun_smul_of_nonneg _ _ hc,
    mean_const_mul]

theorem continuous_rotate (x : Euclid d) :
    Continuous fun U : Rotation d => toLinearIsometryEquiv U x :=
  (continuous_toLinearIsometryEquiv d).clm_apply continuous_const

theorem rotationSupport_sub (hd : 0 < d) (k : ℕ) (K : EBody d) (x y : Euclid d) :
    rotationSupport k K (x + y) ≤ rotationSupport k K x + rotationSupport k K y := by
  have hc (v : Euclid d) : Continuous fun U : Rotation d =>
      K.innerSupportFun (toLinearIsometryEquiv U v) :=
    (continuous_support K).comp (continuous_rotate v)
  rw [rotationSupport, rotationSupport, rotationSupport, ← mean_add k (hc x) (hc y)]
  refine mean_mono hd k (hc (x + y)) ((hc x).add (hc y)) fun U => ?_
  rw [map_add]
  exact K.innerSupportFun_add_le _ _

def smooth (hd : 0 < d) (k : ℕ) (K : EBody d) : EBody d :=
  ConvexBody.ofInnerSupportFun (rotationSupport k K)
    (rotationSupport_hom k K) (rotationSupport_sub hd k K)

theorem smooth_support (hd : 0 < d) (k : ℕ) (K : EBody d) (u : Sphere d) :
    (smooth hd k K).innerSupportFun u.val = average k (support K) u := by
  rw [smooth, ConvexBody.innerSupportFun_ofInnerSupportFun]
  simp only [rotationSupport, mean, average, support, coe_actSphere]

theorem WithinRadius.smooth_bound {K : EBody d} (hK : WithinRadius K) (hd : 0 < d) (k : ℕ) :
    WithinRadius (smooth hd k K) := by
  rw [withinRadius_iff]
  intro u
  rw [smooth_support]
  have hc := (continuous_spherical_support K).comp (continuous_actSphere_left u)
  constructor
  · have h := mean_mono hd k (continuous_const (y := 0)) hc
      (fun U => (hK.support (actSphere U u)).1)
    rw [mean_const hd] at h
    exact h
  · have h := mean_mono hd k hc (continuous_const (y := (radius d : ℝ)))
      (fun U => (hK.support (actSphere U u)).2)
    rw [mean_const hd] at h
    exact h

theorem WithinRadius.smooth_error {K : EBody d} (hK : WithinRadius K) (hd : 0 < d) (k : ℕ)
    (u : Sphere d) :
    |K.innerSupportFun u.val - (smooth hd k K).innerSupportFun u.val| ≤
      (radius d : ℝ) * Real.sqrt (errorSq d k) := by
  rw [smooth_support, abs_sub_comm]
  exact average_error hd k (continuous_spherical_support K) (radius_nonneg d)
    (fun v w => abs_support_sub_le hK.2 v.val w.val) u

end HeineShephard.Curvature
