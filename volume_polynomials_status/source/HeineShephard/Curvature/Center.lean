module

public import HeineShephard.Curvature.Moments
public import HeineShephard.Curvature.Support
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
public import PaperLib.Geometry.Convex.PolarSection

/-!
# The Steiner point and the first spherical harmonic

The degree-one projection is the linear function given by the Steiner
point. Subtracting the point translates the body and eliminates exactly
that projection. Membership of the point is proved by reflection below.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Metric MvPolynomial VolumePolynomials
open scoped RealInnerProductSpace Pointwise

variable {d : ℕ}

def steiner (K : EBody d) : Euclid d :=
  (d : ℝ) • ∫ u : Sphere d, support K u • u.val ∂σ d

def center (K : EBody d) : EBody d := translateBody (-steiner K) K

theorem support_translate (x : Euclid d) (K : EBody d) (u : Sphere d) :
    support (translateBody x K) u = ⟪x, u.val⟫ + support K u := by
  have he : translateBody x K = x +ᵥ K := by
    apply ConvexBody.ext
    rw [coe_translateBody, ConvexBody.coe_vadd]
  rw [he, support, ConvexBody.innerSupportFun_vadd, support]

theorem support_center (K : EBody d) (u : Sphere d) :
    support (center K) u = support K u - ⟪steiner K, u.val⟫ := by
  rw [center, support_translate, inner_neg_left, sub_eq_add_neg, add_comm]

theorem steiner_inner (K : EBody d) (x : Euclid d) :
    ⟪steiner K, x⟫ = (d : ℝ) * ∫ u : Sphere d, ⟪x, u.val⟫ * support K u ∂σ d := by
  have hi : Integrable (fun u : Sphere d => support K u • u.val) (σ d) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [steiner, real_inner_smul_left, real_inner_comm, ← integral_inner hi]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun u => by
    dsimp only
    rw [real_inner_smul_right, mul_comm])

theorem sphere_inner_product (x y : Euclid d) :
    (∫ u : Sphere d, ⟪x, u.val⟫ * ⟪y, u.val⟫ ∂σ d) = ⟪x, y⟫ / (d : ℝ) := by
  rw [σ, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    finrank_euclideanSpace_fin]

theorem first_projection (hd : 0 < d) (f : Sphere d → ℝ) (x : Sphere d) :
    projection 1 f x = (d : ℝ) * ∫ u : Sphere d, ⟪x.val, u.val⟫ * f u ∂σ d := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [projection, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [zonal, zonalHarmonic_one_apply, Fintype.card_fin, real_inner_comm, mul_assoc]

theorem first_projection_support (hd : 0 < d) (K : EBody d) (x : Sphere d) :
    projection 1 (support K) x = ⟪steiner K, x.val⟫ := by
  rw [first_projection hd, steiner_inner]

theorem centered_center (hd : 0 < d) (K : EBody d) : Centered (center K) := by
  intro x
  rw [first_projection hd]
  simp_rw [support_center, mul_sub]
  rw [integral_sub, sphere_inner_product, mul_sub, ← steiner_inner,
    mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0), real_inner_comm, sub_self]
  all_goals exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

theorem centered_iff (hd : 0 < d) (K : EBody d) : Centered K ↔ steiner K = 0 := by
  constructor
  · intro h
    by_contra hn
    have he := h (unitDir hn)
    rw [first_projection_support hd] at he
    change ⟪steiner K, direction (steiner K)⟫ = 0 at he
    rw [direction, real_inner_smul_right, real_inner_self_eq_norm_sq] at he
    have := norm_pos_iff.mpr hn
    exact (by positivity : 0 < ‖steiner K‖⁻¹ * ‖steiner K‖ ^ 2).ne' he
  · intro h u
    rw [first_projection_support hd, h, inner_zero_left]

end HeineShephard.Curvature
