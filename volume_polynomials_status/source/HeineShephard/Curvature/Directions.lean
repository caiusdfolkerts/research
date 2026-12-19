module

public import HeineShephard.Curvature.Minors
public import PaperLib.Geometry.Convex.MixedVolume.SupportCalculus

/-!
# The support functions on the sphere

We use the ordinary inner support function and its unique extension by
positive homogeneity. Boundedness by the normalized radius is a statement
about the body itself.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial Metric Filter Set
open scoped Topology RealInnerProductSpace


abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev EBody (d : ℕ) := ConvexBody (Euclid d)
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Euclid d) 1

variable {n d : ℕ}

def AdmissibleAt (p : MvPolynomial (Fin d) ℝ) (u : Fin d → ℝ) : Prop :=
  0 ≤ eval u p ∧ eval u p ≤ (radius d : ℝ) ∧ (curvatureAt p u).PosSemidef

def Admissible (p : MvPolynomial (Fin d) ℝ) : Prop := ∀ u : Sphere d, AdmissibleAt p u.val

def direction (x : Euclid d) : Euclid d := ‖x‖⁻¹ • x

theorem direction_norm {x : Euclid d} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

def unitDir {x : Euclid d} (hx : x ≠ 0) : Sphere d :=
  ⟨direction x, mem_sphere_zero_iff_norm.mpr (direction_norm hx)⟩

theorem direction_sphere (u : Sphere d) : direction u.val = u.val := by
  rw [direction, norm_eq_of_mem_sphere u, inv_one, one_smul]

theorem sphere_ne_zero (u : Sphere d) : u.val ≠ 0 := by
  intro h
  have he := norm_eq_of_mem_sphere u
  rw [h, norm_zero] at he
  exact zero_ne_one he

theorem norm_mul_direction (x : Euclid d) : ‖x‖ • direction x = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem direction_smul {r : ℝ} (hr : 0 < r) (x : Euclid d) : direction (r • x) = direction x := by
  rw [direction, direction, norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-- The extension p̃(x) = ‖x‖p(x/‖x‖), with value zero at zero. -/
def extension (p : MvPolynomial (Fin d) ℝ) (x : Euclid d) : ℝ :=
  ‖x‖ * eval (direction x) p

@[simp]
theorem extension_zero (p : MvPolynomial (Fin d) ℝ) : extension p 0 = 0 := by
  simp [extension]

@[simp]
theorem extension_sphere (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) :
    extension p u.val = eval u.val p := by
  rw [extension, direction_sphere, norm_eq_of_mem_sphere u, one_mul]

theorem extension_hom (p : MvPolynomial (Fin d) ℝ) (x : Euclid d) (r : ℝ) (hr : 0 ≤ r) :
    extension p (r • x) = r * extension p x := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  rw [extension, extension, direction_smul h, norm_smul, Real.norm_of_nonneg hr, mul_assoc]

/-- Realization of a polynomial on the entire sphere as a support function. -/
def Supports (K : EBody d) (p : MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ u : Sphere d, K.innerSupportFun u.val = eval u.val p

theorem support_direction (K : EBody d) (x : Euclid d) :
    K.innerSupportFun x = ‖x‖ * K.innerSupportFun (direction x) := by
  rw [← K.innerSupportFun_smul_of_nonneg _ (norm_nonneg _), norm_mul_direction]

theorem supports_iff (K : EBody d) (p : MvPolynomial (Fin d) ℝ) :
    Supports K p ↔ K.innerSupportFun = extension p := by
  constructor
  · intro h
    funext x
    by_cases hx : x = 0
    · simp [hx, ConvexBody.innerSupportFun_zero]
    rw [support_direction K x, extension]
    exact congrArg _ (h (unitDir hx))
  · intro h u
    rw [h, extension_sphere]

theorem Supports.unique {K L : EBody d} {p : MvPolynomial (Fin d) ℝ}
    (hK : Supports K p) (hL : Supports L p) : K = L := by
  rw [ConvexBody.eq_iff_innerSupportFun_eq, (supports_iff _ _).mp hK, (supports_iff _ _).mp hL]

def WithinRadius (K : EBody d) : Prop :=
  (0 : Euclid d) ∈ K ∧ (K : Set (Euclid d)) ⊆ closedBall 0 (radius d : ℝ)

theorem radius_nonneg (d : ℕ) : 0 ≤ (radius d : ℝ) := by
  unfold radius
  positivity

theorem WithinRadius.support {K : EBody d} (hK : WithinRadius K) (u : Sphere d) :
    0 ≤ K.innerSupportFun u.val ∧ K.innerSupportFun u.val ≤ (radius d : ℝ) := by
  constructor
  · simpa using K.inner_le_innerSupportFun u.val hK.1
  · apply K.innerSupportFun_le_iff.mpr
    intro x hx
    exact (real_inner_le_norm x u.val).trans (by
      rw [norm_eq_of_mem_sphere u, mul_one]
      exact mem_closedBall_zero_iff.mp (hK.2 hx))

theorem withinRadius_iff (K : EBody d) :
    WithinRadius K ↔ ∀ u : Sphere d,
      0 ≤ K.innerSupportFun u.val ∧ K.innerSupportFun u.val ≤ (radius d : ℝ) := by
  refine ⟨WithinRadius.support, fun h => ⟨?_, ?_⟩⟩
  · change (0 : Euclid d) ∈ (K : Set (Euclid d))
    rw [K.coe_eq_halfspaces]
    intro x
    rw [inner_zero_left]
    by_cases hx : x = 0
    · simp [hx, ConvexBody.innerSupportFun_zero]
    rw [support_direction K x]
    exact mul_nonneg (norm_nonneg _) (h (unitDir hx)).1
  · intro x hx
    rw [mem_closedBall_zero_iff]
    by_cases he : x = 0
    · simpa [he] using radius_nonneg d
    have hb := (K.inner_le_innerSupportFun (direction x) hx).trans (h (unitDir he)).2
    rw [direction, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he), one_mul] at hb
    exact hb

theorem abs_support_sub_le {K : EBody d} {R : ℝ}
    (h : (K : Set (Euclid d)) ⊆ closedBall 0 R) (u v : Euclid d) :
    |K.innerSupportFun u - K.innerSupportFun v| ≤ R * ‖u - v‖ := by
  have hd (x y : Euclid d) : K.innerSupportFun x - K.innerSupportFun y ≤ R * ‖x - y‖ := by
    obtain ⟨z, hz, he⟩ := K.exists_mem_inner_eq_innerSupportFun x
    rw [← he]
    refine (sub_le_sub_left (K.inner_le_innerSupportFun y hz) _).trans ?_
    rw [← inner_sub_right]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (h hz)) (norm_nonneg _))
  exact abs_sub_le_iff.mpr ⟨hd u v, (norm_sub_rev u v) ▸ hd v u⟩

theorem continuous_support (K : EBody d) : Continuous K.innerSupportFun := by
  obtain ⟨R, h⟩ := K.isBounded.subset_closedBall (0 : Euclid d)
  refine (LipschitzWith.of_dist_le_mul (K := R.toNNReal) fun u v => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_support_sub_le h u v).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal R) (norm_nonneg _))

end HeineShephard.Curvature
