module

public import HeineShephard.Planar.ProbeBounds

/-! # Three canonical widths of a triangle -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory OAI.Paper092
open VolumePolynomials VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Probes
open Plucker

def U := PlanarCorner.segmentBody (0,1)
def V := PlanarCorner.segmentBody (-1,0)
def W := PlanarCorner.segmentBody (-1,1)

/-- Widths in the coordinates X, Y, X+Y, and doubled area. -/
def Witness (x y z a : ℝ) : Prop :=
  ∃ A : PlanarBody, M A U = x ∧ M A V = y ∧ M A W = z ∧ M A A = a

theorem right_one : rightTriangle 1 1 = unitTriangle := by
  apply ConvexBody.ext
  rw [rightTriangle, coe_mapBody]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x,hx,by simp⟩

theorem unit_doubled_area : M unitTriangle unitTriangle = 1 := by
  rw [M, unitTriangle_mixedArea]
  have hr (l : Point →L[ℝ] ℝ) :
      SupportGeometry.support (unitTriangle : Set Point) l =
        max 0 (max (l (1,0)) (l (0,1))) := by
    rw [← right_one, rightTriangle_support, one_mul, one_mul]
  norm_num [hr, normal_apply]

theorem tri_sup (a b u : Point) :
    edgeSupport (mapBody (frame a b) unitTriangle) u =
      max 0 (max (normal u a) (normal u b)) := by
  rw [edgeSupport, support_mapBody, ← right_one, rightTriangle_support]
  simp [frame_apply]

def osc (u v : ℝ) := max 0 (max u v) + max 0 (max (-u) (-v))

theorem tri_probe (a b u : Point) :
    M (mapBody (frame a b) unitTriangle) (segmentBody u) = osc (normal u a) (normal u b) := by
  rw [M_seg, tri_sup, tri_sup, normal_neg, neg_apply, neg_apply]
  rfl

theorem tri_area (a b : Point) :
    M (mapBody (frame a b) unitTriangle) (mapBody (frame a b) unitTriangle) =
      |determinant a b| := by
  rw [M, mixedArea_mapBody, frame_det, mul_left_comm,
    show 2 * mixedArea volume unitTriangle unitTriangle = 1 from unit_doubled_area, mul_one]

theorem triangle (a b : Point) :
    Witness (osc a.1 b.1) (osc a.2 b.2) (osc (a.1+a.2) (b.1+b.2)) |determinant a b| := by
  refine ⟨mapBody (frame a b) unitTriangle, ?_, ?_, ?_, tri_area _ _⟩
  all_goals simp [U,V,W,tri_probe,normal_apply,sub_eq_add_neg,add_comm]

theorem osc_swap (u v : ℝ) : osc u v = osc v u := by unfold osc; rw [max_comm u v,max_comm (-u)]

theorem osc_neg (u v : ℝ) : osc (-u) (-v) = osc u v := by simp [osc,add_comm]

theorem osc_order {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : osc u v = v := by
  rw [osc, max_eq_right hv, max_eq_right (hu.trans hv), max_eq_left (neg_le_neg hv),
    max_eq_left (neg_nonpos.mpr hu), add_zero]

theorem osc_span {u v : ℝ} (hu : u ≤ 0) (hv : 0 ≤ v) : osc u v = v-u := by
  rw [osc, max_eq_right (hu.trans hv), max_eq_right hv, max_eq_left (neg_le_neg (hu.trans hv)),
    max_eq_right (neg_nonneg.mpr hu), sub_eq_add_neg]

variable {p q r : ℝ}

theorem triangle_center (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Witness (q+r) (p+r) (p+q) (S p q r) := by
  have h := triangle (q+r,-r) (q,p)
  dsimp only at h
  rw [osc_swap, osc_order hq (le_add_of_nonneg_right hr), osc_span (neg_nonpos.mpr hr) hp,
    sub_neg_eq_add, show q+r + -r = q by ring, add_comm q p, osc_order hq (le_add_of_nonneg_left hp),
    show determinant (q+r,-r) (q,p) = S p q r by unfold determinant S; ring,
    abs_of_nonneg (by unfold S; positivity)] at h
  exact h

theorem triangle_x {x y z : ℝ} (hy : 0 ≤ y)
    (hxy : y ≤ x) (hxz : z ≤ x) (ht : x ≤ y+z) : Witness x y z (x*(y+z-x)) := by
  have h := triangle (x,-y) (x,z-x)
  dsimp only at h
  rw [osc_order (hy.trans hxy) le_rfl, show z-x = -(x-z) by ring, osc_neg,
    osc_swap y (x-z), osc_order (sub_nonneg.mpr hxz) (by linarith : x-z ≤ y),
    show x + -y = x-y by ring, show x + -(x-z) = z by ring,
    osc_order (sub_nonneg.mpr hxy) (by linarith : x-y ≤ z),
    show determinant (x,-y) (x,-(x-z)) = x*(y+z-x) by unfold determinant; ring,
    abs_of_nonneg (mul_nonneg (hy.trans hxy) (sub_nonneg.mpr ht))] at h
  exact h

theorem triangle_y {x y z : ℝ} (hx : 0 ≤ x)
    (hyx : x ≤ y) (hyz : z ≤ y) (ht : y ≤ x+z) : Witness x y z (y*(x+z-y)) := by
  have h := triangle (-x,y) (z-y,y)
  dsimp only at h
  rw [osc_order (hx.trans hyx) le_rfl, show z-y = -(y-z) by ring, osc_neg,
    osc_swap x (y-z), osc_order (sub_nonneg.mpr hyz) (by linarith : y-z ≤ x),
    show -x+y = y-x by ring, show -(y-z)+y = z by ring,
    osc_order (sub_nonneg.mpr hyx) (by linarith : y-x ≤ z),
    show determinant (-x,y) (-(y-z),y) = -(y*(x+z-y)) by unfold determinant; ring, abs_neg,
    abs_of_nonneg (mul_nonneg (hx.trans hyx) (sub_nonneg.mpr ht))] at h
  exact h

theorem triangle_z {x y z : ℝ} (hx : 0 ≤ x)
    (hzx : x ≤ z) (hzy : y ≤ z) (ht : z ≤ x+y) : Witness x y z (z*(x+y-z)) := by
  have h := triangle (x,z-x) (z-y,y)
  dsimp only at h
  rw [osc_swap x (z-y), osc_order (sub_nonneg.mpr hzy) (by linarith : z-y ≤ x),
    osc_order (sub_nonneg.mpr hzx) (by linarith : z-x ≤ y),
    show x+(z-x) = z by ring, show z-y+y = z by ring, osc_order (hx.trans hzx) le_rfl,
    show determinant (x,z-x) (z-y,y) = z*(x+y-z) by unfold determinant; ring,
    abs_of_nonneg (mul_nonneg (hx.trans hzx) (sub_nonneg.mpr ht))] at h
  exact h

end HeineShephard.Planar.Probes
