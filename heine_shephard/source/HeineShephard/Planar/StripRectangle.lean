module

public import HeineShephard.Planar.StripMinimum

/-! Two independent probes. Minkowski interpolation between a diagonal and the rectangle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory OAI.Paper092 VolumePolynomials
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace HeineShephard.Planar.Probes
open Plucker

def rectangle (x y : ℝ) := para (x,0) (0,y)
def diagonal (x y : ℝ) := PlanarCorner.segmentBody (x,y)

def between (x y t : ℝ) := (1-t) • diagonal x y + t • rectangle x y

variable {x y t a : ℝ}

theorem diagonal_widths (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M (diagonal x y) U = x ∧ M (diagonal x y) V = y ∧ M (diagonal x y) (diagonal x y) = 0 := by
  simp [diagonal,U,V,M_seg_seg,determinant,abs_of_nonneg hx,abs_of_nonneg hy,mul_comm]

theorem rectangle_widths (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M (rectangle x y) U = x ∧ M (rectangle x y) V = y ∧ M (rectangle x y) (rectangle x y) = 2*x*y := by
  have h := para_values (x,0) (0,y)
  simp only [abs_of_nonneg hx,abs_of_nonneg hy,abs_zero,add_zero,zero_add,determinant,
    zero_mul,sub_zero,abs_of_nonneg (mul_nonneg hx hy)] at h
  exact ⟨h.1.1,h.1.2.1,h.2.trans (by ring)⟩

theorem rectangle_diagonal (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M (rectangle x y) (diagonal x y) = 2*x*y := by
  simp only [rectangle,diagonal,para,M_add,M_seg_seg,determinant,zero_mul,sub_zero,zero_sub,
    abs_neg,mul_comm y x,abs_of_nonneg (mul_nonneg hx hy)]
  ring

theorem between_values (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Icc 0 1) :
    M (between x y t) U = x ∧ M (between x y t) V = y ∧
    M (between x y t) (between x y t) = 2*x*y*t*(2-t) := by
  have h (A) : M (between x y t) A =
      (1-t)*M (diagonal x y) A + t*M (rectangle x y) A := by
    rw [between,M_add,M_scale _ _ (sub_nonneg.mpr ht.2),M_scale _ _ ht.1]
  obtain ⟨hd,hd',hd''⟩ := diagonal_widths hx hy
  obtain ⟨hr,hr',hr''⟩ := rectangle_widths hx hy
  refine ⟨by rw [h,hd,hr]; ring,by rw [h,hd',hr']; ring,?_⟩
  rw [h,M_comm (diagonal x y),M_comm (rectangle x y),h,h,hd'',hr'',
    M_comm (diagonal x y) (rectangle x y),rectangle_diagonal hx hy]
  ring

theorem between_attains (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ∈ Icc 0 (2*x*y)) :
    ∃ t ∈ Icc (0:ℝ) 1, M (between x y t) U = x ∧ M (between x y t) V = y ∧
      M (between x y t) (between x y t) = a := by
  let f (s : ℝ) := 2*x*y*s*(2-s)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨t,ht,hv⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
    (show a ∈ Icc (f 0) (f 1) by norm_num [f]; exact ha)
  obtain ⟨hu,hw,he⟩ := between_values hx hy ht
  exact ⟨t,ht,hu,hw,he.trans hv⟩

end HeineShephard.Planar.Probes
