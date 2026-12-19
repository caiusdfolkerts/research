module

public import HeineShephard.Planar.StripHexagon

/-! An explicit minimizing triangle or parallelogram touches each of its six supporting lines. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory OAI.Paper092 VolumePolynomials
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace HeineShephard.Planar.Probes
open Plucker

def para (a b : Point) := PlanarCorner.segmentBody a + PlanarCorner.segmentBody b

theorem para_values (a b : Point) :
    ThreeWidths (para a b) (|a.1|+|b.1|) (|a.2|+|b.2|) (|a.1+a.2|+|b.1+b.2|) ∧
    M (para a b) (para a b) = 2 * |determinant a b| := by
  constructor
  · unfold ThreeWidths para
    simp [U,V,W,M_add,M_seg_seg,determinant,sub_eq_add_neg]
  · rw [para,M_add,M_comm _ (_+_),M_add,M_comm _ (_+_),M_add]
    simp only [M_seg_seg,det_swap b a,abs_neg]
    have hz (x : Point) : determinant x x = 0 := by unfold determinant; ring
    rw [hz,hz,abs_zero]
    ring

def Candidate (p q r a : ℝ) : Prop :=
  ∃ A : PlanarBody, ((∃ u v, A = mapBody (frame u v) unitTriangle) ∨ (∃ u v, A = para u v)) ∧
    ThreeWidths A (q+r) (p+r) (p+q) ∧ M A A = a

variable {p q r : ℝ}

theorem center_candidate (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Candidate p q r (S p q r) := by
  let a : Point := (q+r,-r)
  let b : Point := (q,p)
  refine ⟨mapBody (frame a b) unitTriangle,Or.inl ⟨_,_,rfl⟩,?_,?_⟩
  · simp only [ThreeWidths,U,V,W,tri_probe,normal_apply,a,b,one_mul,zero_mul,
      neg_mul,sub_zero,zero_sub,neg_neg,sub_neg_eq_add]
    rw [zero_add,osc_swap,osc_order hq (le_add_of_nonneg_right hr),osc_span (neg_nonpos.mpr hr) hp,
      sub_neg_eq_add,add_sub_cancel_right,add_comm q p,osc_order hq (le_add_of_nonneg_left hp)]
    exact ⟨rfl,rfl,rfl⟩
  · rw [tri_area,show determinant a b = S p q r by unfold a b determinant S; ring,
      abs_of_nonneg (by unfold S; positivity)]

theorem para_candidate (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Candidate p q r (2*p*(q+r)) ∧ Candidate p q r (2*q*(p+r)) ∧ Candidate p q r (2*r*(p+q)) := by
  refine ⟨⟨_,.inr ⟨(q+r,-r),(0,p),rfl⟩,?_⟩,⟨_,.inr ⟨(-r,p+r),(q,0),rfl⟩,?_⟩,
    ⟨_,.inr ⟨(q,p),(r,-r),rfl⟩,?_⟩⟩
  · have h := para_values (q+r,-r) (0,p)
    simp only [abs_of_nonneg hp,abs_of_nonneg (add_nonneg hq hr),abs_neg,abs_zero,
      abs_of_nonneg hr,add_zero,zero_add,add_neg_cancel_right,abs_of_nonneg hq,
      add_comm q p,add_comm r p,determinant,mul_zero,sub_zero,
      abs_of_nonneg (mul_nonneg (add_nonneg hq hr) hp)] at h
    exact ⟨h.1,h.2.trans (by ring)⟩
  · have h := para_values (-r,p+r) (q,0)
    rw [show determinant (-r,p+r) (q,0) = -((p+r)*q) by unfold determinant; ring] at h
    simp only [abs_of_nonneg hq,abs_of_nonneg (add_nonneg hp hr),abs_neg,abs_zero,
      abs_of_nonneg hr,add_zero,show -r+(p+r) = p by ring,abs_of_nonneg hp,
      add_comm r q,abs_of_nonneg (mul_nonneg (add_nonneg hp hr) hq)] at h
    exact ⟨h.1,h.2.trans (by ring)⟩
  · have h := para_values (q,p) (r,-r)
    rw [show determinant (q,p) (r,-r) = -(r*(p+q)) by unfold determinant; ring] at h
    simp only [abs_of_nonneg hq,abs_of_nonneg hp,abs_neg,abs_zero,abs_of_nonneg hr,
      add_zero,add_neg_cancel,add_comm q p,abs_of_nonneg (add_nonneg hp hq),
      abs_of_nonneg (mul_nonneg hr (add_nonneg hp hq))] at h
    exact ⟨h.1,h.2.trans (by ring)⟩

theorem minimizer (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Candidate p q r (lower p q r) := by
  unfold lower
  obtain ⟨h₁,h₂,h₃⟩ := para_candidate hp hq hr
  rcases min_choice (S p q r) (min (2*p*(q+r)) (min (2*q*(p+r)) (2*r*(p+q)))) with h|h
  · rw [h]; exact center_candidate hp hq hr
  rw [h]
  rcases min_choice (2*p*(q+r)) (min (2*q*(p+r)) (2*r*(p+q))) with h|h
  · rw [h]; exact h₁
  rw [h]
  rcases min_choice (2*q*(p+r)) (2*r*(p+q)) with h|h
  · rw [h]; exact h₂
  · rw [h]; exact h₃

end HeineShephard.Planar.Probes
