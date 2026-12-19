module

public import HeineShephard.Planar.ThreeSegments

/-! Supporting strips and area bounds for arbitrary compact convex sets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory OAI.Paper092 VolumePolynomials
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace HeineShephard.Planar.Probes
open Plucker

/-- Supporting strips in the coordinates X, Y, X+Y. The offset is left free. -/
def Touches (A : PlanarBody) (f : Point → ℝ) (a l : ℝ) :=
  (∀ v ∈ A, f v ∈ Icc a (a+l)) ∧ (∃ v ∈ A, f v = a) ∧ (∃ v ∈ A, f v = a+l)

def ThreeWidths (A : PlanarBody) (x y z : ℝ) :=
  M A U = x ∧ M A V = y ∧ M A W = z

variable {A : PlanarBody} {x y z p q r : ℝ}

theorem support_strip (A : PlanarBody) (e : Point) :
    Touches A (normal e) (-edgeSupport A (-e)) (M A (segmentBody e)) := by
  obtain ⟨a,ha,ha'⟩ := hit A (-e)
  obtain ⟨b,hb,hb'⟩ := hit A e
  unfold Hits at ha' hb'
  rw [normal_neg,neg_apply] at ha'
  rw [M_seg]
  refine ⟨fun v hv => ?_,⟨a,ha,by linarith⟩,⟨b,hb,by linarith⟩⟩
  have hl := normal_le hv (-e)
  rw [normal_neg,neg_apply] at hl
  exact ⟨by linarith,by linarith [normal_le hv e]⟩

theorem ThreeWidths.supports (h : ThreeWidths A x y z) :
    ∃ a b c, Touches A Prod.fst a x ∧ Touches A Prod.snd b y ∧
      Touches A (fun v => v.1+v.2) c z := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨-edgeSupport A (-(0,1)),-edgeSupport A (-(-1,0)),-edgeSupport A (-(-1,1)),?_,?_,?_⟩
  · simpa only [U,show (normal (0,1) : Point → ℝ) = Prod.fst from
      funext fun v => by simp [normal_apply]] using support_strip A (0,1)
  · simpa only [V,show (normal (-1,0) : Point → ℝ) = Prod.snd from
      funext fun v => by simp [normal_apply]] using support_strip A (-1,0)
  · simpa only [W,show (normal (-1,1) : Point → ℝ) = fun v => v.1+v.2 from
      funext fun v => by simp [normal_apply]] using support_strip A (-1,1)

/-- Bounds on the doubled area of any body with the three prescribed widths. -/
theorem ThreeWidths.bounds (h : ThreeWidths A (q+r) (p+r) (p+q)) :
    lower p q r ≤ M A A ∧ M A A ≤ 2*S p q r := by
  let K : Tuple 4 := ![W,V,U,A]
  let B : Mat 4 := Matrix.of fun i j => M (K i) (K j)
  have hr : Realized B :=
    realize_scaled K (fun _ => 1) 1 (fun _ => zero_le_one) zero_le_one
      (fun _ _ => by simp [B])
  have hn : Nonnegative B := fun _ _ => M_nonneg _ _
  have hz : ThreeProbes B := ⟨M_WW,M_VV,M_UU⟩
  have hD : D B = 1 := by norm_num [D,B,K,M_WV,M_WU,M_VU]
  have hx : X B = q+r := by
    change M W V * M U A = q+r
    rw [M_WV,one_mul,M_comm,h.1]
  have hy : Y B = p+r := by
    change M W U * M V A = p+r
    rw [M_WU,one_mul,M_comm,h.2.1]
  have hw : Z B = p+q := by
    change M W A * M V U = p+q
    rw [M_VU,mul_one,M_comm,h.2.2]
  have hh := (bounds_iff hx hy hw).mp (hr.probe_bounds hn (hD.symm ▸ zero_lt_one) hz)
  rw [hD, one_mul] at hh
  exact hh

end HeineShephard.Planar.Probes
