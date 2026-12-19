module

public import HeineShephard.Arithmetic.Slide

/-!
# The shear section of the four-body volume locus

The two reference segments force the unit shear once the common area
exceeds one half. The other possible sign would put the planar body in
a parallelogram of area one half.
-/

@[expose] public section
noncomputable section

open VolumePolynomials MeasureTheory

namespace HeineShephard.Arithmetic

theorem area_bound (K : K2) : area K ≤ breadth K xAxis * ht K := by
  have h : (K : Set P2) ⊆
      (xAxis '' (K : Set P2)) ×ˢ (yAxis '' (K : Set P2)) := by
    intro x hx
    exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
  have hc := (K.isCompact.image xAxis.continuous).prod (K.isCompact.image yAxis.continuous)
  have hm := measureReal_mono (μ := volume) h hc.measure_lt_top.ne
  rw [measureReal_def, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul] at hm
  rw [← breadth_volume,ht,← breadth_volume]
  exact hm

theorem opposite_bound (K : K2) (a : ℝ) :
    2 * area K ≤ breadth K (detDir (-a, 2)) * ht K := by
  let f := (PlanarExtrusion.frameMap (-2,0) (-a,1)).toContinuousLinearMap
  have hd : LinearMap.det f.toLinearMap = -2 := by
    change LinearMap.det (PlanarExtrusion.frameMap _ _) = _
    rw [PlanarExtrusion.frameMap_det]
    simp [PlanarExtrusion.determinant]
  have hx : xAxis.comp f = detDir (-a,2) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [f,PlanarExtrusion.frameMap]
    ring
  have hy : yAxis.comp f = yAxis := by
    apply ContinuousLinearMap.ext
    intro x
    simp [f,PlanarExtrusion.frameMap]
  have h := area_bound (mapBody f K)
  rw [area_map, hd, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2), ht, breadth_map,
    breadth_map, hx, hy] at h
  exact h

namespace Shear

def R : P2 →L[ℝ] P2 := tilt 1 1

@[simp] theorem R_apply (x : P2) : R x = (x.1+x.2,x.2) := by simp [R]

def shear (K : K2) : K2 := mapBody R K
def mixed (K : K2) : ℝ := PlanarMixedForm.mixedArea volume K (shear K)

theorem polar_eq (K : K2) : polar K (shear K) = 2 * mixed K := rfl

def coordinates : Fin 4 ≃ Label Unit Unit where
  toFun := ![.B (),.C (),.S (),.I]
  invFun
    | .B _ => 0
    | .C _ => 1
    | .S _ => 2
    | .I => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by cases i <;> rfl

def diagram (A V : ℝ) : Diagram Unit Unit ℝ where
  q := 1
  label _ := 1
  height _ := 1
  mix _ _ := 2*A
  breadth _ _ := 1
  cross _ _ _ := 2*V

def H (A V : ℝ) : Coefficients 4 3 := cubic coordinates (diagram A V).table

theorem H_squarefree (A V : ℝ) : SquarefreeAt 3 (H A V) :=
  Diagram.squarefree (D := diagram A V) (fun _ _ => rfl) coordinates

theorem data_iff (A V : ℝ) (K : K2) :
    (diagram A V).Data (fun _ => K) ↔ ht K = 1 ∧ area K = A ∧ mixed K = V := by
  constructor
  · intro h
    have ha : 2*A = polar K K := h.m () ()
    have hv : 2*V = polar K (shear K) := h.x () () ()
    rw [polar_self] at ha
    rw [polar_eq] at hv
    exact ⟨(h.h ()).symm,by linarith,by linarith⟩
  · rintro ⟨hh,ha,hv⟩
    refine ⟨fun _ => hh.symm,?_,?_,?_⟩
    · intro i j
      change 2*A = polar K K
      rw [polar_self,ha]
    · intro i j
      change 1 = breadth K (detDir (-1,1-1))
      rw [sub_self,detDir_horizontal,hh]
      norm_num
    · intro i a j
      change 2*V = polar K (shear K)
      rw [polar_eq,hv]

theorem orientation {A V : ℝ} (hA : 1/2 < A)
    {B C : Unit → K2} {a b : Unit → ℝ}
    (hf : (diagram A V).Fits (place B C a b)) (hb : ∀ i, |b i| = 1) :
    b = (fun _ => 1) ∧ |a ()| = 1 := by
  have hp : 0 < (diagram A V).mix () () := by change 0 < 2*A; linarith
  have hh : ht (C ()) = 1 := hf.height_C hp ()
  have hw : breadth (C ()) (detDir (-a (),1-b ())) = 1 := hf.width_C () ()
  rcases (abs_eq (zero_le_one : (0:ℝ) ≤ 1)).mp (hb ()) with h|h
  · rw [h,sub_self,detDir_horizontal,abs_neg,hh,mul_one] at hw
    exact ⟨by funext i; exact h, hw⟩
  · have ha : polar (C ()) (C ()) = 2*A := hf.CC () ()
    rw [polar_self] at ha
    rw [h,show (1:ℝ)- -1 = 2 by norm_num] at hw
    have ht := opposite_bound (C ()) (a ())
    rw [hw,hh] at ht
    linarith

/-- Lemma 6.2 with the literal area, vertical width, and mixed area
against the linear image under (x,y) ↦ (x+y,y). -/
theorem section_iff {A V : ℝ} (hA : 1/2 < A) :
    H A V ∈ VolumeLocus 4 3 ↔
      ∃ K : K2, ht K = 1 ∧ area K = A ∧ mixed K = V := by
  constructor
  · intro h
    have hp : 0 < (diagram A V).mix () () := by change 0 < 2*A; linarith
    obtain ⟨B,C,a,b,hf,hb⟩ := Diagram.normalized (D := diagram A V) coordinates
      (fun _ _ => rfl) hp zero_lt_one h
    obtain ⟨rfl,ha⟩ := orientation hA hf hb
    obtain ⟨B',C',h'⟩ := hf.move (a ()) 0 ha
    have eq : (fun i => a () * a i + 0 * ((1:ℝ)-1)) = fun _ => (1:ℝ) := by
      funext i
      cases i
      have hx := congrArg (fun x : ℝ => x^2) ha
      simpa [sq_abs, ← pow_two] using hx
    rw [eq] at h'
    exact ⟨B' (), (data_iff A V _).mp (h'.data hp)⟩
  · rintro ⟨K,hK⟩
    exact Diagram.data_locus coordinates (D := diagram A V) le_rfl ((data_iff A V K).mpr hK)

end Shear

end HeineShephard.Arithmetic
