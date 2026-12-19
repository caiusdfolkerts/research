module

public import HeineShephard.Planar.ProbeBounds

/-! # A chord proof of the three-width lower bound -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset MeasureTheory
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Probes
open Plucker

variable {A : PlanarBody} {u v a b : Point} {p q r : ℝ}

theorem normal_sum (u v a : Point) : normal (u+v) a = normal u a + normal v a := by
  simp only [normal_apply, Prod.fst_add, Prod.snd_add]
  ring

theorem det_projected (ha : Polygon A) (u v : Point) (ha' : Chord A a) (hb' : Chord A b) :
    normal u a * normal v b - normal v a * normal u b ≤ |determinant u v| * M A A := by
  have he : normal u a * normal v b - normal v a * normal u b =
      determinant u v * determinant a b := by
    simp only [normal_apply, determinant]
    ring
  rw [he]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (det_chords ha ha' hb') (abs_nonneg _)))

theorem three_chords (h : Polygon A) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu : M A (segmentBody u) = q+r) (hv : M A (segmentBody v) = p+r)
    (hw : M A (segmentBody (u+v)) = p+q) :
    lower p q r ≤ |determinant u v| * M A A := by
  obtain ⟨a,ha,ha'⟩ := extreme_chord A u
  obtain ⟨b,hb,hb'⟩ := extreme_chord A v
  obtain ⟨c,hc,hc'⟩ := extreme_chord A (u+v)
  rw [hu] at ha'
  rw [hv] at hb'
  rw [hw, normal_sum] at hc'
  have hca : normal v c = p+q-normal u c := by linarith only [hc']
  have hua := ha.upper (u+v)
  have hub := hb.upper (u+v)
  rw [hw, normal_sum, ha'] at hua
  rw [hw, normal_sum, hb'] at hub
  have hlo (d) (hd : Chord A d) : -(q+r) ≤ normal u d ∧ -(p+r) ≤ normal v d :=
    ⟨by rw [← hu]; exact hd.lower _, by rw [← hv]; exact hd.lower _⟩
  refine chord_estimate (a := normal v a + r) (b := normal u b + r)
    (c := normal u c - q) hp hq hr ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> linarith only [hua,(hlo a ha).2]
  · constructor <;> linarith only [hub,(hlo b hb).1]
  · have huc := hc.upper u
    have hvc := hc.upper v
    rw [hu] at huc
    rw [hv] at hvc
    constructor <;> linarith only [huc,hvc,hc']
  · have hh := det_projected h u v ha hb
    rw [ha',hb'] at hh
    unfold S
    linarith only [hh]
  · have hh := det_projected h u v ha hc
    rw [ha',hca] at hh
    unfold S
    linarith only [hh]
  · have hh := det_projected h u v hc hb
    rw [hb',hca] at hh
    unfold S
    linarith only [hh]

variable {B : Mat 4}

set_option maxHeartbeats 800000 in
theorem probe_det (hb : B.IsSymm) (h : ThreeProbes B) :
    B.det = 2 * D B * B 3 3 - Q B := by
  obtain ⟨h0,h1,h2⟩ := h
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl, h0,h1,h2, symm_entry hb 1 0, symm_entry hb 2 0, symm_entry hb 2 1,
    symm_entry hb 3 0, symm_entry hb 3 1, symm_entry hb 3 2, D, Q, X, Y, Z]
  ring

end HeineShephard.Planar.Probes
