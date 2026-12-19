module

public import HeineShephard.Planar.ProbeWitness
public import HeineShephard.Planar.ProbeNecessity

/-! # Heine's three-segment criterion with three nonparallel probes -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar
open Plucker

namespace Probes

theorem realize_scaled {n : ℕ} {B : Mat n} (K : Tuple n) (w : Vec n) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t)
    (h : ∀ i j, B i j = t*w i*w j*M (K i) (K j)) : Realized B := by
  let L := frame (2*t,0) (0,1)
  have hl : |LinearMap.det L.toLinearMap| = 2*t := by
    unfold L
    rw [frame_det]
    simp [determinant, abs_of_nonneg ht]
  refine ⟨fun i => mapBody L (w i • K i), ?_⟩
  ext i j
  rw [mixedMatrix_apply, h, mixedArea_mapBody, hl, mixedArea_smul_left _ _ _ (hw i),
    mixedArea_smul_right _ _ _ (hw j), M]
  ring

variable {B : Mat 4}

set_option maxHeartbeats 900000 in
theorem realize (hb : B.IsSymm) (hn : Nonnegative B) (hd : 0 < D B)
    (hz : ThreeProbes B) (h : Witness (X B) (Y B) (Z B) (D B * B 3 3)) : Realized B := by
  obtain ⟨A,ha,hb',hc,he⟩ := h
  obtain ⟨h0,h1,h2⟩ := hz
  obtain ⟨hp,hq,hr⟩ := D_pos hn hd
  have ha' := (M_comm U A).trans ha
  have hb'' := (M_comm V A).trans hb'
  have hc' := (M_comm W A).trans hc
  apply realize_scaled ![W,V,U,A] ![(B 1 2)⁻¹,(B 0 2)⁻¹,(B 0 1)⁻¹,(D B)⁻¹] (D B) _ hd.le
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M_UU,M_UV,M_UW,M_VU,M_VV,M_VW,M_WU,M_WV,M_WW,ha,hb',hc,he,ha',hb'',hc',
        h0,h1,h2,symm_entry hb 1 0,symm_entry hb 2 0,symm_entry hb 2 1,
        symm_entry hb 3 0,symm_entry hb 3 1,symm_entry hb 3 2, X,Y,Z,D] <;> field_simp
  · intro i
    fin_cases i <;> simp <;> positivity

end Probes

variable {B : Mat 4}

theorem probe_realize (hb : B.IsSymm) (hn : Nonnegative B) (hz : ThreeProbes B)
    (hd : 0 < D B) (ht : Triangle B) (h : ProbeBounds B) : Realized B := by
  obtain ⟨p,q,r,hp,hq,hr,hx,hy,hw⟩ := Probes.split ht
  obtain ⟨hl,hu⟩ := (Probes.bounds_iff hx hy hw).mp h
  apply Probes.realize hb hn hd hz
  rw [hx,hy,hw]
  exact Probes.attainable hp hq hr hl hu

/-- Heine's three-segment criterion, §3.2 page 10. -/
theorem three_segments (hb : B.IsSymm) (hn : Nonnegative B) (hz : ThreeProbes B)
    (hd : 0 < D B) : IsMixedArea B ↔ Triangle B ∧ ProbeBounds B := by
  rw [isMixedArea_iff_matrix hb]
  change Realized B ↔ _
  exact ⟨fun h => ⟨h.triangle,h.probe_bounds hn hd hz⟩,
    fun h => probe_realize hb hn hz hd h.1 h.2⟩

end HeineShephard.Planar
