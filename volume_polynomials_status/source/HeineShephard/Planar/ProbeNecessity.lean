module

public import HeineShephard.Planar.ProbeChords

/-! # Necessity of Heine's inequalities for three probes -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar

open Plucker
namespace Probes

variable {A : PlanarBody} {B : Mat 4} {a b c : Point}

theorem D_pos (hn : Nonnegative B) (h : 0 < D B) :
    0 < B 0 1 ∧ 0 < B 0 2 ∧ 0 < B 1 2 := by
  have hh := pos_of_mul_pos_left h (hn 1 2)
  exact ⟨pos_of_mul_pos_left hh (hn _ _), pos_of_mul_pos_right hh (hn _ _),
    pos_of_mul_pos_right h (mul_nonneg (hn _ _) (hn _ _))⟩

theorem normalize (ha : Polygon A) (hn : Nonnegative B) (hd : 0 < D B)
    (hab : |determinant a b| = 2*B 0 1) (hac : |determinant a c| = 2*B 0 2)
    (hbc : |determinant b c| = 2*B 1 2) (h0 : M A (segmentBody a) = 2*B 0 3)
    (h1 : M A (segmentBody b) = 2*B 1 3) (h2 : M A (segmentBody c) = 2*B 2 3) :
    ∃ u v : Point, |determinant u v| = D B / 2 ∧ M A (segmentBody u) = X B ∧
      M A (segmentBody v) = Y B ∧ M A (segmentBody (u+v)) = Z B := by
  obtain ⟨h01,h02,h12⟩ := D_pos hn hd
  have h12' : 0 < 2 * B 1 2 := by positivity
  have hbc' := abs_pos.mp (hbc.trans_gt h12')
  obtain ⟨s,t,h⟩ := coordinates (det_swap_ne hbc') ((B 1 2 / 2) • a)
  have hs : |s| = B 0 1 / 2 := by
    have he := congrArg (fun x => |determinant b x|) h
    rw [det_smul, add_comm, det_combo, abs_mul, abs_mul, hbc,
      det_swap a b, abs_neg, hab, abs_of_nonneg (by positivity : 0 ≤ B 1 2 / 2)] at he
    apply mul_right_cancel₀ h12'.ne'
    linarith only [he]
  have ht : |t| = B 0 2 / 2 := by
    have he := congrArg (fun x => |determinant c x|) h
    rw [det_smul, det_combo, abs_mul, abs_mul, det_swap b c, abs_neg, hbc,
      det_swap a c, abs_neg, hac, abs_of_nonneg (by positivity : 0 ≤ B 1 2 / 2)] at he
    apply mul_right_cancel₀ h12'.ne'
    linarith only [he]
  refine ⟨s • c, t • b, ?_, ?_, ?_, ?_⟩
  · rw [det_smul, det_swap b, det_smul, abs_mul, abs_neg, abs_mul, hs, ht, hbc, D]
    ring
  · rw [segment_scale ha, hs, h2, X]
    ring
  · rw [segment_scale ha, ht, h1, Y]
    ring
  · rw [← h, segment_scale ha, abs_of_nonneg (by positivity : 0 ≤ B 1 2 / 2), h0, Z]
    ring

theorem normalized_tuple (h : Realized B) (hn : Nonnegative B) (hd : 0 < D B)
    (hz : ThreeProbes B) :
    ∃ A : PlanarBody, Polygon A ∧ M A A = 2*B 3 3 ∧
    ∃ u v : Point, |determinant u v| = D B / 2 ∧ M A (segmentBody u) = X B ∧
      M A (segmentBody v) = Y B ∧ M A (segmentBody (u+v)) = Z B := by
  obtain ⟨_,_,_,⟨P⟩⟩ := ((mixedMatrix_iff_orderedGram (B := B) (by decide)).mp h).boundary
  obtain ⟨K,hK,rfl⟩ := P.realize
  have hp (i) := Polygon.of_rep (hK i)
  obtain ⟨h0,h1,h2⟩ := hz
  obtain ⟨a,ha⟩ := zero_segment (hp 0) (show 2*mixedMatrix K 0 0 = 0 by rw [h0,mul_zero])
  obtain ⟨b,hb⟩ := zero_segment (hp 1) (show 2*mixedMatrix K 1 1 = 0 by rw [h1,mul_zero])
  obtain ⟨c,hc⟩ := zero_segment (hp 2) (show 2*mixedMatrix K 2 2 = 0 by rw [h2,mul_zero])
  refine ⟨K 3,hp 3,rfl,normalize (a := a) (b := b) (c := c) (hp 3) hn hd ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [← M_seg_seg, ← ha _ (polygon_seg _), M_comm, ← hb _ (hp 0), M_comm]
    rfl
  · rw [← M_seg_seg, ← ha _ (polygon_seg _), M_comm, ← hc _ (hp 0), M_comm]
    rfl
  · rw [← M_seg_seg, ← hb _ (polygon_seg _), M_comm, ← hc _ (hp 1), M_comm]
    rfl
  · rw [M_comm, ← ha _ (hp 3)]; rfl
  · rw [M_comm, ← hb _ (hp 3)]; rfl
  · rw [M_comm, ← hc _ (hp 3)]; rfl

end Probes

theorem Realized.probe_bounds {B : Mat 4} (h : Realized B) (hn : Nonnegative B)
    (hd : 0 < D B) (hz : ThreeProbes B) : ProbeBounds B := by
  obtain ⟨p,q,r,hp,hq,hr,hx,hy,hw⟩ := Probes.split h.triangle
  obtain ⟨A,ha,hm,u,v,huv,hu,hv,hs⟩ := Probes.normalized_tuple h hn hd hz
  rw [Probes.bounds_iff hx hy hw]
  constructor
  · have hh := Probes.three_chords ha hp hq hr (hu.trans hx) (hv.trans hy) (hs.trans hw)
    rw [huv,hm] at hh
    linarith only [hh]
  · have hh := (h.isMixed.one_positive h.symm (by decide)).det4 hn
    rw [Probes.probe_det h.symm hz] at hh
    have hQ : Q B = 4*Probes.S p q r := by unfold Q Probes.S; rw [hx,hy,hw]; ring
    linarith only [hh,hQ]

end HeineShephard.Planar
