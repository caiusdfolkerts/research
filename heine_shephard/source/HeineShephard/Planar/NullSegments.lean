module

public import HeineShephard.Planar.Four

/-! # Null mixed-area rows and exact segment probes -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset MeasureTheory
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar

open Plucker

namespace Probes

variable {A : PlanarBody} {u v : Point}

/-- The chord vectors of a body, allowing the zero chord. -/
def Chord (A : PlanarBody) (v : Point) : Prop := ∃ p ∈ A, ∃ q ∈ A, v = p-q

theorem Chord.neg (h : Chord A v) : Chord A (-v) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := h
  exact ⟨q,hq,p,hp,neg_sub _ _⟩

theorem Chord.upper (h : Chord A v) (u : Point) :
    normal u v ≤ M A (segmentBody u) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := h
  have hh := normal_le hq (-u)
  rw [normal_neg,neg_apply] at hh
  rw [map_sub, M_seg, sub_eq_add_neg]
  exact add_le_add (normal_le hp _) hh

theorem Chord.lower (h : Chord A v) (u : Point) :
    -M A (segmentBody u) ≤ normal u v := by
  have hh := h.neg.upper u
  rwa [map_neg, neg_le] at hh

theorem extreme_chord (A : PlanarBody) (u : Point) :
    ∃ v, Chord A v ∧ normal u v = M A (segmentBody u) := by
  obtain ⟨p,hp,h⟩ := hit A u
  obtain ⟨q,hq,h'⟩ := hit A (-u)
  unfold Hits at h h'
  rw [normal_neg,neg_apply] at h'
  exact ⟨p-q, ⟨p,hp,q,hq,rfl⟩, by rw [map_sub, M_seg, sub_eq_add_neg, h, h']⟩

theorem det_chords (ha : Polygon A) (hu : Chord A u) (hv : Chord A v) :
    |determinant u v| ≤ M A A := by
  obtain ⟨p,hp,q,hq,rfl⟩ := hu
  obtain ⟨r,hr,s,hs,rfl⟩ := hv
  rw [← M_seg_seg, M_comm]
  exact (chord_le (polygon_seg _) hr hs).trans ((M_comm _ _).trans_le (chord_le ha hp hq))

theorem chord_line (ha : Polygon A) (hz : M A A = 0) (hu : Chord A u)
    (hu' : u ≠ 0) (hv : Chord A v) : ∃ a : ℝ, v = a • u :=
  collinear hu' (abs_nonpos_iff.mp ((det_chords ha hu hv).trans_eq hz))

theorem zero_segment (ha : Polygon A) (hz : M A A = 0) :
    ∃ u, ∀ B, Polygon B → M A B = M (segmentBody u) B := by
  by_cases hpos : ∃ w, 0 < M A (segmentBody w)
  · obtain ⟨w,hw⟩ := hpos
    obtain ⟨u,hu,he⟩ := extreme_chord A w
    have hne : u ≠ 0 := fun h => by rw [h, map_zero] at he; exact hw.ne he
    obtain ⟨p,hp,q,hq,rfl⟩ := hu
    have hseg (r) (hr : r ∈ A) : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ r-q = a • (p-q) := by
      have hd : Chord A (p-q) := ⟨p,hp,q,hq,rfl⟩
      have hr' : Chord A (r-q) := ⟨r,hr,q,hq,rfl⟩
      obtain ⟨a,heq⟩ := chord_line ha hz hd hne hr'
      have hle := hr'.upper w
      have hge := Chord.upper (A := A) (v := p-r) ⟨p,hp,r,hr,rfl⟩ w
      rw [heq, map_smul, smul_eq_mul, he] at hle
      rw [show p-r = p-q-(r-q) by abel, heq, map_sub, map_smul, smul_eq_mul, he] at hge
      exact ⟨a, nonneg_of_mul_nonneg_left (by linarith only [hge]) hw,
        le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hw, heq⟩
    refine ⟨p-q, fun B hb => ?_⟩
    obtain ⟨_,e,hB⟩ := hb
    symm
    apply chord_eq hB hp hq
    intro i
    rcases le_total 0 (normal (e i) (p-q)) with h | h
    · left
      apply (hits_iff hp).mpr
      intro r hr
      obtain ⟨a,_,ha',he'⟩ := hseg r hr
      have hh := mul_le_mul_of_nonneg_right ha' h
      rw [one_mul, ← smul_eq_mul, ← map_smul, ← he', map_sub, map_sub] at hh
      linarith only [hh]
    · right
      apply (hits_iff hq).mpr
      intro r hr
      obtain ⟨a,ha',_,he'⟩ := hseg r hr
      have hh := mul_nonpos_of_nonneg_of_nonpos ha' h
      rwa [← smul_eq_mul, ← map_smul, ← he', map_sub, sub_nonpos] at hh
  · obtain ⟨p,hp⟩ := A.nonempty
    refine ⟨p-p, fun B hb => ?_⟩
    obtain ⟨_,e,hB⟩ := hb
    symm
    apply chord_eq hB hp hp
    intro i
    left
    apply (hits_iff hp).mpr
    intro r hr
    have hh := (Chord.upper (A := A) (v := r-p) ⟨r,hr,p,hp,rfl⟩ (e i)).trans
      (not_lt.mp fun h => hpos ⟨e i,h⟩)
    rwa [map_sub, sub_nonpos] at hh

theorem segment_scale (ha : Polygon A) (u : Point) (a : ℝ) :
    M A (segmentBody (a • u)) = |a| * M A (segmentBody u) := by
  obtain ⟨_,_,h⟩ := ha
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← M_rep_seg h, mul_left_comm, ← M_rep_seg h, mul_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, abs_mul]

end Probes
end HeineShephard.Planar
