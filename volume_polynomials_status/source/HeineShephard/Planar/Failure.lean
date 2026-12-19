module

public import HeineShephard.Planar.Width

/-! # A failure of the Plücker inequality admits no segment replacement -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Plucker

variable {A B C D : PlanarBody} {u v p : Point}

def Bad (A B C D : PlanarBody) : Prop :=
  M A C * M B D + M A D * M B C < M A B * M C D

theorem Bad.swap (h : Bad A B C D) : Bad B A C D := by
  unfold Bad at *
  rw [M_comm B A]
  linarith only [h]

theorem Bad.flip (h : Bad A B C D) : Bad C D A B := by
  unfold Bad at *
  rw [M_comm C A, M_comm C B, M_comm D A, M_comm D B]
  linarith only [h]

theorem Bad.replace (h : Bad A B C D) {L : PlanarBody}
    (he : M L B = M A B) (hc : M L C ≤ M A C) (hd : M L D ≤ M A D) :
    Bad L B C D := by
  unfold Bad
  rw [he]
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hc (M_nonneg _ _))
    (mul_le_mul_of_nonneg_right hd (M_nonneg _ _))) h

def center (A : PlanarBody) (u : Point) := (edgeSupport A u - edgeSupport A (-u)) / 2

theorem normal_bound (hp : p ∈ A) (u : Point) (r : ℝ) :
    r * normal u p ≤ |r| * (M A (segmentBody u) / 2) + r * center A u := by
  rw [M_seg, center]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_left (normal_le hp u) hr]
  · have hlo := normal_le hp (-u)
    rw [normal_neg, neg_apply] at hlo
    rw [abs_of_nonpos hr]
    linarith only [mul_le_mul_of_nonpos_left hlo hr]

theorem det_bound (A : PlanarBody) (u v d : Point) :
    determinant u v * edgeSupport A d ≤
      |normal d v| * (M A (segmentBody u) / 2) + (-normal d v) * center A u +
      (|normal d u| * (M A (segmentBody v) / 2) + normal d u * center A v) := by
  obtain ⟨p, hp, he⟩ := hit A d
  have h := add_le_add (normal_bound hp u (-normal d v)) (normal_bound hp v (normal d u))
  rw [abs_neg] at h
  refine le_trans (le_of_eq ?_) h
  rw [← show normal d p = _ from he]
  simp only [determinant, normal_apply]
  ring

theorem two_segments_aux (h : Polygon B) (A : PlanarBody) (u v : Point) :
    determinant u v * M A B ≤
      M A (segmentBody u) * M B (segmentBody v) + M A (segmentBody v) * M B (segmentBody u) := by
  obtain ⟨n,e,he⟩ := h
  have hi := sum_le_sum (s := univ) fun i _ => det_bound A u v (e i)
  rw [← mul_sum, ← M_rep he, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul, M_rep_seg he, M_rep_seg he,
    sum_neg_distrib, rep_normal he, rep_normal he] at hi
  linarith only [hi]

theorem two_segments (h : Polygon B) (A : PlanarBody) (u v : Point) :
    ¬ Bad (segmentBody u) (segmentBody v) A B := by
  unfold Bad
  rw [M_seg_seg, M_comm _ A, M_comm _ A, M_comm _ B, M_comm _ B]
  apply not_lt_of_ge
  rcases le_total 0 (determinant u v) with hd | hd
  · rw [abs_of_nonneg hd]
    linarith only [two_segments_aux h A u v]
  · rw [abs_of_nonpos hd]
    have he : -determinant u v = determinant v u := by unfold determinant; ring
    rw [he]
    linarith only [two_segments_aux h A v u]

theorem one_segment (hc : Polygon C) (hd : Polygon D) (A : PlanarBody) (v : Point) :
    ¬ Bad A (segmentBody v) C D := by
  intro h
  obtain ⟨p, hp, he⟩ := hit A v
  obtain ⟨q, hq, hf⟩ := hit A (-v)
  have hrep : Represents (segmentBody v) (![v,-v] : Fin 2 → Point) := by
    intro T
    rw [twice_mixedArea_segment_support, Fin.sum_univ_two]
    rfl
  have hsame := chord_eq hrep hp hq (by
    intro i
    fin_cases i
    · exact Or.inl he
    · exact Or.inr hf)
  exact two_segments hd C _ _ (h.replace hsame (chord_le hc hp hq) (chord_le hd hp hq))

theorem Bad.no_two {ι : Type} [Fintype ι] {e : ι → Point} (h : Bad A B C D)
    (ha : Represents A e) (hc : Polygon C) (hd : Polygon D)
    {p q : Point} (hp : p ∈ B) (hq : q ∈ B) :
    ¬ ∀ i, Hits B p (e i) ∨ Hits B q (e i) := by
  intro he
  exact one_segment hc hd A _ (h.swap.replace (chord_eq ha hp hq he)
    (chord_le hc hp hq) (chord_le hd hp hq)).swap

end HeineShephard.Planar.Plucker
