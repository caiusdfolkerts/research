module

public import HeineShephard.Planar.Directions
public import HeineShephard.Planar.Combinations

/-! # Mixed widths and segment replacements

For the Plücker inequalities (Averkov–Soprunov, paper reference [4]) we
work with the doubled mixed area `M`. On segments it is the absolute
determinant. Replacing one polygon by the segment between two of its
points can only decrease its mixed areas, with equality whenever the two
points already realize all relevant support values.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory OAI.Paper092
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Plucker

variable {ι : Type} [Fintype ι] {e : ι → Point}
variable {A B : PlanarBody} {u v p q : Point}

def M (A B : PlanarBody) : ℝ := 2 * mixedArea volume A B

theorem M_comm (A B : PlanarBody) : M A B = M B A := by
  unfold M
  rw [mixedArea_symm]

theorem M_nonneg (A B : PlanarBody) : 0 ≤ M A B :=
  mul_nonneg (by norm_num) (mixedArea_nonnegative _ _ _)

theorem M_rep (h : Represents A e) (B : PlanarBody) :
    M B A = ∑ i, edgeSupport B (e i) := h B

theorem M_seg (A : PlanarBody) (u : Point) :
    M A (segmentBody u) = edgeSupport A u + edgeSupport A (-u) :=
  twice_mixedArea_segment_support _ _

theorem M_seg_seg (u v : Point) :
    M (segmentBody u) (segmentBody v) = |determinant u v| := mixedArea_segments _ _

def Polygon (A : PlanarBody) : Prop :=
  ∃ n : ℕ, ∃ e : Fin n → Point, Represents A e

theorem Polygon.of_rep (h : Represents A e) : Polygon A := by
  let f := Fintype.equivFin ι
  exact ⟨_, e ∘ f.symm, fun B => (M_rep h B).trans
    (f.symm.sum_comp (fun i => edgeSupport B (e i))).symm⟩

theorem polygon_seg (u : Point) : Polygon (segmentBody u) := by
  refine ⟨2, ![u, -u], fun A => ?_⟩
  rw [twice_mixedArea_segment_support, Fin.sum_univ_two]
  rfl

theorem rep_balance (h : Represents A e) : ∑ i, e i = 0 :=
  Prod.ext (by rw [Prod.fst_sum]; exact h.balance.1)
    (by rw [Prod.snd_sum]; exact h.balance.2)

theorem rep_normal (h : Represents A e) (v : Point) : (∑ i, normal (e i) v) = 0 := by
  simp only [normal_apply, sum_sub_distrib, ← sum_mul, h.balance.1, h.balance.2,
    zero_mul, sub_zero]

theorem M_rep_seg (h : Represents A e) (v : Point) :
    (∑ i, |normal (e i) v|) = 2 * M A (segmentBody v) := by
  rw [M_comm, M_rep h]
  simp only [edgeSupport, support_segmentBody, ← sum_div]
  ring

def Hits (A : PlanarBody) (p u : Point) : Prop := normal u p = edgeSupport A u

theorem hit (A : PlanarBody) (u : Point) : ∃ p ∈ A, Hits A p u :=
  SupportGeometry.exists_support A.isCompact A.nonempty _

theorem normal_le (hp : p ∈ A) (u : Point) : normal u p ≤ edgeSupport A u :=
  SupportGeometry.le_support A.isCompact _ hp

theorem hits_iff (hp : p ∈ A) : Hits A p u ↔ ∀ x ∈ A, normal u x ≤ normal u p := by
  constructor
  · intro h x hx
    exact (normal_le hx u).trans_eq h.symm
  · intro h
    exact le_antisymm (normal_le hp u) (SupportGeometry.support_le A.nonempty _ h)

theorem edgeSupport_smul (A : PlanarBody) (u : Point) {a : ℝ} (ha : 0 ≤ a) :
    edgeSupport A (a • u) = a * edgeSupport A u := by
  rw [edgeSupport, normal_smul, support_smul_functional _ _ ha]
  rfl

theorem normal_combo (r s : ℝ) (u v p : Point) :
    normal (r • u + s • v) p = r * normal u p + s * normal v p := by
  simp only [normal_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem support_combo_le (A : PlanarBody) (u v : Point) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    edgeSupport A (r • u + s • v) ≤ r * edgeSupport A u + s * edgeSupport A v := by
  apply SupportGeometry.support_le A.nonempty
  intro p hp
  rw [normal_combo]
  exact add_le_add (mul_le_mul_of_nonneg_left (normal_le hp u) hr)
    (mul_le_mul_of_nonneg_left (normal_le hp v) hs)

theorem support_combo_eq (hp : p ∈ A) (hu : Hits A p u) (hv : Hits A p v) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    edgeSupport A (r • u + s • v) = r * edgeSupport A u + s * edgeSupport A v := by
  apply le_antisymm (support_combo_le _ _ _ hr hs)
  rw [← show normal u p = _ from hu, ← show normal v p = _ from hv, ← normal_combo]
  exact normal_le hp _

theorem chord_formula (h : Represents A e) (p q : Point) :
    M (segmentBody (p-q)) A = ∑ i, max (normal (e i) p) (normal (e i) q) := by
  have he (i : ι) : max (normal (e i) p) (normal (e i) q) =
      edgeSupport (segmentBody (p-q)) (e i) +
      (normal (e i) p + normal (e i) q) / 2 := by
    rw [edgeSupport, support_segmentBody, map_sub]
    rcases le_total (normal (e i) p) (normal (e i) q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he, sum_add_distrib, ← sum_div, sum_add_distrib, rep_normal h, M_rep h]
  ring

theorem chord_le (h : Polygon A) (hp : p ∈ B) (hq : q ∈ B) :
    M (segmentBody (p-q)) A ≤ M B A := by
  obtain ⟨_, _, he⟩ := h
  rw [chord_formula he, M_rep he]
  exact sum_le_sum fun i _ => max_le (normal_le hp _) (normal_le hq _)

theorem chord_eq (h : Represents A e) (hp : p ∈ B) (hq : q ∈ B)
    (hh : ∀ i, Hits B p (e i) ∨ Hits B q (e i)) :
    M (segmentBody (p-q)) A = M B A := by
  rw [chord_formula h, M_rep h]
  apply sum_congr rfl
  intro i _
  refine le_antisymm (max_le (normal_le hp _) (normal_le hq _)) ?_
  rcases hh i with h | h
  · exact h.symm.trans_le (le_max_left _ _)
  · exact h.symm.trans_le (le_max_right _ _)

end HeineShephard.Planar.Plucker
