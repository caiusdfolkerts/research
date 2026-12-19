module

public import HeineShephard.Planar.Regroup

/-! # Detecting oriented exposed edges by triangular probes

The edge representation tests the mixed-area functional. We show directly
that every nontrivial exposed face has one of the represented orientations.
Compare the segment [0,2d] with a triangle obtained by moving its midpoint
slightly outward. If no vector is a positive multiple of d, its finitely many
test values are unchanged. An exposed edge in direction d forces a strict
increase of the mixed-area functional. This argument includes line segments.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory Filter OAI.Paper092
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
open scoped Pointwise Topology
namespace HeineShephard.Planar

variable {ι : Type*} [Fintype ι] {P : PlanarBody} {e : ι → Point}

def turn (d : Point) : Point := (d.2, -d.1)

theorem sq_length_pos {d : Point} (h : d ≠ 0) : 0 < d.1 ^ 2 + d.2 ^ 2 := by
  by_cases hx : d.1 = 0
  · have hy : d.2 ≠ 0 := fun he => h (Prod.ext hx he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

theorem same_orientation {d f : Point} (hd : d ≠ 0) (hp : normal f d = 0)
    (hpos : 0 < normal f (turn d)) : ∃ a : ℝ, 0 < a ∧ f = a • d := by
  have h := sq_length_pos hd
  refine ⟨normal f (turn d) / (d.1 ^ 2 + d.2 ^ 2), div_pos hpos h, ?_⟩
  rw [normal_apply] at hp
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, normal_apply, turn]
  · field_simp
    linear_combination -d.2 * hp
  · field_simp
    linear_combination d.1 * hp

theorem normal_turn_inj {d p q : Point} (hd : d ≠ 0)
    (hd' : normal d p = normal d q) (ht : normal (turn d) p = normal (turn d) q) :
    p = q := by
  have h := sq_length_pos hd
  simp only [normal_apply, turn] at hd' ht
  ext
  · apply mul_left_cancel₀ h.ne'
    linear_combination d.2 * hd' - d.1 * ht
  · apply mul_left_cancel₀ h.ne'
    linear_combination -d.1 * hd' - d.2 * ht

private theorem thin_triangle {d : Point} (hd : d ≠ 0)
    (hn : ¬∃ i, ∃ a : ℝ, 0 < a ∧ e i = a • d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε * normal (e i) (turn d) ≤ |normal (e i) d| := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i, ε * normal (e i) (turn d) ≤ |normal (e i) d| := by
    apply eventually_all.mpr
    intro i
    by_cases hz : normal (e i) d = 0
    · have hnp : normal (e i) (turn d) ≤ 0 := by
        by_contra! hpos
        exact hn ⟨i, same_orientation hd hz hpos⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (show 0 < ε from hε)) hnp).trans
        (abs_nonneg _)
    · have hp : 0 * normal (e i) (turn d) < |normal (e i) d| := by
        rw [zero_mul]; exact abs_pos.mpr hz
      have hc : Continuous (fun ε : ℝ => ε * normal (e i) (turn d)) :=
        continuous_id.mul continuous_const
      filter_upwards [hc.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
        |>.tendsto.eventually (gt_mem_nhds hp)] with ε hε
      exact hε.le
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem probe_matrix (v w : Point) (h : 0 < determinant v w) :
    2 * mixedArea volume (mapBody (frame v w) unitTriangle) P =
      edgeSupport P (-w) + edgeSupport P v + edgeSupport P (w-v) := by
  have hu : Represents unitTriangle (![(0,-1), (1,0), (-1,1)] : Fin 3 → Point) := by
    intro A
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero, add_assoc] using unitTriangle_mixedArea A
  have ht := represents_frame hu v w h P
  have h₁ : frame v w (0,-1) = -w := by simp [frame_apply]
  have h₂ : frame v w (1,0) = v := by simp [frame_apply]
  have h₃ : frame v w (-1,1) = w-v := by simp [frame_apply, sub_eq_add_neg, add_comm]
  rw [mixedArea_symm]
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, add_assoc, h₁, h₂, h₃, edgeSupport] using ht

private theorem probe_support_le (d f : Point) (ε : ℝ)
    (h : ε * normal f (turn d) ≤ |normal f d|) :
    edgeSupport (mapBody (frame (d + ε • turn d) ((2 : ℝ) • d)) unitTriangle) f ≤
      normal f d + |normal f d| := by
  apply SupportGeometry.support_le (mapBody _ unitTriangle).nonempty
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := (mem_unitTriangle y).mp hy
  rw [frame_apply, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  let M := normal f d + |normal f d|
  have hm : 0 ≤ M := by unfold M; linarith [neg_le_abs (normal f d)]
  have hv : normal f d + ε * normal f (turn d) ≤ M := add_le_add_right h _
  have hw : 2 * normal f d ≤ M := by unfold M; linarith [le_abs_self (normal f d)]
  have hp := add_le_add (mul_le_mul_of_nonneg_left hv h₁) (mul_le_mul_of_nonneg_left hw h₂)
  exact hp.trans (by rw [← add_mul]; exact mul_le_of_le_one_left hm h₃)

private theorem supports_abs_sum (h : Represents P e) (d : Point) :
    (∑ i, |normal (e i) d|) = 2 * (edgeSupport P d + edgeSupport P (-d)) := by
  have hs := h (segmentBody d)
  rw [mixedArea_symm, twice_mixedArea_segment_support] at hs
  simp only [support_segmentBody, ← sum_div] at hs
  unfold edgeSupport
  linarith

private theorem probe_comparison (h : Represents P e) (d : Point) (hd : d ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ i, ε * normal (e i) (turn d) ≤ |normal (e i) d|) :
    edgeSupport P (d + ε • turn d) + edgeSupport P (d - ε • turn d) ≤ 2 * edgeSupport P d := by
  let v := d + ε • turn d
  let w := (2 : ℝ) • d
  have hdet : 0 < determinant v w := by
    have heq : determinant v w = 2 * ε * (d.1 ^ 2 + d.2 ^ 2) := by
      simp only [v, w, turn, determinant, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos (by positivity) (sq_length_pos hd)
  let T := mapBody (frame v w) unitTriangle
  have hsum := sum_le_sum (s := univ) (fun i _ => probe_support_le d (e i) ε (he i))
  have hbal : (∑ i, normal (e i) d) = 0 := by
    simp only [normal_apply, sum_sub_distrib, ← sum_mul, h.balance.1, h.balance.2,
      zero_mul, sub_zero]
  change (∑ i, edgeSupport T (e i)) ≤ _ at hsum
  have ht : (∑ i, edgeSupport T (e i)) =
      edgeSupport P (-w) + edgeSupport P v + edgeSupport P (w-v) :=
    (h T).symm.trans (probe_matrix v w hdet)
  have hw : edgeSupport P (-w) = 2 * edgeSupport P (-d) := by
    unfold edgeSupport w
    rw [← smul_neg, normal_smul, support_smul_functional _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hwv : w - v = d - ε • turn d := by
    unfold w v
    rw [two_smul]
    abel
  rw [ht, hw, hwv, sum_add_distrib, hbal, supports_abs_sum h] at hsum
  unfold v at hsum
  linarith

private theorem probe_face_bound {d : Point} {ε : ℝ} (hε : 0 < ε)
    (h : edgeSupport P (d + ε • turn d) + edgeSupport P (d - ε • turn d) ≤
      2 * edgeSupport P d)
    {p q : Point} (hp : p ∈ P) (hq : q ∈ P)
    (hp' : normal d p = edgeSupport P d) (hq' : normal d q = edgeSupport P d) :
    normal (turn d) p ≤ normal (turn d) q := by
  have hl : normal (d + ε • turn d) p ≤ edgeSupport P (d + ε • turn d) :=
    SupportGeometry.le_support P.isCompact _ hp
  have hr : normal (d - ε • turn d) q ≤ edgeSupport P (d - ε • turn d) :=
    SupportGeometry.le_support P.isCompact _ hq
  have he := (add_le_add hl hr).trans h
  apply le_of_mul_le_mul_left _ hε
  simp only [normal_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp' hq' he ⊢
  linarith

theorem represented_direction (h : Represents P e) {d : Point} (hd : d ≠ 0)
    {p q : Point} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q)
    (hface : ∀ x ∈ P, normal d x ≤ normal d p ∧ normal d x ≤ normal d q) :
    ∃ i, ∃ a : ℝ, 0 < a ∧ e i = a • d := by
  by_contra hn
  obtain ⟨ε, hε, he⟩ := thin_triangle hd hn
  have hc := probe_comparison h d hd hε he
  have hp' : normal d p = edgeSupport P d :=
    le_antisymm (SupportGeometry.le_support P.isCompact _ hp)
      (SupportGeometry.support_le P.nonempty _ fun x hx => (hface x hx).1)
  have hq' : normal d q = edgeSupport P d :=
    le_antisymm (SupportGeometry.le_support P.isCompact _ hq)
      (SupportGeometry.support_le P.nonempty _ fun x hx => (hface x hx).2)
  exact hne (normal_turn_inj hd (hp'.trans hq'.symm)
    (le_antisymm (probe_face_bound hε hc hp hq hp' hq') (probe_face_bound hε hc hq hp hq' hp')))

end HeineShephard.Planar
