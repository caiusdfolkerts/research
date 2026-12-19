module

public import HeineShephard.Planar.Tracks

/-! # The corner identity in slope coordinates

An edge of a track has vector (σ a, a r) with σ = 1 or −1 and a ≥ 0.
Only edges in the same open quadrant interact in the corner correction.
Summing that correction recovers the distance kernel of Lemma 3.3.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace HeineShephard.Planar

abbrev Point := ℝ × ℝ

def step (σ r a : ℝ) : Point := (σ * a, a * r)

def overlap (e f : Point) : ℝ :=
  if 0 < e.1 * f.1 ∧ 0 < e.2 * f.2 then
    min (|e.1| * |f.2|) (|e.2| * |f.1|) else 0

private theorem twice_overlap_abs (x y : ℝ) :
    2 * (if 0 < x * y then min |y| |x| else 0) = |y| + |x| - |x-y| := by
  rcases lt_trichotomy 0 x with hx | hx | hx
  · rcases lt_trichotomy 0 y with hy | hy | hy
    · rw [ite_eq_left (mul_pos hx hy), abs_of_pos hx, abs_of_pos hy]
      rcases le_total y x with h | h
      · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    · simp [← hy]
    · rw [ite_eq_right (mul_neg_of_pos_of_neg hx hy).not_gt, abs_of_pos hx,
        abs_of_neg hy, abs_of_pos (sub_pos.mpr (hy.trans hx))]
      ring
  · simp [← hx]
  · rcases lt_trichotomy 0 y with hy | hy | hy
    · rw [ite_eq_right (mul_neg_of_neg_of_pos hx hy).not_gt, abs_of_neg hx,
        abs_of_pos hy, abs_of_neg (sub_neg.mpr (hx.trans hy))]
      ring
    · simp [← hy]
    · rw [ite_eq_left (mul_pos_of_neg_of_neg hx hy), abs_of_neg hx, abs_of_neg hy]
      rcases le_total y x with h | h
      · rw [min_eq_right (neg_le_neg h), abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [min_eq_left (neg_le_neg h), abs_of_nonpos (sub_nonpos.mpr h)]
        ring

theorem overlap_opposite {σ τ a b : ℝ} (hστ : σ * τ ≤ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    overlap (step σ x a) (step τ y b) = 0 := by
  have hf : σ * a * (τ * b) ≤ 0 := by
    rw [mul_mul_mul_comm]
    exact mul_nonpos_of_nonpos_of_nonneg hστ (mul_nonneg ha hb)
  simp [overlap, step, hf.not_gt]

theorem overlap_same {σ a b : ℝ} (hσ : |σ| = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    2 * overlap (step σ x a) (step σ y b) =
      a * |b * y| + |a * x| * b - a * b * |x-y| := by
  rcases ha.eq_or_lt with h | ha
  · simp [← h, step, overlap]
  rcases hb.eq_or_lt with h | hb
  · simp [← h, step, overlap]
  have hp := mul_pos ha hb
  have hσ0 : σ ≠ 0 := by intro h; simp [h] at hσ
  have hf : 0 < σ * a * (σ * b) := by
    rw [mul_mul_mul_comm]
    exact mul_pos (mul_self_pos.mpr hσ0) hp
  have hs : 0 < a * x * (b * y) ↔ 0 < x * y := by
    rw [mul_mul_mul_comm, mul_pos_iff_of_pos_left hp]
  simp only [overlap, step, hf, hs, true_and, abs_mul, hσ, one_mul,
    abs_of_pos ha, abs_of_pos hb]
  have h := congrArg (fun z => a * b * z) (twice_overlap_abs x y)
  have hmin : min (a * (b * |y|)) (a * |x| * b) = a * b * min |y| |x| := by
    rw [mul_min_of_nonneg _ _ hp.le]
    congr 1 <;> ring
  rw [hmin, ← mul_ite_zero]
  linarith

variable {n l s t : ℕ} {m : Vec n}

namespace Track

def edge (T : Track m l) (σ : ℝ) (i : Fin n) (u : Fin (l+1)) : Point :=
  step σ (T.r u) (T.a u i)

def totalRise (T : Track m l) (i : Fin n) : ℝ := ∑ u, |T.a u i * T.r u|

theorem overlap_sum (T : Track m l) {σ : ℝ} (hσ : |σ| = 1) (i j : Fin n) :
    2 * (∑ u, ∑ v, overlap (T.edge σ i u) (T.edge σ j v)) =
      m i * T.totalRise j + T.totalRise i * m j - T.distanceSum i j := by
  unfold totalRise distanceSum
  rw [← T.total i, ← T.total j, sum_mul, sum_mul, ← sum_add_distrib,
    ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  exact overlap_same hσ (T.nonneg u i) (T.nonneg v j) _ _

end Track

abbrev Slots (s t : ℕ) := Fin (s+1) ⊕ Fin (t+1)

def edgeFamily (L : Track m s) (U : Track m t) (i : Fin n) : Slots s t → Point :=
  Sum.elim (L.edge 1 i) (U.edge (-1) i)

theorem edgeFamily_horizontal (L : Track m s) (U : Track m t) (i : Fin n) :
    (∑ u, (edgeFamily L U i u).1) = 0 := by
  rw [Fintype.sum_sum_type]
  simp [edgeFamily, Track.edge, step, L.total, U.total]

theorem edgeFamily_vertical (L : Track m s) (U : Track m t) (i : Fin n) :
    (∑ u, (edgeFamily L U i u).2) = L.rise i + U.rise i := by
  rw [Fintype.sum_sum_type]
  rfl

theorem edgeFamily_abs_horizontal (L : Track m s) (U : Track m t) (i : Fin n) :
    (∑ u, |(edgeFamily L U i u).1|) = 2 * m i := by
  rw [Fintype.sum_sum_type]
  simp only [edgeFamily, Track.edge, step, Sum.elim_inl, Sum.elim_inr, one_mul,
    neg_one_mul, abs_neg, abs_of_nonneg (L.nonneg _ _), abs_of_nonneg (U.nonneg _ _),
    L.total, U.total, two_mul]

theorem edgeFamily_abs_vertical (L : Track m s) (U : Track m t) (i : Fin n) :
    (∑ u, |(edgeFamily L U i u).2|) = L.totalRise i + U.totalRise i := by
  rw [Fintype.sum_sum_type]
  rfl

theorem edgeFamily_overlap (L : Track m s) (U : Track m t) (i j : Fin n) :
    2 * (∑ u, ∑ v, overlap (edgeFamily L U i u) (edgeFamily L U j v)) =
    m i * (L.totalRise j + U.totalRise j) + (L.totalRise i + U.totalRise i) * m j -
      (L.distanceSum i j + U.distanceSum i j) := by
  have h₁ (u : Fin (s+1)) (v : Fin (t+1)) :
      overlap (L.edge 1 i u) (U.edge (-1) j v) = 0 :=
    overlap_opposite (show (1 : ℝ) * (-1) ≤ 0 by norm_num) (L.nonneg _ _) (U.nonneg _ _) _ _
  have h₂ (u : Fin (t+1)) (v : Fin (s+1)) :
      overlap (U.edge (-1) i u) (L.edge 1 j v) = 0 :=
    overlap_opposite (show (-1 : ℝ) * 1 ≤ 0 by norm_num) (U.nonneg _ _) (L.nonneg _ _) _ _
  simp only [Fintype.sum_sum_type, edgeFamily, Sum.elim_inl, Sum.elim_inr, h₁, h₂,
    sum_const_zero, add_zero, zero_add]
  rw [mul_add, L.overlap_sum (by norm_num), U.overlap_sum (by norm_num)]
  ring

end HeineShephard.Planar
