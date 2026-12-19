module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith

/-! # Ordering the roots of sin w = ±w

On a horizontal line of height y > 0 the two scalar equations force the
positive real part to equal X(y). The gap X(y) − γ(y) is strictly increasing.
This argument uses the real mean value theorem and never rounds a root.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Poles

open Real Set Filter
open scoped Topology

def angle (y : ℝ) := arccos (y / sinh y)
def abscissa (y : ℝ) := cosh y * sin (angle y)
def gap (y : ℝ) := abscissa y - angle y

theorem sinh_lt_mul_cosh {y : ℝ} (hy : 0 < y) : sinh y < y * cosh y := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope sinh cosh hy continuous_sinh.continuousOn
    (fun x _ => hasDerivAt_sinh x)
  rw [sinh_zero, sub_zero, sub_zero, eq_div_iff hy.ne'] at he
  rw [← he, mul_comm y]
  exact mul_lt_mul_of_pos_right (cosh_strictMonoOn ht.1.le hy.le ht.2) hy

theorem ratio_strictAnti : StrictAntiOn (fun y : ℝ => y / sinh y) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (continuousOn_id.div continuous_sinh.continuousOn (fun _ hy => sinh_ne_zero.mpr
      (mem_Ioi.mp hy).ne')) ?_
  intro y hy
  rw [interior_Ioi, mem_Ioi] at hy
  have hs := (sinh_pos_iff.mpr hy).ne'
  have he := (hasDerivAt_id' y).div (hasDerivAt_sinh y) hs
  change deriv ((fun x => x) / sinh) y < 0
  rw [he.deriv, one_mul]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (sinh_lt_mul_cosh hy)) (sq_pos_of_ne_zero hs)

theorem ratio_pos {y : ℝ} (hy : 0 < y) : 0 < y / sinh y :=
  div_pos hy (sinh_pos_iff.mpr hy)

theorem ratio_lt_one {y : ℝ} (hy : 0 < y) : y / sinh y < 1 :=
  (div_lt_one (sinh_pos_iff.mpr hy)).mpr (self_lt_sinh_iff.mpr hy)

theorem angle_pos {y : ℝ} (hy : 0 < y) : 0 < angle y :=
  arccos_pos.mpr (ratio_lt_one hy)

theorem angle_lt {y : ℝ} (hy : 0 < y) : angle y < π / 2 :=
  arccos_lt_pi_div_two.mpr (ratio_pos hy)

theorem cos_angle {y : ℝ} (hy : 0 < y) : cos (angle y) = y / sinh y :=
  cos_arccos (by linarith [ratio_pos hy]) (ratio_lt_one hy).le

theorem angle_strictMono : StrictMonoOn angle (Ioi 0) := by
  intro x hx y hy hxy
  exact arccos_lt_arccos (by linarith [ratio_pos (mem_Ioi.mp hy)])
    (ratio_strictAnti hx hy hxy) (ratio_lt_one hx).le

theorem sin_angle_pos {y : ℝ} (hy : 0 < y) : 0 < sin (angle y) :=
  sin_pos_of_pos_of_lt_pi (angle_pos hy) ((angle_lt hy).trans (half_lt_self pi_pos))


theorem abscissa_pos {y : ℝ} (hy : 0 < y) : 0 < abscissa y :=
  mul_pos (cosh_pos _) (sin_angle_pos hy)

private theorem gap_aux {a y : ℝ} (hy : 0 < y) (ha : 0 ≤ a) (hay : a < angle y) :
    angle y - a < cosh y * (sin (angle y) - sin a) := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope sin cos hay continuous_sin.continuousOn
    (fun x _ => hasDerivAt_sin x)
  rw [eq_div_iff (sub_pos.mpr hay).ne'] at he
  have hc : cos (angle y) < cos t := cos_lt_cos_of_nonneg_of_le_pi
    (ha.trans ht.1.le) (by linarith [angle_lt hy, pi_pos]) ht.2
  have hm : 1 < cosh y * cos (angle y) := by
    rw [cos_angle hy, ← mul_div_assoc, one_lt_div (sinh_pos_iff.mpr hy), mul_comm]
    exact sinh_lt_mul_cosh hy
  rw [← he, ← mul_assoc]
  exact lt_mul_of_one_lt_left (sub_pos.mpr hay)
    (hm.trans (mul_lt_mul_of_pos_left hc (cosh_pos _)))

theorem gap_pos {y : ℝ} (hy : 0 < y) : 0 < gap y := by
  simpa [gap, abscissa, sub_pos] using gap_aux hy (le_refl _) (angle_pos hy)

theorem gap_strictMono : StrictMonoOn gap (Ioi 0) := by
  intro x hx y hy hxy
  have h₁ := gap_aux hy (angle_pos hx).le (angle_strictMono hx hy hxy)
  have h₂ := mul_lt_mul_of_pos_right
    (cosh_strictMonoOn (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le hxy) (sin_angle_pos hx)
  unfold gap abscissa
  linarith

theorem gap_continuous : ContinuousOn gap (Ioi 0) := by
  have ha : ContinuousOn angle (Ioi 0) :=
    continuous_arccos.comp_continuousOn (continuousOn_id.div continuous_sinh.continuousOn
      fun _ hy => sinh_ne_zero.mpr (mem_Ioi.mp hy).ne')
  exact (continuous_cosh.continuousOn.mul (continuous_sin.comp_continuousOn ha)).sub ha

theorem gap_one : gap 1 < π := by
  have h₁ : cosh 1 < 3 := by
    linarith [sinh_add_cosh 1, exp_one_lt_three, sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 1)]
  have h₂ := mul_le_mul_of_nonneg_left (sin_le_one (angle 1)) (cosh_pos 1).le
  unfold gap abscissa
  linarith [pi_gt_three, angle_pos (by norm_num : (0 : ℝ) < 1)]


theorem gap_large (b : ℝ) : ∃ y, 1 ≤ y ∧ b ≤ gap y := by
  let c := sin (angle 1)
  let y := max 1 ((b + π) / c)
  have hc : 0 < c := sin_angle_pos zero_lt_one
  have hy : 1 ≤ y := le_max_left _ _
  have hy' := zero_lt_one.trans_le hy
  have hm : b + π ≤ y * c := (div_le_iff₀ hc).mp (le_max_right _ _)
  have hs : c ≤ sin (angle y) := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans (angle_pos zero_lt_one).le) (angle_lt hy').le
    (angle_strictMono.monotoneOn zero_lt_one hy' hy)
  have h := mul_le_mul ((self_lt_sinh_iff.mpr hy').trans (sinh_lt_cosh y)).le hs
    hc.le (cosh_pos _).le
  refine ⟨y, hy, ?_⟩
  unfold gap abscissa
  linarith [angle_lt hy', pi_pos]

theorem exists_height {b : ℝ} (hb : π ≤ b) : ∃ y, 0 < y ∧ gap y = b := by
  obtain ⟨y, hy, hm⟩ := gap_large b
  have h := gap_continuous.mono (show Icc 1 y ⊆ Ioi 0 from
    fun x hx => zero_lt_one.trans_le hx.1)
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hy h
    (show b ∈ Icc (gap 1) (gap y) from ⟨gap_one.le.trans hb, hm⟩)
  exact ⟨x, zero_lt_one.trans_le hx.1, hxe⟩

end HeineShephard.Poles

