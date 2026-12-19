module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Derivatives of compact convex graphs

Bounded variation gives an integrable derivative. The one-sided fundamental
theorem of calculus applies on the entire interval, even for vertical tangents. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

/-- A continuous convex endpoint of a horizontal section. No Lipschitz bound
is assumed at the supporting lines. -/
structure Curve (H : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < H
  convex : ConvexOn ℝ (Icc 0 H) f
  cont : ContinuousOn f (Icc 0 H)

variable {H a b : ℝ} {f : ℝ → ℝ}

theorem variation_of_mono (hab : a ≤ b) (hm : MonotoneOn f (Icc a b)) :
    BoundedVariationOn f (Icc a b) := by
  have h := hm.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [inter_self] at h
  rw [BoundedVariationOn,h]
  exact ENNReal.ofReal_ne_top

theorem Curve.variation (h : Curve H f) : BoundedVariationOn f (Icc 0 H) := by
  obtain ⟨m,hm,he⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.pos.le) h.cont
  have h₁ : MonotoneOn (-f) (Icc 0 m) := by
    intro x hx y hy hxy
    have hx' : x ∈ Icc 0 H := ⟨hx.1,hx.2.trans hm.2⟩
    have hle := h.convex.le_max_of_mem_segment hx' hm
      (show y ∈ segment ℝ x m by rw [segment_eq_Icc hx.2]; exact ⟨hxy,hy.2⟩)
    rw [max_eq_left (he hx')] at hle
    exact neg_le_neg hle
  have h₂ : MonotoneOn f (Icc m H) := by
    intro x hx y hy hxy
    have hy' : y ∈ Icc 0 H := ⟨hm.1.trans hy.1,hy.2⟩
    have hle := h.convex.le_max_of_mem_segment hm hy'
      (show x ∈ segment ℝ m y by rw [segment_eq_Icc hy.1]; exact ⟨hx.1,hxy⟩)
    rwa [max_eq_right (he hy')] at hle
  have h₃ : BoundedVariationOn f (Icc 0 m) := by
    simpa only [BoundedVariationOn,eVariationOn,Pi.neg_apply,edist_neg_neg] using
      variation_of_mono hm.1 h₁
  have hj := eVariationOn.Icc_add_Icc f hm.1 hm.2 (mem_univ m)
  simp only [univ_inter] at hj
  unfold BoundedVariationOn
  rw [← hj]
  exact ENNReal.add_ne_top.mpr ⟨h₃,variation_of_mono hm.2 h₂⟩

theorem Curve.variation' (h : Curve H f) : BoundedVariationOn f (uIcc 0 H) := by
  rw [uIcc_of_le h.pos.le]
  exact h.variation

theorem Curve.ae_mem (h : Curve H f) : ∀ᵐ x : ℝ, x ∈ Icc 0 H → DifferentiableAt ℝ f x := by
  simpa only [uIcc_of_le h.pos.le] using h.variation'.ae_differentiableAt_of_mem_uIcc

theorem Curve.ae_diff (h : Curve H f) :
    ∀ᵐ x ∂volume.restrict (Icc 0 H), DifferentiableAt ℝ f x :=
  (ae_restrict_iff' measurableSet_Icc).mpr h.ae_mem

theorem Curve.integrable (h : Curve H f) : IntervalIntegrable (deriv f) volume 0 H :=
  h.variation'.intervalIntegrable_deriv

theorem Curve.integrableOn (h : Curve H f) : IntegrableOn (deriv f) (Icc 0 H) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le h.pos.le).mp h.integrable

def right (f : ℝ → ℝ) (x : ℝ) := derivWithin f (Ioi x) x

theorem right_eq {x : ℝ} (h : DifferentiableAt ℝ f x) : right f x = deriv f x :=
  h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)

theorem Curve.integrable_right (h : Curve H f) : IntervalIntegrable (right f) volume 0 H := by
  apply h.integrable.congr_ae
  rw [uIoc_of_le h.pos.le]
  filter_upwards [ae_restrict_of_ae h.ae_mem, ae_restrict_mem measurableSet_Ioc] with t hd ht
  exact (right_eq (hd (Ioc_subset_Icc_self ht))).symm

theorem Curve.hasRight (h : Curve H f) {x : ℝ} (hx : x ∈ Ioo 0 H) :
    HasDerivWithinAt f (right f x) (Ioi x) x :=
  h.convex.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [interior_Icc])

theorem Curve.delta (h : Curve H f) (ha : 0 ≤ a) (hb : b ≤ H) (hab : a ≤ b) :
    ∫ t in a..b, deriv f t = f b - f a := by
  have hsub : Icc a b ⊆ Icc 0 H := Icc_subset_Icc ha hb
  calc
    _ = ∫ t in a..b, right f t := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le hab]
      filter_upwards [h.ae_mem] with x hd hx
      exact (right_eq (hd (hsub (Ioc_subset_Icc_self hx)))).symm
    _ = f b - f a := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (h.cont.mono hsub)
        (fun x hx => h.hasRight ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)
        (h.integrable_right.mono_set ?_)
      rwa [uIcc_of_le hab,uIcc_of_le h.pos.le]

theorem Curve.moment (h : Curve H f) :
    (∫ t in (0:ℝ)..H, deriv f t * t) = f H * H - ∫ t in (0:ℝ)..H, f t := by
  have hf : IntervalIntegrable f volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.pos.le]
    exact h.cont
  have hi : IntervalIntegrable (fun x => right f x * x) volume 0 H :=
    h.integrable_right.mul_continuousOn continuousOn_id
  have hp : (∫ t in (0:ℝ)..H, right f t * t + f t) =
      f H * H - f 0 * 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun x => f x * x) h.pos.le (h.cont.mul continuousOn_id) ?_ (hi.add hf)
    intro x hx
    have hm := (h.hasRight hx).mul (hasDerivWithinAt_id x (Ioi x))
    simp only [id_eq,mul_one] at hm
    exact hm
  rw [intervalIntegral.integral_add hi hf,mul_zero,sub_zero] at hp
  rw [← eq_sub_iff_add_eq.mpr hp]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le h.pos.le]
  filter_upwards [h.ae_mem] with x hd hx
  rw [right_eq (hd (Ioc_subset_Icc_self hx))]

theorem Curve.monotone (h : Curve H f) {x y : ℝ} (hx : x ∈ Icc 0 H) (hy : y ∈ Icc 0 H)
    (hd : DifferentiableAt ℝ f x) (he : DifferentiableAt ℝ f y) (hxy : x ≤ y) :
    deriv f x ≤ deriv f y := by
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  exact (h.convex.deriv_le_slope hx hy hxy hd).trans (h.convex.slope_le_deriv hx hy hxy he)

end HeineShephard.Sections
