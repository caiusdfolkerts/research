module

public import HeineShephard.Analysis.Horizontal
public import PaperLib.Analysis.Contour.RectangularResidue
public import PaperLib.Analysis.Complex.StripResidue

/-! # Shifting the integral of a meromorphic function

Only decay on the two vertical sides and analyticity on the closed
strip away from a specified finite set are used. The open neighborhood
required by the residue theorem is constructed here.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open Filter MeasureTheory Set Complex TauCeti.Contour
open scoped Topology Real

def across (G : ℂ → ℂ) (y : ℝ) : ℂ := ∫ x, G (line y x)

def EdgeDecay (G : ℂ → ℂ) (a b : ℝ) :=
  ∃ M R : ℝ, 0 ≤ M ∧ ∀ w : ℂ, w.im ∈ Icc a b → R ≤ ‖w‖ →
    ‖G w‖ ≤ M / ‖w‖

theorem shift_across {G : ℂ → ℂ} {a b : ℝ} {S : Finset ℂ} (hab : a ≤ b)
    (hS : ∀ z ∈ S, a < z.im ∧ z.im < b)
    (ha : ∀ w : ℂ, w.im ∈ Icc a b → w ∉ S → AnalyticAt ℂ G w)
    (hm : ∀ z ∈ S, MeromorphicAt G z)
    (hi : Integrable (fun x => G (line a x))) (hj : Integrable (fun x => G (line b x)))
    (hv : EdgeDecay G a b) :
    across G a - across G b = 2 * π * I * ∑ z ∈ S, residue G z := by
  let U := {w : ℂ | AnalyticAt ℂ G w} ∪ (S : Set ℂ)
  have hu : {w : ℂ | w.im ∈ Icc a b} ⊆ U := by
    intro w hw
    by_cases h : w ∈ S
    · exact Or.inr h
    · exact Or.inl (ha w hw h)
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    rcases hw with h|h
    · exact mem_of_superset (isOpen_analyticAt ℂ G |>.mem_nhds h) subset_union_left
    · exact mem_of_superset
        (Complex.continuous_im.continuousAt (Icc_mem_nhds (hS w h).1 (hS w h).2)) hu
  have hd : DifferentiableOn ℂ G (U \ (S : Set ℂ)) :=
    fun _ hw => (show AnalyticAt ℂ G _ from hw.1.resolve_right hw.2).differentiableAt.differentiableWithinAt
  obtain ⟨M, R, hM, h⟩ := hv
  have ht : Tendsto (fun x : ℝ => M / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have le (x : ℝ) (hx : R ≤ x) (hp : 0 < x) (w : ℂ)
      (hy : w.im ∈ Icc a b) (hw : x ≤ |w.re|) : ‖G w‖ ≤ M / x := by
    have hle := hw.trans (Complex.abs_re_le_norm w)
    exact (h w hy (hx.trans hle)).trans (div_le_div_of_nonneg_left hM hp hle)
  apply Complex.integral_horizontal_shift_eq_two_pi_I_sum_residue hab ho hu hS hd hm hi hj
  · refine Complex.tendsto_verticalSegment_atTop_zero_of_bound ?_ ht
    filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with x hx hp y hy
    exact le x hx hp _ (by simpa [uIcc_of_le hab] using hy) (by simpa using le_abs_self x)
  · refine Complex.tendsto_verticalSegment_neg_atTop_zero_of_bound ?_ ht
    filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with x hx hp y hy
    exact le x hx hp _ (by simpa [uIcc_of_le hab] using hy) (by simpa using le_abs_self x)


theorem close_above {G : ℂ → ℂ} {a : ℝ}
    (ha : ∀ w : ℂ, a ≤ w.im → AnalyticAt ℂ G w)
    (hi : ∀ y : ℝ, a ≤ y → Integrable (fun x => G (line y x)))
    (hv : ∀ y : ℝ, a ≤ y → EdgeDecay G a y)
    (ht : Tendsto (across G) atTop (𝓝 0)) :
    across G a = 0 := by
  refine tendsto_nhds_unique tendsto_const_nhds (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop a] with y hy
  have h := shift_across (G := G) (S := ∅) hy (by simp)
    (fun w hw _ => ha w hw.1) (by simp) (hi _ le_rfl) (hi _ hy) (hv y hy)
  rw [Finset.sum_empty, mul_zero, sub_eq_zero] at h
  exact h.symm

theorem close_below {G : ℂ → ℂ} {b : ℝ} {S : Finset ℂ}
    (hS : ∀ z ∈ S, z.im < b)
    (ha : ∀ w : ℂ, w.im ≤ b → w ∉ S → AnalyticAt ℂ G w)
    (hm : ∀ z ∈ S, MeromorphicAt G z)
    (hi : ∀ᶠ y in atTop, Integrable (fun x => G (line (-y) x)))
    (hj : Integrable (fun x => G (line b x)))
    (hv : ∀ᶠ y in atTop, EdgeDecay G (-y) b)
    (ht : Tendsto (fun y => across G (-y)) atTop (𝓝 0)) :
    -across G b = 2 * π * I * ∑ z ∈ S, residue G z := by
  have he : ∀ᶠ y : ℝ in atTop, ∀ z ∈ S, -y < z.im :=
    (S.eventually_all).mpr fun z _ =>
      (eventually_gt_atTop (-z.im)).mono fun y hy => by linarith
  have h := ht.sub (tendsto_const_nhds (x := across G b))
  rw [zero_sub] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (-b), hi, hv, he] with y hy h₁ h₂ h₃
  exact (shift_across (by linarith : -y ≤ b) (S := S)
    (fun z hz => ⟨h₃ z hz, hS z hz⟩) (fun w hw => ha w hw.2) hm h₁ hj h₂).symm

end HeineShephard.Spectral

