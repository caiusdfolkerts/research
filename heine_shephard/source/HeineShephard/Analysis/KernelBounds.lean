module

public import HeineShephard.Analysis.TailRatio

/-! # Estimates for the subtracted Cauchy kernel -/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Complex MeasureTheory Filter Set
open scoped Topology

variable {p : Parameter} {C : ℂ → ℂ} {E : ℝ → ℝ} {z s w : ℂ} {τ δ : ℝ}

theorem tailRatio_bound (hc : IsFactor p C) (E : ℝ → ℝ) (hw : w.im ≤ 0) :
    ‖tailRatio p C E w‖ ≤ 2 * (1 + ‖w‖) * ‖hat E w‖ := by
  have hn := hc.lower (w := -w) (by simpa)
  rw [tailRatio_lower hc E hw, norm_div, norm_mul]
  have hm : ‖1 + I * w‖ ≤ 1 + ‖w‖ := by
    simpa using norm_add_le (1 : ℂ) (I * w)
  calc
    _ ≤ (1 + ‖w‖) * ‖hat E w‖ / (1 / 2) :=
      by gcongr
    _ = _ := by ring

def radius (p : Parameter) (s : ℂ) := max 1 (max (2 * ‖s‖) (2 * ‖(p.1 : ℂ)‖))

theorem radius_ge (p : Parameter) (s : ℂ) : 1 ≤ radius p s := le_max_left _ _

theorem far_left (hw : radius p s ≤ ‖w‖) : ‖w‖ / 2 ≤ ‖w - s‖ := by
  have hl : 2 * ‖s‖ ≤ ‖w‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  linarith [norm_sub_norm_le w s]

theorem far_right (hw : radius p s ≤ ‖w‖) : ‖w‖ / 2 ≤ ‖w - p.1‖ := by
  have hl : 2 * ‖(p.1 : ℂ)‖ ≤ ‖w‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  linarith [norm_sub_norm_le w (p.1 : ℂ)]


theorem difference_bound (hc : IsFactor p C) (E : ℝ → ℝ) (h₀ : w.im ≤ 0)
    (hw : radius p s ≤ ‖w‖) :
    ‖differenceKernel p C E s w‖ ≤ 16 * ‖s - p.1‖ * (‖hat E w‖ / ‖w‖) := by
  have hu := (radius_ge p s).trans hw
  have hn : 0 < ‖w‖ := zero_lt_one.trans_le hu
  have h₁ := far_left hw
  have h₂ := far_right hw
  have ht := tailRatio_bound hc E h₀
  rw [differenceKernel, norm_div, norm_mul, norm_mul]
  calc
    _ ≤ ‖s - p.1‖ * (2 * (2 * ‖w‖) * ‖hat E w‖) / ((‖w‖ / 2) * (‖w‖ / 2)) := by
      have hb : ‖tailRatio p C E w‖ ≤ 2 * (2 * ‖w‖) * ‖hat E w‖ := by
        refine ht.trans ?_
        gcongr
        linarith
      gcongr
    _ = 16 * ‖s - p.1‖ * (‖hat E w‖ / ‖w‖) := by field_simp; ring

def topBound (p : Parameter) (s : ℂ) (τ : ℝ) :=
  3 / 2 * ‖s - p.1‖ * (1 + ‖s + p.1‖ / τ)

theorem topBound_nonneg (p : Parameter) (s : ℂ) (ht : 0 < τ) : 0 ≤ topBound p s τ := by
  unfold topBound
  positivity

theorem above_lower (hs : s.im ≤ 0) (hw : τ ≤ w.im) :
    τ ≤ ‖w - s‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im]
  exact (by linarith : τ ≤ w.im - s.im).trans (le_abs_self _)

theorem multiplier_bound (hc : IsFactor p C) (hs : s.im ≤ 0) (ht : 0 < τ) (hw : τ ≤ w.im) :
    ‖multiplier p C s w‖ ≤ topBound p s τ / ‖w‖ := by
  have hi := ht.trans_le hw
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr (fun e => hi.ne' (congrArg Complex.im e))
  have hn := norm_minu hi.le
  have hh := above_lower hs hw
  have hk := hc.upper hi.le
  have h₁ : ‖w + p.1‖ / ‖w - s‖ ≤ 1 + ‖s + p.1‖ / τ := by
    have h : ‖w + p.1‖ ≤ ‖w - s‖ + ‖s + p.1‖ :=
      (congrArg norm (show w + p.1 = (w - s) + (s + p.1) by ring)).trans_le (norm_add_le _ _)
    refine (div_le_div_of_nonneg_right h (norm_nonneg _)).trans ?_
    rw [add_div, div_self (ht.trans_le hh).ne']
    gcongr
  rw [multiplier, norm_div, norm_mul, norm_mul, norm_mul, topBound]
  calc
    _ = ‖C w‖ * ‖s - p.1‖ * (‖w + p.1‖ / ‖w - s‖) / ‖1 - I * w‖ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by gcongr


theorem multiplier_far (hc : IsFactor p C) (h₀ : 0 ≤ w.im) (hw : radius p s ≤ ‖w‖) :
    ‖multiplier p C s w‖ ≤ 6 * ‖s - p.1‖ / ‖w‖ := by
  have hp : 0 < ‖w‖ := zero_lt_one.trans_le ((radius_ge p s).trans hw)
  have hn := norm_minu h₀
  have hh := far_left hw
  have hk := hc.upper h₀
  have hu : ‖w + p.1‖ ≤ 2 * ‖w‖ := by
    have h : 2 * ‖(p.1 : ℂ)‖ ≤ ‖w‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
    linarith [norm_add_le w (p.1 : ℂ)]
  rw [multiplier, norm_div, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ ‖s - p.1‖ * (3 / 2) * (2 * ‖w‖) / (‖w‖ * (‖w‖ / 2)) := by gcongr
    _ = _ := by field_simp; ring

theorem difference_decay (d : StripData p C z τ δ) (hE : Window (-2) 0 E)
    (s : ℂ) (a : ℝ) : EdgeDecay (differenceKernel p C E s) a τ := by
  obtain ⟨M, hM⟩ := hE.norm_hat_strip τ
  let D := max (∫ x, ‖E x‖) |M|
  have hD : 0 ≤ D := le_max_of_le_right (abs_nonneg _)
  refine ⟨16 * ‖s - p.1‖ * D, max (radius p s) (4 * Real.exp τ), by positivity, ?_⟩
  intro w hw hu
  have hr := (le_max_left _ _).trans hu
  have hf := (le_max_right _ _).trans hu
  have hp := zero_lt_one.trans_le ((radius_ge p s).trans hr)
  rcases le_or_gt w.im 0 with hi|hi
  · have he : ‖hat E w‖ ≤ D := (hE.norm_hat_le (decays.neg hi)).trans (le_max_left _ _)
    rw [mul_div_assoc]
    exact (difference_bound d.fac E hi hr).trans (by gcongr)
  · have he : ‖hat E w‖ ≤ D :=
      (hM w hi.le hw.2).trans ((le_abs_self _).trans (le_max_right _ _))
    have hn := d.far w hi.le hw.2 hf
    have hb := multiplier_far d.fac hi.le hr
    rw [difference_upper d.fac E s hi, norm_div, norm_mul]
    calc
      _ ≤ 6 * ‖s - p.1‖ / ‖w‖ * D / (1 / 2) := by gcongr
      _ = 12 * ‖s - p.1‖ * D / ‖w‖ := by ring
      _ ≤ _ := by gcongr; norm_num

end HeineShephard.Spectral

