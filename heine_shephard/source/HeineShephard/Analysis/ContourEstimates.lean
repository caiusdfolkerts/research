module

public import HeineShephard.Analysis.KernelBounds

/-! # Three horizontal integrals

The lower integral tends to zero as its height tends to minus infinity.
The part of the upper integral from the interior eigenfunction vanishes
by closing above. The reflected tail pays the full exponential factor.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Complex Filter Set MeasureTheory
open scoped Topology

variable {p : Parameter} {C : ℂ → ℂ} {E f : ℝ → ℝ} {z s : ℂ} {τ δ L : ℝ}

theorem bottom_integral (d : StripData p C z τ δ) (hE : Window (-2) 0 E)
    (hb : sqNorm E ≤ 32) (s : ℂ) :
    (∀ᶠ y in atTop, Integrable (fun x => differenceKernel p C E s (line (-y) x))) ∧
      Tendsto (fun y => across (differenceKernel p C E s) (-y)) atTop (𝓝 0) := by
  have h₀ : ∀ᶠ y in atTop,
      Integrable (fun x => differenceKernel p C E s (line (-y) x)) ∧
        ‖across (differenceKernel p C E s) (-y)‖ ≤ 16 * ‖s - p.1‖ * lineCost 32 y := by
    filter_upwards [eventually_ge_atTop (radius p s)] with y hy
    have hp := zero_lt_one.trans_le ((radius_ge p s).trans hy)
    have hr (x : ℝ) : radius p s ≤ ‖line (-y) x‖ :=
      hy.trans (by simpa [abs_of_pos hp] using line_norm_ge (-y) x)
    have hi (x : ℝ) : (line (-y) x).im ≤ 0 := by simp [hp.le]
    rw [← lineCost_neg]
    refine hE.integrate_line hb (neg_ne_zero.mpr hp.ne') (decays.neg (neg_nonpos.mpr hp.le))
      (by positivity) (continuous_iff_continuousAt.mpr ?_) (fun x =>
        difference_bound d.fac E (hi x) (hr x))
    intro x
    have hn := zero_lt_one.trans_le ((radius_ge p s).trans (hr x))
    have he := half_pos hn
    have h₁ := norm_pos_iff.mp (he.trans_le (far_left (hr x)))
    have h₂ := norm_pos_iff.mp (he.trans_le (far_right (hr x)))
    have hc := (tailRatio_analytic d.fac hE (hi x)).continuousAt
    exact (ContinuousAt.div (continuousAt_const.mul hc)
      ((continuousAt_id.sub continuousAt_const).mul (continuousAt_id.sub continuousAt_const))
      (mul_ne_zero h₁ h₂)).comp (line_continuous (-y)).continuousAt
  refine ⟨h₀.mono fun _ h => h.1, ?_⟩
  have ht := (lineCost_atTop 32).const_mul (16 * ‖s - p.1‖)
  rw [mul_zero] at ht
  exact squeeze_zero_norm' (h₀.mono fun _ h => h.2) ht


def interiorTerm (p : Parameter) (C : ℂ → ℂ) (f : ℝ → ℝ) (s w : ℂ) : ℂ :=
  multiplier p C s w * hat f w

def reflectedTerm (L : ℝ) (p : Parameter) (C : ℂ → ℂ) (E : ℝ → ℝ) (s w : ℂ) : ℂ :=
  multiplier p C s w * traveling L w * hat E (-w) / denom p w

theorem interior_integral (hc : IsFactor p C) (h : EigenData L p f)
    (hs : s.im ≤ 0) (ht : 0 < τ) :
    Integrable (fun x => interiorTerm p C f s (line τ x)) ∧ across (interiorTerm p C f s) τ = 0 := by
  have ha (w : ℂ) (hw : τ ≤ w.im) : AnalyticAt ℂ (interiorTerm p C f s) w :=
    (multiplier_analytic hc hs (ht.trans_le hw)).mul (h.window.entire.analyticAt _)
  have hn := topBound_nonneg p s ht
  have he (y : ℝ) (hy : τ ≤ y) : Integrable (fun x => interiorTerm p C f s (line y x)) ∧
      ‖across (interiorTerm p C f s) y‖ ≤ topBound p s τ * lineCost 1 y := by
    have hp := ht.trans_le hy
    refine h.window.integrate_line h.bound hp.ne' (decays.pos hp.le) hn
      (continuous_iff_continuousAt.mpr ?_) ?_
    · intro x
      exact (ha _ (by simpa using hy : τ ≤ (line y x).im)).continuousAt.comp
        (line_continuous y).continuousAt
    · intro x
      rw [interiorTerm, norm_mul, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (multiplier_bound hc hs ht (by simpa)) (norm_nonneg _)
  refine ⟨(he _ le_rfl).1, close_above ha (fun y hy => (he y hy).1) ?_ ?_⟩
  · intro y _
    have hp : 0 ≤ ∫ t, ‖f t‖ := integral_nonneg fun _ => norm_nonneg _
    refine ⟨topBound p s τ * ∫ t, ‖f t‖, 0, mul_nonneg hn hp, ?_⟩
    intro w hw _
    have h₁ := multiplier_bound hc hs ht hw.1
    have h₂ := h.window.norm_hat_le (decays.pos (ht.le.trans hw.1))
    rw [interiorTerm, norm_mul, mul_div_right_comm]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (div_nonneg hn (norm_nonneg _))
  · have hl := (lineCost_atTop 1).const_mul (topBound p s τ)
    rw [mul_zero] at hl
    exact squeeze_zero_norm' ((eventually_ge_atTop τ).mono fun y hy => (he y hy).2) hl


theorem reflected_integral (d : StripData p C z τ δ) (hE : Window (-2) 0 E)
    (hb : sqNorm E ≤ 32) (hs : s.im ≤ 0) (L : ℝ) :
    Integrable (fun x => reflectedTerm L p C E s (line τ x)) ∧
      ‖across (reflectedTerm L p C E s) τ‖ ≤
        topBound p s τ * Real.exp (-τ * L) / δ * lineCost 32 τ := by
  have hn := topBound_nonneg p s d.tau
  have hδ := d.margin
  refine hE.integrate_reflected hb d.tau.ne' (decays.neg (neg_nonpos.mpr d.tau.le))
    (by positivity) (continuous_iff_continuousAt.mpr ?_) ?_
  · intro x
    have ha := (multiplier_analytic d.fac hs
      (by simpa using d.tau : 0 < (line τ x).im)).continuousAt
    have ht : Continuous (traveling L) := by unfold traveling; fun_prop
    have he : Continuous (fun w => hat E (-w)) := hE.entire.continuous.comp continuous_neg
    have hd := (denom_entire d.sym p).continuous.continuousAt (x := line τ x)
    exact (((ha.mul ht.continuousAt).mul he.continuousAt).div hd
      (d.top_ne (line_im τ x))).comp (line_continuous τ).continuousAt
  · intro x
    have ht := d.top _ (line_im τ x)
    have hm := multiplier_bound d.fac hs d.tau (line_im τ x).ge
    rw [reflectedTerm, norm_div, norm_mul, norm_mul, traveling_norm, line_im]
    calc
      _ ≤ topBound p s τ / ‖line τ x‖ * Real.exp (-τ * L) *
          ‖hat E (-line τ x)‖ / δ := by gcongr
      _ = _ := by ring

theorem top_integral (d : StripData p C z τ δ) (h : EigenData L p f) (hs : s.im ≤ 0) :
    Integrable (fun x => differenceKernel p C (exterior p f) s (line τ x)) ∧
      ‖across (differenceKernel p C (exterior p f) s) τ‖ ≤
        topBound p s τ * Real.exp (-τ * L) / δ * lineCost 32 τ := by
  obtain ⟨hi, he⟩ := interior_integral d.fac h hs d.tau
  obtain ⟨hr, hb⟩ := reflected_integral d (h.ext_window d.sym) (h.ext_bound d.sym d.kbound) hs L
  have hu : (fun x => differenceKernel p C (exterior p f) s (line τ x)) =
      fun x => -interiorTerm p C f s (line τ x) - reflectedTerm L p C (exterior p f) s (line τ x) := by
    ext1 x
    have hp : 0 < (line τ x).im := by simpa using d.tau
    have hn := d.top_ne (line_im τ x)
    rw [difference_upper d.fac _ _ hp, interiorTerm, reflectedTerm]
    field_simp
    linear_combination (multiplier p C s (line τ x)) * h.transform d.sym (line τ x)
  unfold across at *
  rw [hu]
  refine ⟨hi.neg.sub hr, ?_⟩
  have hi' : Integrable (fun x => -interiorTerm p C f s (line τ x)) := hi.neg
  rw [integral_sub hi' hr, integral_neg, he, neg_zero, zero_sub, norm_neg]
  exact hb

end HeineShephard.Spectral

