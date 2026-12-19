module

public import HeineShephard.Analysis.Geometry
public import HeineShephard.Analysis.Move
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Meromorphic continuation of the exterior quotient

The lower formula is used on a neighborhood of every point in the
closed lower half-plane. The upper formula fills in the removable value
at i and exhibits the two simple poles. The two agree as functions,
including the totalized division convention at a pole.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Filter Set MeasureTheory Complex TauCeti.Contour
open scoped Topology Real ComplexConjugate

def tailRatio (p : Parameter) (C : ℂ → ℂ) (E : ℝ → ℝ) (w : ℂ) : ℂ :=
  if C (-w) = 0 then
    (w^2 - (p.1 : ℂ)^2) * C w * hat E w / ((1 - I * w) * denom p w)
  else (1 + I * w) * hat E w / C (-w)

def differenceKernel (p : Parameter) (C : ℂ → ℂ) (E : ℝ → ℝ) (s w : ℂ) : ℂ :=
  (s - p.1) * tailRatio p C E w / ((w - s) * (w - p.1))

def multiplier (p : Parameter) (C : ℂ → ℂ) (s w : ℂ) : ℂ :=
  (s - p.1) * C w * (w + p.1) / ((1 - I * w) * (w - s))

def amplitude (p : Parameter) (C : ℂ → ℂ) (z : ℂ) : ℂ :=
  (C z) ^ 2 / ((1 - I * z) ^ 2 * deriv (denom p) z)

variable {p : Parameter} {C : ℂ → ℂ} {E : ℝ → ℝ} {s z w : ℂ} {τ δ : ℝ}

theorem tailRatio_lower (hc : IsFactor p C) (E : ℝ → ℝ) (hw : w.im ≤ 0) :
    tailRatio p C E w = (1 + I * w) * hat E w / C (-w) := by
  rw [tailRatio, ite_eq_right (hc.ne (by simpa))]

theorem tailRatio_analytic (hc : IsFactor p C) (hE : Window (-2) 0 E) (hw : w.im ≤ 0) :
    AnalyticAt ℂ (tailRatio p C E) w := by
  have hn : C (-w) ≠ 0 := hc.ne (by simpa)
  have h : AnalyticAt ℂ (fun t => (1 + I * t) * hat E t / C (-t)) w := by
    exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul
      (hE.entire.analyticAt _)).div ((hc.entire.analyticAt _).comp analyticAt_id.neg) hn
  refine h.congr ?_
  filter_upwards [((hc.entire.continuous.comp continuous_neg).continuousAt
    (x := w)).eventually_ne hn] with x hx
  exact (ite_eq_right hx).symm


theorem tailRatio_upper (hc : IsFactor p C) (E : ℝ → ℝ) (hw : 0 < w.im) :
    tailRatio p C E w =
    (w^2 - (p.1 : ℂ)^2) * C w * hat E w / ((1 - I * w) * denom p w) := by
  rw [tailRatio]
  split
  · rfl
  next hn =>
    have hd : denom p w ≠ 0 := by
      intro h
      have he := hc.factor w
      rw [h, mul_zero] at he
      exact mul_ne_zero (mul_ne_zero (separated_sq hw _) (hc.ne hw.le)) hn he
    rw [div_eq_div_iff hn (mul_ne_zero (minu_ne hw.le) hd)]
    have he : (1 + I * w) * (1 - I * w) = 1 + w ^ 2 := by
      rw [← sq_sub_sq, one_pow, mul_pow, Complex.I_sq]
      ring
    linear_combination (hat E w * denom p w) * he - (hat E w) * hc.factor w

theorem difference_upper (hc : IsFactor p C) (E : ℝ → ℝ) (s : ℂ) (hw : 0 < w.im) :
    differenceKernel p C E s w = multiplier p C s w * hat E w / denom p w := by
  rw [differenceKernel, tailRatio_upper hc E hw, multiplier, sq_sub_sq]
  have hn := sub_ne_zero.mpr (separated_real hw p.1)
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem multiplier_analytic (hc : IsFactor p C) (hs : s.im ≤ 0) (hw : 0 < w.im) :
    AnalyticAt ℂ (multiplier p C s) w := by
  exact ((analyticAt_const.mul (hc.entire.analyticAt w)).mul
    (analyticAt_id.add analyticAt_const)).div
    ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul
      (analyticAt_id.sub analyticAt_const))
    (mul_ne_zero (minu_ne hw.le) (sub_ne_zero.mpr (separated hw hs)))

theorem difference_germ (hc : IsFactor p C) (E : ℝ → ℝ) (s : ℂ) (hw : 0 < w.im) :
    differenceKernel p C E s =ᶠ[𝓝 w] fun t => multiplier p C s t * hat E t / denom p t := by
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hw)] with t ht
  exact difference_upper hc E s ht


theorem difference_analytic (d : StripData p C z τ δ) (hE : Window (-2) 0 E)
    (hs : s.im ≤ 0) (hw : w.im ≤ τ) (h₁ : w ≠ s) (h₂ : w ≠ (p.1 : ℂ))
    (h₃ : w ≠ z) (h₄ : w ≠ -conj z) :
    AnalyticAt ℂ (differenceKernel p C E s) w := by
  rcases le_or_gt w.im 0 with h|h
  · exact (analyticAt_const.mul (tailRatio_analytic d.fac hE h)).div
      ((analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const))
      (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))
  · have hn : denom p w ≠ 0 := fun he => (d.roots w h hw he).elim h₃ h₄
    exact (((multiplier_analytic d.fac hs h).mul (hE.entire.analyticAt w)).div
      ((denom_entire d.sym p).analyticAt w) hn).congr (difference_germ d.fac E s h).symm

theorem difference_mero_lower (hc : IsFactor p C) (hE : Window (-2) 0 E)
    (s : ℂ) (hw : w.im ≤ 0) :
    MeromorphicAt (differenceKernel p C E s) w :=
  Complex.meromorphicAt_div_of_analyticAt
    (analyticAt_const.mul (tailRatio_analytic hc hE hw))
    ((analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const))

theorem difference_mero_upper (d : StripData p C z τ δ) (hE : Window (-2) 0 E)
    (hs : s.im ≤ 0) (hw : 0 < w.im) :
    MeromorphicAt (differenceKernel p C E s) w := by
  rw [MeromorphicAt.meromorphicAt_congr ((difference_germ d.fac E s hw).filter_mono
    nhdsWithin_le_nhds)]
  exact Complex.meromorphicAt_div_of_analyticAt
    ((multiplier_analytic d.fac hs hw).mul (hE.entire.analyticAt w))
    ((denom_entire d.sym p).analyticAt w)


theorem residue_first (hc : IsFactor p C) (hE : Window (-2) 0 E)
    (hs : s.im ≤ 0) (hn : s ≠ (p.1 : ℂ)) :
    residue (differenceKernel p C E s) s = tailRatio p C E s := by
  have hd : deriv (fun t : ℂ => (t - s) * (t - p.1)) s = s - p.1 := by
    simp
  unfold differenceKernel
  rw [Complex.residue_div_simple_zero
    (g := fun w => (s - p.1) * tailRatio p C E w) (h := fun w => (w - s) * (w - p.1))
    (analyticAt_const.mul (tailRatio_analytic hc hE hs))
    ((analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const))
    (by simp) (by rw [hd]; exact sub_ne_zero.mpr hn), hd]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)

theorem residue_second (hc : IsFactor p C) (hE : Window (-2) 0 E)
    (hn : s ≠ (p.1 : ℂ)) :
    residue (differenceKernel p C E s) p.1 = -tailRatio p C E p.1 := by
  have hd : deriv (fun t : ℂ => (t - s) * (t - p.1)) p.1 = (p.1 : ℂ) - s := by
    simp
  unfold differenceKernel
  rw [Complex.residue_div_simple_zero
    (g := fun w => (s - p.1) * tailRatio p C E w) (h := fun w => (w - s) * (w - p.1))
    (analyticAt_const.mul (tailRatio_analytic hc hE (by simp : (p.1 : ℂ).im ≤ 0)))
    ((analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const))
    (by simp) (by rw [hd]; exact sub_ne_zero.mpr hn.symm), hd, ← neg_sub s (p.1 : ℂ),
    div_neg, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

theorem residue_upper (d : StripData p C z τ δ) (hE : Window (-2) 0 E)
    (hs : s.im ≤ 0) (hw : 0 < w.im) (hr : denom p w = 0) (hd : deriv (denom p) w ≠ 0) :
    residue (differenceKernel p C E s) w = multiplier p C s w * hat E w / deriv (denom p) w := by
  rw [residue_congr_nhdsNE ((difference_germ d.fac E s hw).filter_mono nhdsWithin_le_nhds)]
  exact Complex.residue_div_simple_zero ((multiplier_analytic d.fac hs hw).mul
    (hE.entire.analyticAt _)) ((denom_entire d.sym p).analyticAt w) hr hd


/-- The negative of the residue crossed in the shift. -/
def poleTerm (p : Parameter) (C : ℂ → ℂ) (E : ℝ → ℝ) (L : ℝ) (s z : ℂ) :=
  (s - p.1) * ((z + p.1) / (z - s)) * amplitude p C z *
    traveling L z * tailRatio p C E (-z)

theorem pole_residue {L : ℝ} {f : ℝ → ℝ} (h : EigenData L p f)
    (d : StripData p C z τ δ) (hs : s.im ≤ 0) (hw : 0 < w.im) (hr : denom p w = 0)
    (hd : deriv (denom p) w ≠ 0) :
    residue (differenceKernel p C (exterior p f) s) w =
      -poleTerm p C (exterior p f) L s w := by
  have he : hat (exterior p f) w = -(traveling L w * hat (exterior p f) (-w)) := by
    have e := h.transform d.sym w
    rw [hr, zero_mul, eq_comm, sub_eq_zero, neg_eq_iff_eq_neg] at e
    exact e
  rw [residue_upper d (h.ext_window d.sym) hs hw hr hd, he, poleTerm, amplitude,
    tailRatio_lower d.fac _ (by simpa using hw.le : (-w).im ≤ 0), neg_neg, mul_neg I w,
    ← sub_eq_add_neg, multiplier]
  have hn := d.fac.ne hw.le
  have hi := minu_ne hw.le
  have h₀ := sub_ne_zero.mpr (separated hw hs)
  field_simp

theorem amplitude_ne (hc : IsFactor p C) (hz : 0 ≤ z.im) (hd : deriv (denom p) z ≠ 0) :
    amplitude p C z ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (hc.ne hz)) (mul_ne_zero (pow_ne_zero _ (minu_ne hz)) hd)

theorem amplitude_mirror (hc : IsFactor p C) (z : ℂ) :
    amplitude p C (-conj z) = -conj (amplitude p C z) := by
  simp only [amplitude, hc.reality, denom_deriv_mirror, map_div₀, map_mul, map_pow, map_sub,
    map_one, Complex.conj_I, mul_neg, neg_mul, div_neg]

theorem traveling_mirror (L : ℝ) (z : ℂ) :
    traveling L (-conj z) = conj (traveling L z) := by
  simp [traveling, ← Complex.exp_conj]

end HeineShephard.Spectral

