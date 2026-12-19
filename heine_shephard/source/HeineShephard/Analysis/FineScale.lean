module

public import HeineShephard.Analysis.Motion

/-!
# The reflected correction at the negative frequency

At s = −θ the rational factor (z + θ)/(z − s) is one for both poles.
The two signed residues therefore reduce to a single imaginary part.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open Filter Complex
open scoped Topology Real ComplexConjugate

theorem topBound_neg {p : Parameter} (hp : 0 < p.1) (τ : ℝ) :
    topBound p (-(p.1 : ℂ)) τ = 3 * p.1 := by
  rw [topBound, neg_add_cancel, norm_zero, zero_div, add_zero, mul_one,
    show -(p.1 : ℂ) - p.1 = -(2 * (p.1 : ℂ)) by ring, norm_neg, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  ring

theorem negative_pole_term {p : Parameter} {C : ℂ → ℂ} {E : ℝ → ℝ}
    {w : ℂ} (hw : 0 < w.im) (L : ℝ) :
    poleTerm p C E L (-p.1) w = -2 * p.1 *
      (amplitude p C w * traveling L w * tailRatio p C E (-w)) := by
  have he : w + p.1 ≠ (0 : ℂ) := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hw.ne' this
  rw [poleTerm, sub_neg_eq_add, div_self he]
  ring

namespace EigenPath

variable (e : EigenPath) (D : Scattering)

def fineScale (L : ℝ) := 4 * e.x L * carrier D L

def scaledDefect (L : ℝ) : ℂ :=
  defect (e.p L) (D.C (e.p L)) (e.E L) L (-(e.x L : ℂ)) (D.Z (e.p L)) /
    (e.fineScale D L : ℂ) / e.ratio D L 0

theorem fineScale_pos : ∀ᶠ L in atTop, 0 < e.fineScale D L := by
  filter_upwards [e.x_pos] with L h using mul_pos (by positivity) (carrier_pos _ _)

theorem scaledDefect_limit : Tendsto (e.scaledDefect D) atTop (𝓝 0) := by
  let M := (3 / 4) / D.δ * lineCost 32 D.τ / (2 * π)
  apply e.quotient_decay D (sub_pos.mpr D.lead.upper) (tendsto_const_nhds (x := M))
  filter_upwards [e.valid, e.data D, e.neg_x_ne, e.fineScale_pos D] with L h d hn hpos
  have hh := contour_bound h d (by simp : (-(e.x L : ℂ)).im ≤ 0) hn
  unfold x at hh
  rw [topBound_neg h.pos] at hh
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  refine (div_le_div_of_nonneg_right hh hpos.le).trans_eq ?_
  have he : Real.exp (-(D.τ - D.z.im) * L) = Real.exp (-D.τ * L) / carrier D L := by
    rw [carrier, ← Real.exp_sub]
    congr 1
    ring
  rw [he, fineScale, x]
  unfold M
  have hp := h.pos
  have hc := carrier_pos D L
  field_simp


theorem normalized_mirror {L : ℝ} (h : IsFactor (e.p L) (D.C (e.p L))) {w : ℂ}
    (hw : w.im ≤ 0) : e.normalized D L (-conj w) = conj (e.normalized D L w) := by
  unfold normalized ratio
  have he := tailRatio_mirror h (e.E L) (show (0 : ℂ).im ≤ 0 by simp)
  rw [map_zero, neg_zero] at he
  rw [map_div₀, ← he, tailRatio_mirror h (e.E L) hw]

theorem pulse_identity :
    ∀ᶠ L in atTop, defect (e.p L) (D.C (e.p L)) (e.E L) L (-(e.x L : ℂ)) (D.Z (e.p L)) /
      e.ratio D L 0 =
        e.normalized D L (-(e.x L : ℂ)) - e.normalized D L (e.x L) +
          4 * (e.x L : ℂ) * I * ((e.pulse D L).im : ℂ) := by
  filter_upwards [e.data D] with L d
  have hj := d.im
  have hk : 0 < (-conj (D.Z (e.p L))).im := by simpa using hj
  have he : ∀ w : ℂ, 0 < w.im →
      poleTerm (e.p L) (D.C (e.p L)) (e.E L) L (-(e.x L : ℂ)) w / e.ratio D L 0 =
        -2 * (e.x L : ℂ) * (amplitude (e.p L) (D.C (e.p L)) w *
          traveling L w * e.normalized D L (-w)) := by
    intro w hw
    rw [x, negative_pole_term hw, normalized, ratio, mul_div_assoc, mul_div_assoc]
  have hm := e.normalized_mirror D d.fac
    (w := -D.Z (e.p L)) (by simpa using hj.le)
  rw [map_neg] at hm
  rw [defect, sub_div, sub_div, sub_div, he _ hk, he _ hj, amplitude_mirror d.fac,
    traveling_mirror, hm]
  have hi : e.pulse D L - conj (e.pulse D L) = 2 * (e.pulse D L).im * I := by
    apply Complex.ext <;> simp
    ring
  rw [show 4 * (e.x L : ℂ) * I * ((e.pulse D L).im : ℂ) =
    2 * e.x L * (e.pulse D L - conj (e.pulse D L)) by rw [hi]; ring]
  rw [pulse, Scattering.amp, map_mul, map_mul]
  unfold normalized ratio x
  ring


def phaseSlope (L : ℝ) : ℂ := (cis (e.offset D L) - 1) / e.fineScale D L

theorem slope_identity :
    ∀ᶠ L in atTop, e.phaseSlope D L * e.normalized D L (-(e.x L : ℂ)) =
      (((e.pulse D L).im / carrier D L : ℝ) : ℂ) * I - e.scaledDefect D L := by
  filter_upwards [e.cis_equation D, e.pulse_identity D, e.x_pos] with L h₁ h₂ hp
  rw [h₁] at h₂
  rw [phaseSlope, scaledDefect, div_right_comm _ _ (e.ratio D L 0), h₂, fineScale,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hx : (e.x L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hc := Complex.ofReal_ne_zero.mpr (carrier_pos D L).ne'
  field_simp
  ring

theorem phaseSlope_limit (hu : e.Fine) :
    Tendsto (fun L => e.phaseSlope D L - (oscillation D L : ℂ) * I) atTop (𝓝 0) := by
  have h₁ := Complex.continuous_ofReal.continuousAt.tendsto.comp (e.pulse_im D hu)
  rw [Complex.ofReal_zero] at h₁
  let a := fun L => (((e.pulse D L).im / carrier D L : ℝ) : ℂ) * I - e.scaledDefect D L
  let w := fun L => (oscillation D L : ℂ) * I
  have h : Tendsto (fun L => a L - w L) atTop (𝓝 0) := by
    have hh := (h₁.mul_const I).sub (e.scaledDefect_limit D)
    rw [zero_mul, sub_zero] at hh
    apply hh.congr
    intro L
    simp only [a, w, Function.comp_apply, Complex.ofReal_sub]
    ring
  have hb (L : ℝ) : ‖w L‖ ≤ ‖D.amp 0‖ := by
    simpa [w] using oscillation_le D L
  have hi := (e.normalized_neg_freq D).inv₀ one_ne_zero
  rw [inv_one] at hi
  refine (multiply_near_one h hb hi).congr' ?_
  filter_upwards [e.slope_identity D, (e.normalized_neg_freq D).eventually_ne one_ne_zero]
    with L he hn
  unfold a w
  rw [← he, mul_inv_cancel_right₀ hn]

theorem sine_limit (hu : e.Fine) :
    Tendsto (fun L => Real.sin (e.offset D L) / e.fineScale D L - oscillation D L)
      atTop (𝓝 0) := by
  have h := Complex.continuous_im.continuousAt.tendsto.comp (e.phaseSlope_limit D hu)
  simpa [Function.comp_def, phaseSlope] using h


theorem offset_fine (hu : e.Fine) :
    Tendsto (fun L => e.offset D L / e.fineScale D L - oscillation D L) atTop (𝓝 0) := by
  have hs := Real.continuous_sinc.continuousAt.tendsto.comp (e.offset_limit D)
  rw [Real.sinc_zero] at hs
  have hi := hs.inv₀ one_ne_zero
  rw [inv_one] at hi
  refine (multiply_near_one (e.sine_limit D hu) (oscillation_le D) hi).congr' ?_
  filter_upwards [hs.eventually_ne one_ne_zero] with L hn
  simp only [Function.comp_apply] at *
  by_cases h : e.offset D L = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h] at hn ⊢
  have h' := left_ne_zero_of_mul (show Real.sin (e.offset D L) * (e.offset D L)⁻¹ ≠ 0 from
    by rwa [← div_eq_mul_inv])
  rw [inv_div]
  field_simp

end EigenPath
end HeineShephard.Spectral

