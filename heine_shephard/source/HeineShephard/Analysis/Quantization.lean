module

public import HeineShephard.Analysis.Decay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # The first angular frequency

The interval for Lθ excludes all multiples of 2π other than zero in the
phase mismatch. Taking an inverse sine is then legitimate on a tail.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Filter Complex Set
open scoped Topology Real

@[simp] theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x
@[simp] theorem cis_im (x : ℝ) : (cis x).im = Real.sin x := Complex.exp_ofReal_mul_I_im x

theorem phase_convergence {v : ℝ → ℝ}
    (hc : Tendsto (fun L => cis (v L)) atTop (𝓝 1))
    (hb : ∀ᶠ L in atTop, |v L| ≤ π + π / 2) : Tendsto v atTop (𝓝 0) := by
  have h₁ : Tendsto (fun L => Real.cos (v L)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hc
  have h₂ : Tendsto (fun L => Real.sin (v L)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hc
  have h := Real.continuous_arcsin.continuousAt.tendsto.comp h₂
  rw [Real.arcsin_zero] at h
  refine h.congr' ?_
  filter_upwards [hb, h₁.eventually_const_lt zero_lt_one] with L hL h₀
  have he : |v L| ≤ π / 2 := by
    by_contra! hn
    have hh := Real.cos_nonpos_of_pi_div_two_le_of_le hn.le hL
    rw [Real.cos_abs] at hh
    exact h₀.not_ge hh
  exact Real.arcsin_sin (abs_le.mp he).1 (abs_le.mp he).2

namespace EigenPath

variable (e : EigenPath) (D : Scattering)

def offset (L : ℝ) := mismatch D.C L (e.p L)

theorem cis_equation :
    ∀ᶠ L in atTop, e.normalized D L (e.x L) =
      cis (e.offset D L) * e.normalized D L (-(e.x L : ℂ)) := by
  filter_upwards [e.valid, e.data D] with L h d
  unfold normalized ratio x E offset
  rw [phase_equation h D.sym d.fac, mul_div_assoc]

theorem cis_limit : Tendsto (fun L => cis (e.offset D L)) atTop (𝓝 1) := by
  have hm := e.normalized_neg_freq D
  have h := (e.normalized_at_freq D).div hm one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [e.cis_equation D, hm.eventually_ne one_ne_zero] with L he hn
  exact (div_eq_iff hn).mpr he


theorem offset_limit : Tendsto (e.offset D) atTop (𝓝 0) := by
  apply phase_convergence (e.cis_limit D)
  have hφ := phase_limit D.fac e.small
  filter_upwards [e.valid, hφ.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_div_two_pos)
    Real.pi_div_two_pos)] with L h hL
  have hl : 0 < L := by linarith [h.large]
  have h₁ : -(π / 2) < phase D.C (e.p L) := hL.1
  have h₂ : phase D.C (e.p L) < π / 2 := hL.2
  unfold offset mismatch
  rw [abs_le]
  constructor <;> linarith [mul_pos hl h.pos, h.freq, Real.pi_pos]

include D in
theorem scaled : Tendsto (fun L => L * e.x L) atTop (𝓝 π) := by
  have h := ((e.offset_limit D).add_const π).sub (phase_limit D.fac e.small)
  rw [zero_add, sub_zero] at h
  simpa only [offset, mismatch, sub_add_cancel, add_sub_cancel_right, x] using h

end EigenPath
end HeineShephard.Spectral

