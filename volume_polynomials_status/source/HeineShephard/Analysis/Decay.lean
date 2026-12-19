module

public import HeineShephard.Analysis.Family
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponentially small changes in the exterior ratio

We keep the normalization by the value at zero. Its reciprocal is at
most quadratic in the interval length. This polynomial loss is absorbed
by the strict separation between any two fixed contour heights.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Filter Complex
open scoped Topology Real ComplexConjugate

theorem exponential_decay {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℝ => L ^ 2 * Real.exp (-b * L)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb

namespace EigenPath

variable (e : EigenPath) (D : Scattering)

theorem quotient_decay {b c : ℝ} {v : ℝ → ℂ} {a : ℝ → ℝ}
    (hb : 0 < b) (ha : Tendsto a atTop (𝓝 c))
    (hv : ∀ᶠ L in atTop, ‖v L‖ ≤ a L * Real.exp (-b * L)) :
    Tendsto (fun L => v L / e.ratio D L 0) atTop (𝓝 0) := by
  have hh := (ha.const_mul 6).mul (exponential_decay hb)
  rw [mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [e.origin_lower D, hv, eventually_gt_atTop (0 : ℝ)] with L h h' hL
  rw [norm_div]
  calc
    _ ≤ a L * Real.exp (-b * L) / (1 / (6 * L ^ 2)) :=
      div_le_div₀ ((norm_nonneg _).trans h') h' (by positivity) h
    _ = _ := by rw [one_div, div_inv_eq_mul]; ring

theorem pole_decay {P s : ℝ → ℂ} {w t : ℂ}
    (hp : Tendsto P atTop (𝓝 w)) (hw : 0 < w.im) (hs : Tendsto s atTop (𝓝 t))
    (ht : t.im ≤ 0) {a : ℂ}
    (ha : Tendsto (fun L => amplitude (e.p L) (D.C (e.p L)) (P L)) atTop (𝓝 a)) :
    Tendsto (fun L => poleTerm (e.p L) (D.C (e.p L)) (e.E L) L (s L) (P L) /
      e.ratio D L 0) atTop (𝓝 0) := by
  have hx : Tendsto (fun L => (e.x L : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp e.x_limit)
  have hn : w - t ≠ 0 := sub_ne_zero.mpr (separated hw ht)
  have h₁ := ((hs.sub hx).mul ((hp.add hx).div (hp.sub hs) hn)).mul ha
  have h₂ := h₁.norm.mul ((hp.norm.const_add 1).const_mul 16)
  apply e.quotient_decay D (half_pos hw) h₂
  have hh := (Complex.continuous_im.continuousAt.tendsto.comp hp).eventually_const_lt
    (half_lt_self hw)
  filter_upwards [e.ratio_lower_bound D, hh, eventually_gt_atTop (0 : ℝ)] with L hb hi hL
  have hi' : w.im / 2 < (P L).im := hi
  have hm := hb (-P L) (by rw [neg_im]; linarith)
  rw [norm_neg] at hm
  simp only [poleTerm, x, norm_mul, traveling_norm, Pi.div_apply]
  rw [mul_right_comm _ (Real.exp _) _]
  gcongr
  · exact hm


theorem defect_decay {s : ℝ → ℂ} {t : ℂ} (hs : Tendsto s atTop (𝓝 t))
    (h₀ : ∀ᶠ L in atTop, (s L).im ≤ 0)
    (hn : ∀ᶠ L in atTop, s L ≠ (e.x L : ℂ)) :
    Tendsto (fun L => defect (e.p L) (D.C (e.p L)) (e.E L) L (s L) (D.Z (e.p L)) /
      e.ratio D L 0) atTop (𝓝 0) := by
  have hx : Tendsto (fun L => (e.x L : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp e.x_limit)
  have he := ((hs.sub hx).norm.const_mul (3 / 2)).mul
    (((hs.add hx).norm.div_const D.τ).const_add 1)
  have hb := ((he.div_const D.δ).mul_const (lineCost 32 D.τ)).div_const (2 * π)
  apply e.quotient_decay D D.tau hb
  filter_upwards [e.valid, e.data D, h₀, hn] with L h d h₁ h₂
  refine (contour_bound h d h₁ h₂).trans ?_
  simp only [topBound, x]
  exact le_of_eq (by ring)

theorem normalized_diff {s : ℝ → ℂ} {t : ℂ} (hs : Tendsto s atTop (𝓝 t)) (ht : t.im ≤ 0)
    (h₀ : ∀ᶠ L in atTop, (s L).im ≤ 0)
    (hn : ∀ᶠ L in atTop, s L ≠ (e.x L : ℂ)) :
    Tendsto (fun L => e.normalized D L (s L) - e.normalized D L (e.x L)) atTop (𝓝 0) := by
  have h₁ := e.pole_decay D (e.pole_limit D) D.lead.root.2.1 hs ht (e.amp_limit D)
  have hk : Tendsto (fun L => -conj (D.Z (e.p L))) atTop (𝓝 (-conj D.z)) :=
    (continuous_star.continuousAt.tendsto.comp (e.pole_limit D)).neg
  have hm : Tendsto (fun L => amplitude (e.p L) (D.C (e.p L)) (-conj (D.Z (e.p L))))
      atTop (𝓝 (-conj (D.amp 0))) := by
    have hu := (continuous_star.continuousAt.tendsto.comp (e.amp_limit D)).neg
    refine hu.congr' ?_
    filter_upwards [e.data D] with L d using (amplitude_mirror d.fac _).symm
  have h₂ := e.pole_decay D hk (by simpa using D.lead.root.2.1) hs ht hm
  have he := ((e.defect_decay D hs h₀ hn).add h₂).add h₁
  rw [add_zero, add_zero] at he
  refine he.congr' ?_
  filter_upwards with L
  simp only [defect, normalized, ratio, x, sub_div, sub_add_cancel]


theorem normalized_at_freq :
    Tendsto (fun L => e.normalized D L (e.x L)) atTop (𝓝 1) := by
  have h := e.normalized_diff D (s := fun _ => 0) tendsto_const_nhds (by simp)
    (Eventually.of_forall fun _ => by simp)
    (e.x_pos.mono fun _ h => (Complex.ofReal_ne_zero.mpr h.ne').symm)
  have hh := (tendsto_const_nhds (x := (1 : ℂ))).sub h
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [e.origin_ne D] with L hL
  rw [normalized, div_self hL, sub_sub_cancel]

theorem normalized_limit {s : ℝ → ℂ} {t : ℂ} (hs : Tendsto s atTop (𝓝 t)) (ht : t.im ≤ 0)
    (h₀ : ∀ᶠ L in atTop, (s L).im ≤ 0)
    (hn : ∀ᶠ L in atTop, s L ≠ (e.x L : ℂ)) :
    Tendsto (fun L => e.normalized D L (s L)) atTop (𝓝 1) := by
  have h := (e.normalized_diff D hs ht h₀ hn).add (e.normalized_at_freq D)
  simpa only [sub_add_cancel, zero_add] using h

theorem normalized_neg_pole :
    Tendsto (fun L => e.normalized D L (-D.Z (e.p L))) atTop (𝓝 1) := by
  apply e.normalized_limit D (e.pole_limit D).neg (by simpa using D.lead.root.2.1.le)
  · filter_upwards [e.data D] with L d using by simpa using d.im.le
  · filter_upwards [e.data D] with L d
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.ofReal_im] at hh
    linarith [d.im]

theorem neg_x_ne : ∀ᶠ L in atTop, -(e.x L : ℂ) ≠ (e.x L : ℂ) := by
  filter_upwards [e.x_pos] with L hL
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.ofReal_re] at he
  linarith

theorem normalized_neg_freq :
    Tendsto (fun L => e.normalized D L (-(e.x L : ℂ))) atTop (𝓝 1) := by
  have hx : Tendsto (fun L => (e.x L : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp e.x_limit)
  exact e.normalized_limit D hx.neg (by simp) (Eventually.of_forall fun _ => by simp) e.neg_x_ne

end EigenPath
end HeineShephard.Spectral

