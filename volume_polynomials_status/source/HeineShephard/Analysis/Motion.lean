module

public import HeineShephard.Analysis.Quantization
public import HeineShephard.Analysis.Asymptotic

/-!
# The moving pole on the finer profile scale

No derivative of an oscillating error is taken. Evenness in the
frequency makes the first derivative of the pole vanish in that direction.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Complex Filter Set
open scoped Topology Real ComplexConjugate

theorem scaled_increment {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y}
    (hf : DifferentiableAt ℝ F 0) {p : ℝ → X} {q : X}
    (hp : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun L => L • p L) atTop (𝓝 q)) :
    Tendsto (fun L => L • (F (p L) - F 0)) atTop (𝓝 (fderiv ℝ F 0 q)) := by
  simpa only [zero_add] using (hasFDerivWithinAt_univ.mpr hf.hasFDerivAt).lim
    (c := fun L : ℝ => L) hp (Eventually.of_forall fun _ => mem_univ _) hq

namespace EigenPath

variable (e : EigenPath) (D : Scattering)

def Fine : Prop := Tendsto (fun L => L * ‖e.u L‖) atTop (𝓝 0)

theorem pole_speed (hu : e.Fine) :
    Tendsto (fun L : ℝ => (L : ℂ) * (D.Z (e.p L) - D.z)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun L => L • e.u L) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply (show Tendsto (fun L => L * ‖e.u L‖) atTop (𝓝 0) from hu).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
  let q : Parameter := (π, 0)
  have hq : Tendsto (fun L => L • e.p L) atTop (𝓝 q) :=
    (e.scaled D).prodMk_nhds h₁
  let r := fun L => (-e.x L, e.u L)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := e.x_limit.neg.prodMk_nhds e.u_limit
    rw [neg_zero] at h
    exact h
  have hrq : Tendsto (fun L => L • r L) atTop (𝓝 (-q)) := by
    have h := (e.scaled D).neg.prodMk_nhds h₁
    simp only [← mul_neg] at h
    simp only [q, Prod.neg_mk, neg_zero]
    exact h
  have hd := D.branch.analytic.differentiableAt
  have h₂ := scaled_increment hd e.small hq
  have h₃ := scaled_increment hd hr hrq
  have he : (fun L => L • (D.Z (r L) - D.Z 0)) =ᶠ[atTop]
      fun L => L • (D.Z (e.p L) - D.Z 0) := by
    filter_upwards [e.small.eventually (D.branch.even D.sym)] with L h
    unfold r x u
    rw [h]
  have ha := tendsto_nhds_unique h₂ (h₃.congr' he)
  rw [map_neg] at ha
  have hz : fderiv ℝ D.Z 0 q = 0 := by linear_combination ha / 2
  rw [hz, D.branch.at_zero] at h₂
  simpa only [Complex.real_smul] using h₂


def carrier (L : ℝ) := Real.exp (-D.z.im * L)
def pulse (L : ℝ) :=
  D.amp (e.p L) * traveling L (D.Z (e.p L)) * e.normalized D L (-D.Z (e.p L))

theorem carrier_pos (L : ℝ) : 0 < carrier D L := Real.exp_pos _

theorem traveling_decomposition (L : ℝ) (z w : ℂ) :
    traveling L w =
      Complex.exp (I * ((L : ℂ) * (w - z))) * cis (z.re * L) * (Real.exp (-z.im * L) : ℂ) := by
  rw [traveling, cis, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg]
  congr 1
  have h := Complex.re_add_im z
  linear_combination -I * (L : ℂ) * h + (z.im : ℂ) * (L : ℂ) * Complex.I_sq

theorem pulse_asymptotic (hu : e.Fine) :
    Tendsto (fun L => e.pulse D L / (carrier D L : ℂ) - D.amp 0 * cis (D.z.re * L))
      atTop (𝓝 0) := by
  have h₀ := (e.pole_speed D hu).const_mul I
  rw [mul_zero] at h₀
  have h₁ := Complex.continuous_exp.continuousAt.tendsto.comp h₀
  rw [Complex.exp_zero] at h₁
  have h₂ := (((e.amp_limit D).mul h₁).mul (e.normalized_neg_pole D)).sub_const (D.amp 0)
  rw [mul_one, mul_one, sub_self] at h₂
  rw [tendsto_zero_iff_norm_tendsto_zero] at h₂ ⊢
  apply h₂.congr'
  filter_upwards with L
  rw [pulse, traveling_decomposition L D.z]
  have hn : (carrier D L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (carrier_pos D L).ne'
  change ‖D.amp (e.p L) * Complex.exp (I * ((L : ℂ) * (D.Z (e.p L) - D.z))) *
    e.normalized D L (-D.Z (e.p L)) - D.amp 0‖ = _
  generalize hc : cis (D.z.re * L) = c
  have hm : ‖c‖ = 1 := hc ▸ cis_norm _
  rw [← mul_one ‖_ - D.amp 0‖, ← hm, ← norm_mul]
  congr 1
  unfold carrier at *
  field_simp

def oscillation (D : Scattering) (L : ℝ) := Oscillation.wave (D.amp 0) D.z.re L

theorem pulse_im (hu : e.Fine) :
    Tendsto (fun L => (e.pulse D L).im / carrier D L - oscillation D L)
      atTop (𝓝 0) := by
  have h := Complex.continuous_im.continuousAt.tendsto.comp (e.pulse_asymptotic D hu)
  simpa only [Function.comp_def, Complex.sub_im, Complex.div_ofReal_im, Complex.zero_im,
    oscillation, Oscillation.wave, cis] using h


theorem oscillation_le (L : ℝ) : ‖oscillation D L‖ ≤ ‖D.amp 0‖ := by
  rw [Real.norm_eq_abs]
  refine (Complex.abs_im_le_norm (D.amp 0 * cis (D.z.re * L))).trans ?_
  rw [norm_mul, cis_norm, mul_one]

end EigenPath

theorem multiply_near_one {𝕜 : Type} [NormedField 𝕜] {a w t : ℝ → 𝕜} {M : ℝ}
    (ha : Tendsto (fun L => a L - w L) atTop (𝓝 0))
    (hw : ∀ L, ‖w L‖ ≤ M) (ht : Tendsto t atTop (𝓝 1)) :
    Tendsto (fun L => a L * t L - w L) atTop (𝓝 0) := by
  have ht' := (ht.sub_const 1).norm.mul_const M
  rw [sub_self, norm_zero, zero_mul] at ht'
  have hu : Tendsto (fun L => (t L - 1) * w L) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht'
    filter_upwards with L
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hw L) (norm_nonneg _)
  have h := (ha.mul ht).add hu
  rw [zero_mul, zero_add] at h
  exact h.congr (fun _ => by ring)

end HeineShephard.Spectral

