module

public import HeineShephard.Scaling.Young
public import HeineShephard.Spectral.Rearrangement
public import VolumePolynomials.ExponentialFourier

/-!
# The approximate identity in the lower bound of Proposition 5.3

Autocorrelation is continuous for every L² profile. Thus no extra regularity
of a near maximizer is required to take the limit against the exponential.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace HeineShephard.Scaling
open Spectral

variable {a b L : ℝ} {f : ℝ → ℝ}

def decay (s : ℝ) := Real.exp (-|s| / 2)

theorem decay_integrable : Integrable decay := by
  unfold decay
  simpa only [one_div,inv_mul_eq_div,neg_div] using
    VolumePolynomials.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)

theorem decay_mass : (∫ s, decay s) = 4 := by
  have h := VolumePolynomials.integral_exp_mul_I_mul_exp_neg_mul_abs
    (by norm_num : (0 : ℝ) < 1 / 2) 0
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,integral_complex_ofReal,
    Complex.ofReal_inj] at h
  norm_num at h
  simpa only [decay,one_div,inv_mul_eq_div,neg_div] using h

theorem decay_le (s : ℝ) : ‖decay s‖ ≤ 1 := by
  rw [decay,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by norm_num)

theorem energy_corr (hf : Window a b f) (L : ℝ) :
    (∫ x, f x * ∫ y, f y * decay (L*x - L*y)) = ∫ s, decay (L*s) * corr f s := by
  have hi : Integrable (fun p : ℝ × ℝ => f p.2 * mirror f (p.1-p.2)) (volume.prod volume) :=
    hf.integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf.mirror_mem.integrable
  have hm : Integrable (Function.uncurry (fun s x => decay (L*s) * (f x * mirror f (s-x))))
      (volume.prod volume) :=
    hi.bdd_mul (f := fun p : ℝ × ℝ => decay (L*p.1)) (c := 1) (by unfold decay; fun_prop)
      (.of_forall fun p => decay_le (L*p.1))
  refine Eq.trans ?_ ((integral_integral_swap hm).symm.trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [← integral_sub_left_eq_self (fun y => f y * decay (L*x-L*y)) volume x,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [mirror,neg_sub,mul_sub,sub_sub_cancel]
    ring
  · exact integral_congr_ae (.of_forall fun _ => integral_const_mul _ _)

theorem rescale_corr (ht : 0 < L) (f : ℝ → ℝ) :
    L * (∫ s, decay (L*s) * corr f s) = ∫ t, decay t * corr f (t/L) := by
  have h := Measure.integral_comp_mul_left (fun t => decay t * corr f (t/L)) L
  simp only [mul_div_cancel_left₀ _ ht.ne', abs_of_pos (inv_pos.mpr ht), smul_eq_mul] at h
  rw [h, mul_inv_cancel_left₀ ht.ne']

theorem energy_limit (hf : Window a b f) :
    Tendsto (fun L : ℝ => L * (∫ x, f x * ∫ y, f y * Real.exp (-|L*x - L*y|/2)))
      atTop (𝓝 (4*sqNorm f)) := by
  have hc : Continuous (corr f) := conv_continuous hf.mem hf.mirror_mem.mem
  have hz : corr f 0 = sqNorm f := (product_conv f f).symm.trans (product_self _)
  have he : (∫ t, decay t * sqNorm f) = 4 * sqNorm f := by rw [integral_mul_const,decay_mass]
  have hh : Tendsto (fun L : ℝ => ∫ t, decay t * corr f (t/L))
      atTop (𝓝 (∫ t, decay t * sqNorm f)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => decay t * sqNorm f)
      ?_ ?_ (decay_integrable.mul_const _) ?_
    · exact .of_forall fun _ => by unfold decay; fun_prop
    · refine .of_forall fun L => .of_forall fun t => ?_
      have h := conv_sq_bound hf.mem hf.mirror_mem.mem (t/L)
      rw [sqNorm_mirror, ← sq] at h
      have hd : 0 ≤ decay t := (Real.exp_pos _).le
      rw [norm_mul,Real.norm_of_nonneg hd,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (le_of_sq_le_sq (by rw [sq_abs]; exact h) (sqNorm_nonneg _)) hd
    refine .of_forall fun t => ?_
    rw [← hz]
    exact ((hc.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)).const_mul _
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact ((congrArg (L * ·) (energy_corr hf L)).trans (rescale_corr hL f)).symm

end HeineShephard.Scaling

