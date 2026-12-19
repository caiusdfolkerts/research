module

public import HeineShephard.Spectral.Young
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Real short profiles and their autocorrelations

The Hilbert-space pairing with a translated reflection gives the
pointwise convolution. Translation is continuous in L², including for
functions given only up to null sets.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

def profileLp (h : H) : L2R := (Real.sqrt 2)⁻¹ • ones + h.val

theorem ones_ae : ⇑ones =ᵐ[volume] box.indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

theorem profileLp_ae (h : H) : ⇑(profileLp h) =ᵐ[volume] profile h := by
  filter_upwards [Lp.coeFn_add ((Real.sqrt 2)⁻¹ • ones) h.val,
    Lp.coeFn_smul (Real.sqrt 2)⁻¹ ones, ones_ae] with x hx hs ho
  rw [profileLp, hx, Pi.add_apply, hs, Pi.smul_apply, ho, profile, uniform]
  by_cases h : x ∈ box <;> simp [h]

theorem profile_memLp (h : H) : MemLp (profile h) 2 volume := (profile_window h).mem

theorem profile_support (h : H) : ∀ᵐ x : ℝ, x ∉ box → profile h x = 0 := (profile_window h).supp

theorem profile_integrable (h : H) : Integrable (profile h) volume := (profile_window h).integrable

theorem uniform_integrable : Integrable uniform := uniform_window.integrable

theorem integral_profile (h : H) : (∫ x, profile h x) = Real.sqrt 2 := profile_mean h

theorem profile_zero_ae : profile 0 =ᵐ[volume] uniform := by
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))] with x hx
  change uniform x + (0 : L2R) x = _
  rw [hx, Pi.zero_apply, add_zero]

def shift (x : ℝ) : L2R →ₗᵢ[ℝ] L2R :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun t => x - t) (volume.measurePreserving_sub_left x)

theorem shift_ae (x : ℝ) (g : L2R) : ⇑(shift x g) =ᵐ[volume] (fun t => g (x-t)) :=
  Lp.coeFn_compMeasurePreserving g (volume.measurePreserving_sub_left x)

theorem continuous_shift (g : L2R) : Continuous (fun x => shift x g) := by
  let S : ℝ → C(ℝ, ℝ) := fun x => ⟨fun t => x - t, by fun_prop⟩
  have hs : Continuous S := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.sub continuous_snd
  have hm (x : ℝ) : MeasurePreserving (S x) volume volume := volume.measurePreserving_sub_left x
  exact (continuous_const (y := g)).compMeasurePreservingLp hs hm (by norm_num)

theorem inner_shift_eq_conv (f g : L2R) (x : ℝ) :
    ⟪f, shift x g⟫ = conv f g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [shift_ae x g] with t ht
  simp [ht, mul_comm]

theorem kernel_eq_inner (h : H) (x : ℝ) :
    kernel h x = ⟪profileLp h, shift x (profileLp h)⟫ := by
  rw [inner_shift_eq_conv, conv_congr (profileLp_ae h) (profileLp_ae h)]
  rfl

@[fun_prop] theorem kernel_cont (h : H) : Continuous (kernel h) := by
  simp_rw [show kernel h = (fun x => ⟪profileLp h, shift x (profileLp h)⟫) from
    funext (kernel_eq_inner h)]
  exact continuous_const.inner (continuous_shift _)

end HeineShephard.Spectral
