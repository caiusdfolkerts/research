module

public import HeineShephard.Operator.Schwarz

/-!
# Symmetric decreasing reduction at every aspect ratio

Apply the PaperLib Riesz inequality with the convolution itself in the
third slot. Preservation of its L² norm then gives the required
four-function inequality by Cauchy–Schwarz.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TauCeti
open scoped Topology RealInnerProductSpace ENNReal

namespace HeineShephard.Spectral.Schwarz

variable {a b c : ℝ} {p f g : ℝ → ℝ}

theorem integrand_nonneg (hf : ∀ᵐ x, 0 ≤ f x) (hg : ∀ᵐ x, 0 ≤ g x) (x : ℝ) :
    ∀ᵐ y, 0 ≤ f y * g (x-y) := by
  filter_upwards [hf,ae_reflect hg x] with y hy hz
  exact mul_nonneg hy hz

theorem nonneg (hf : ∀ᵐ x, 0 ≤ f x) (hg : ∀ᵐ x, 0 ≤ g x) (x : ℝ) :
    0 ≤ conv f g x := integral_nonneg_of_ae (integrand_nonneg hf hg x)

theorem triple (hp : Window (-c) c p) (hf : Window (-a) a f) (hg : Window (-b) b g)
    (hpn : ∀ᵐ x, 0 ≤ p x) (hfn : ∀ᵐ x, 0 ≤ f x) (hgn : ∀ᵐ x, 0 ≤ g x) :
    ENNReal.ofReal (product p (conv f g)) =
      ∫⁻ x, ∫⁻ y, nn p x * nn g (x-y) * nn f y := by
  have hn : ∀ᵐ x, 0 ≤ p x * conv f g x :=
    hpn.mono fun x hx => mul_nonneg hx (nonneg hfn hgn x)
  rw [product,ofReal_integral_eq_lintegral_ofReal (f := fun x => p x * conv f g x)
    (hp.mem.integrable_mul (hf.convolve hg).mem) hn]
  apply lintegral_congr_ae
  filter_upwards [hpn] with x hx
  rw [ENNReal.ofReal_mul hx,conv,ofReal_integral_eq_lintegral_ofReal
    (conv_integrable hf.mem hg.mem x) (integrand_nonneg hfn hgn x),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [hfn] with y hy
  rw [ENNReal.ofReal_mul hy]
  unfold nn
  ac_rfl

theorem riesz (hp : Window (-c) c p) (hf : Window (-a) a f) (hg : Window (-b) b g)
    (hpn : ∀ᵐ x, 0 ≤ p x) (hfn : ∀ᵐ x, 0 ≤ f x) (hgn : ∀ᵐ x, 0 ≤ g x) :
    product p (conv f g) ≤ product (rearrange p) (conv (rearrange f) (rearrange g)) := by
  have hpn' := (unimodal hp).nonneg
  have hfn' := (unimodal hf).nonneg
  have hgn' := (unimodal hg).nonneg
  have hn : 0 ≤ product (rearrange p) (conv (rearrange f) (rearrange g)) :=
    integral_nonneg_of_ae (hpn'.mono fun x hx => mul_nonneg hx (nonneg hfn' hgn' x))
  rw [← ENNReal.ofReal_le_ofReal_iff hn,triple hp hf hg hpn hfn hgn,
    triple (window hp hpn) (window hf hfn) (window hg hgn) hpn' hfn' hgn']
  refine (lintegral_riesz_1d hp.mem.aemeasurable.ennreal_ofReal
    hg.mem.aemeasurable.ennreal_ofReal hf.mem.aemeasurable.ennreal_ofReal).trans_eq ?_
  apply lintegral_congr_ae
  filter_upwards [nn_rearrange hp] with x hx
  apply lintegral_congr_ae
  filter_upwards [ae_reflect (nn_rearrange hg) x,nn_rearrange hf] with y hy hz
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hx.symm hy.symm) hz.symm

theorem improves (hf : UnitProfile a f) (hg : UnitProfile b g) :
    sqNorm (conv f g) ≤ sqNorm (conv (rearrange f) (rearrange g)) := by
  have hp : Window (-(a+b)) (a+b) (conv f g) := by
    simpa only [neg_add] using (unit_mem hf).convolve (unit_mem hg)
  have hn : ∀ᵐ x, 0 ≤ conv f g x := Eventually.of_forall (nonneg hf.2.1 hg.2.1)
  have h := riesz hp (unit_mem hf) (unit_mem hg) hn hf.2.1 hg.2.1
  rw [product_self] at h
  have h₁ := pow_le_pow_left₀ (sqNorm_nonneg _) h 2
  have h₂ := product_bound (window hp hn).mem
    ((unit_mem (unit hf)).convolve (unit_mem (unit hg))).mem
  rw [norm hp hn] at h₂
  by_cases ht : 0 < sqNorm (conv f g)
  · apply le_of_mul_le_mul_left _ ht
    rw [← sq]
    exact h₁.trans h₂
  exact (le_of_not_gt ht).trans (sqNorm_nonneg _)

theorem symmetric_reduction (hf : UnitProfile a f) (hg : UnitProfile b g) :
    ∃ u v, UnitProfile a u ∧ UnitProfile b v ∧ AeUnimodal 0 u ∧ AeUnimodal 0 v ∧
      sqNorm (conv f g) ≤ sqNorm (conv u v) :=
  ⟨_,_,unit hf,unit hg,unimodal (unit_mem hf),unimodal (unit_mem hg),improves hf hg⟩

end HeineShephard.Spectral.Schwarz
