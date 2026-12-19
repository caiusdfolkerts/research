module

public import HeineShephard.Analysis.Horizontal
public import HeineShephard.Spectral.ConvolutionL2

/-!
# The two exterior tails of the eigenfunction

Cut at 0 and L without changing any representative inside the closed
interval. Reflection identifies the right tail exactly. All statements
about the input eigenfunction itself remain almost everywhere statements.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Filter Set MeasureTheory Complex
open scoped Topology

theorem kernel_window (s : SymbolLaws) (h : H) : Window (-2) 2 (kernel h) := by
  refine ⟨?_, Eventually.of_forall (s.supp h)⟩
  rw [memLp_two_iff_integrable_sq (s.cont h).aestronglyMeasurable]
  refine ((s.cont h).pow 2).continuousOn.integrableOn_compact
    (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) |>.integrable_of_forall_notMem_eq_zero ?_
  intro x hx
  simp [s.supp h x hx]

theorem kernel_bound (s : SymbolLaws) :
    ∀ᶠ h in 𝓝 (0 : H), sqNorm (kernel h) ≤ 16 := by
  filter_upwards [s.unif 1 zero_lt_one] with h hh
  let g := (Icc (-2 : ℝ) 2).indicator (fun _ => (4 : ℝ))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  calc
    sqNorm (kernel h) ≤ ∫ t : ℝ, g t := by
      refine integral_mono (kernel_window s h).mem.integrable_sq hg ?_
      intro x
      by_cases hx : x ∈ Icc (-2 : ℝ) 2
      · have he := abs_lt.mp (hh x)
        rw [s.triangle] at he
        have hl := le_max_left (0 : ℝ) (1 - |x| / 2)
        have hu : max 0 (1 - |x| / 2) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg x])
        change (kernel h x)^2 ≤ g x
        rw [show g x = 4 from indicator_of_mem hx _]
        nlinarith
      · simp [g, hx, s.supp h x hx]
    _ = 16 := by
      norm_num [g, integral_indicator, Real.volume_real_Icc, measurableSet_Icc]

def exterior (p : Parameter) (f : ℝ → ℝ) : ℝ → ℝ :=
  (Iio (0 : ℝ)).indicator (fun x => (energy p)⁻¹ * conv (kernel p.2) f x)

variable {L : ℝ} {p : Parameter} {f : ℝ → ℝ}

theorem EigenData.window (h : EigenData L p f) : Window 0 L f := ⟨h.mem, h.supp⟩

theorem EigenData.positive (h : EigenData L p f) : 0 < energy p :=
  zero_lt_one.trans_le h.lo

theorem EigenData.ext_window (h : EigenData L p f) (s : SymbolLaws) :
    Window (-2) 0 (exterior p f) := by
  have hc := kernel_window s p.2
  refine ⟨((hc.convolve h.window).scale (energy p)⁻¹).mem.indicator measurableSet_Iio.nullMeasurableSet, ?_⟩
  apply Eventually.of_forall
  intro x hx
  by_cases ht : x < 0
  · have hzero := hc.conv_out h.window (x := x) (by simp only [mem_Icc] at *; grind)
    simp [exterior, hzero]
  · simp [exterior, ht]


theorem EigenData.ext_bound (h : EigenData L p f) (s : SymbolLaws)
    (hk : sqNorm (kernel p.2) ≤ 16) : sqNorm (exterior p f) ≤ 32 := by
  let g := (Icc (-2 : ℝ) 0).indicator (fun _ => (16 : ℝ))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  calc
    sqNorm (exterior p f) ≤ ∫ t : ℝ, g t := by
      refine integral_mono_ae (h.ext_window s).mem.integrable_sq hg ?_
      filter_upwards [(h.ext_window s).supp] with x hx
      by_cases hx' : x ∈ Icc (-2 : ℝ) 0
      · have hc := conv_sq_bound (kernel_window s p.2).mem h.mem x
        have hn : conv (kernel p.2) f x ^ 2 ≤ 16 := by
          exact hc.trans ((mul_le_mul hk h.bound (sqNorm_nonneg f)
            (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (mul_one _))
        rw [show g x = 16 from indicator_of_mem hx' _]
        by_cases hu : x < 0
        · rw [exterior, indicator_of_mem (mem_Iio.mpr hu), mul_pow]
          have hp : (energy p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.lo
          have h₀ : 0 ≤ (energy p)⁻¹ := (inv_pos.mpr h.positive).le
          exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)).trans hn
        · simp [exterior, hu]
      · simp [g, hx', hx hx']
    _ = 32 := by norm_num [g, integral_indicator, Real.volume_real_Icc, measurableSet_Icc]

theorem EigenData.convolution_symm (h : EigenData L p f) (s : SymbolLaws) (x : ℝ) :
    conv (kernel p.2) f (L - x) = conv (kernel p.2) f x := by
  rw [conv, conv, ← integral_neg_eq_self (fun t => kernel p.2 t * f (L - x - t))]
  apply integral_congr_ae
  filter_upwards [ae_reflect h.symm x] with t ht
  rw [s.symm, show L - x - -t = L - (x - t) by ring, ht]

theorem EigenData.decomposition (h : EigenData L p f) (s : SymbolLaws) :
    ∀ᵐ x : ℝ, (energy p)⁻¹ * conv (kernel p.2) f x =
      f x + exterior p f x + exterior p f (L - x) := by
  have hL := h.large
  filter_upwards [h.equation, h.supp] with x he hs
  rcases lt_or_ge x 0 with hx|hx
  · have h₁ : ¬ L - x < 0 := by linarith
    simp [exterior, hx, h₁, hs (by simp [hx.not_ge])]
  rcases lt_or_ge L x with ht|ht
  · have h₁ : L - x < 0 := by linarith
    simp [exterior, hx.not_gt, h₁, h.convolution_symm s, hs (by simp [ht.not_ge])]
  · have h₁ : ¬ L - x < 0 := by linarith
    rw [he ⟨hx, ht⟩, ← show energy p = symbol p.2 p.1 from rfl,
      inv_mul_cancel_left₀ h.positive.ne']
    simp [exterior, hx.not_gt, h₁]


def traveling (L : ℝ) (w : ℂ) := Complex.exp (I * w * L)

theorem traveling_norm (L : ℝ) (w : ℂ) : ‖traveling L w‖ = Real.exp (-w.im * L) :=
  wave_norm w L

theorem EigenData.transform (h : EigenData L p f) (s : SymbolLaws) (w : ℂ) :
    denom p w * hat f w =
      -hat (exterior p f) w - traveling L w * hat (exterior p f) (-w) := by
  let E := exterior p f
  have i₁ := h.window.int_tilted w
  have i₂ := (h.ext_window s).int_tilted w
  have i₃ : Integrable fun x => traveling L w * tilted E (-w) (L - x) :=
    ((volume.measurePreserving_sub_left L).integrable_comp_of_integrable
      ((h.ext_window s).int_tilted (-w))).const_mul _
  have i₄ : Integrable (fun x => tilted f w x + tilted E w x) := i₁.add i₂
  have he : (energy p : ℂ)⁻¹ * hat (conv (kernel p.2) f) w =
      hat f w + hat E w + traveling L w * hat E (-w) := by
    change (energy p : ℂ)⁻¹ * (∫ x, tilted (conv (kernel p.2) f) w x) =
      (∫ x, tilted f w x) + (∫ x, tilted E w x) + traveling L w * (∫ x, tilted E (-w) x)
    rw [← integral_sub_left_eq_self (tilted E (-w)) volume L, ← integral_const_mul,
      ← integral_const_mul, ← integral_add i₁ i₂, ← integral_add i₄ i₃]
    apply integral_congr_ae
    filter_upwards [h.decomposition s] with x hx
    have hm : traveling L w * Complex.exp (I * -w * ((L - x : ℝ) : ℂ)) =
        Complex.exp (I * w * x) := by
      rw [traveling, ← Complex.exp_add, Complex.ofReal_sub]
      congr 1
      ring
    simp only [tilted, ← mul_assoc, hm, E]
    have hc := congrArg Complex.ofReal hx
    push_cast at hc
    linear_combination (Complex.exp (I * w * x)) * hc
  rw [Factor.hat_conv w ((kernel_window s _).int_tilted _) i₁] at he
  change (1 - hat (kernel p.2) w / (energy p : ℂ)) * hat f w =
      -hat E w - traveling L w * hat E (-w)
  rw [div_eq_mul_inv]
  linear_combination -he


theorem EigenData.ext_mean (h : EigenData L p f) (s : SymbolLaws) :
    ∫ x, exterior p f x = (2 - energy p) / (2 * energy p) := by
  have e := h.transform s 0
  have hm : hat (kernel p.2) 0 = 2 := by
    simpa using (s.real p.2 0).trans (congrArg Complex.ofReal (s.mean p.2))
  rw [denom, hm, neg_zero, Factor.hat_zero, Factor.hat_zero, traveling, h.mean] at e
  push_cast at e
  have hr : 1 - 2 / energy p = -(∫ x, exterior p f x) - (∫ x, exterior p f x) := by
    apply Complex.ofReal_injective
    push_cast
    simpa [energy] using e
  have hp := h.positive.ne'
  field_simp at hr ⊢
  linarith

theorem EigenData.ext_mean_lower (h : EigenData L p f) (s : SymbolLaws) :
    1 / (4 * L ^ 2) ≤ ∫ x, exterior p f x := by
  have hl := h.large
  have hl' : 0 < L ^ 2 := by nlinarith
  have hu : energy p ≤ 2 - 1 / L ^ 2 := h.hi
  have hp := h.positive
  rw [h.ext_mean s, le_div_iff₀ (by positivity)]
  calc
    _ ≤ 1 / (4 * L ^ 2) * (2 * 2) := by
      gcongr
      exact hu.trans (sub_le_self _ (by positivity))
    _ = 1 / L ^ 2 := by ring
    _ ≤ _ := by linarith

end HeineShephard.Spectral

