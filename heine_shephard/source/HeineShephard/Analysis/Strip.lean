module

public import HeineShephard.Analysis.Branch

/-! # Uniform bounds on horizontal strips -/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open MeasureTheory Filter Complex Set Poles
open scoped Topology ComplexConjugate

theorem wave_norm (w : ℂ) (x : ℝ) :
    ‖Complex.exp (I * w * (x : ℂ))‖ = Real.exp (-w.im * x) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.I_mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

theorem hat_interval (s : SymbolLaws) (h : H) (w : ℂ) :
    hat (kernel h) w =
    ∫ x in Icc (-2 : ℝ) 2, Complex.exp (I * w * (x : ℂ)) * (kernel h x : ℂ) := by
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro x
  by_cases hx : x ∈ Icc (-2 : ℝ) 2
  · rw [indicator_of_mem hx]
  · simp [hx, s.supp h x hx]

theorem hat_kernel_close (s : SymbolLaws) (τ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : H in 𝓝 0, ∀ w : ℂ, 0 ≤ w.im → w.im ≤ τ →
      ‖hat (kernel h) w - hat (kernel 0) w‖ ≤ δ := by
  let ε := δ / (4 * Real.exp (2 * τ))
  filter_upwards [s.unif ε (by unfold ε; positivity)] with h hh
  intro w h₀ ht
  let f := fun (v : H) (x : ℝ) => Complex.exp (I * w * (x : ℂ)) * (kernel v x : ℂ)
  have hf (v : H) : IntegrableOn (f v) (Icc (-2 : ℝ) 2) :=
    (show Continuous (f v) by
      have := s.cont v
      unfold f
      fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  rw [hat_interval s, hat_interval s, ← integral_sub (hf h) (hf 0)]
  refine (norm_setIntegral_le_of_norm_le_const (C := Real.exp (2 * τ) * ε)
    measure_Icc_lt_top ?_).trans ?_
  · intro x hx
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      wave_norm]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hx.1])) (hh x).le
      (abs_nonneg _) (Real.exp_pos _).le
  · rw [Real.volume_real_Icc_of_le (by norm_num)]
    unfold ε
    field_simp
    linarith


theorem sin_norm_horizontal {w : ℂ} {τ : ℝ} (h₀ : 0 ≤ w.im) (ht : w.im ≤ τ) :
    ‖Complex.sin w‖ ≤ Real.exp τ := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [re_sin, im_sin, abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _),
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr h₀), ← Real.cosh_add_sinh]
  apply add_le_add
  · exact (mul_le_of_le_one_left (Real.cosh_pos _).le (Real.abs_sin_le_one _)).trans
      (Real.cosh_strictMonoOn.monotoneOn h₀ (h₀.trans ht) ht)
  · exact (mul_le_of_le_one_left (Real.sinh_nonneg_iff.mpr h₀)
      (Real.abs_cos_le_one _)).trans (Real.sinh_le_sinh.mpr ht)

theorem hat_zero_far (b : BaseTransform) {w : ℂ} {τ : ℝ} (h₀ : 0 ≤ w.im) (ht : w.im ≤ τ)
    (hw : 4 * Real.exp τ ≤ ‖w‖) : ‖hat (kernel 0) w‖ ≤ 1 / 4 := by
  have hn : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw
  rw [b w (norm_pos_iff.mp hn), norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
  have hs : ‖Complex.sin w‖ / ‖w‖ ≤ 1 / 4 :=
    (div_le_iff₀ hn).mpr (by linarith [sin_norm_horizontal h₀ ht])
  nlinarith [div_nonneg (norm_nonneg (Complex.sin w)) hn.le]

theorem denom_far (s : SymbolLaws) (b : BaseTransform) (τ : ℝ) :
    ∀ᶠ p in 𝓝 (0 : Parameter), ∀ w : ℂ, 0 ≤ w.im → w.im ≤ τ →
      4 * Real.exp τ ≤ ‖w‖ → 1 / 2 ≤ ‖denom p w‖ := by
  filter_upwards [energy_pos s, (continuous_snd.tendsto (0 : Parameter)).eventually
    (hat_kernel_close s τ (show 0 < (1 : ℝ) / 4 by norm_num))] with p hp hh
  intro w h₀ ht hw
  have he := hh w h₀ ht
  have hz := hat_zero_far b h₀ ht hw
  have h₁ := norm_sub_norm_le (hat (kernel p.2) w) (hat (kernel 0) w)
  have h₂ : ‖hat (kernel p.2) w / (energy p : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < energy p)]
    apply (div_le_iff₀ (by linarith : 0 < energy p)).mpr
    linarith
  have h₃ := norm_sub_norm_le (1 : ℂ) (hat (kernel p.2) w / (energy p : ℂ))
  rw [norm_one] at h₃
  exact le_trans (by linarith : 1 / (2 : ℝ) ≤ 1 - ‖hat (kernel p.2) w / (energy p : ℂ)‖) h₃


theorem denom_small (C : Parameter → ℂ → ℂ) (hc : Factorization C) :
    ∀ᶠ x : Parameter × ℂ in 𝓝 0, denom x.1 x.2 = 0 →
      x.2 = (x.1.1 : ℂ) ∨ x.2 = -(x.1.1 : ℂ) := by
  have hv := hc.valid.self_of_nhds
  have cn : C 0 0 ≠ 0 := hv.ne (by simp)
  have hn : ∀ᶠ x : Parameter × ℂ in 𝓝 0, C x.1 x.2 ≠ 0 := (hc.continuous 0).eventually_ne cn
  have hm : Tendsto (fun x : Parameter × ℂ => (x.1, -x.2)) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun x : Parameter × ℂ => (x.1, -x.2)) by fun_prop).tendsto' _ _ (by simp)
  filter_upwards [hn, hm.eventually hn, (continuous_fst.tendsto (0 : Parameter × ℂ)).eventually
    hc.valid] with x h₁ h₂ h₃
  intro hx
  have he := h₃.factor x.2
  rw [hx, mul_zero] at he
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h₂)).resolve_right h₁))

def slab (τ : ℝ) : Set ℂ :=
  Metric.closedBall 0 (4 * Real.exp τ) ∩ {w : ℂ | w.im ∈ Icc 0 τ}

theorem slab_compact (τ : ℝ) : IsCompact (slab τ) :=
  (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage Complex.continuous_im)

theorem base_roots (s : SymbolLaws) (b : BaseTransform) {z : ℂ} {τ : ℝ} (a : LeadingPair z τ)
    {w : ℂ} (h : w.im ∈ Icc 0 τ) (he : denom 0 w = 0) :
    w = 0 ∨ w = z ∨ w = -conj z := by
  by_cases hw : w = 0
  · exact Or.inl hw
  have hi := lt_of_le_of_ne h.1 (fun e => denom_real_base_ne s b hw e.symm he)
  exact Or.inr (a.only w hi h.2 ((denom_base_iff s b hw).mp he))


theorem roots_strip (s : SymbolLaws) (b : BaseTransform) {C : Parameter → ℂ → ℂ}
    (hc : Factorization C) {z : ℂ} {τ : ℝ} (a : LeadingPair z τ)
    {Z : Parameter → ℂ} (hz : PoleBranch z Z) :
    ∀ᶠ p in 𝓝 (0 : Parameter), ∀ w : ℂ, w.im ∈ Icc 0 τ → denom p w = 0 →
      w = (p.1 : ℂ) ∨ w = -(p.1 : ℂ) ∨ w = Z p ∨ w = -conj (Z p) := by
  have h : ∀ᶠ p in 𝓝 (0 : Parameter), ∀ w ∈ slab τ, denom p w = 0 →
      w = (p.1 : ℂ) ∨ w = -(p.1 : ℂ) ∨ w = Z p ∨ w = -conj (Z p) := by
    apply (slab_compact τ).eventually_forall_of_forall_eventually
    intro w hw
    by_cases he : denom 0 w = 0
    · rcases base_roots s b a hw.2 he with rfl|rfl|rfl
      · filter_upwards [denom_small C hc] with x hx e
        exact (hx e).imp_right Or.inl
      · filter_upwards [hz.unique] with x hx e using Or.inr (Or.inr (Or.inl (hx e)))
      · filter_upwards [hz.mirror_unique] with x hx e using Or.inr (Or.inr (Or.inr (hx e)))
    · filter_upwards [(denom_analytic s w).continuousAt.eventually_ne he] with x hx e using
        (hx e).elim
  filter_upwards [h, denom_far s b τ] with p hp hn
  intro w hw he
  rcases le_total ‖w‖ (4 * Real.exp τ) with hle|hle
  · exact hp w ⟨by simpa [Metric.mem_closedBall], hw⟩ he
  · have hn' := hn w hw.1 hw.2 hle
    norm_num [he] at hn'


theorem top_separation (s : SymbolLaws) (b : BaseTransform) {z : ℂ} {τ : ℝ}
    (a : LeadingPair z τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p in 𝓝 (0 : Parameter), ∀ w : ℂ, w.im = τ → δ ≤ ‖denom p w‖ := by
  let K := slab τ ∩ {w : ℂ | w.im = τ}
  have hk : IsCompact K :=
    (slab_compact τ).inter_right (isClosed_eq Complex.continuous_im continuous_const)
  have ht := a.root.2.1.trans a.upper
  have h : ∀ᶠ x in 𝓝 (0 : ℝ × Parameter), ∀ w ∈ K, x.1 < ‖denom x.2 w‖ := by
    apply hk.eventually_forall_of_forall_eventually
    intro w hw
    have ht' : w.im = τ := hw.2
    have hn : denom 0 w ≠ 0 := by
      intro he
      rcases base_roots s b a hw.1.2 he with rfl|rfl|rfl
      · simp at ht'
        linarith
      · exact a.upper.ne ht'
      · exact a.upper.ne (by simpa using ht')
    have hd : ContinuousAt (fun x : (ℝ × Parameter) × ℂ => ‖denom x.1.2 x.2‖) (0, w) :=
      ((denom_analytic s w).continuousAt.comp
        (f := fun x : (ℝ × Parameter) × ℂ => (x.1.2, x.2))
        (show ContinuousAt (fun x : (ℝ × Parameter) × ℂ => (x.1.2, x.2)) (0, w) by fun_prop)).norm
    exact (show ContinuousAt (fun x : (ℝ × Parameter) × ℂ => x.1.1) (0, w) by
      fun_prop).eventually_lt hd (norm_pos_iff.mpr hn)
  rw [show (0 : ℝ × Parameter) = (0, 0) from rfl, nhds_prod_eq] at h
  have hc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ p in 𝓝 (0 : Parameter),
      ∀ w ∈ K, δ < ‖denom p w‖ := h.curry.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hc).exists
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), ?_⟩
  filter_upwards [hδ', denom_far s b τ] with p hp hf
  intro w hw
  rcases le_total ‖w‖ (4 * Real.exp τ) with hl|hl
  · exact (min_le_left _ _).trans (hp w ⟨⟨by simpa [Metric.mem_closedBall],
      by simpa [hw] using ht.le⟩, hw⟩).le
  · exact (min_le_right _ _).trans (hf w (hw ▸ ht.le) hw.le hl)

end HeineShephard.Spectral

