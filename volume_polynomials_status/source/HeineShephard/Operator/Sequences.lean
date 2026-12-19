module

public import HeineShephard.Operator.Tests

/-! # Localization of every maximizing sequence, as used in Lemma 5.6 -/

@[expose] public section
noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology

namespace HeineShephard.Spectral

variable {L : ℝ} {ι : Type*} {l : Filter ι} {f g : ι → ℝ → ℝ}

theorem long.strict_test (hL : long L) : 2 - 8 * gap L < lam (L/2) := by
  apply lt_of_lt_of_le _ (constant_sine_lower hL.pos)
  have hp := hL.pos
  unfold gap
  field_simp
  nlinarith [pi_pos,pi_lt_d2]

/-- No symmetry is needed for the estimate on the mean. The conclusion
holds along arbitrary filters, hence in particular for every sequence. -/
theorem maximizing_mean (hL : long L)
    (hf : ∀ᶠ i in l, UnitProfile (L/2) (f i)) (hg : ∀ᶠ i in l, UnitProfile 1 (g i))
    (hm : Tendsto (fun i => sqNorm (conv (f i) (g i))) l (𝓝 (lam (L/2)))) :
    ∀ᶠ i in l, 0 < (∫ x, g i x) ∧
      2 / (∫ x, g i x)^2 - 1 ≤ 8 * gap L := by
  filter_upwards [hf,hg,hm.eventually (lt_mem_nhds hL.strict_test)] with i hfi hgi hq
  have hv := hq.trans_le (unit_young hfi hgi)
  have hn : 1 ≤ (∫ x, g i x)^2 := by linarith [hL.gap_small]
  have hp : 0 < (∫ x, g i x) := by
    have hl := integral_nonneg_of_ae hgi.2.1
    exact lt_of_le_of_ne hl fun hh => by rw [← hh] at hn; norm_num at hn
  refine ⟨hp,?_⟩
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hn hL.gap_pos.le]

/-- For even short profiles the fixed-mean representative lies in the
strict interior of the search ball, with exactly the norm from the paper. -/
theorem maximizing_localized (hL : long L)
    (hf : ∀ᶠ i in l, UnitProfile (L/2) (f i)) (hg : ∀ᶠ i in l, UnitProfile 1 (g i))
    (he : ∀ᶠ i in l, ∀ᵐ x : ℝ, g i (-x) = g i x)
    (hm : Tendsto (fun i => sqNorm (conv (f i) (g i))) l (𝓝 (lam (L/2)))) :
    ∀ᶠ i in l, ∃ h : H,
      profile h =ᵐ[volume] (sqrt 2 / (∫ x, g i x)) • g i ∧
      ‖h‖^2 = 2 / (∫ x, g i x)^2 - 1 ∧ ‖h‖^2 ≤ 8 * gap L ∧ ‖h‖ < 3/L := by
  filter_upwards [hg,he,maximizing_mean hL hf hg hm] with i hgi hei hi
  obtain ⟨hp,hu⟩ := hi
  obtain ⟨h,c,hc,hc',hq⟩ := scaled_profile hgi hei hp.ne'
  have hh : ‖h‖^2 = 2 / (∫ x, g i x)^2 - 1 := by
    rw [← hq,mul_div_cancel_right₀ _ (by positivity),hc']
    ring
  have hb := hh.trans_le hu
  refine ⟨h,?_,hh,hb,lt_search hL hb⟩
  have hm' := integral_congr_ae hc
  simp only [profile_mean,Pi.smul_apply,smul_eq_mul,integral_const_mul] at hm'
  rw [div_eq_iff hp.ne' |>.mpr hm']
  exact hc

end HeineShephard.Spectral
