module

public import HeineShephard.Curvature.Rotations

/-!
# Concentration of the powers of the trace weight

A continuous bump at the identity gives a lower bound for the mass on
each smaller neighborhood. An elementary estimate for consecutive powers
then proves convergence of the ratio to two.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Filter Matrix.OrthogonalGroup
open scoped Topology

variable {d : ℕ}

theorem integrable_haar {f : Rotation d → ℝ} (hf : Continuous f) :
    Integrable f (haar d) := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mass_le (hd : 0 < d) (k : ℕ) : mass d (k + 1) ≤ 2 * mass d k := by
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)) ?_
  intro U
  dsimp only
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (peak_bounds hd U).2 (pow_nonneg (peak_bounds hd U).1 _)

theorem errorSq_nonneg (hd : 0 < d) (k : ℕ) : 0 ≤ errorSq d k :=
  mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀ (mass_pos hd k)).mpr (mass_le hd k)))

theorem mass_lower (hd : 0 < d) {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * r ^ k ≤ mass d k := by
  let f := fun U : Rotation d => max ((peak U - r) / 2) 0
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨∫ U, f U ∂haar d, ?_, ?_⟩
  · apply hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1)
      (.of_compactSpace _) (fun _ => le_max_right _ _)
    unfold f
    rw [peak_one hd]
    exact (lt_max_of_lt_left (by linarith)).ne'
  · intro k
    rw [← integral_mul_const, mass]
    refine integral_mono (integrable_haar (hf.mul continuous_const))
      (integrable_haar (by fun_prop)) ?_
    intro U
    dsimp only
    obtain ⟨h₁, h₂⟩ := peak_bounds hd U
    rcases le_total (peak U) r with h | h
    · rw [show f U = 0 from max_eq_right (by linarith), zero_mul]
      exact pow_nonneg h₁ _
    · exact (mul_le_of_le_one_left (pow_nonneg hr.le _) (show f U ≤ 1 by
        unfold f; exact max_le (by linarith) zero_le_one)).trans (pow_le_pow_left₀ hr.le h k)

theorem mass_step (hd : 0 < d) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    r * mass d k ≤ mass d (k + 1) + r * r ^ k := by
  have h := integral_mono
    (integrable_haar (f := fun U : Rotation d => r * peak U ^ k) (by fun_prop))
    (integrable_haar (f := fun U : Rotation d => peak U ^ (k + 1) + r * r ^ k) (by fun_prop))
    (by
      intro U
      dsimp only
      have hu := (peak_bounds hd U).1
      rcases le_total (peak U) r with h | h
      · exact le_add_of_nonneg_of_le (pow_nonneg hu _)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h k) hr.le)
      · rw [pow_succ']
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h (pow_nonneg hu _))
          (by positivity))
  rw [integral_const_mul, integral_add (integrable_haar (by fun_prop)) (integrable_const _),
    integral_const, probReal_univ, one_smul] at h
  exact h

theorem tendsto_mass_ratio (hd : 0 < d) :
    Tendsto (fun k => mass d (k + 1) / mass d k) atTop (𝓝 2) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨r, hxr, hr⟩ := exists_between (max_lt hx (show (0 : ℝ) < 2 by norm_num))
    have hr₀ : 0 < r := (le_max_right _ _).trans_lt hxr
    have hx' : x < r := (le_max_left _ _).trans_lt hxr
    obtain ⟨s, hrs, hs⟩ := exists_between hr
    have hs₀ : 0 < s := hr₀.trans hrs
    obtain ⟨c, hc, hlower⟩ := mass_lower hd hs₀ hs
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr₀.le hs₀.le)
      ((div_lt_one hs₀).mpr hrs)
    have hpos : 0 < ((r - x) * c) / r := by have := sub_pos.mpr hx'; positivity
    filter_upwards [ht.eventually (gt_mem_nhds hpos)] with k hk
    rw [div_pow, div_lt_div_iff₀ (pow_pos hs₀ k) hr₀] at hk
    have h₁ := mul_le_mul_of_nonneg_left (hlower k) (sub_nonneg.mpr hx'.le)
    rw [lt_div_iff₀ (mass_pos hd k)]
    linarith only [hk, h₁, mass_step hd hr₀ k]
  · intro x hx
    exact Eventually.of_forall fun k =>
      ((div_le_iff₀ (mass_pos hd k)).mpr (mass_le hd k)).trans_lt hx

theorem tendsto_errorSq (hd : 0 < d) : Tendsto (errorSq d) atTop (𝓝 0) := by
  simpa only [sub_self, mul_zero] using!
    ((tendsto_mass_ratio hd).const_sub 2).const_mul (2 * (d : ℝ))

end HeineShephard.Curvature
