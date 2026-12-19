module

public import HeineShephard.Factor.SmoothMaximum

/-!
# Passing from fixed profiles to the oscillatory maximum

The first comparison uses only the second-order error estimate. It
shows that the true maximizing profile differs from the analytic
stationary profile by o(1/L). Both profiles now lie on the finer scale
where the oscillating term is known, and their estimates squeeze the
maximum. No derivative bounds on an exponentially small remainder are
needed.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral

open Filter Set
open scoped Topology

variable {T : ℝ → H → ℝ} {θ : Parameter → ℝ} {a : ℂ} {α β : ℝ}

namespace Peak

variable {u v : ℝ → H}

theorem small_gap (ha : PointwiseExpansion T θ a α β)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hmax : ∀ᶠ L in atTop, score T L (v L) ≤ score T L (u L))
    (hdef : ∀ᶠ L in atTop, smoothScore θ (1 / L, u L) + ‖u L - v L‖^2/4 ≤
      smoothScore θ (1 / L, v L)) :
    Tendsto (fun L => L * ‖u L - v L‖) atTop (𝓝 0) := by
  have ht := ((ha.coarse u hu).sub (ha.coarse v hv)).const_mul 4
  rw [sub_zero, mul_zero] at ht
  have hs : Tendsto (fun L => (L * ‖u L - v L‖)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun L => sq_nonneg _) ?_
    filter_upwards [hmax,hdef] with L hm hd
    have h : ‖u L - v L‖^2 ≤ 4 * (scoreError T θ L (u L) - scoreError T θ L (v L)) := by
      unfold scoreError
      linarith
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg L)).trans_eq (by ring)
  have hr := hs.sqrt
  rw [Real.sqrt_zero] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact Real.sqrt_sq (by positivity)

theorem small_profile (ha : PointwiseExpansion T θ a α β)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hmax : ∀ᶠ L in atTop, score T L (v L) ≤ score T L (u L))
    (hdef : ∀ᶠ L in atTop, smoothScore θ (1 / L, u L) + ‖u L - v L‖^2/4 ≤
      smoothScore θ (1 / L, v L))
    (hs : Tendsto (fun L => L * ‖v L‖) atTop (𝓝 0)) :
    Tendsto (fun L => L * ‖u L‖) atTop (𝓝 0) := by
  have ht := (small_gap ha hu hv hmax hdef).add hs
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact mul_nonneg hL.le (norm_nonneg _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) hL.le

theorem scale_nonpos (β : ℝ) {L : ℝ} (hL : 0 < L) : Oscillation.scale β L ≤ 0 := by
  unfold Oscillation.scale
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
    (Real.exp_pos _).le

theorem squeeze_error (ha : PointwiseExpansion T θ a α β)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hatt : ∀ᶠ L in atTop, score T L (u L) = lam (L / 2))
    (hlow : ∀ᶠ L in atTop, score T L (v L) ≤ lam (L / 2))
    (hdef : ∀ᶠ L in atTop, smoothScore θ (1 / L, u L) + ‖u L - v L‖^2/4 ≤
      smoothScore θ (1 / L, v L))
    (hs : Tendsto (fun L => L * ‖v L‖) atTop (𝓝 0)) :
    Tendsto (fun L => (lam (L / 2) - smoothScore θ (1 / L, v L)) / Oscillation.scale β L -
      Oscillation.wave a α L) atTop (𝓝 0) := by
  have hm : ∀ᶠ L in atTop, score T L (v L) ≤ score T L (u L) := by
    filter_upwards [hatt, hlow] with L hu hv
    exact hv.trans_eq hu.symm
  have hs' := small_profile ha hu hv hm hdef hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ha.fine u hu hs') (ha.fine v hv hs) ?_ ?_
  · filter_upwards [hatt, hdef, eventually_gt_atTop (0 : ℝ)] with L he hd hL
    refine sub_le_sub ?_ le_rfl
    apply div_le_div_of_nonpos_of_le (scale_nonpos β hL)
    rw [scoreError, he]
    linarith [sq_nonneg ‖u L - v L‖]
  filter_upwards [hlow, eventually_gt_atTop (0 : ℝ)] with L hv hL
  exact sub_le_sub (div_le_div_of_nonpos_of_le (scale_nonpos β hL)
    (sub_le_sub hv le_rfl)) le_rfl

end Peak

theorem expansion_of_pointwise (s : SymbolLaws)
    (ht : SpectralLaw T) (ha : PointwiseExpansion T θ a α β) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G 0 ∧ Oscillation.Expansion G a α β := by
  obtain ⟨g, h0, hg, hd, hdef⟩ := Peak.exists_smooth_maximum s ha.analytic ha.zero
  let G : ℝ → ℝ := fun z => smoothScore θ (z,g z)
  have hG : AnalyticAt ℝ G 0 :=
    (Peak.smooth_analytic s ha.analytic ha.zero).comp_of_eq (analyticAt_id.prod hg)
      (by simp [h0])
  let v : ℝ → H := fun L => g (1 / L)
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [h0] using! hg.continuousAt.tendsto.comp Peak.inv_tendsto
  obtain ⟨u, hu, hatt⟩ := ht.attained
  have hlow : ∀ᶠ L in atTop, score T L (v L) ≤ lam (L / 2) :=
    (tendsto_id.prodMk hv).eventually ht.lower
  have hdef' : ∀ᶠ L in atTop, smoothScore θ (1 / L, u L) + ‖u L - v L‖^2/4 ≤ G (1 / L) :=
    (Peak.inv_tendsto.prodMk_nhds hu).eventually hdef
  have hh := Peak.squeeze_error ha hu hv hatt hlow hdef' (Peak.stationary_small h0 hd)
  refine ⟨G, hG, fun L => (lam (L / 2) - G (1 / L)) / Oscillation.scale β L -
    Oscillation.wave a α L, hh, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [add_sub_cancel, mul_div_cancel₀ _ (Oscillation.scale_ne β hL)]

end HeineShephard.Spectral
