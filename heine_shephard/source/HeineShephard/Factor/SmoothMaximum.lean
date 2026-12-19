module

public import HeineShephard.Factor.PeakDerivative
public import HeineShephard.Factor.PeakDeficit

/-!
# Analytic maximization of the nonoscillatory eigenvalue model

The model frequency vanishes identically in a neighborhood on the
slice z = 0. The multiplier is even in the frequency, so the first
horizontal derivative vanishes on this slice as well.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Peak

open Filter Set
open scoped Topology

variable {θ : Parameter → ℝ}

theorem smooth_analytic (s : SymbolLaws) (ha : AnalyticAt ℝ θ 0)
    (hz : ∀ᶠ h : H in 𝓝 0, θ (0,h) = 0) : AnalyticAt ℝ (smoothScore θ) 0 := by
  have h0 : θ 0 = 0 := hz.self_of_nhds
  have hn : AnalyticAt ℝ (fun p : Parameter => symbol p.2 (θ p)) 0 :=
    (energy_analytic s).comp_of_eq (ha.prod analyticAt_snd) (by simp [h0])
  have hd : AnalyticAt ℝ (fun p : Parameter => 1 + ‖p.2‖^2) 0 :=
    analyticAt_const.add ((normSq_analytic (0 : H)).comp_of_eq
      (analyticAt_snd (p := (0 : Parameter))) rfl)
  exact hn.div hd (by simp)

theorem smooth_slice (s : SymbolLaws) (hz : ∀ᶠ h : H in 𝓝 0, θ (0,h) = 0) :
    ∀ᶠ h : H in 𝓝 0, smoothScore θ (0,h) = 2 / (1 + ‖h‖^2) := by
  filter_upwards [hz] with h ht
  simp only [smoothScore, ht, s.mean]

theorem smooth_horizontal (s : SymbolLaws) (ha : AnalyticAt ℝ θ 0)
    (hz : ∀ᶠ h : H in 𝓝 0, θ (0,h) = 0) :
    ∀ᶠ h : H in 𝓝 0, fderiv ℝ (smoothScore θ) (0,h) (1,0) = 0 := by
  have ht : Tendsto (fun h : H => ((0 : ℝ), h)) (𝓝 0) (𝓝 (0 : Parameter)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hz, ht.eventually ha.eventually_analyticAt,
    ht.eventually (energy_analytic s).eventually_analyticAt,
    ht.eventually (smooth_analytic s ha hz).eventually_analyticAt] with h hh hθ hs hB
  have hD : HasDerivAt (fun t => smoothScore θ (t,h))
      (fderiv ℝ (smoothScore θ) (0,h) (1,0)) 0 :=
    hB.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) h)) rfl
  have hs' : HasDerivAt (symbol h) 0 0 := by
    have hs0 : DifferentiableAt ℝ (symbol h) 0 := hs.curry_left.differentiableAt
    simpa only [symbol_deriv_zero s] using hs0.hasDerivAt
  have hθ' : DifferentiableAt ℝ (fun z => θ (z,h)) 0 := hθ.curry_left.differentiableAt
  have hc := hs'.comp_of_eq 0 hθ'.hasDerivAt hh.symm
  rw [zero_mul] at hc
  have hd := hc.div_const (1 + ‖h‖^2)
  rw [zero_div] at hd
  exact hD.unique hd

theorem exists_smooth_maximum (s : SymbolLaws) (ha : AnalyticAt ℝ θ 0)
    (hz : ∀ᶠ h : H in 𝓝 0, θ (0,h) = 0) :
    ∃ g : ℝ → H, g 0 = 0 ∧ AnalyticAt ℝ g 0 ∧ HasDerivAt g 0 0 ∧
      ∀ᶠ p : Parameter in 𝓝 0,
        smoothScore θ p + ‖p.2 - g p.1‖^2/4 ≤ smoothScore θ (p.1, g p.1) := by
  have hB := smooth_analytic s ha hz
  have he := smooth_slice s hz
  obtain ⟨g, h0, hg, hs⟩ := exists_stationary hB he
  have ht : Tendsto g (𝓝 0) (𝓝 0) := h0 ▸ hg.continuousAt.tendsto
  exact ⟨g, h0, hg, stationary_deriv hB he (smooth_horizontal s ha hz) h0 hg hs,
    eventual_deficit hB he ht hs⟩

theorem inv_tendsto : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))

theorem stationary_small {g : ℝ → H} (h0 : g 0 = 0) (hd : HasDerivAt g 0 0) :
    Tendsto (fun L : ℝ => L * ‖g (1 / L)‖) atTop (𝓝 0) := by
  have ht := hd.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  have hh := ht.norm
  rw [norm_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp [h0, norm_smul, abs_of_pos hL]

end HeineShephard.Spectral.Peak
