module

public import HeineShephard.Analysis.MeanValue

/-! # The slope of the multiplier near its peak

In the units used here the limiting slope is −4π/3. We need it along
every intermediate frequency between the exact and model frequencies.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open Filter Set
open scoped Topology Real

theorem partialFreq_energy {x : ℝ} {u : H} (ha : AnalyticAt ℝ energy (x,u)) :
    partialFreq energy (x,u) = deriv (symbol u) x :=
  (partialFreq_deriv ha).deriv.symm

theorem partialFreq_zero (s : SymbolLaws) :
    ∀ᶠ u : H in 𝓝 0, partialFreq energy (0,u) = 0 := by
  have he : Tendsto (fun u : H => ((0 : ℝ), u)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [he.eventually (energy_analytic s).eventually_analyticAt] with u hu
  exact (partialFreq_energy hu).trans (symbol_deriv_zero s u)

theorem partialFreq_second (s : SymbolLaws) (b : BaseTransform) :
    partialFreq (partialFreq energy) 0 = -(4 : ℝ) / 3 := by
  have he : Tendsto (fun x : ℝ => (x, (0 : H))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hh : (fun x : ℝ => partialFreq energy (x,0)) =ᶠ[𝓝 0] deriv (symbol 0) := by
    filter_upwards [he.eventually (energy_analytic s).eventually_analyticAt] with x hx
    exact partialFreq_energy hx
  exact (partialFreq_deriv (t := 0) (v := (0 : H))
    (partialFreq_analytic (energy_analytic s))).deriv.symm.trans
      (hh.deriv_eq.trans (symbol_second s b))

theorem scaled_velocity (s : SymbolLaws) (b : BaseTransform) {x : ℝ → ℝ} {u : ℝ → H}
    (hx : Tendsto x atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0))
    (hs : Tendsto (fun L => L * x L) atTop (𝓝 π)) :
    Tendsto (fun L => L * partialFreq energy (x L,u L)) atTop (𝓝 (-(4 * π) / 3)) := by
  have ha := partialFreq_analytic (energy_analytic s)
  obtain ⟨c,hc,hm⟩ := mean_path ha hx tendsto_const_nhds hu
  have hd := between_limit hx tendsto_const_nhds hc
  have ht := hs.mul ((partialFreq_analytic ha).continuousAt.tendsto.comp
    (hd.prodMk_nhds hu))
  rw [partialFreq_second s b, show π * (-(4 : ℝ)/3) = -(4*π)/3 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [hu.eventually (partialFreq_zero s), hm] with L h₀ h
  simp only [h₀, sub_zero] at h
  change L * x L * partialFreq (partialFreq energy) (c L,u L) = _
  rw [h, mul_assoc]

end HeineShephard.Spectral

