module

public import HeineShephard.Analysis.Velocity
public import HeineShephard.Factor.Comparison

/-! # From the phase displacement to the difference of the two scores -/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral.EigenPath
open Filter
open scoped Topology Real

variable (e : EigenPath) (D : Scattering) {θ : Parameter → ℝ}

def gap (θ : Parameter → ℝ) (L : ℝ) :=
  (energy (e.p L) - energy (phaseModel θ e.u L,e.u L)) / (1 + ‖e.u L‖^2)

theorem norm_factor :
    Tendsto (fun L => 1 + ‖e.u L‖ ^ 2) atTop (𝓝 1) := by
  simpa using (e.u_limit.norm.pow 2).const_add 1

theorem gap_slope (b : BaseTransform) (h : PhaseBranch D.C θ) :
    ∃ k : ℝ → ℝ, Tendsto (fun L => L * k L) atTop (𝓝 (-(4 * π) / 3)) ∧
      ∀ᶠ L in atTop, e.gap θ L =
        (e.x L - phaseModel θ e.u L) * k L / (1 + ‖e.u L‖^2) := by
  have hy := h.limit e.u_limit
  obtain ⟨m,h₁,h₂⟩ := mean_path (energy_analytic D.sym) e.x_limit hy e.u_limit
  have hm := between_limit e.x_limit hy h₁
  have hs := between_scaled (e.scaled D) (h.scaled D.fac e.u_limit) h₁
  refine ⟨_, scaled_velocity D.sym b hm e.u_limit hs, ?_⟩
  filter_upwards [h₂] with L hL
  exact congrArg (· / (1 + ‖e.u L‖^2)) hL

theorem offset_slope (h : PhaseBranch D.C θ) :
    ∃ v : ℝ → ℝ, Tendsto (fun L => 1 + v L / L) atTop (𝓝 1) ∧
      ∀ᶠ L in atTop, e.offset D L =
        (L + v L) * (e.x L - phaseModel θ e.u L) := by
  have hy := h.limit e.u_limit
  obtain ⟨m,h₁,h₂⟩ := mean_path (phase_analytic D.fac) e.x_limit hy e.u_limit
  have hm := between_limit e.x_limit hy h₁
  have hv := (partialFreq_analytic (phase_analytic D.fac)).continuousAt.tendsto.comp
    (hm.prodMk_nhds e.u_limit)
  refine ⟨fun L => partialFreq (phase D.C) (m L,e.u L), ?_, ?_⟩
  · simpa only [add_zero] using! (hv.div_atTop tendsto_id).const_add 1
  filter_upwards [h₂,h.exact e.u_limit] with L hL he
  change L * e.x L + phase D.C (e.x L,e.u L) - π = _
  linarith

theorem gap_coarse (b : BaseTransform) (h : PhaseBranch D.C θ) :
    Tendsto (fun L => L ^ 2 * e.gap θ L) atTop (𝓝 0) := by
  obtain ⟨k,hk,he⟩ := e.gap_slope D b h
  have hl := ((((e.scaled D).sub (h.scaled D.fac e.u_limit)).mul hk).div e.norm_factor
    one_ne_zero)
  rw [sub_self, zero_mul, zero_div] at hl
  refine hl.congr' ?_
  filter_upwards [he] with L hL
  rw [Pi.div_apply, hL]
  ring

end HeineShephard.Spectral.EigenPath

