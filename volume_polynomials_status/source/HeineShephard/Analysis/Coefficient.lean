module

public import HeineShephard.Analysis.EnergyGap

/-! # The exact prefactor in Theorem 5.5

The factor 4 in the phase displacement, the first frequency π/L and the
multiplier slope −4π/(3L) combine to give −16π²/(3L³).
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral.EigenPath
open Filter
open scoped Topology Real

variable (e : EigenPath) (D : Scattering) {θ : Parameter → ℝ}

def coeff (k v : ℝ → ℝ) (L : ℝ) :=
  -(3 * (L * e.x L) * (L * k L)) /
    (4 * π ^ 2 * (1 + v L / L) * (1 + ‖e.u L‖^2))

include D in
theorem coeff_limit {k v : ℝ → ℝ}
    (hk : Tendsto (fun L => L * k L) atTop (𝓝 (-(4 * π) / 3)))
    (hv : Tendsto (fun L => 1 + v L / L) atTop (𝓝 1)) :
    Tendsto (e.coeff k v) atTop (𝓝 1) := by
  have hn := (((e.scaled D).const_mul 3).mul hk).neg
  have hd := (hv.const_mul (4 * π ^ 2)).mul e.norm_factor
  have hh := hn.div hd (by positivity)
  rw [show -(3 * π * (-(4 * π) / 3)) / (4 * π ^ 2 * 1 * 1) = 1 by field_simp] at hh
  exact hh

private theorem ratio_eq {L x y k v u t : ℝ} (hL : 0 < L)
    (hx : 0 < x) (ht : 0 < t) (hv : 0 < 1 + v / L) :
    (L + v) * (x - y) / (4 * x * t) *
      (-(3 * (L * x) * (L * k)) / (4 * π ^ 2 * (1 + v / L) * (1 + u^2))) =
    ((x - y) * k / (1 + u^2)) / (-(16 * π ^ 2) / (3 * L ^ 3) * t) := by
  have h : 1 + v / L = (L + v) / L := by field_simp
  rw [h] at hv ⊢
  have hp : 0 < L + v := (div_pos_iff_of_pos_right hL).mp hv
  field_simp
  ring

theorem gap_fine (b : BaseTransform) (h : PhaseBranch D.C θ) (hu : e.Fine) :
    Tendsto (fun L => e.gap θ L / Oscillation.scale D.z.im L - oscillation D L)
      atTop (𝓝 0) := by
  obtain ⟨k,hk,he⟩ := e.gap_slope D b h
  obtain ⟨v,hv,ho⟩ := e.offset_slope D h
  have hh := multiply_near_one (e.offset_fine D hu) (oscillation_le D) (e.coeff_limit D hk hv)
  refine hh.congr' ?_
  filter_upwards [he,ho,e.x_pos,hv.eventually (lt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0 : ℝ)] with L h₁ h₂ hx hv' hL
  rw [h₁,h₂]
  exact congrArg (· - oscillation D L) (ratio_eq hL hx (carrier_pos D L) hv')

end HeineShephard.Spectral.EigenPath

