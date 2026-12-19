module

public import HeineShephard.Spectral.Polarization

/-! Quantitative tangent estimates on the top of the spectrum.
The proof uses only the stationary equation and a gap on vectors
of integral zero. -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {h k : H} {f g : Signal L}

theorem Principal.peak_support (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hk : small k) : peak L h + slope h (k-h) f ≤ peak L k := by
  have hu := peak_upper s b hL hk f
  have hv := variation_eq h (k-h) f
  rw [add_sub_cancel,hf.diag,← hf.slope_mul] at hv
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf.nonzero))).mp
  linarith only [hu,hv,sq_nonneg ‖changeMap L (k-h) f‖]

theorem Principal.peak_remainder_eq (hg : Principal k g) (h : H) (r : ℝ) :
    (peak L k - peak L h - r) * ‖g‖^2 =
      tangentForm h (k-h) r g - J L h g g + ‖changeMap L (k-h) g‖^2 := by
  have hv := variation_eq h (k-h) g
  rw [add_sub_cancel,hg.diag] at hv
  rw [tangentForm,J_peak,real_inner_self_eq_norm_sq]
  linarith only [hv]

theorem Principal.peak_remainder (hf : Principal h f) (hg : Principal k g)
    (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : tiny h) (hk : small k) :
    peak L k - peak L h - slope h (k-h) f ≤ 10^14 * gap L * ‖k-h‖^2 := by
  let d := k-h
  have hp := hf.tangent_price s b hL hh d g
  have hw := hf.fluctuation hg s b hL hh.small
  have hx := (variation_bounds s b hL hh d g).2
  have hy := hg.energy_change s b hL hh.small hk
  have hz : B L h f f ≤ 16 * gap L * ‖g‖^2 := by
    linarith only [hf.energy_norm s b hL hh.small,
      mul_le_mul_of_nonneg_left (hf.norm_ratio hg s b hL hh.small) hL.gap_pos.le]
  have h₁ := mul_le_mul_of_nonneg_left hy (sq_nonneg ‖d‖)
  have h₂ := mul_le_mul_of_nonneg_left hz (sq_nonneg ‖d‖)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg.nonzero))).mp
  rw [hg.peak_remainder_eq]
  have h₃ := mul_nonneg hL.gap_pos.le (mul_nonneg (sq_nonneg ‖d‖) (sq_nonneg ‖g‖))
  unfold d at *
  linarith only [hp,hw,hx,h₁,h₂,h₃]

theorem Principal.peak_tangent (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : tiny h) (hk : small k) :
    |peak L k - peak L h - slope h (k-h) f| ≤ 10^14 * gap L * ‖k-h‖^2 := by
  obtain ⟨g,hg⟩ := principal_exists s b hL hk
  rw [abs_of_nonneg (by linarith only [hf.peak_support s b hL hk] :
    0 ≤ peak L k - peak L h - slope h (k-h) f)]
  exact hf.peak_remainder hg s b hL hh hk

theorem slope_neg (h d : H) (f : Signal L) : slope h (-d) f = -slope h d f := by
  rw [slope,slope,variation_neg,neg_div]

end HeineShephard.Spectral
