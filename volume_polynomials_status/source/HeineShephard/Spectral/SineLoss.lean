module

public import HeineShephard.Spectral.SineTest

/-! The upper test and the interval carrying the first frequency. -/

@[expose] public section
noncomputable section
open Real Set

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H}

theorem sine_bound (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    loss h (test L) ≤ (3/4) * (π/L)^2 * sqNorm (test L) := by
  have hp : 0 < L+2 := by linarith [hL.pos]
  have hd := ((test'_window L).parseval hp (by linarith)).mul_left (3/4)
  rw [norm_test' hL.pos] at hd
  apply (mul_le_mul_iff_right₀ hp).mp
  have he : (L+2) * (3/4 * (π/L)^2 * sqNorm (test L)) =
      3/4 * ((L+2) * (sqNorm (test L) * (π/L)^2)) := by ring
  rw [he]
  apply hasSum_le _ ((test_window L).parseval_loss h hp le_rfl) hd
  intro j
  rw [hat_test_norm hL.pos,mul_left_comm (3/4)]
  exact mul_le_mul_of_nonneg_left (hh.upper s b _) (sq_nonneg _)

theorem sine_gap (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    loss h (test L) ≤ 8 * gap L * sqNorm (test L) := by
  apply (sine_bound s b hL hh).trans
  apply mul_le_mul_of_nonneg_right _ (sqNorm_nonneg _)
  have hp := hL.pos
  unfold gap
  field_simp
  nlinarith [pi_pos,pi_lt_d2]

theorem exists_frequency (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    {μ : ℝ} (lo : 2 - 8 * gap L ≤ μ) (hi : μ ≤ 2 - gap L) :
    ∃ θ : ℝ, μ = symbol h θ ∧ 0 < θ ∧ θ * L ≤ 3 * π / 2 := by
  have hp := hL.pos
  have hθ : 0 < 3 * π / 2 / L := by positivity
  have hl : |3 * π / 2 / L| ≤ 1/4 := by
    rw [abs_of_pos hθ,div_le_div_iff₀ hp (by norm_num)]
    unfold long at hL
    linarith [pi_lt_four]
  have hu : 8 * gap L ≤ (3/5) * (3 * π / 2 / L)^2 := by
    unfold gap
    field_simp
    nlinarith [pi_gt_three]
  have he := hu.trans (hh.near s b hl)
  unfold deficit at he
  have hc : Continuous (symbol h) :=
    Complex.continuous_re.comp ((s.entire h).continuous.comp Complex.continuous_ofReal)
  have hm : μ < symbol h 0 := by rw [s.mean];linarith [hL.gap_pos]
  obtain ⟨θ,hθ',hθe⟩ := intermediate_value_Icc' hθ.le hc.continuousOn
    (show μ ∈ Icc (symbol h (3 * π / 2 / L)) (symbol h 0) from ⟨by linarith,hm.le⟩)
  refine ⟨θ,hθe.symm,lt_of_le_of_ne hθ'.1 ?_,(le_div_iff₀ hp).mp hθ'.2⟩
  intro h0
  rw [← h0] at hθe
  exact hm.ne hθe.symm

end HeineShephard.Spectral
