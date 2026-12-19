module

public import HeineShephard.Spectral.Rayleigh

/-! Mean-zero coercivity and the normalized minimizing vector.
We use only the Lax–Milgram equivalence after adding a rank-one
mean term, so this argument does not assume compactness of the operator. -/

@[expose] public section
noncomputable section
open Set InnerProductSpace
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H} {f : Signal L}

theorem J_gap (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (hf : mean L f = 0) :
    12 * gap L * ‖f‖^2 ≤ J L h f f := by
  have h₁ := B_mean s b hL hh f
  rw [hf,zero_pow (by norm_num),zero_div,sub_zero] at h₁
  rw [J_eq,real_inner_self_eq_norm_sq]
  linarith [mul_le_mul_of_nonneg_right (first_bounds s b hL hh).2 (sq_nonneg ‖f‖)]

theorem J_relative (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (hf : mean L f = 0) : B L h f f ≤ 2 * J L h f f := by
  have h₁ := J_gap s b hL hh hf
  have hp := mul_nonneg hL.gap_pos.le (sq_nonneg ‖f‖)
  have h₂ := mul_le_mul_of_nonneg_right (first_bounds s b hL hh).2 (sq_nonneg ‖f‖)
  have h₃ := J_eq h f f
  rw [real_inner_self_eq_norm_sq] at h₃
  linarith

theorem mean_gap (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (hf : J L h f f ≤ gap L * ‖f‖^2) : ‖f‖^2 ≤ 2 * (mean L f)^2 / (L+2) := by
  have h₁ := B_mean s b hL hh f
  have h₂ := mul_le_mul_of_nonneg_right (first_bounds s b hL hh).2 (sq_nonneg ‖f‖)
  rw [J_eq,real_inner_self_eq_norm_sq] at hf
  rw [mul_div_assoc]
  apply (mul_le_mul_iff_right₀ hL.gap_pos).mp
  linarith [mul_nonneg hL.gap_pos.le (sq_nonneg ‖f‖)]

theorem mean_gap_unit (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (hf : J L h f f ≤ gap L * ‖f‖^2) : ‖f‖^2 ≤ (mean L f)^2 := by
  apply (mean_gap s b hL hh hf).trans
  rw [div_le_iff₀ (by linarith [hL.pos])]
  linarith [mul_nonneg (sq_nonneg (mean L f)) hL.pos.le]

def formAdd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E →L[ℝ] E →L[ℝ] ℝ) := a + b

def corrected (L : ℝ) (h : H) : Form L :=
  formAdd (J L h) ((mean L).smulRight (mean L))

theorem corrected_eq (h : H) (f g : Signal L) :
    corrected L h f g = J L h f g + mean L f * mean L g := rfl

theorem corrected_coercive (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    IsCoercive (corrected L h) := by
  refine ⟨12 * gap L, mul_pos (by norm_num) hL.gap_pos, fun f => ?_⟩
  have h₁ := B_mean s b hL hh f
  have hp := hL.pos
  have h₂ : 20 * gap L * ((mean L f)^2/(L+2)) ≤ (mean L f)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    rw [mul_comm ((mean L) f ^ 2)]
    exact mul_le_mul_of_nonneg_right (by linarith [hL.gap_small]) (sq_nonneg _)
  rw [corrected_eq,J_eq,real_inner_self_eq_norm_sq]
  linarith [mul_le_mul_of_nonneg_right (first_bounds s b hL hh).2 (sq_nonneg ‖f‖)]

def solveEquiv (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    Signal L ≃L[ℝ] (Signal L →L[ℝ] ℝ) :=
  (corrected_coercive s b hL hh).continuousLinearEquivOfBilin.trans
    (toDual ℝ _).toContinuousLinearEquiv

theorem solveEquiv_apply (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (v w : Signal L) : solveEquiv s b hL hh v w = corrected L h v w :=
  (corrected_coercive s b hL hh).continuousLinearEquivOfBilin_apply v w

theorem constrained_minimizer (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    ∃ f : Signal L, mean L f = 1 ∧ ∀ u : Signal L, mean L u = 0 → J L h f u = 0 := by
  obtain ⟨v,hv⟩ := (solveEquiv s b hL hh).surjective (mean L)
  have he (w : Signal L) : J L h v w + mean L v * mean L w = mean L w := by
    rw [← corrected_eq,← solveEquiv_apply s b hL hh,hv]
  have hn : mean L v ≠ 0 := by
    intro hz
    have hx := he v
    rw [hz,zero_mul,add_zero] at hx
    have hu := J_gap s b hL hh hz
    rw [hx] at hu
    have hv0 : v = 0 := by
      by_contra hv0
      exact hu.not_gt (mul_pos (mul_pos (by norm_num) hL.gap_pos) (by positivity))
    obtain ⟨w,hw⟩ := mean_one_exists hL
    have hy := he w
    simp [hv0,hw] at hy
  refine ⟨(mean L v)⁻¹ • v, by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn],?_⟩
  intro u hu
  have h₁ := he u
  rw [hu,mul_zero,add_zero] at h₁
  rw [map_smul,smul_apply,smul_eq_mul,h₁,mul_zero]

end HeineShephard.Spectral
