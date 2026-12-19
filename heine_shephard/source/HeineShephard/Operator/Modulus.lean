module

public import HeineShephard.Operator.Sequences

/-!
# Taking absolute values in the fixed-mean problem

The short function must be rescaled after taking absolute values.
This preserves the fixed mean, decreases the distance to the constant
profile and does not lower the objective.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

theorem absolute_profile (h : H) :
    ∃ k : H, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      profile k =ᵐ[volume] c • (fun x => |profile h x|) ∧
      (1 + ‖k‖^2) = c^2 * (1 + ‖h‖^2) ∧ ‖k‖ ≤ ‖h‖ := by
  let g := fun x => |profile h x|
  have hg : Window (-1) 1 g := (profile_window h).abs
  have hmean : Real.sqrt 2 ≤ ∫ x, g x := by
    rw [← profile_mean h]
    exact integral_mono (profile_window h).integrable hg.integrable fun _ => le_abs_self _
  have hpos : 0 < ∫ x, g x := lt_of_lt_of_le (by positivity) hmean
  let c := Real.sqrt 2 / (∫ x, g x)
  have h₀ : 0 < c := by dsimp [c]; positivity
  have h₁ : c ≤ 1 := (div_le_one hpos).mpr hmean
  have he : ∀ᵐ x, c * g (-x) = c * g x := by
    filter_upwards [profile_even h] with x hx
    simp only [g,hx]
  have hm : (∫ x, c * g x) = Real.sqrt 2 := by rw [integral_const_mul,div_mul_cancel₀ _ hpos.ne']
  obtain ⟨k,hk⟩ := short_of_mean (hg.scale c) he hm
  change profile k =ᵐ[volume] c • g at hk
  have hs : 1 + ‖k‖^2 = c^2 * (1 + ‖h‖^2) := by
    have hn : sqNorm g = sqNorm (profile h) := by simp [g,sqNorm]
    have hh := ae_sqNorm hk
    rwa [sqNorm_scale,hn,profile_sq,profile_sq] at hh
  refine ⟨k,c,h₀,h₁,hk,hs,?_⟩
  have hi := mul_le_of_le_one_left (by positivity : 0 ≤ 1 + ‖h‖^2)
    (by simpa using pow_le_pow_left₀ h₀.le h₁ 2 : c^2 ≤ 1)
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

theorem modulus_peak {L : ℝ} (hL : 0 < L) {h k : H} {c : ℝ}
    (he : profile k =ᵐ[volume] c • (fun x => |profile h x|)) :
    c^2 * peak L h ≤ peak L k := by
  have ht := eigenvalues_subset L h (centered_top_all hL h).1
  obtain ⟨f,hf,hp,hr⟩ := ht
  let F := fun x => |f x|

  have hn : sqNorm F = sqNorm f := by simp [F,sqNorm]
  have h₁ := (centered_peak hL k).1 (show sqNorm (conv F (profile k)) / sqNorm F ∈
      rayleighValues (L/2) (profile k) from ⟨F,hf.abs,hn.symm ▸ hp,rfl⟩)
  refine le_trans ?_ h₁
  rw [hn,hr,conv_congr (EventuallyEq.refl _ _) he,conv_scale_right,sqNorm_scale,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply integral_mono (hf.convolve (profile_window h)).mem.integrable_sq
    (hf.abs.convolve (profile_window h).abs).mem.integrable_sq
  intro x
  simpa only [sq_abs,F] using pow_le_pow_left₀ (abs_nonneg _) (conv_abs_le f (profile h) x) 2

theorem objective_modulus {L : ℝ} (hL : 0 < L) (h : H) :
    ∃ k : H, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      profile k =ᵐ[volume] c • (fun x => |profile h x|) ∧
      ‖k‖ ≤ ‖h‖ ∧ objective L h ≤ objective L k := by
  obtain ⟨k,c,h₀,h₁,he,hm,hn⟩ := absolute_profile h
  refine ⟨k,c,h₀,h₁,he,hn,?_⟩
  rw [objective,objective,hm,← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
    ((mul_comm _ _).trans_le (modulus_peak hL he))) (by positivity)

end HeineShephard.Spectral
