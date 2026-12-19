module

public import HeineShephard.Operator.UniformHessian

/-!
# The odd subspace and the constant short profile

The odd subspace has zero mean on the centered interval. The sine
on the translated interval becomes the Dirichlet cosine after recentering.
For the constant short profile the quadratic coefficient in the multiplier
bound improves from 3/4 to 2/3.
-/

@[expose] public section
noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H}

theorem small.odd_bound (hh : small h) (hL : long L) {f : ℝ → ℝ}
    (hf : Window (-(L/2)) (L/2) f) (ho : ∀ᵐ x : ℝ, f (-x) = -f x) :
    bandEdge L * sqNorm f ≤ 2 * sqNorm f - sqNorm (conv f (profile h)) := by
  have hm : (∫ x, f x) = 0 := by
    have he := integral_congr_ae ho
    rw [integral_neg_eq_self,integral_neg] at he
    linarith
  have hz : mean L hf.uncenter.wrap = 0 := by
    rw [mean,average_wrap]
    exact (integral_add_right_eq_self f (-(L/2))).trans hm
  have hu := hh.mean_zero_band hL hz
  rw [B_diag,loss,conv_congr hf.uncenter.coe_wrap (EventuallyEq.refl _ _),
    ae_sqNorm hf.uncenter.coe_wrap,hf.uncenter.sq_wrap,
    conv_translate,sqNorm_translate,sqNorm_translate] at hu
  exact hu

theorem constant_sine_test (hL : 0 < L) :
    loss 0 (test L) ≤ (2/3) * (π/L)^2 * sqNorm (test L) := by
  have hp : 0 < L+2 := by positivity
  have hd := ((test'_window L).parseval hp (by linarith)).mul_left (2/3)
  rw [norm_test' hL] at hd
  apply (mul_le_mul_iff_right₀ hp).mp
  have he : (L+2) * (2/3 * (π/L)^2 * sqNorm (test L)) =
      2/3 * ((L+2) * (sqNorm (test L) * (π/L)^2)) := by ring
  rw [he]
  apply hasSum_le _ ((test_window L).parseval_loss 0 hp le_rfl) hd
  intro j
  rw [hat_test_norm hL,mul_left_comm (2/3)]
  exact mul_le_mul_of_nonneg_left (base_upper symbol_laws base_transform _) (sq_nonneg _)

theorem constant_sine_lower (hL : 0 < L) : 2 - 2/3 * (π/L)^2 ≤ lam (L/2) := by
  have hf := (test_window L).center
  have hg := profile_window 0
  have hp : 0 < sqNorm (test L) := by rw [norm_test hL]; positivity
  have hu := (conv_unit_bound hf hg).trans (unit_lam_le
    (unit_window hf (by rwa [sqNorm_translate])) (unit_window hg (by rw [profile_sq]; positivity)))
  rw [conv_translate,sqNorm_translate,sqNorm_translate,profile_sq,norm_zero,zero_pow (by decide),
    add_zero,mul_one] at hu
  apply le_trans _ hu
  rw [le_div_iff₀ hp]
  have hm := constant_sine_test hL
  unfold loss at hm
  linarith

theorem constant_profile_bound {r : ℝ} (hr : 0 < r) :
    2 - π^2 / (6 * r^2) ≤ lam r := by
  have hu := constant_sine_lower (show 0 < 2*r by positivity)
  rw [show 2*r/2 = r by ring] at hu
  convert hu using 2
  field_simp
  ring

theorem objective_le_all (hL : 0 < L) (h : H) : objective L h ≤ lam (L/2) := by
  obtain ⟨u,hu,hp,he⟩ := eigenvalues_subset_general _ (profile_window h) (profile_even h)
    (centered_top_all hL h).1
  have hg := profile_window h
  have hh : 0 < sqNorm (profile h) := by rw [profile_sq]; positivity
  have hm := (conv_unit_bound hu hg).trans (unit_lam_le (unit_window hu hp) (unit_window hg hh))
  rw [profile_sq] at hm
  rw [objective,he,div_div]
  exact hm

end HeineShephard.Spectral
