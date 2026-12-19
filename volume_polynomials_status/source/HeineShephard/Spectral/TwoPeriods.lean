module

public import HeineShephard.Spectral.Multiplier

/-! # Two-period spectral bounds

The short and long supports have combined length L+2. On this period
only the constant Fourier coefficient is exceptional, giving the strong
bound on the mean-zero subspace. With period 2L the constant coefficient
can account for at most half of the mass of a function supported on
[0,L], giving the lower bound on the whole space. -/

@[expose] public section
noncomputable section
open Real MeasureTheory

namespace HeineShephard.Spectral

def gap (L : ℝ) := 1 / L ^ 2

def loss (h : H) (f : ℝ → ℝ) := 2 * sqNorm f - sqNorm (conv f (profile h))

def long (L : ℝ) := 200 ≤ L

variable {L T : ℝ} {f : ℝ → ℝ} {h k : H}

theorem long.pos (hL : long L) : 0 < L := lt_of_lt_of_le (by norm_num) hL

theorem long.gap_pos (hL : long L) : 0 < gap L := by
  have := hL.pos
  unfold gap
  positivity

theorem long.gap_small (hL : long L) : gap L ≤ 1/10000 := by
  unfold long at hL
  have h : 10000 ≤ L^2 := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) h

theorem long.cancel (hL : long L) : gap L * L^2 = 1 :=
  one_div_mul_cancel (pow_ne_zero _ hL.pos.ne')

theorem Window.parseval_loss (hf : Window 0 L f) (h : H) (hT : 0 < T) (hs : L+2 ≤ T) :
    HasSum (fun j => ‖hat f (freq T j)‖^2 * deficit h (freq T j)) (T * loss h f) := by
  have ha := (hf.parseval hT (by linarith)).mul_right 2
  have hc := hf.conv_parseval (profile_window h) hT (by linarith)
  convert ha.sub hc using 1
  · funext j
    rw [deficit,symbol_sq]
    ring
  · unfold loss
    ring

theorem freq_lower (hT : 0 < T) {j : ℤ} (hj : j ≠ 0) : 2 * π / T ≤ |freq T j| := by
  have hi : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  rw [freq,abs_div,abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_pos hT,abs_neg,
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hi) hT.le

theorem Window.first_band (hf : Window 0 L f) (s : SymbolLaws) (hT : 0 < T) (hs : L+2 ≤ T) {r : ℝ}
    (he : ∀ j : ℤ, j ≠ 0 → r ≤ deficit h (freq T j)) :
    r * (sqNorm f - (∫ x, f x)^2/T) ≤ loss h f := by
  have hp := hf.parseval hT (by linarith)
  have hz := hasSum_ite_eq (0 : ℤ) ((∫ x : ℝ, f x)^2)
  have hsum := (hp.sub hz).mul_left r
  have hi : r * (T * sqNorm f - (∫ x, f x)^2) ≤ T * loss h f := by
    apply hasSum_le _ hsum (hf.parseval_loss _ hT hs)
    intro j
    by_cases hj : j = 0
    · subst j
      simp [hat_freq_zero,deficit,s.mean]
    · simp only [ite_eq_right hj,sub_zero]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (he j hj) (sq_nonneg _)
  apply (mul_le_mul_iff_right₀ hT).mp
  convert hi using 1
  field_simp

theorem Window.weight_compare (hf : Window 0 L f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) (hk : small k) :
    loss h f ≤ 200 * loss k f := by
  have hp : 0 < L+2 := by linarith [hL.pos]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_left_comm]
  apply hasSum_le _ (hf.parseval_loss h hp le_rfl)
    ((hf.parseval_loss k hp le_rfl).mul_left 200)
  intro j
  rw [mul_left_comm 200]
  exact mul_le_mul_of_nonneg_left (hh.relative hk s b _) (sq_nonneg _)

theorem Window.gap_with_mean (hf : Window 0 L f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) :
    20 * gap L * (sqNorm f - (∫ x, f x)^2/(L+2)) ≤ loss h f := by
  have hp := hL.pos
  unfold long at hL
  apply hf.first_band s (by linarith) le_rfl
  intro j hj
  have h₁ : 2*π/(L+2) ≤ 1/10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [pi_lt_four]
  apply le_trans _ (hh.lower_band s b (by positivity) h₁ (freq_lower (by linarith) hj))
  have h₂ : 59/10/L ≤ 2*π/(L+2) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith [pi_gt_three]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2)
    (by norm_num))
  unfold gap
  field_simp
  norm_num

theorem Window.gap_uniform (hf : Window 0 L f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) :
    gap L * sqNorm f ≤ loss h f := by
  have hp := hL.pos
  have hg := hL.gap_pos
  unfold long at hL
  have hm := hf.mean_bound hp.le
  rw [sub_zero] at hm
  have hu : (∫ x, f x)^2/(2*L) ≤ sqNorm f / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hq : gap L * sqNorm f ≤ 2 * gap L * (sqNorm f - (∫ x, f x)^2/(2*L)) := by
    linarith [mul_le_mul_of_nonneg_left hu hg.le]
  apply hq.trans
  apply hf.first_band s (by positivity) (by linarith)
  intro j hj
  have h₁ : 2*π/(2*L) ≤ 1/10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [pi_lt_four]
  apply le_trans _ (hh.lower_band s b (by positivity) h₁ (freq_lower (by positivity) hj))
  unfold gap
  field_simp
  nlinarith [pi_gt_three]

end HeineShephard.Spectral
