module

public import HeineShephard.Operator.Second

/-!
# The lower asymptotic constant of the first level

A translate of the long signal, subtracted from the original, kills
the zero frequency. A gap of three between copies keeps their convolved
supports disjoint. Parseval on the doubled interval gives the required
constant without an auxiliary Robin boundary problem.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace HeineShephard.Spectral

namespace DoubleWindow

variable {a b T L : ℝ} {f : ℝ → ℝ} {h : H}

def copyDiff (T : ℝ) (f : ℝ → ℝ) := f - translate (-T) f

theorem window (hf : Window a b f) (hT : 0 < T) :
    Window a (b + T) (copyDiff T f) := by
  have ht := hf.translate_by (-T)
  refine ⟨hf.mem.sub ht.mem,?_⟩
  filter_upwards [ht.supp,hf.supp] with x htx hfx hx
  have hu : x ∉ Icc a b := by
    simp only [mem_Icc] at hx ⊢
    grind
  have hv : x ∉ Icc (a - -T) (b - -T) := by
    simp only [mem_Icc] at hx ⊢
    grind
  simp only [copyDiff,Pi.sub_apply,hfx hu,htx hv,sub_self]

theorem mean_zero (hf : Window a b f) (T : ℝ) : ∫ x : ℝ, copyDiff T f x = 0 := by
  simp only [copyDiff,Pi.sub_apply]
  rw [integral_sub hf.integrable (hf.translate_by (-T)).integrable]
  exact sub_eq_zero.mpr (integral_add_right_eq_self f (-T)).symm

theorem norm_sq (hf : Window a b f) (hT : b < a + T) :
    sqNorm (copyDiff T f) = 2 * sqNorm f := by
  have ht := hf.translate_by (-T)
  have he : sqNorm (copyDiff T f) = sqNorm f + sqNorm (translate (-T) f) := by
    unfold sqNorm
    rw [← integral_add hf.mem.integrable_sq ht.mem.integrable_sq]
    apply integral_congr_ae
    filter_upwards [hf.supp,ht.supp] with x hfx htx
    by_cases hx : x ∈ Icc a b
    · have hu : x ∉ Icc (a - -T) (b - -T) := fun hm => by linarith [hx.2,hm.1]
      simp [copyDiff,htx hu]
    simp [copyDiff,hfx hx]
  rw [he,sqNorm_translate,two_mul]

theorem conv_eq (hf : Window a b f) (T : ℝ) (h : H) :
    conv (copyDiff T f) (profile h) = copyDiff T (conv f (profile h)) := by
  rw [copyDiff,copyDiff,← conv_translate]
  funext x
  simp only [Pi.sub_apply,conv,sub_mul]
  exact integral_sub (conv_integrable hf.mem (profile_window h).mem x)
    (conv_integrable (hf.translate_by (-T)).mem (profile_window h).mem x)

theorem loss_eq (hf : Window 0 L f) (h : H) :
    loss h (copyDiff (L+3) f) = 2 * loss h f := by
  rw [loss,loss,norm_sq hf (by linarith),conv_eq hf,norm_sq (hf.convolve (profile_window h))
    (by linarith)]
  ring

theorem lower (hf : Window 0 L f) (hL : long L) (hh : small h) :
    3/5 * (2*π/(2*L+5))^2 * sqNorm f ≤ loss h f := by
  have hp := hL.pos
  have hT : 0 < 2*L+5 := by positivity
  have hs : 2*π/(2*L+5) ≤ 1/10 := by
    rw [div_le_div_iff₀ hT (by norm_num)]
    linarith [pi_lt_four,show 200 ≤ L from hL]
  have hw := window hf (show 0 < L+3 by linarith)
  have hq := hw.first_band (h := h) symbol_laws hT (by linarith)
    (fun _ hj => hh.lower_band symbol_laws base_transform (by positivity) hs (freq_lower hT hj))
  rw [mean_zero hf,norm_sq hf (by linarith),loss_eq hf,zero_pow (by decide),zero_div,
    sub_zero] at hq
  linarith

end DoubleWindow

variable {L : ℝ} {h : H}

/-- Matching the paper's lower estimate up to the additive length five in the
double window. The squared ratio (2L/(2L+5))² tends to one. -/
theorem small.sharp_first (hh : small h) (hL : long L) :
    3/5 * (2*π/(2*L+5))^2 ≤ firstLoss L h ∧ firstLoss L h ≤ 3/4 * (π/L)^2 := by
  obtain ⟨f,hf⟩ := principal_exists symbol_laws base_transform hL hh
  have hq := DoubleWindow.lower f.window hL hh
  rw [← B_diag,hf.loss,Band.norm_sq] at hq
  exact ⟨le_of_mul_le_mul_right hq (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf.nonzero)),
    (hh.first_level hL).2⟩

theorem first_level_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ h : H, small h →
      (3/5 - ε) * (π/L)^2 ≤ firstLoss L h ∧ firstLoss L h ≤ 3/4 * (π/L)^2 := by
  have ht : Tendsto (fun L : ℝ => 2 + 5/L) atTop (𝓝 (2+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hu := (tendsto_const_nhds (x := (3:ℝ)/5*2^2)).div (ht.pow 2) (by norm_num)
  rw [show (3:ℝ)/5*2^2/(2+0)^2 = 3/5 by norm_num] at hu
  filter_upwards [eventually_long,hu.eventually (lt_mem_nhds (sub_lt_self _ hε))] with L hL hq
  intro h hh
  have hp := hL.pos
  refine ⟨?_,(hh.first_level hL).2⟩
  refine le_trans (mul_le_mul_of_nonneg_right hq.le (sq_nonneg _)) ?_
  simp only [Pi.div_apply]
  convert (hh.sharp_first hL).1 using 1
  field_simp

end HeineShephard.Spectral
