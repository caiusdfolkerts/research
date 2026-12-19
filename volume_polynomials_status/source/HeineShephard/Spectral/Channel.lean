module

public import HeineShephard.Spectral.Band

/-! Bounded bilinearity of convolution between the two Hilbert spaces. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ}

def response (g : Short) (f : Signal L) : L2R :=
  (f.window.convolve g.window).mem.toLp _

theorem response_ae (g : Short) (f : Signal L) :
    response g f =ᵐ[volume] conv f.val g.val := (f.window.convolve g.window).mem.coeFn_toLp

theorem response_bound (g : Short) (f : Signal L) : ‖response g f‖ ≤ 2 * ‖g‖ * ‖f‖ := by
  have he : ‖response g f‖^2 = sqNorm (conv f.val g.val) :=
    toLp_sq (f.window.convolve g.window).mem
  have hh := f.window.young_length g.window (by norm_num)
  rw [Band.norm_sq,Band.norm_sq,← he] at hh
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [show 0 ≤ ‖f‖^2 * ‖g‖^2 by positivity]

theorem conv_add_left {f g v : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hv : MemLp v 2 volume) :
    conv (f+g) v = conv f v + conv g v := by
  funext x
  simp only [conv,Pi.add_apply,add_mul]
  exact integral_add (conv_integrable hf hv x) (conv_integrable hg hv x)

theorem conv_add_right {f g v : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hv : MemLp v 2 volume) :
    conv v (f+g) = conv v f + conv v g := by
  rw [conv_comm,conv_add_left hf hg hv,conv_comm v f,conv_comm v g]

theorem conv_scale_left (f g : ℝ → ℝ) (c : ℝ) : conv (c • f) g = c • conv f g := by
  funext x
  simp only [conv,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem conv_scale_right (f g : ℝ → ℝ) (c : ℝ) : conv f (c • g) = c • conv f g := by
  rw [conv_comm,conv_scale_left,conv_comm]

theorem response_add_left (g k : Short) (f : Signal L) :
    response (g+k) f = response g f + response k f := by
  apply Lp.ext
  have he : conv f.val (g+k).val = conv f.val g.val + conv f.val k.val :=
    (conv_congr (EventuallyEq.refl _ _) (Lp.coeFn_add g.val k.val)).trans
      (conv_add_right g.window.mem k.window.mem f.window.mem)
  apply (response_ae _ _).trans
  rw [he]
  exact ((response_ae g f).add (response_ae k f)).symm.trans (Lp.coeFn_add _ _).symm

theorem response_add_right (g : Short) (f k : Signal L) :
    response g (f+k) = response g f + response g k := by
  apply Lp.ext
  have he : conv (f+k).val g.val = conv f.val g.val + conv k.val g.val :=
    (conv_congr (Lp.coeFn_add f.val k.val) (EventuallyEq.refl _ _)).trans
      (conv_add_left f.window.mem k.window.mem g.window.mem)
  apply (response_ae _ _).trans
  rw [he]
  exact ((response_ae g f).add (response_ae g k)).symm.trans (Lp.coeFn_add _ _).symm

theorem response_smul_left (c : ℝ) (g : Short) (f : Signal L) :
    response (c • g) f = c • response g f := by
  apply Lp.ext
  have he : conv f.val (c • g).val = c • conv f.val g.val :=
    (conv_congr (EventuallyEq.refl _ _) (Lp.coeFn_smul c g.val)).trans
      (conv_scale_right _ _ _)
  apply (response_ae _ _).trans
  rw [he]
  exact ((response_ae g f).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm

theorem response_smul_right (c : ℝ) (g : Short) (f : Signal L) :
    response g (c • f) = c • response g f := by
  apply Lp.ext
  have he : conv (c • f).val g.val = c • conv f.val g.val :=
    (conv_congr (Lp.coeFn_smul c f.val) (EventuallyEq.refl _ _)).trans
      (conv_scale_left _ _ _)
  apply (response_ae _ _).trans
  rw [he]
  exact ((response_ae g f).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm

def channel (L : ℝ) : Short →L[ℝ] Signal L →L[ℝ] L2R :=
  (LinearMap.mk₂ ℝ response response_add_left response_smul_left
    response_add_right response_smul_right).mkContinuous₂ 2 response_bound

theorem channel_ae (g : Short) (f : Signal L) :
    channel L g f =ᵐ[volume] conv f.val g.val := response_ae _ _

def synthesis (L : ℝ) (h : H) := channel L (short h)

theorem synthesis_ae (h : H) (f : Signal L) :
    synthesis L h f =ᵐ[volume] conv f.val (profile h) :=
  (channel_ae _ _).trans (conv_congr (EventuallyEq.refl _ _) (short_eq h)).eventuallyEq

theorem synthesis_norm_sq (h : H) (f : Signal L) :
    ‖synthesis L h f‖^2 = sqNorm (conv f.val (profile h)) := by
  rw [← sqNorm_L2R,ae_sqNorm (synthesis_ae h f)]

end HeineShephard.Spectral
