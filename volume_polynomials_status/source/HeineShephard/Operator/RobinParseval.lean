module

public import HeineShephard.Operator.RobinOperator

/-!
# Finite-period Parseval comparison

Polarization on a period containing the convolved window computes
the Green quadratic form exactly with the truncated kernel. The
period may be arbitrarily large.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

namespace HeineShephard.Spectral.Robin

variable {r s R T : ℝ} {f g : ℝ → ℝ}

theorem hat_sum (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    hat (fun x => f x + g x) t = hat f t + hat g t := by
  unfold hat
  rw [← integral_add (integrable_phase hf t) (integrable_phase hg t)]
  simp only [Complex.ofReal_add,mul_add]

theorem sq_sum (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    sqNorm (fun x => f x + g x) = sqNorm f + 2 * product f g + sqNorm g := by
  have h : (hf.toLp f + hg.toLp g : L2R) =ᵐ[volume] (fun x => f x + g x) :=
    (Lp.coeFn_add _ _).trans (hf.coeFn_toLp.add hg.coeFn_toLp)
  have he : product (hf.toLp f) (hg.toLp g) = product f g :=
    integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  rw [← ae_sqNorm h,sqNorm_L2R,norm_add_sq_real,toLp_sq,toLp_sq,← product_inner,he]

theorem norm_identity (z w : ℂ) :
    (‖z + z*w‖^2 - ‖z‖^2 - ‖z*w‖^2)/2 = ‖z‖^2 * w.re := by
  have he : ‖1+w‖^2 = 1+2*w.re+‖w‖^2 := by
    have h := Complex.sq_norm_sub_sq_re (1+w)
    simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zero_add] at h
    linarith [Complex.sq_norm_sub_sq_re w]
  rw [show z + z*w = z*(1+w) by ring,norm_mul,norm_mul,mul_pow,mul_pow,he]
  ring

theorem green_parseval (x : Space r) (s : ℝ) (hr : 0 < r) (hR : 2*r ≤ R)
    (hT : 2*r+2*R ≤ T) :
    HasSum (fun j => ‖hat x.val (freq T j)‖^2 * (hat (cutoff s R) (freq T j)).re)
      (T * ⟪operator r s x,x⟫) := by
  have hk := cutoff_window s R
  have hv := x.window.convolve hk
  have hf := x.window.mono (show -r + -R ≤ -r by linarith) (show r ≤ r+R by linarith)
  have ht : 0 < T := by linarith
  have hp : r+R-(-r+ -R) ≤ T := by linarith
  have h := ((((hf.add hv).parseval ht hp).sub (hf.parseval ht hp)).sub
    (hv.parseval ht hp)).div_const 2
  convert h using 1
  · funext j
    simp only [hat_sum hf.integrable hv.integrable,hf.hat_convolution hk]
    exact (norm_identity _ _).symm
  · rw [sq_sum hf.mem hv.mem,product_symm x.val,← green_pairing s x x hR]
    change T * ⟪applyGreen s x,x⟫ = _
    ring

theorem truncated_parseval (x : Space r) (s : ℝ) (hr : 0 < r) (hR : 2*r ≤ R)
    (hT : 2*r+2*R ≤ T) :
    HasSum (fun j => ‖hat x.val (freq T j)‖^2 *
      ((1 - (hat (cutoff s R) (freq T j)).re)/s^2))
      (T * ((‖x‖^2 - ⟪operator r s x,x⟫)/s^2)) := by
  have h := ((x.window.parseval (show 0 < T by linarith) (by linarith)).sub
    (green_parseval x s hr hR hT)).div_const (s^2)
  convert h using 1
  · funext j
    ring
  · rw [Band.norm_sq]
    ring

theorem loss_parseval (x : Space r) (h : H) (hr : 0 < r) (hT : 2*r+2 ≤ T) :
    HasSum (fun j => ‖hat x.val (freq T j)‖^2 * deficit h (freq T j))
      (T * loss h x.val) := by
  have ht : 0 < T := by linarith
  have ha := (x.window.parseval ht (by linarith)).mul_right 2
  have hc := x.window.conv_parseval (profile_window h) ht (by linarith)
  convert ha.sub hc using 1
  · funext j
    rw [deficit,symbol_sq]
    ring
  · unfold loss
    ring

end HeineShephard.Spectral.Robin
