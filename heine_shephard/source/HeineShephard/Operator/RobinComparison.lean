module

public import HeineShephard.Operator.RobinMinMax
public import HeineShephard.Operator.RobinParseval

/-!
# Comparison of the windowed quadratic forms

The L¹ tail of the exponential kernel bounds the Fourier truncation
error uniformly in frequency. Letting the cutoff tend to infinity
transfers the pointwise symbol bound to the compressed operators.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

namespace HeineShephard.Spectral.Robin

variable {r s R c : ℝ} {h : H} {j : ℕ}

def tail (s R : ℝ) := ∫ x : ℝ, |green s x - cutoff s R x|

theorem tail_limit (hs : 0 < s) : Tendsto (tail s) atTop (𝓝 0) := by
  have hi := integrable_green hs
  have he : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
  rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |green s x|)
  · exact Eventually.of_forall fun R =>
      (hi.sub (cutoff_window s R).integrable).abs.aestronglyMeasurable
  · refine Eventually.of_forall fun R => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Icc (-R) R <;> simp [cutoff,truncate,hx]
  · exact hi.abs
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |x|] with R hR
    simp [cutoff,truncate,show x ∈ Icc (-R) R from abs_le.mp hR]

theorem real_error (hs : 0 < s) (R t : ℝ) :
    (hat (green s) t).re - (hat (cutoff s R) t).re ≤ tail s R := by
  have he : hat (green s) t - hat (cutoff s R) t =
      hat (fun x => green s x - cutoff s R x) t := by
    unfold hat
    rw [← integral_sub (integrable_phase (integrable_green hs) t)
      (integrable_phase (cutoff_window s R).integrable t)]
    simp only [Complex.ofReal_sub,mul_sub]
  rw [← Complex.sub_re,he]
  exact (Complex.re_le_norm _).trans (hat_mod_bound _ t)

theorem symbol_error (hs : 0 < s) (R t : ℝ) :
    (1-(hat (cutoff s R) t).re)/s^2 ≤ symbolValue s t + tail s R/s^2 := by
  have h := real_error hs R t
  rw [hat_green hs,← Complex.ofReal_inv,Complex.ofReal_re] at h
  have he : symbolValue s t = (1-(1+s^2*t^2)⁻¹)/s^2 := by
    rw [symbolValue]
    field_simp
    ring
  rw [he,← add_div,div_le_div_iff_of_pos_right (by positivity)]
  linarith

theorem finite_compare (hr : 0 < r) (hs : 0 < s) (hc : 0 ≤ c)
    (hl : ∀ t, c * symbolValue s t ≤ deficit h t) (x : Space r)
    (hR : 2*r ≤ R) (hR' : 1 ≤ R) :
    c * ((‖x‖^2 - ⟪operator r s x,x⟫)/s^2) ≤
      loss h x.val + sqNorm x.val * (c * (tail s R/s^2)) := by
  let T := 2*r+2*R
  have hp : 0 < T := by dsimp [T]; linarith
  have hf := x.window.parseval hp (by dsimp [T]; linarith)
  have ha := (truncated_parseval x s hr hR (T := T) le_rfl).mul_left c
  have hb := (loss_parseval x h hr (T := T) (by dsimp [T]; linarith)).add
    (hf.mul_right (c * (tail s R/s^2)))
  have hi : c * (T * ((‖x‖^2 - ⟪operator r s x,x⟫)/s^2)) ≤
      T * loss h x.val + T * sqNorm x.val * (c * (tail s R/s^2)) := by
    apply hasSum_le _ ha hb
    intro i
    have he := (mul_le_mul_of_nonneg_left (symbol_error hs R (freq T i)) hc)
    rw [mul_add] at he
    have ht := he.trans (add_le_add_left (hl _) _)
    have h₁ := mul_le_mul_of_nonneg_left ht (sq_nonneg ‖hat x.val (freq T i)‖)
    linarith only [h₁]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hi]

theorem comparison (hr : 0 < r) (hs : 0 < s) (hc : 0 ≤ c)
    (hl : ∀ t, c * symbolValue s t ≤ deficit h t) (x : Space r) :
    c * ((‖x‖^2 - ⟪operator r s x,x⟫)/s^2) ≤ loss h x.val := by
  have ht := (((tail_limit hs).div_const (s^2)).const_mul c).const_mul (sqNorm x.val)
  have hv := ht.const_add (loss h x.val)
  rw [zero_div,mul_zero,mul_zero,add_zero] at hv
  apply ge_of_tendsto hv
  filter_upwards [eventually_ge_atTop (2*r),eventually_ge_atTop 1] with R hR hR'
  exact finite_compare hr hs hc hl x hR hR'

theorem small_compare (hr : 0 < r) (hh : small h) (x : Space r) :
    3/5 * ((‖x‖^2 - ⟪operator r 8 x,x⟫)/8^2) ≤ loss h x.val := by
  apply comparison hr (by norm_num) (by norm_num)
  intro t
  rw [symbolValue,← mul_div_assoc]
  exact (hh.multiplier t).1

theorem small_minmax (hr : 0 < r) (hh : small h) (hj : 0 < j) (x : Space r)
    (hx : Admissible 8 j x) : 3/5 * level r 8 j * ‖x‖^2 ≤ loss h x.val := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (minmax hr (by norm_num) hj hx)
    (by norm_num : (0:ℝ) ≤ 3/5)).trans (small_compare hr hh x)

end HeineShephard.Spectral.Robin
