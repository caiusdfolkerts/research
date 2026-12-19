module

public import HeineShephard.Scaling.Intervals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The two-interval test in the proof of Proposition 5.3

The autocorrelation of an interval indicator is the function giving the
length of its overlap with a translate. The product of the two overlap
lengths is a quadratic on the common positive half of their supports.
Its integral gives the sharp value of this particular test pair.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Scaling

open MeasureTheory Set Filter Spectral

def intervalProfile (a : ℝ) := (Icc (-a) a).indicator (fun _ => (1 : ℝ))

variable {a b : ℝ}

theorem interval_window (a : ℝ) : Window (-a) a (intervalProfile a) :=
  ⟨memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet _
     (.inr measure_Icc_lt_top.ne),
    Eventually.of_forall (fun _ h => indicator_of_notMem h _)⟩

theorem interval_size (ha : 0 ≤ a) : sqNorm (intervalProfile a) = 2*a := by
  have h (t : ℝ) : (intervalProfile a t)^2 = intervalProfile a t := by
    by_cases ht : t ∈ Icc (-a) a <;> simp [intervalProfile, ht]
  simp only [sqNorm, h]
  simp only [intervalProfile, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (neg_le_self ha), smul_eq_mul]
  ring

theorem interval_overlap (a x : ℝ) : corr (intervalProfile a) x = max 0 (2*a - |x|) := by
  have h (t : ℝ) : intervalProfile a t * mirror (intervalProfile a) (x-t) =
      (Icc (max (-a) (x-a)) (min a (x+a))).indicator (fun _ => (1 : ℝ)) t := by
    have hc : t ∈ Icc (max (-a) (x-a)) (min a (x+a)) ↔
        t ∈ Icc (-a) a ∧ -(x-t) ∈ Icc (-a) a := by
      simp only [mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    by_cases ht : t ∈ Icc (-a) a <;> by_cases hx : -(x-t) ∈ Icc (-a) a <;>
      simp [intervalProfile, mirror, indicator, ht, hc]
  simp only [corr, conv, h]
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul, mul_one]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, min_eq_left (by linarith : a ≤ x+a),
      max_eq_right (by linarith : -a ≤ x-a)]
    simp only [max_def]; split_ifs <;> linarith
  · rw [abs_of_nonpos hx, min_eq_right (by linarith : x+a ≤ a),
      max_eq_left (by linarith : x-a ≤ -a)]
    simp only [max_def]; split_ifs <;> linarith

private theorem overlap_integral (hb : 0 < b) (hba : b ≤ a) :
    (∫ x : ℝ, max 0 (2*a - |x|) * max 0 (2*b - |x|)) = 8*a*b^2 - 8*b^3/3 := by
  let q (x : ℝ) := max 0 (2*a - |x|) * max 0 (2*b - |x|)
  let p (x : ℝ) := (2*a-x)*(2*b-x)
  let F (x : ℝ) := x^3 / 3 - (a+b)*x^2 + 4*a*b*x
  have hp : (∫ x in (0:ℝ)..2*b, p x) = F (2*b) - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have hd := (((hasDerivAt_pow 3 x).div_const 3).sub
        ((hasDerivAt_pow 2 x).const_mul (a+b))).add ((hasDerivAt_id' x).const_mul (4*a*b))
      convert hd using 1
      simp only [p, Nat.cast_ofNat]
      norm_num
      ring
    · exact (show Continuous p by unfold p; fun_prop).intervalIntegrable _ _
  have hc : Continuous q := by unfold q; fun_prop
  have hn : ∀ x : ℝ, x ∉ Icc (-(2*b)) (2*b) → q x = 0 := by
    intro x hx
    have h : 2*b < |x| := lt_of_not_ge (fun e => hx (abs_le.mp e))
    simp [q, max_eq_left (sub_nonpos.mpr h.le)]
  have hsym := intervalIntegral.integral_comp_neg q (a := 0) (b := 2*b)
  have he (x : ℝ) : q (-x) = q x := by simp [q]
  simp only [neg_zero, he] at hsym
  have hm : (∫ x in (0:ℝ)..2*b, q x) = ∫ x in (0:ℝ)..2*b, p x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by positivity : 0 ≤ 2*b)] at hx
    unfold q p
    rw [abs_of_nonneg hx.1, max_eq_right (by linarith [hx.2] : 0 ≤ 2*a - x),
      max_eq_right (sub_nonneg.mpr hx.2)]
  change (∫ x, q x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(2*b) ≤ 2*b),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
      (hc.intervalIntegrable 0 _), ← hsym, hm, hp]
  unfold F
  ring

theorem interval_test_value (hb : 0 < b) (hba : b ≤ a) :
    sqNorm (conv (unit (intervalProfile a)) (unit (intervalProfile b))) =
      2*b - 2*b^2/(3*a) := by
  have ha := hb.trans_le hba
  have h (t : ℝ) (ht : 0 < t) :
      unit (intervalProfile t) = (Real.sqrt (2*t))⁻¹ • intervalProfile t := by
    funext x
    rw [unit, interval_size ht.le, Pi.smul_apply, smul_eq_mul, abs_of_nonneg]
    exact indicator_nonneg (fun _ _ => zero_le_one) x
  rw [h a ha, h b hb, conv_scale_left, conv_scale_right, sqNorm_scale, sqNorm_scale,
    inv_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*a),
    Real.sq_sqrt (by positivity : 0 ≤ 2*b), (interval_window a).autocorrelation (interval_window b)]
  simp only [product, interval_overlap, overlap_integral hb hba]
  field_simp
  ring

theorem indicator_lower (hb : 0 < b) (hba : b ≤ a) :
    2*a*b/(a+b) ≤ 2*b - 2*b^2/(3*a) ∧ 2*b - 2*b^2/(3*a) ≤ Λ a b := by
  have ha := hb.trans_le hba
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hba (sq_nonneg b)]
  · rw [← interval_test_value hb hba]
    exact unit_le hb (unit_window (interval_window a) (by rw [interval_size ha.le]; positivity))
      (unit_window (interval_window b) (by rw [interval_size hb.le]; positivity))

end HeineShephard.Scaling
