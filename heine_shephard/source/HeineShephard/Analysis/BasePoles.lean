module

public import HeineShephard.Analysis.Symbol
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.LinearCombination

/-! # Zeros of the base multiplier

We differentiate the cleared identity, so no division at the origin and
no branch of a complex square root enters the proof.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open Complex Poles MeasureTheory
open scoped ComplexConjugate

theorem hat_neg_conj (f : ℝ → ℝ) (w : ℂ) : hat f (-conj w) = conj (hat f w) := by
  rw [hat, hat, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, conj_I, conj_ofReal,
    conj_ofReal, neg_mul, mul_neg]

theorem denom_mirror (p : Parameter) (w : ℂ) : denom p (-conj w) = conj (denom p w) := by
  rw [denom, hat_neg_conj, denom, map_sub, map_one, map_div₀, conj_ofReal]

theorem denom_base (s : SymbolLaws) (b : BaseTransform) (w : ℂ) :
    w^2 * denom 0 w = w^2 - Complex.sin w ^ 2 := by
  by_cases hw : w = 0
  · simp [hw]
  change w ^ 2 * (1 - hat (kernel 0) w / (symbol 0 0 : ℂ)) = _
  rw [s.mean, b w hw, Complex.ofReal_ofNat]
  field_simp

theorem denom_base_iff (s : SymbolLaws) (b : BaseTransform) {w : ℂ} (hw : w ≠ 0) :
    denom 0 w = 0 ↔ IsRoot w := by
  rw [← mul_eq_zero_iff_left (pow_ne_zero 2 hw), denom_base s b, sub_eq_zero, eq_comm,
    sq_eq_sq_iff_eq_or_eq_neg]
  rfl

theorem denom_real_base_ne (s : SymbolLaws) (b : BaseTransform) {w : ℂ}
    (hw : w ≠ 0) (hi : w.im = 0) : denom 0 w ≠ 0 := by
  intro he
  have hn : w.re ≠ 0 := fun h => hw (Complex.ext h hi)
  have hh := Real.abs_sin_lt_abs hn
  have hm := re_sin w
  rw [hi, Real.cosh_zero, mul_one] at hm
  rcases (denom_base_iff s b hw).mp he with h|h <;> rw [h] at hm
  · exact hh.ne (congrArg abs hm.symm)
  · rw [Complex.neg_re] at hm
    exact hh.ne (by rw [← hm, abs_neg])


theorem denom_simple (s : SymbolLaws) (b : BaseTransform) {w : ℂ} (hw : w ≠ 0)
    (he : denom 0 w = 0) : deriv (denom 0) w ≠ 0 := by
  intro hd
  have hg : HasDerivAt (denom 0) 0 w := by
    rw [← hd]
    exact (denom_entire s 0 w).hasDerivAt
  have hl := ((hasDerivAt_id' w).fun_pow 2).fun_mul hg
  have hr := ((hasDerivAt_id' w).fun_pow 2).sub ((Complex.hasDerivAt_sin w).fun_pow 2)
  have hf : (fun z : ℂ => z ^ 2 * denom 0 z) =
      ((fun z : ℂ => z ^ 2) - fun z => Complex.sin z ^ 2) := funext (denom_base s b)
  rw [hf] at hl
  have e := hl.unique hr
  norm_num [he] at e
  have hh := (denom_base_iff s b hw).mp he
  have hc : Complex.cos w = 1 ∨ Complex.cos w = -1 := by
    rcases hh with h|h <;> rw [h] at e
    · exact Or.inl (mul_left_cancel₀ hw (by linear_combination e / 2))
    · exact Or.inr (mul_left_cancel₀ hw (by linear_combination -e / 2))
  have hzero := Complex.sin_eq_zero_iff_cos_eq.mpr hc
  rcases hh with h|h <;> simp [h, hw] at hzero

theorem IsFactor.ne {p : Parameter} {C : ℂ → ℂ} (hc : IsFactor p C)
    {w : ℂ} (hw : 0 ≤ w.im) : C w ≠ 0 := by
  intro he
  have h := hc.bound w hw
  norm_num [he] at h

theorem IsFactor.lower {p : Parameter} {C : ℂ → ℂ} (hc : IsFactor p C)
    {w : ℂ} (hw : 0 ≤ w.im) : 1 / 2 ≤ ‖C w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (C w)
  rw [norm_sub_rev, norm_one] at h
  linarith [hc.bound w hw]

theorem IsFactor.upper {p : Parameter} {C : ℂ → ℂ} (hc : IsFactor p C)
    {w : ℂ} (hw : 0 ≤ w.im) : ‖C w‖ ≤ 3 / 2 := by
  have h := norm_sub_norm_le (C w) (1 : ℂ)
  rw [norm_one] at h
  linarith [hc.bound w hw]

end HeineShephard.Spectral

