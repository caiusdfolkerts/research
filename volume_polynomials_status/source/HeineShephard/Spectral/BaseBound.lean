module

public import HeineShephard.Analysis.Symbol
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Comparison of the uniform-profile symbol with its quadratic part.
Two halvings of the angle already give the constant needed for the gap. -/

@[expose] public section
noncomputable section
open Real

namespace HeineShephard.Spectral

variable {t : ℝ}

theorem base_upper (s : SymbolLaws) (b : BaseTransform) (t : ℝ) :
    2 - symbol 0 t ≤ (2/3) * t^2 := by
  by_cases ht : t = 0
  · simp [ht,s.mean]
  have h₁ : |t| - |sin t| ≤ |t|^3 / 6 := (abs_sub_abs_le_abs_sub _ _).trans (abs_sub_sin_le t)
  have h₂ : |t| + |sin t| ≤ 2*|t| := by linarith [abs_sin_le_abs (x := t)]
  have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero ht)).mp
  rw [mul_sub,congrFun (symbol_zero_mul b) t]
  have he : |t|^4 = t^4 := by rw [show 4 = 2 * 2 by rfl,pow_mul,sq_abs,pow_mul]
  linarith [sq_abs t,sq_abs (sin t)]

theorem two_halves (b : BaseTransform) (ht : t ≠ 0) :
    symbol 0 t ≤ 2 * (cos (t/2))^2 * (cos (t/4))^2 := by
  apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero ht)).mp
  rw [congrFun (symbol_zero_mul b) t]
  have he : sin t = 4 * sin (t/4) * cos (t/4) * cos (t/2) := by
    calc
      _ = 2 * sin (t/2) * cos (t/2) := by rw [← sin_two_mul]; ring_nf
      _ = _ := by
        rw [show sin (t/2) = 2*sin (t/4)*cos (t/4) by rw [← sin_two_mul]; ring_nf]
        ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_right (sin_sq_le_sq (x := t/4))
    (show 0 ≤ cos (t/2)^2 * cos (t/4)^2 by positivity)]

theorem base_lower (b : BaseTransform) (ht : t ≠ 0) :
    2 * (sin (t/2)^2 + cos (t/2)^2 * sin (t/4)^2) ≤ 2 - symbol 0 t := by
  have h := two_halves b ht
  rw [sin_sq,sin_sq]
  linarith

theorem near_sin (h : |t| ≤ 1/8) : (98/100) * t^2 ≤ sin t ^ 2 := by
  have h₀ : 0 ≤ |t| := abs_nonneg _
  have h₁ := abs_sub_sin_le (x := t)
  have h₂ : |t|^2 ≤ (1/8:ℝ)^2 := pow_le_pow_left₀ h₀ h 2
  have h₃ : 99/100 * |t| ≤ |sin t| := by
    linarith [abs_sub_abs_le_abs_sub t (sin t),mul_le_mul_of_nonneg_right h₂ h₀]
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  rw [mul_pow,sq_abs,sq_abs] at h₄
  linarith [sq_nonneg t]

theorem near_cos (h : |t| ≤ 1/8) : 98/100 ≤ cos t ^ 2 := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h₁
  linarith [sin_sq_le_sq (x := t),sin_sq_add_cos_sq t]

theorem base_near (s : SymbolLaws) (b : BaseTransform) (h : |t| ≤ 1/4) :
    (61/100)* t^2 ≤ 2 - symbol 0 t := by
  by_cases ht : t = 0
  · simp [ht,s.mean]
  have hh : |t/2| ≤ 1/8 := by norm_num [abs_div];linarith
  have hq : |t/4| ≤ 1/8 := by norm_num [abs_div];linarith
  apply le_trans _ (base_lower b ht)
  linarith [near_sin hh,mul_le_mul (near_cos hh) (near_sin hq) (by positivity)
    (by positivity),sq_nonneg t]

theorem base_far (b : BaseTransform) (h : 1/4 ≤ |t|) :
    1/50 ≤ 2 - symbol 0 t := by
  have ht : t ≠ 0 := by intro ht; rw [ht,abs_zero] at h;norm_num at h
  rcases le_total |t| 2 with he|he
  · apply le_trans _ (base_lower b ht)
    have h₁ : |t/2| ≤ 1 := by norm_num [abs_div];linarith
    have h₂ : 1/8 ≤ |t/2| := by norm_num [abs_div];linarith
    have h₃ : |t/2| ^ 3 ≤ |t/2| := pow_le_of_le_one (abs_nonneg _) h₁ (by norm_num)
    have hs : 1/10 ≤ |sin (t/2)| := by
      linarith [abs_sub_abs_le_abs_sub (t/2) (sin (t/2)),abs_sub_sin_le (x := t/2)]
    have hh := pow_le_pow_left₀ (by norm_num) hs 2
    rw [sq_abs] at hh
    linarith [show 0 ≤ cos (t/2)^2 * sin (t/4)^2 by positivity]
  · have hs : symbol 0 t ≤ 1/2 := by
      apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero ht)).mp
      rw [congrFun (symbol_zero_mul b) t]
      have h₁ := pow_le_pow_left₀ (by norm_num) he 2
      rw [sq_abs] at h₁
      linarith [sin_sq_le_one t]
    linarith

end HeineShephard.Spectral
