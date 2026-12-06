module
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic

@[expose] public section

/-! First-order optimization of the area penalty.  The width parameter is
`k / T`.  At this scale the loss in the denominator and the first variation
of the numerator have the same order. -/

namespace Diagonal.Penalty

open Filter Topology
noncomputable section

/-- The squared numerator divided by the penalized denominator for a family
parameterized by the reciprocal of the penalty. -/
def ratio (L Q : ℝ → ℝ) (n k h : ℝ) : ℝ :=
  (L (k*h))^2 / (Q (k*h) + n*k^2*h)

theorem ratio_first_variation
    (L Q : ℝ → ℝ) (l q n k : ℝ) (hL : HasDerivAt L l 0)
    (hQ : HasDerivAt Q q 0) (hpos : 0 < Q 0) :
    HasDerivAt (ratio L Q n k)
      ((2 * L 0 * l * Q 0 - (L 0)^2*q) / (Q 0)^2*k -
        (L 0)^2*n/(Q 0)^2*k^2) 0 := by
  have hk : HasDerivAt (fun h : ℝ => k*h) k 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
  have hL' := (show HasDerivAt L l (k*0) by simpa using hL).comp 0 hk
  have hQ' := (show HasDerivAt Q q (k*0) by simpa using hQ).comp 0 hk
  have hp := (hasDerivAt_id (0 : ℝ)).const_mul (n*k^2)
  have hn : (Q (k*0) + n*k^2*0) ≠ 0 := by simpa using ne_of_gt hpos
  have h := (hL'.pow 2).div (hQ'.add hp) hn
  apply h.congr_deriv
  simp [Function.comp_def]
  field_simp
  ring

/-- Passing from the derivative at zero to the sharp first-order scale at infinity. -/
theorem tendsto_scaled_difference {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) :
    Tendsto (fun T : ℝ => T * (f T⁻¹ - f 0)) atTop (𝓝 a) := by
  have hi : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_inv_atTop_zero, (eventually_gt_atTop (0 : ℝ)).mono
      (fun T hT => by simpa using ne_of_gt hT)⟩
  simpa [Function.comp_def, slope, vsub_eq_sub, smul_eq_mul] using hf.tendsto_slope.comp hi

/-- The optimal coefficient, including equality, in the scalar penalty estimate. -/
theorem complete_square (b c x : ℝ) (hc : 0 < c) :
    b*x-c*x^2 ≤ b^2/(4*c) ∧
    (b*x-c*x^2 = b^2/(4*c) ↔ x=b/(2*c)) := by
  have identity : b^2/(4*c) - (b*x-c*x^2) = c*(x-b/(2*c))^2 := by
    field_simp
    ring
  constructor
  · have := mul_nonneg hc.le (sq_nonneg (x-b/(2*c)))
    linarith
  · constructor
    · intro he
      have hz : (x-b/(2*c))^2 = 0 := (mul_eq_zero.mp (by linarith [identity] : c*(x-b/(2*c))^2=0)).resolve_left hc.ne'
      nlinarith [sq_nonneg (x-b/(2*c))]
    · intro he
      rw [he] at identity ⊢
      linarith

end
end Diagonal.Penalty
