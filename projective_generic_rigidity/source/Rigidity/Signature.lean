module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ProjectiveRigidity
open scoped RealInnerProductSpace

/-- Orthogonal to a positive vector in the diagonal signature-(1,n) model,
the form is nonpositive and vanishes precisely at zero (Lemma 3.2). -/
theorem onePositiveOrthogonal {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (a t : ℝ) (b w : W) (positive : ⟪b,b⟫ < a*a)
    (orthogonal : a*t = ⟪b,w⟫) :
    t*t ≤ ⟪w,w⟫ ∧ (t*t = ⟪w,w⟫ ↔ t = 0 ∧ w = 0) := by
  have cs := real_inner_mul_inner_self_le b w
  rw [← orthogonal] at cs
  have aa : 0 < a*a := (real_inner_self_nonneg).trans_lt positive
  by_cases h : w = 0
  · subst w
    simp at orthogonal
    have ht : t = 0 := orthogonal.resolve_left (by intro ha; simp [ha] at aa)
    simp [ht]
  · have ww : 0 < ⟪w,w⟫ := real_inner_self_pos.mpr h
    have ss := mul_lt_mul_of_pos_right positive ww
    have strict : t*t < ⟪w,w⟫ := by
      apply lt_of_mul_lt_mul_left (a := a*a)
      nlinarith only [cs,ss]
      exact aa.le
    exact ⟨strict.le, iff_of_false strict.ne (fun H => h H.2)⟩

/-- Pullback through signature coordinates; any omitted coordinates are exactly
the radical, so the equality criterion is for the degenerate form as well. -/
theorem polarOrthogonalEquality {E W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (B : E → E → ℝ) (L : E → ℝ) (S : E → W)
    (diagonal : ∀ z y, B z y = L z*L y - ⟪S z,S y⟫)
    (one z : E) (positive : 0 < B one one) (orthogonal : B one z = 0) :
    B z z ≤ 0 ∧ (B z z = 0 ↔ ∀ y, B z y = 0) := by
  rw [diagonal] at positive orthogonal
  obtain ⟨nonpos,eq⟩ := onePositiveOrthogonal (L one) (L z) (S one) (S z)
    (sub_pos.mp positive) (sub_eq_zero.mp orthogonal)
  refine ⟨by simpa [diagonal] using nonpos, ⟨?_,fun h => h z⟩⟩
  intro hz y
  obtain ⟨hL,hS⟩ := eq.mp (sub_eq_zero.mp ((diagonal z z).symm.trans hz))
  simp [diagonal,hL,hS]
end ProjectiveRigidity
