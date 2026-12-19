module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # The convolution extremum

The functions are representatives on the real line, extended by zero
outside their prescribed interval. Nonnegativity and support are understood
almost everywhere. The normalization and the objective use the squares of
the ordinary Lebesgue L² norms, as in (5.1).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace HeineShephard

def UnitProfile (a : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧
    (∀ᵐ x ∂volume, x ∉ Set.Icc (-a) a → f x = 0) ∧ (∫ x, (f x)^2) = 1

def conv (f g : ℝ → ℝ) : ℝ → ℝ := fun x => ∫ t, f t * g (x-t)

/-- Equation (5.1) on a pair of intervals with half-lengths a and b. -/
def Λ (a b : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ f g, UnitProfile a f ∧ UnitProfile b g ∧ v = ∫ x, (conv f g x)^2}

def lam (r : ℝ) : ℝ := Λ r 1

end HeineShephard
