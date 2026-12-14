module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace ProjectiveRigidity
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rank-two skew operator used to freeze a facet in Lemma 8.2. -/
def freezeRotation (a w x : E) := ⟪a,x⟫ • w - ⟪w,x⟫ • a

theorem freezeSkew (a w x y : E) :
    ⟪freezeRotation a w x,y⟫ = -⟪x,freezeRotation a w y⟫ := by
  simp only [freezeRotation, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x w, real_inner_comm x a]
  ring

theorem freezeFacet (a w p u : E) (height : ℝ) (unit : ⟪a,a⟫ = 1)
    (tangent : ⟪a,w⟫ = 0) (incidence : ⟪a,u⟫ + ⟪w,p⟫ = height) :
    freezeRotation a w a = w ∧ ⟪a,u - (freezeRotation a w p + height • a)⟫ = 0 := by
  constructor
  · have wa : ⟪w,a⟫ = 0 := by rw [real_inner_comm]; exact tangent
    simp only [freezeRotation, unit, wa, one_smul, zero_smul, sub_zero]
  · simp only [freezeRotation, inner_add_right, inner_sub_right, real_inner_smul_right,
      unit, tangent, mul_zero, mul_one]
    linarith

/-- Projecting the adjacent normal and differentiating its normalization
transports its incidence equation to the stationary facet hyperplane.
dp and du are differences between two ridge positions and velocities. -/
theorem ridgeRestriction (a b w dp du : E) (s : ℝ)
    (posTan : ⟪a,dp⟫ = 0) (velTan : ⟪a,du⟫ = 0) (onRidge : ⟪b,dp⟫ = 0)
    (incidence : ⟪b,du⟫ + ⟪w,dp⟫ = 0) :
    let proj := fun v : E => v - ⟪a,v⟫ • a
    let n := s⁻¹ • proj b
    let dn := s⁻¹ • (proj w - ⟪n,proj w⟫ • n)
    ⟪n,du⟫ + ⟪dn,dp⟫ = 0 := by
  simp only [inner_sub_left, real_inner_smul_left, posTan, velTan, onRidge, mul_zero,
    sub_zero, ← mul_add, incidence]

end ProjectiveRigidity
