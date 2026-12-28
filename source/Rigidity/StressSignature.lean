module
public import Rigidity.PolarForm

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

/-- The nonpositive half of the polar signature, including the equality
case. The single positive direction is supplied by the support heights. -/
def Signature (S : P.Face) : Prop :=
  ∀ x : Link S → ℝ, (∑ i, H height i * x i) = 0 →
    (∑ i, H x i * x i) ≤ 0 ∧
    ((∑ i, H x i * x i) = 0 → ∃ t : Space d, ∀ i, x i = ⟪b i,t⟫)

end ProjectiveRigidity.Polytope
