module
public import Rigidity.System
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open scoped RealInnerProductSpace
open Set
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F]

namespace Framework
variable (P : Framework d V F)

def nullity : ℕ := Module.finrank ℝ P.motions

/-- Projective-orbit conclusion in Theorems 1.1 and 1.2. The universal
proof is given by `Framework.generic_orbit` in `Rigidity.Main`. -/
def GenericOrbitRigidity : Prop :=
  ∃ p : MvPolynomial (Fin (d+1) × Fin (d+1)) ℝ, p ≠ 0 ∧
    ∀ g : HomMatrix d, P.Admissible g → MvPolynomial.eval (fun ij => g ij.1 ij.2) p ≠ 0 →
      (P.projectiveImage g).nullity = (d+1).choose 2

end Framework

def ProjectiveOrbitAssertion (d : ℕ) : Prop :=
  ∀ n m : ℕ, ∀ P : Framework d (Fin n) (Fin m), P.ConvexRealization → P.GenericOrbitRigidity

end ProjectiveRigidity
