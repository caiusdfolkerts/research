module
public import Rigidity.Statements

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Set

namespace Framework
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F] (P : Framework d V F)

/-- The component conclusion of Theorem 1.2. The nonempty principal open
subset is dense because the component is irreducible. -/
def GenericComponentNullity (k : ℕ) : Prop :=
  ∀ Z, isRealComponent Z P.componentLocus →
    ∃ p : MvPolynomial (Coordinates d V F) ℝ,
      (∃ x ∈ Z, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x ∈ Z, MvPolynomial.eval x p ≠ 0 → (P.atCoordinates x).nullity = k
end Framework

/-- Both clauses of Theorem 1.2, proved by `theorem_1_2` in `Rigidity.Main`. -/
def AllDimensionsAssertion : Prop :=
  ∀ d, 3 ≤ d → ProjectiveOrbitAssertion d ∧
    ∀ n m, ∀ P : Framework d (Fin n) (Fin m), P.ConvexRealization →
      P.GenericComponentNullity ((d+1).choose 2)

theorem fourDimensionalSpecialization (h : AllDimensionsAssertion) {n m}
    (P : Framework 4 (Fin n) (Fin m)) (realized : P.ConvexRealization) :
    P.GenericComponentNullity 10 :=
  (h 4 (by decide)).2 n m P realized
end ProjectiveRigidity
