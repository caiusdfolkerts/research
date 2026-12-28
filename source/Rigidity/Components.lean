module
public import Rigidity.Statements

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Set

/-- Closure in the real Zariski topology of affine coordinate space. -/
def realZariskiClosure {I : Type*} (S : Set (I → ℝ)) : Set (I → ℝ) :=
  {x | ∀ p : MvPolynomial I ℝ, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

def algebraicallyIrreducible {I : Type*} (Z : Set (I → ℝ)) : Prop :=
  Z.Nonempty ∧ realZariskiClosure Z = Z ∧
  ∀ A B : Set (I → ℝ), realZariskiClosure A = A → realZariskiClosure B = B →
    Z ⊆ A ∪ B → Z ⊆ A ∨ Z ⊆ B

def isRealComponent {I : Type*} (Z S : Set (I → ℝ)) : Prop :=
  algebraicallyIrreducible Z ∧ Z ⊆ S ∧
    ∀ Y, algebraicallyIrreducible Y → Z ⊆ Y → Y ⊆ S → Y = Z

namespace Framework
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F] (P : Framework d V F)
abbrev Coordinates (d : ℕ) (V F : Type*) := (V ⊕ F) × Fin d

/-- Vary vertex and normal coordinates while preserving labeled incidences. -/
def atCoordinates (x : Coordinates d V F → ℝ) : Framework d V F :=
  {P with p := fun i => WithLp.toLp 2 fun k => x (.inl i,k),
          a := fun f => WithLp.toLp 2 fun k => x (.inr f,k)}

def componentLocus : Set (Coordinates d V F → ℝ) :=
  realZariskiClosure {x | (P.atCoordinates x).ConvexRealization}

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
