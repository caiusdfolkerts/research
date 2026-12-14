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

/-- Labels attaining the maximum of a functional on the vertex hull. -/
def supportVertices (n : Space d) : Set V :=
  {i | ∀ j, ⟪n,P.p j⟫ ≤ ⟪n,P.p i⟫}

def facetLabels (f : F) : Set V := {i | P.incident f i}

/-- Geometric realization predicate. Singleton exposed faces are vertices,
two-vertex exposed faces are edges, and codimension-one exposed faces are facets. -/
def ConvexRealization : Prop :=
  Function.Injective P.p ∧ affineSpan ℝ (range P.p) = ⊤ ∧
  (∀ i, ∃ n, P.supportVertices n = {i}) ∧
  (∀ i j, P.edge i j ↔ i ≠ j ∧ ∃ n, P.supportVertices n = {i,j}) ∧
  Function.Injective P.facetLabels ∧
  (∀ f, ‖P.a f‖ = 1 ∧ P.facetLabels f = P.supportVertices (P.a f) ∧
    Module.finrank ℝ (vectorSpan ℝ (P.p '' P.facetLabels f)) + 1 = d) ∧
  (∀ n, Module.finrank ℝ (vectorSpan ℝ (P.p '' P.supportVertices n)) + 1 = d →
    ∃ f, P.facetLabels f = P.supportVertices n)

abbrev HomMatrix (d : ℕ) := Matrix (Fin (d+1)) (Fin (d+1)) ℝ

def homogeneous (i : V) : Fin (d+1) → ℝ := Fin.snoc (fun k => P.p i k) 1

def denominator (g : HomMatrix d) (i : V) := g.mulVec (P.homogeneous i) (Fin.last d)

def Admissible (g : HomMatrix d) : Prop := g.det ≠ 0 ∧ ∀ i, 0 < P.denominator g i

def projectiveImage (g : HomMatrix d) : Framework d V F where
  p i := WithLp.toLp 2 fun k => g.mulVec (P.homogeneous i) k.castSucc / P.denominator g i
  a f :=
    let faceForm : Fin (d+1) → ℝ := Fin.snoc (fun k => P.a f k) (-⟪P.a f,P.p (P.root f)⟫)
    let n : Space d := WithLp.toLp 2 fun k => g⁻¹.transpose.mulVec faceForm k.castSucc
    ‖n‖⁻¹ • n
  edge := P.edge
  incident := P.incident
  root := P.root
  root_incident := P.root_incident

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
