module
public import Mathlib.Analysis.InnerProductSpace.PiL2

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Infinitesimally rigid projective images of polytopes

For every convex polytope of dimension at least three, a generic admissible
projective image is infinitesimally rigid with the edge and facet constraints
of (2.1). This holds within each projective orbit, even arbitrarily close
to the identity. Generic nullity follows on each real irreducible component
of the closure of the convex realisation space.
-/

@[expose] public section
namespace ProjectiveRigidity
open scoped InnerProductSpace
/-- Euclidean space of dimension d. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Labeled data entering the paper's rigidity operator. Convexity and unit
normalization are geometric hypotheses on these data. -/
structure Framework (d : ℕ) (V F : Type*) where
  p : V → Space d
  a : F → Space d
  edge : V → V → Prop
  incident : F → V → Prop
  root : F → V
  root_incident : ∀ f, incident f (root f)

namespace Framework
variable {d : ℕ} {V F : Type*} (P : Framework d V F)
/-- Velocities of the vertices and the outward unit facet normals. -/
abbrev Velocities (d : ℕ) (V F : Type*) := (V → Space d) × (F → Space d)

/-- Equations (2.1a)–(2.1c), including the derivative of unit normalization. -/
def IsMotion (v : Velocities d V F) : Prop :=
  (∀ i j, P.edge i j → ⟪P.p i - P.p j, v.1 i - v.1 j⟫_ℝ = 0) ∧
  (∀ f i, P.incident f i →
    ⟪P.a f, v.1 i - v.1 (P.root f)⟫_ℝ + ⟪v.2 f, P.p i - P.p (P.root f)⟫_ℝ = 0) ∧
  (∀ f, ⟪P.a f, v.2 f⟫_ℝ = 0)

/-- The real vector space of solutions to (2.1). -/
def motions : Submodule ℝ (Velocities d V F) where
  carrier := {v | P.IsMotion v}
  zero_mem' := by simp [IsMotion]
  add_mem' := by
    rintro u v ⟨hu,hf,hn⟩ ⟨hv,hg,hm⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      simp [add_sub_add_comm, inner_add_right, hu i j h, hv i j h]
    · intro f i h
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_sub_add_comm,
        inner_add_right, inner_add_left]
      linarith [hf f i h, hg f i h]
    · intro f
      simp [inner_add_right, hn, hm]
  smul_mem' := by
    rintro t u ⟨hu,hf,hn⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      simp [← smul_sub, real_inner_smul_right, hu i j h]
    · intro f i h
      simp [← smul_sub, real_inner_smul_right, real_inner_smul_left, ← mul_add, hf f i h]
    · intro f
      simp [real_inner_smul_right, hn]

end Framework
end ProjectiveRigidity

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

/-- The vertex labels incident with facet f. -/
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

/-- Square matrices in homogeneous coordinates. -/
abbrev HomMatrix (d : ℕ) := Matrix (Fin (d+1)) (Fin (d+1)) ℝ

/-- The vertex with last coordinate one. -/
def homogeneous (i : V) : Fin (d+1) → ℝ := Fin.snoc (fun k => P.p i k) 1

/-- The last coordinate after applying the matrix. -/
def denominator (g : HomMatrix d) (i : V) := g.mulVec (P.homogeneous i) (Fin.last d)

/-- The invertible matrix has positive denominator at every vertex. If the pole misses the convex hull, the sign of a representative can always be chosen this way. -/
def Admissible (g : HomMatrix d) : Prop := g.det ≠ 0 ∧ ∀ i, 0 < P.denominator g i

/-- Transform vertices by dehomogenisation and supporting hyperplanes by inverse transpose. Renormalise the outward normals and keep all incidences. -/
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

/-- Dimension of the kernel of the rigidity matrix (2.1). -/
def nullity : ℕ := Module.finrank ℝ P.motions

end Framework
end ProjectiveRigidity
end

noncomputable section
namespace ProjectiveRigidity
open Set

/-- Closure in the real Zariski topology of affine coordinate space. -/
def realZariskiClosure {I : Type*} (S : Set (I → ℝ)) : Set (I → ℝ) :=
  {x | ∀ p : MvPolynomial I ℝ, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

/-- A nonempty real algebraic set not covered by two proper closed subsets. -/
def algebraicallyIrreducible {I : Type*} (Z : Set (I → ℝ)) : Prop :=
  Z.Nonempty ∧ realZariskiClosure Z = Z ∧
  ∀ A B : Set (I → ℝ), realZariskiClosure A = A → realZariskiClosure B = B →
    Z ⊆ A ∪ B → Z ⊆ A ∨ Z ⊆ B

/-- A maximal irreducible real algebraic subset of S. -/
def isRealComponent {I : Type*} (Z S : Set (I → ℝ)) : Prop :=
  algebraicallyIrreducible Z ∧ Z ⊆ S ∧
    ∀ Y, algebraicallyIrreducible Y → Z ⊆ Y → Y ⊆ S → Y = Z

namespace Framework
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F] (P : Framework d V F)
/-- One coordinate per vertex or facet normal and ambient axis. -/
abbrev Coordinates (d : ℕ) (V F : Type*) := (V ⊕ F) × Fin d

/-- Vary vertex and normal coordinates while preserving labeled incidences. -/
def atCoordinates (x : Coordinates d V F → ℝ) : Framework d V F :=
  {P with p := fun i => WithLp.toLp 2 fun k => x (.inl i,k),
          a := fun f => WithLp.toLp 2 fun k => x (.inr f,k)}

/-- Real Zariski closure of all convex realisations with the given labelled incidences. -/
def componentLocus : Set (Coordinates d V F → ℝ) :=
  realZariskiClosure {x | (P.atCoordinates x).ConvexRealization}

/-- Read off all vertex and unit-normal coordinates. -/
def coordinates : Coordinates d V F → ℝ
  | (.inl i,k) => P.p i k
  | (.inr f,k) => P.a f k

/-- Indices of the homogeneous transformation matrix. -/
abbrev Parameters (d : ℕ) := Fin (d+1) × Fin (d+1)
/-- The matrix entries as a polynomial evaluation point. -/
abbrev entries (g : HomMatrix d) : Parameters d → ℝ := fun ij => g ij.1 ij.2

end Framework
end ProjectiveRigidity
end

namespace ProjectiveRigidity.Framework
open Set MvPolynomial
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F] (P : Framework d V F)

/-- Theorem 1.1. The exceptional set is algebraic in projective matrix coordinates. Its complement is dense among admissible transformations. -/
theorem orbit_nullity (hd : 3 ≤ d) (h : P.ConvexRealization) :
    ∃ (n : ℕ) (q : MvPolynomial (Parameters d) ℝ), q.IsHomogeneous n ∧ q ≠ 0 ∧
      (∀ (g : HomMatrix d) (t : ℝ), t ≠ 0 →
        (eval (entries (t • g)) q ≠ 0 ↔ eval (entries g) q ≠ 0)) ∧
      (∀ g, P.Admissible g → eval (entries g) q ≠ 0 →
        (P.projectiveImage g).nullity = (d+1).choose 2) ∧
      ∀ g, P.Admissible g → ∀ U : Set (HomMatrix d), IsOpen U → g ∈ U →
        ∃ k ∈ U, P.Admissible k ∧ eval (entries k) q ≠ 0 := by sorry

/-- Theorem 1.1. Approximation simultaneously in matrix and realisation coordinates. -/
theorem near_identity (hd : 3 ≤ d) (h : P.ConvexRealization)
    (U : Set (HomMatrix d)) (hU : IsOpen U) (h1 : (1 : HomMatrix d) ∈ U)
    (B : Set (Coordinates d V F → ℝ)) (hB : IsOpen B) (hP : P.coordinates ∈ B) :
    ∃ g ∈ U, P.Admissible g ∧ (P.projectiveImage g).coordinates ∈ B ∧
      (P.projectiveImage g).ConvexRealization ∧
      (P.projectiveImage g).nullity = (d+1).choose 2 := by sorry

/-- Corollary 1.2. The principal open set in each component even has a Zariski dense subset of convex realisations. -/
theorem component_nullity (hd : 3 ≤ d) (Z : Set (Coordinates d V F → ℝ))
    (hZ : isRealComponent Z P.componentLocus) :
    ∃ p : MvPolynomial (Coordinates d V F) ℝ,
      (∃ x ∈ Z, (P.atCoordinates x).ConvexRealization ∧ eval x p ≠ 0) ∧
      realZariskiClosure {x | x ∈ Z ∧ eval x p ≠ 0} = Z ∧
      realZariskiClosure {x | x ∈ Z ∧ (P.atCoordinates x).ConvexRealization ∧ eval x p ≠ 0} = Z ∧
      ∀ x ∈ Z, eval x p ≠ 0 → (P.atCoordinates x).nullity = (d+1).choose 2 := by sorry

/-- The projective image in the fixed incidence structure remains convex. -/
theorem admissible_convex (h : P.ConvexRealization) {g : HomMatrix d} (hg : P.Admissible g) :
    (P.projectiveImage g).ConvexRealization := by sorry

/-- Each convex realisation belongs to an irreducible component. -/
theorem component_through_realisation (h : P.ConvexRealization) :
    ∃ Z, isRealComponent Z P.componentLocus ∧ P.coordinates ∈ Z := by sorry

/-- In a convex realisation, minimal nullity makes every motion Euclidean,
including the velocities of the outward unit facet normals. -/
theorem euclidean_of_nullity (h : P.ConvexRealization)
    (hn : P.nullity = (d+1).choose 2) (v : Velocities d V F) (hv : P.IsMotion v) :
    ∃ (t : Space d) (A : Space d →ₗ[ℝ] Space d), (∀ x y, ⟪A x,y⟫ = -⟪x,A y⟫) ∧
      v = (fun i => t + A (P.p i), fun f => A (P.a f)) := by sorry

end ProjectiveRigidity.Framework
