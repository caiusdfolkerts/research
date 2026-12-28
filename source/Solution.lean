module
public import Rigidity.ProjectiveOpen
public import Rigidity.ComponentOpen

@[expose] public section
namespace ProjectiveRigidity.Framework
open Set MvPolynomial
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F] (P : Framework d V F)

/-- The dimension of the kernel of (2.1). The solution set is already a
linear subspace, so taking its span does not change it. -/
noncomputable def motionDimension : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {v | P.IsMotion v})

omit [Fintype V] [Fintype F] in
private theorem motionDimension_eq : P.motionDimension = P.nullity := by
  change Module.finrank ℝ (Submodule.span ℝ (P.motions : Set (Velocities d V F))) = _
  rw [Submodule.span_eq]
  rfl

/-- Theorem 1.1. The exceptional set is algebraic in projective matrix coordinates. Its complement is dense among admissible transformations. -/
theorem orbit_nullity (hd : 3 ≤ d) (h : P.ConvexRealization) :
    ∃ (n : ℕ) (q : MvPolynomial (Parameters d) ℝ), q.IsHomogeneous n ∧ q ≠ 0 ∧
      (∀ (g : HomMatrix d) (t : ℝ), t ≠ 0 →
        (eval (entries (t • g)) q ≠ 0 ↔ eval (entries g) q ≠ 0)) ∧
      (∀ g, P.Admissible g → eval (entries g) q ≠ 0 →
        (P.projectiveImage g).motionDimension = (d+1).choose 2) ∧
      ∀ g, P.Admissible g → ∀ U : Set (HomMatrix d), IsOpen U → g ∈ U →
        ∃ k ∈ U, P.Admissible k ∧ eval (entries k) q ≠ 0 := by
  simp only [motionDimension_eq]
  exact P.projective_open hd h

/-- Theorem 1.1. Approximation simultaneously in matrix and realisation coordinates. -/
theorem near_identity (hd : 3 ≤ d) (h : P.ConvexRealization)
    (U : Set (HomMatrix d)) (hU : IsOpen U) (h1 : (1 : HomMatrix d) ∈ U)
    (B : Set (Coordinates d V F → ℝ)) (hB : IsOpen B) (hP : P.coordinates ∈ B) :
    ∃ g ∈ U, P.Admissible g ∧ (P.projectiveImage g).coordinates ∈ B ∧
      (P.projectiveImage g).ConvexRealization ∧
      (P.projectiveImage g).motionDimension = (d+1).choose 2 := by
  simp only [motionDimension_eq]
  exact P.rigid_images_near hd h U hU h1 B hB hP

/-- Corollary 1.2. The principal open set in each component even has a Zariski dense subset of convex realisations. -/
theorem component_nullity (hd : 3 ≤ d) (Z : Set (Coordinates d V F → ℝ))
    (hZ : isRealComponent Z P.componentLocus) :
    ∃ p : MvPolynomial (Coordinates d V F) ℝ,
      (∃ x ∈ Z, (P.atCoordinates x).ConvexRealization ∧ eval x p ≠ 0) ∧
      realZariskiClosure {x | x ∈ Z ∧ eval x p ≠ 0} = Z ∧
      realZariskiClosure {x | x ∈ Z ∧ (P.atCoordinates x).ConvexRealization ∧ eval x p ≠ 0} = Z ∧
      ∀ x ∈ Z, eval x p ≠ 0 → (P.atCoordinates x).motionDimension = (d+1).choose 2 := by
  simp only [motionDimension_eq]
  exact P.component_open hd Z hZ

omit [Fintype F] in
/-- The projective image in the fixed incidence structure remains convex. -/
theorem admissible_convex (h : P.ConvexRealization) {g : HomMatrix d} (hg : P.Admissible g) :
    (P.projectiveImage g).ConvexRealization :=
  P.image_convex h hg

omit [Fintype V] [Fintype F] in
/-- Each convex realisation belongs to an irreducible component. -/
theorem component_through_realisation (h : P.ConvexRealization) :
    ∃ Z, isRealComponent Z P.componentLocus ∧ P.coordinates ∈ Z :=
  P.realized_component h

/-- In a convex realisation, minimal nullity makes every motion Euclidean,
including the velocities of the outward unit facet normals. -/
theorem euclidean_of_nullity (h : P.ConvexRealization)
    (hn : P.motionDimension = (d+1).choose 2) (v : Velocities d V F) (hv : P.IsMotion v) :
    ∃ (t : Space d) (A : Space d →ₗ[ℝ] Space d), (∀ x y, ⟪A x,y⟫ = -⟪x,A y⟫) ∧
      v = (fun i => t + A (P.p i), fun f => A (P.a f)) := by
  rw [motionDimension_eq] at hn
  obtain ⟨z,hz⟩ := (P.nullity_iff_rigid h).mp hn ⟨v,hv⟩
  exact ⟨z.1, rotation z.2, rotation_skew z.2, (congrArg Subtype.val hz).symm⟩

end ProjectiveRigidity.Framework
