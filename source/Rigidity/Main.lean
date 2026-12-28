module
public import Rigidity.BaseCertificate
public import Rigidity.PolarComparison

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Set MvPolynomial
open scoped Topology

namespace Framework
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F] (P : Framework d V F)

/-- The orbit assertion of Theorems 1.1 and 1.2, for arbitrary finite
label types. The stress and its signature are constructed from the realization. -/
theorem generic_orbit (hd : 3 ≤ d) (h : P.ConvexRealization) : P.GenericOrbitRigidity := by
  apply P.generic_of_signature hd h
  apply Polytope.polar_signature
  rw [Polytope.dim_origin]
  omega

/-- On the principal open set every motion, including the facet-normal
velocities, comes from an infinitesimal Euclidean motion. -/
theorem generic_euclidean (hd : 3 ≤ d) (h : P.ConvexRealization) :
    ∃ p : MvPolynomial (Fin (d+1) × Fin (d+1)) ℝ, p ≠ 0 ∧
      ∀ g : HomMatrix d, P.Admissible g → eval (fun ij => g ij.1 ij.2) p ≠ 0 →
        Function.Surjective (P.projectiveImage g).rigidMotion := by
  obtain ⟨p,hp,rigid⟩ := P.generic_orbit hd h
  exact ⟨p,hp,fun g hg he =>
    ((P.projectiveImage g).nullity_iff_rigid (P.image_convex h hg)).mp (rigid g hg he)⟩

/-- Rigid images can simultaneously approximate the identity transformation
and the given realization in its vertex and unit-normal coordinates. -/
theorem rigid_images_near (hd : 3 ≤ d) (h : P.ConvexRealization)
    (U : Set (HomMatrix d)) (hU : IsOpen U) (h1 : (1 : HomMatrix d) ∈ U)
    (B : Set (Coordinates d V F → ℝ)) (hB : IsOpen B) (hP : P.coordinates ∈ B) :
    ∃ g ∈ U, P.Admissible g ∧ (P.projectiveImage g).coordinates ∈ B ∧
      (P.projectiveImage g).ConvexRealization ∧
      (P.projectiveImage g).nullity = (d+1).choose 2 := by
  have mem : (P.projectiveImage 1).coordinates ∈ B := by rw [P.image_identity h]; exact hP
  obtain ⟨W,hw,ho,one⟩ := mem_nhds_iff.mp
    ((P.image_continuousAt h).preimage_mem_nhds (hB.mem_nhds mem))
  obtain ⟨g,hg,ha,hr⟩ := P.orbitRigidNearIdentity (P.generic_orbit hd h)
    (U ∩ W) (hU.inter ho) ⟨h1,one⟩
  exact ⟨g,hg.1,ha,hw hg.2,P.image_convex h ha,hr⟩

/-- The component assertion depends only on the fixed labels and incidence
data. The realization coordinates in the definition range over all convex realizations. -/
theorem generic_components (hd : 3 ≤ d) : P.GenericComponentNullity ((d+1).choose 2) :=
  P.component_of_orbit (fun Q => Q.generic_orbit hd) (fun Q h _ hg => Q.image_convex h hg)

end Framework

/-- Theorem 1.1. Generic admissible images of every convex three-polytope
have nullity six. -/
theorem theorem_1_1 : ProjectiveOrbitAssertion 3 :=
  fun _ _ P h => P.generic_orbit (by decide) h

/-- The near-identity clause of Theorem 1.1. -/
theorem theorem_1_1_near {V F : Type*} [Fintype V] [Fintype F] (P : Framework 3 V F)
    (h : P.ConvexRealization) (U : Set (Framework.HomMatrix 3)) (hU : IsOpen U)
    (h1 : (1 : Framework.HomMatrix 3) ∈ U) :
    ∃ g ∈ U, P.Admissible g ∧ (P.projectiveImage g).nullity = 6 :=
  P.orbitRigidNearIdentity (P.generic_orbit (by decide) h) U hU h1

/-- Theorem 1.2. Projective generic rigidity in all dimensions at least
three and generic nullity on each real irreducible realization component. -/
theorem theorem_1_2 : AllDimensionsAssertion :=
  allDimensions_iff_orbits.mpr fun _ hd _ _ P h => P.generic_orbit hd h

/-- The four-dimensional component conclusion with no auxiliary hypothesis. -/
theorem component_nullity_ten {V F : Type*} [Fintype V] [Fintype F] (P : Framework 4 V F) :
    P.GenericComponentNullity 10 := P.generic_components (by decide)

end ProjectiveRigidity
