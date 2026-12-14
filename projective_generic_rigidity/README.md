# Projective generic rigidity of convex polytopes

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-projective_generic_rigidity.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-projective_generic_rigidity.yml)

Lean 4 proofs of Theorems 1.1 and 1.2 of [Projective generic rigidity of convex polytopes](https://caiusfolkerts.com/research/papers/projective-generic-rigidity/).

Every convex polytope of dimension $d\ge 3$ has infinitesimally rigid admissible projective images arbitrarily close to it. The constraints are the edge lengths and facet coplanarities. The generic nullity is $\binom{d+1}{2}$ on each projective orbit and on every irreducible component of the real Zariski closure of the convex realisation space.

## Main results

The declarations are in the namespace `ProjectiveRigidity`. Start with [Main.lean](source/Rigidity/Main.lean).

| Paper | Lean declaration | Conclusion |
|---|---|---|
| Theorem 1.1 | [`theorem_1_1`](source/Rigidity/Main.lean) | Generic nullity six for every convex three-polytope. |
| Theorem 1.1, approximation | [`theorem_1_1_near`](source/Rigidity/Main.lean) | In every neighbourhood of the identity there is an admissible transformation whose image is rigid. |
| Theorem 1.2 | [`theorem_1_2`](source/Rigidity/Main.lean) | Both the orbit and component statements for every $d\ge 3$. |
| Dimension four | [`component_nullity_ten`](source/Rigidity/Main.lean) | Generic nullity ten on each real irreducible component. |

[System.lean](source/Rigidity/System.lean) defines the motion space using the vertex velocities and the unit-normal velocities of system (1.1). [Statements.lean](source/Rigidity/Statements.lean) defines convex realisations and admissible images. [Components.lean](source/Rigidity/Components.lean) defines the real algebraic closure, its components and the principal open sets used for genericity.

The more explicit results work with arbitrary finite label types.

* [`Framework.generic_euclidean`](source/Rigidity/Main.lean) says that on the good open set every motion comes from a translation and a skew linear map.
* [`Framework.rigid_images_near`](source/Rigidity/Main.lean) allows simultaneous neighbourhoods of the identity matrix and of the given vertex and normal coordinates.
* [`Framework.projective_open`](source/Rigidity/ProjectiveOpen.lean) gives a nonzero homogeneous exceptional polynomial. Its nonvanishing is independent of the scalar representative and is dense among admissible matrices.
* [`Framework.component_open`](source/Rigidity/ComponentOpen.lean) proves that the good principal open is dense in each component and that its convex points alone are Zariski dense there. [`Framework.realized_component`](source/Rigidity/ComponentOpen.lean) puts the original realisation on a component.

## The proof in Lean

The proof works directly in every dimension $d \ge 3$. Its induction proves the signature of a polar quadratic form on the faces of a single polytope. The paper uses a three-dimensional argument followed by induction on the rigidity of facets.

Why does projecting the velocities onto a hyperplane suffice? Put the vertex centroid at the origin and write $p_i$ for the resulting vertices. Let $u$ preserve the edge lengths and the distances to the origin to first order. For the polar stress $M$, the edge equations give $p_i\cdot(Mu)_i=0$ at every vertex. Choose a unit vector $e$ with $p_i\cdot e\ne0$ for every $i$, and project onto $e^\perp$. If the flex survives the first variation, a work identity makes the sum of the stress energies of the projected columns zero. Each energy is nonpositive, and equality makes its column linear in the vertices. So each $(Mu)_i$ is parallel to $e$. But it was perpendicular to $p_i$, which forces $(Mu)_i=0$. Now all the columns are linear, and the edge equations at a vertex and its neighbours make the resulting map skew.

The [proof guide](PROOF.md) follows the argument from the face geometry to the projective and component conclusions.

## Build and verification

The package uses Lean `v4.35.0` and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. With Elan installed, run the following in this directory.

```sh
lake exe cache get
lake build
```

The default build includes [verification/check.lean](source/verification/check.lean). It checks the expanded statements, prints the axioms of the main results, and rejects any dependency of a local library declaration on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

The [verification notes](VERIFICATION.md) give the commands for exporting the main proofs and replaying them with Lean and Lean4Lean. The [paper](paper.pdf) is the revised preprint ([Zenodo version 2](https://doi.org/10.5281/zenodo.25211463)).

## Further correspondence with the paper

The following table uses the numbering of the [original preprint](https://doi.org/10.5281/zenodo.25210854) to identify individual ingredients of the manuscript's argument. The main theorem numbers above are unchanged in version 2. Some lemmas take local geometric or algebraic hypotheses. The proofs of the two main results above start from the stated convex realisation assumptions.

| Paper | Lean declaration | Scope |
|---|---|---|
| Equations (1.1)–(1.3) | `Framework.motions`, `Framework.trivialMotion` | The motion submodule and inclusion of infinitesimal Euclidean motions, for arbitrary labeled framework data. |
| Simplex case of bar rigidity | `simplexBarRigidity` | Every relative vertex velocity of a complete simplex comes from one skew linear map, in any dimension. |
| Lemma 2.2 | `eliminateFacetVelocity` | Unique tangent covector with prescribed values on spanning facet differences, equivalent to annihilating all their dependencies. |
| §2.1 | `projectiveBarIff`, `transportDependence` | Transport of homogeneous bar constraints and dependencies under an invertible change of coordinates. |
| Lemma 3.4 | `stressWork` | Zero work against the row sums of a symmetric equilibrium stress supported on bars. |
| Lemma 4.1 | `rankOneTranslation` | Subtracting a translation produces a coned motion, given the two equilibrium stresses, polarization, and spectral equality case. |
| Lemma 5.2 | `cornerEquivalence` | The dimension argument upgrading an injective corner map to an equivalence between right and left kernels of a square pencil. |
| Lemma 6.2 | `twoColumnsForceRotation` | A coned motion whose first two coordinate columns are linear is a rotation, assuming the three projected edge directions of Lemma 6.1. |
| Proposition 6.3 | `compressionNegative` | Strict negativity on nonrotations from the coordinate energy bounds and their equality case. |
| Lemma 7.1 | `singularBlockPerturbation` | Injectivity of the pencil at every sufficiently small nonzero parameter, given injectivity of the kernel-to-cokernel derivative. The proof uses compactness of the unit sphere. |
| Theorem 1.1, near-identity conclusion | `Framework.orbitRigidNearIdentity` | The generic orbit assertion implies existence of an admissible image of the stated nullity in every open neighborhood of the identity. Includes openness of admissibility for the actual homogeneous matrices. |
| Lemma 8.2 | `freezeFacet`, `ridgeRestriction` | Freezing the chosen facet hyperplane and transporting the incidence equation to an intrinsic ridge. |
| §§7–8 | `nearIdentityWitness`, `componentGenericRank` | Nonvanishing along a polynomial interpolation line and the topological passage to generic rank on an irreducible component. |
| §2 | `Framework.centroidBelow`, `Framework.supportOne` | For a convex realization, translating by its vertex centroid gives positive facet supports that can be normalized to one. |
| §§2, 4 | `Homogeneous.pencil`, `Homogeneous.rankOneKernel` | The homogeneous pencil descends to bar motions modulo alternating forms. Its rank-one kernel is characterized by the facet-dependence equations. |
| §3 | `PolarBoundary.equilibrium`, `PolarBoundary.polarization` | On an oriented polar boundary, the edge weights computed from virtual support corners assemble to a symmetric equilibrium matrix with `M(h)k = M(k)h`. |
| §4 | `PolarBoundary.liftSupport`, `PolarBoundary.coneRepresentative` | Compatible radial data extend to facet support vectors. The spectral equality case of the original stress then gives a translation making a motion coned. |
| §§5–6 | `edgeRotation`, `cornerStress`, `Homogeneous.cornerObstruction` | Edge rotations of a coned motion are unique. The vertex corner identity and the obstruction to membership in the image of the limiting operator are checked. |
| §§6–7 | `projectionFunctional`, `stressPerturbation`, `witnessPullback` | A chart can avoid a finite family of directions. Negative corner certificates imply injectivity for small nonzero parameters. The explicit projective matrix pulls the metric back to the witness pencil. |
