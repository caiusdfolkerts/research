# Infinitesimally rigid projective images of polytopes

The edge lengths of a cube do not prevent it from flexing, even if its faces have to remain planar. An arbitrarily small projective transformation can make it infinitesimally rigid. Theorem 1.1 of the [paper](paper.pdf) proves this for every convex polytope in dimension at least three, with the lengths measured after the transformation.

The [statement file](source/Challenge.lean) fixes the labelled vertices, edges and vertex–facet incidences. The facet labels are determined by the sets of vertices exposed by supporting hyperplanes of codimension one in the hull. A root vertex per facet eliminates the offset of its supporting plane. All three groups of equations in (2.1) appear in `IsMotion`, including the derivative of the unit-normal condition. No diagonal lengths are prescribed.

In [Solution.lean](source/Solution.lean) the declarations lie in `ProjectiveRigidity.Framework`.

| Declaration | Role |
|---|---|
| `admissible_convex` | Admissibility preserves convex realisations with the same incidences. The denominator has constant sign on the hull, so we take the representative with positive denominators. |
| `orbit_nullity` | Theorem 1.1 gives a nonzero homogeneous polynomial whose nonvanishing implies nullity $\binom{d+1}{2}$. Its nonvanishing set is dense among admissible matrices. |
| `euclidean_of_nullity` | For a convex realisation of this nullity, every motion is a translation and a skew linear map acting on the vertices, with the same skew map acting on the unit normals. |
| `near_identity` | The approximation in Theorem 1.1 holds simultaneously in matrix and realisation coordinates. |
| `component_through_realisation` | Every convex realisation belongs to an irreducible component of the real Zariski closure. |
| `component_nullity` | Corollary 1.2 gives the generic nullity on each such component. The convex points in the indicated principal open are themselves Zariski dense in that component. |

The substantive Lean sources and paper are from [the research project](https://github.com/caiusdfolkerts/research/tree/3cc4f6e531816d42456db7068788d14a03574a5f/projective_generic_rigidity). For comparison, the shared geometric definitions are collected in [Boundary.lean](source/Rigidity/Boundary.lean) and stated independently in Challenge with the same Mathlib imports. The theorem and equation numbers in the source comments, [proof notes](PROOF.md) and [original verification notes](VERIFICATION.md) follow an earlier manuscript. The table above refers to the included paper.

To check the two modules with the pinned Lean and mathlib versions, run

```sh
lake exe cache get
lake build Challenge Solution
```

The six placeholders in Challenge record the claims for Comparator. The proofs use the substantive library directly, independently of Challenge.

The proof in Lean uses a signature argument in all dimensions, whereas the paper first treats dimension three and then uses induction on facets. The submission concerns the conclusions of Theorem 1.1 and Corollary 1.2. The paper's introduction relates these assertions to Conjectures 6.1 and 5.1 of Adrian-Himmelmann, Schulze and Winter [1]. Priority has not been independently assessed.

The Lean sources are licensed under Apache-2.0. The paper retains its existing copyright. Comparator permits only `propext`, `Quot.sound` and `Classical.choice`. The packaging checks were automated and no separate human review of this snapshot is claimed.
