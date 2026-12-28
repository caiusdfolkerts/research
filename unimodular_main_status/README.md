# Unimodular configurations and complete fans

This comparison covers Theorems 1.1, 1.2 and 3.1 and Corollary 6.2 in
[Caius Folkerts's paper](paper.pdf). The [Challenge](lean/Challenge.lean)
states the results and the [Solution](lean/Solution.lean) connects them to
the accompanying proofs. [Comparator](comparator.json) checks the eight
principal declarations below and eighteen supporting declarations.

## Complete fans

In the namespace `PalomarFans.AllowedBlocks`, the equation for every
oriented facet requires cancellation across that facet. The remaining
equation fixes the covering multiplicity at a generic direction.

* `theorem_3_1` identifies the nonnegative integral solutions of this
  system with the maximal-cone indicators of complete fans on the given rays.
* `theorem_3_1_zero_one` gives the coefficient bound.
* `signed_degree_independent` shows that the choice of generic direction
  does not affect the degree of a signed cycle.
* `theorem_1_1_connectivity` connects any pair of fans by primitive integer
  moves, using only full cones from the two endpoints.

## Primitive facet normals

In the namespace `PalomarDeepMonotone`, the ambient lattice and its dual
are part of the geometric data.

* `Presentation.necessity_and_all_minors` establishes the series-parallel
  property for the normal matroid of a deeply monotone polytope and its minors.
* `Presentation.direct_sum_networks` identifies the component restrictions
  as cycle matroids of series-parallel networks.
* `exact_minor_class` also proves the converse realization statement.
* `Presentation.primitive_facet_normals_uniform` proves that every full
  independent selection of primitive facet normals is an integral basis
  of the dual lattice.

## Verification and scope

The two groups passed mechanical verification separately at
[2e586a9](https://github.com/caiusdfolkerts/research/tree/2e586a9f9f46c97016625586e35cd52e92a1a8ab/unimodular_status)
and [fc5fefb](https://github.com/caiusdfolkerts/research/tree/fc5fefb6eee3aa4a4e4c722e39c19f56200e3bff/unimodular_main_status).
The combined project has its own full preflight workflow.
See [formalization.yaml](formalization.yaml) for provenance and scope.
