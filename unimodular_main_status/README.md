# Primitive normal matroids and their integral bases

This entry covers Theorem 1.2 and Corollary 6.2 of Caius Folkerts,
[*Unimodular configurations and complete fans*](paper.pdf).

The matroid of the primitive facet normals of a deeply monotone polytope
is a direct sum of series-parallel networks. Its minors are series-parallel,
and every series-parallel matroid occurs as such a minor. The primitive
normals are uniformly unimodular. In particular, a full set of normals
independent over the reals gives a basis of the integral dual lattice.

The four principal results in [Challenge](lean/Challenge.lean) are
`Presentation.necessity_and_all_minors`, `Presentation.direct_sum_networks`,
`exact_minor_class` and `Presentation.primitive_facet_normals_uniform`, all
in the namespace `PalomarDeepMonotone`. The [Solution](lean/Solution.lean)
proves them using the accompanying development. [Comparator](comparator.json)
checks these statements and nine supporting declarations.

## Verification

Palomar's [mechanical verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/45937438762)
passed for commit `fc5fefb6eee3aa4a4e4c722e39c19f56200e3bff` on
27 November 2026. This revision updates the documentation and preflight
workflow. The Lean sources, theorem selection, toolchain and dependency
pins are unchanged. Each revision has its own verification run.

See [formalization.yaml](formalization.yaml) for provenance and scope.
The degree-one gluing theorem for complete fans is a separate result and
is outside this comparison.
