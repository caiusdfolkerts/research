# Sublattice resolutions and Betti preservation in all powers

The [Comparator configuration](comparator.json) selects **36 declarations** in
[Challenge.lean](source/Challenge.lean) and [Solution.lean](source/Solution.lean).
Fifteen express results of the [paper](paper.pdf). The other 21 support the
Koszul constructions, Rees homology and finite sums. The [declaration map](map.json)
lists both groups and identifies the source proofs.

| Paper | Selected conclusions |
| --- | --- |
| Theorem 1.1 | For a graph with a closed labelling, its binomial edge ideal and the displayed monomial ideal have equal ordinary graded Betti numbers in every positive power over every field. |
| Theorem 1.2 | The signed fine-degree multichain formula computes Betti numbers in all positive powers. The Rees Koszul homology algebra is generated in auxiliary degree one. |
| Proposition 2.2 | Sorting and predecessor relations give a monic Gröbner basis for the finite Rees presentation. |
| Theorem 4.1 | `RowCovers.theorem41` identifies ordinary powers with both symbolic powers and the intersection of powers of the minimal-cover coordinate primes. |
| Theorem 4.3 | The ideal identities hold for the specified initial ideal. For homogeneous deformations, ordinary Betti equality in the first power gives propagation in ordinary and compatible finer gradings and generation of Rees Koszul homology in auxiliary degree one. |
| Corollaries 5.1 and 5.2 | Strict supports give the grouped binomial expansion, polynomiality in each normalized integer degree and nonnegative forward differences. Projective dimension is nondecreasing and quotient depth is nonincreasing. These conclusions transfer under the first-power criterion. |
| Corollary 10.4 | `corollary104_characteristic_excess` gives the grouped expansion relative to characteristic zero, nonnegative coefficients and nonnegative forward differences. |
| Corollary 10.4 | `corollary104_field_independence` shows that the ordinary Betti table is field-independent for some positive power if and only if it is field-independent for every positive power. |

## Verification and scope

[Palomar’s mechanical check](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52360874089) passed on 28 December 2026 for
[the 36-declaration selection](https://github.com/caiusdfolkerts/research/commit/82eadf8343211c50211e8456b1ec0b01f7dfab7e).
This revision updates the documentation. Its verification is tracked by its own workflow.
The [November 19 preparation record](packaging/full33-provenance.json) concerns
an earlier 33-declaration selection.

[The original project guide](README.original.md) covers more of the paper.
The comparisons here are limited to the declarations in `comparator.json`.
