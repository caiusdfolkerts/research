# Indecomposable generalized permutahedra

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-graphical_zonotopes.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-graphical_zonotopes.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/graphical-zonotopes/graphical-zonotopes-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part023.lean#L900-L904) · [Result index](#main-results)

[Paper on my website](https://caiusfolkerts.com/research/papers/graphical-zonotopes/)

This project contains the full Lean4 formalisation for all principal results in my paper *Indecomposable generalized permutahedra*.

## Palomar

This formalisation has been independently verified with Palomar in 4 parts.

| Palomar entry | Results covered |
| --- | --- |
| [Main results](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-20-000007&version=1) | The path construction (Theorem 3.1), sharp direction bounds (Theorem 4.1), and the 3-tree classification (Theorem 6.1), as well as clique-book, multipartite, and lattice results. |
| [Consequences](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000025&version=1) | Book constructions and their dimension spectra, prescribed-coordinate criteria, lattice decompositions, and sharp lattice dilation for path joins and path cubes. |
| [Separator results](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000017&version=1) | Separator capacity (Lemma 5.1) and the positive-response gluing, extremality, and boundary-lift results of Theorem 5.4. |
| [Spectra](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000027&version=1) | The summand dimensions attained for 3-trees and partial 3-trees, including tree joins (Corollary 6.9), three-hub books, and the planar classification. |

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

Lake builds the bundled proofs in [`source/verified`](source/verified). The
[`verification` target](source/verification/check_1.lean) checks their axiom
dependencies. The files in [`reading`](reading) separate the same proofs by topic.

## Planar drawings

A dart is an oriented edge. To specify a drawing, one can give a simple arc for
each dart. Reversing a dart must preserve its arc as a set. No other vertex may
lie on the arc, and distinct edges may meet only at vertices. The equivalence
below preserves every arc as a set, so it also applies when the two orientations
use different parametrisations.

| Result | Lean declaration in `GraphicalZonotopes` |
| --- | --- |
| Drawings by simple arcs | [`HasPlaneDrawing`](source/verified/parts/part025.lean#L1670), [`PlaneDrawing.exists_isDrawing_iff_dartArcs`](source/verified/parts/part025.lean#L1684) |
| Straight-line drawings | [`HasPlaneStraightLineDrawing.hasPlaneDrawing`](source/verified/parts/part041.lean#L2012), [`PathDrawing.path_hasPlaneDrawing`](source/verified/parts/part041.lean#L2044) |
| Planar obstructions | [`HasPlaneDrawing.triangle_apex_separated`](source/verified/parts/part041.lean#L603), [`HasPlaneDrawing.no_complete_bipartite_three_three`](source/verified/parts/part041.lean#L719) |
| [Corollary 5.3](paper.pdf#page=19), planar 3-trees and stacked triangulations | [`paper_corollary_6_4`](source/verified/parts/part041.lean#L1598), [`paper_corollary_6_4_stacked`](source/verified/parts/part041.lean#L1610) |
| [Corollary 5.4](paper.pdf#page=19), dimensions of indecomposable summands | [`paper_corollary_6_5`](source/verified/parts/part041.lean#L1636) |

## Supplementary subdivision theorem

[`PlaneDrawing.exists_subdivision`](source/verified/subdivision.lean#L511)
extends the drawing criterion to simple paths with finitely many interior contact
times on each edge. Cut at every contact, then insert one extra point in each
gap. Even when two paths meet repeatedly, no two pieces have the same pair of
ends. The resulting finite simple graph has a plane drawing. The pieces labelled
by each original edge cover exactly its trace. Contacts may be tangential and
more than two edges may meet. This subdivides the traces, with coincident
endpoints identified. All vertex positions, even isolated ones, are retained.

This theorem was developed with [Crossing inequalities](https://github.com/caiusdfolkerts/crossing-inequalities).
It supplements the paper and falls outside the four Palomar entries above.
The two projects also share generalizations of the proofs about projected
segments, transitions along paths and degrees in cliques. The original paper
statements are unchanged. See the [reading copy](reading/papers/graphical_zonotopes/planar_subdivision.lean).

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `GraphicalZonotopes`.

| Paper result | Lean statement |
| --- | --- |
| **Theorem 3.1**, p. 8 | [`Path.principal_path_theorem`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part019.lean#L1463), [`Path.PrincipalPathClaim`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part019.lean#L1447-L1459) |
| **Theorem 4.1**, p. 11 | [`sharp_direction_bounds`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part023.lean#L1003) ([`SharpDirectionBounds`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part023.lean#L988-L999)), [`direction_bounds_polytopal`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part023.lean#L900-L904) |
| **Lemma 5.1**, p. 15 | [`Separator.induced_separator_capacity_finite`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part014.lean#L564-L572) |
| **Theorem 5.4**, p. 18 | [`Separator.positive_response_gluing_finite`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part014.lean#L653-L665), [`Separator.PositiveResponseGluingConclusion`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part014.lean#L609-L624), [`Separator.assembled_boundary_lift_transfer`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part014.lean#L596-L602) |
| **Theorem 6.1**, p. 22 | [`threeTree_classification_polytopal`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part023.lean#L2253-L2265), [`threeTree_classification_literal`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part008.lean#L2401-L2409), [`admissible_threeTree_lattice_witness`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part008.lean#L2419-L2427), [`admissible_threeTree_construction`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/graphical_zonotopes/source/verified/parts/part007.lean#L1038-L1045) |
