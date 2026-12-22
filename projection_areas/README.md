# Projection area matrices of rank at most three

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-projection_areas.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-projection_areas.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/coordinate-projection-areas/coordinate-projection-areas-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L536-L540) · [Result index](#main-results)

[Paper on my website](https://caiusfolkerts.com/research/papers/coordinate-projection-areas/)

This project contains the full Lean4 formalisation for all principal results in my paper *Projection area matrices of rank at most three*.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-20-000004 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-20-000004&version=1)). The entry covers rank-three nonapproximation (Theorem 1.1), boundary quartet compatibility, the escape and closure formulas, strict realization with a vertex bound, and the rank-at-most-three classification (Theorem 6.2).

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1.1: nonapproximation, with every four-coordinate restriction realized | [`ProjectionAreaPaper.positive_rank_three_obstruction`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L536-L540) |
| Proposition 2.3: compatibility with positivity only on the two boundary quartets | [`ProjectionAreaPaper.boundary_compatibility_of_local_positivity`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/additional_results.lean#L1765-L1784) |
| Corollary 2.4: at most three boundary quartets, with sharpness | [`ProjectionAreaMixedGeometry.boundary_quartets_bound_sharp`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L1609-L1615) |
| Corollary 2.4: unique partition into two and three labels | [`ProjectionAreaMixedGeometry.boundary_quartets_unique_extension`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L1593-L1597) |
| Corollary 2.4: any five selected labels in an arbitrary ambient dimension | [`ProjectionAreaPaper.selected_boundary_quartets_card_le_three`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L1628-L1632), [`selected_boundary_quartets_unique_extension`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L1648-L1654) |
| Corollary 2.5: exact nonrealizability | [`ProjectionAreaPaper.positive_rank_le_three_not_realizable`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L496-L498) |
| Proposition 3.2: prescribed widths and exact prism families | [`ProjectionAreaEscape.exists_prescribed_width_polytope_exact_prisms`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/projection_escape.lean#L2049-L2063) |
| §3, equation (4): the exact area formula | [`ProjectionAreaEscape.ExactPrism.coordinate_area_prism`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/projection_escape.lean#L2005-L2009) |
| Theorems 1.2 and 3.3: escape characterization | [`ProjectionAreaPaper.escapeCone_eq_divergingDiameterLimits`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/projection_escape.lean#L2126-L2127) |
| Theorems 1.2 and 3.3: closure identity | [`ProjectionAreaPaper.closure_realizationLocus_eq_union_escapeCone`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/projection_escape.lean#L2168-L2169) |
| Theorem 3.3: full-dimensional centrally symmetric polytope approximants | [`ProjectionAreaPaper.mem_escapeCone_iff_exists_full_dimensional_symmetric_sequence`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/projection_escape.lean#L2142-L2149) |
| Theorem 3.3: closedness of the escape cone | [`ProjectionAreaPaper.escapeCone_isClosed`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/projection_escape.lean#L2158) |
| Theorem 4.1: exact strict realization, arbitrary diameter, and actual vertex bound | [`ProjectionAreaStrict.strict_weighted_realization_with_vertex_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/projection_core.lean#L5072-L5084) |
| Theorem 1.2: the strict clause including low-dimensional zero data | [`ProjectionAreaStrict.strict_nonnegative_weighted_realization_with_vertex_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/projection_escape.lean#L2335-L2347) |
| Corollary 5.2: weighted metric obstruction, including vanishing weights | [`ProjectionAreaRankThree.PositiveHollowMatrix.weighted_triangles_obstruction`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/rank_three_algebra.lean#L510-L511) |
| Corollary 5.3: an open family of nonrealizable strict quartets | [`ProjectionAreaPaper.exists_open_nonrealizable_strict_quartets`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L867-L873) |
| Proposition 6.1: general zero-row reduction under the local spectral hypothesis | [`ProjectionAreaSpectralZero.local_spectral_zero_reduction`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L1985-L1994) |
| Theorem 6.2: the complete nonnegative rank-at-most-three classification | [`ProjectionAreaPaper.NonnegativeHollowMatrix.rank_at_most_three_classification`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L586-L588) |
