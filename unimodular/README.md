# Unimodular configurations and complete fans

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-unimodular.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-unimodular.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/unimodular-fans/unimodular-fans-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/unimodular/main_fan_theorems.lean#L23-L29) · [Result index](#main-results)

This project contains the full Lean4 formalisation for the principal results in my paper *Unimodular configurations and complete fans*. I’m still working on the remaining results, which I expect to be ready in a few days.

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
| Theorem 1.1 / Theorem 3.1: complete fans, zero-one coefficients and connectivity | [`Unimodular.AllowedBlocks.theorem_3_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/unimodular/main_fan_theorems.lean#L23-L29), [`theorem_3_1_zero_one`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/unimodular/main_fan_theorems.lean#L34-L40), [`theorem_1_1_connectivity`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/unimodular/fan_connectivity.lean#L130-L139) |
| Theorem 1.2: original-lattice normal matroid and connected series-parallel components | [`Unimodular.OriginalSmoothReflexivePresentation.theorem_1_2_original_lattice_direct_sum_networks`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/continuation/geometry/original_polytope_networks.lean#L65-L81) |
| Exact minor class and cubical realisation | [`Unimodular.SeriesParallel.groundSeriesParallel_iff_normalMatroid_minor`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/unimodular/series_parallel_classification.lean#L52-L59), [`groundSeriesParallel_cubical_realization`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/unimodular/series_parallel_classification.lean#L96-L109) |
| Proposition 5.1: explicit eight-dimensional R₁₀ example | [`Unimodular.ExplicitR10.proposition_5_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/continuation/r10/proposition51.lean#L30-L40) |
| Proposition 6.10: graphic section rings over arbitrary fields | [`Unimodular.GraphicSectionRing.OriginalLattice.AllFields.theorem_6_10_arbitrary_lattice`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/continuation/geometry/original_graphic_all_fields.lean#L277-L288) |
| Theorem 7.1: sharp ray bound and equality | [`Unimodular.ActualFanTheorems.theorem_7_1_bound_and_equality`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/continuation/runtime/type_a_recovered.lean#L381-L388) |
| A₃ enumeration: 729 complete fans, 603 projective and 126 nonprojective | [`Unimodular.LiteralRootCoordinates.a3_literal_complete_fan_count`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/recovery/unimodular/prior_extensions/literal_root_coordinates.lean#L174-L175), [`Unimodular.LiteralA3Projectivity.literal_lattice_projective_fan_count`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/recovery/unimodular/prior_extensions/literal_a3_projectivity.lean#L145-L146), [`literal_nonprojective_fan_count`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/unimodular/source/continuation/geometry/literal_a3_counts.lean#L28-L29) |
