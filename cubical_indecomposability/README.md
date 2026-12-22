# A counterexample to Smilansky’s conjecture

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-cubical_indecomposability.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-cubical_indecomposability.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/smilansky-counterexample/smilansky-counterexample-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_indecomposability/reading/cubical_indecomposability/main.lean#L56-L65) · [Result index](#main-results)

This project contains the full Lean4 formalisation for all principal results in my paper *A counterexample to Smilansky’s conjecture*.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `CubicalIndecomposability`.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1: the rational, full-dimensional cubical and indecomposable witness | [`theorem_one`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_indecomposability/reading/cubical_indecomposability/main.lean#L56-L65) |
| The exact face vector (144, 404, 390, 130) | [`face_vector`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_indecomposability/reading/cubical_indecomposability/face_realization.lean#L156-L158) |
| All parallel redrawings are homothetic | [`parallel_redrawings_homothetic`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_indecomposability/reading/cubical_indecomposability/redrawings.lean#L118-L119) |
| Arbitrary convex Minkowski summands are homothetic | [`minkowski_summands`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_indecomposability/reading/cubical_indecomposability/main.lean#L39-L44) |
| Lemma 2: the literal one-dimensional deformation-space criterion | [`lemma_two`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_indecomposability/reading/cubical_indecomposability/deformation_dimension.lean#L220-L226) |
| Lemma 3(i) | [`lemma_three_one`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_indecomposability/reading/cubical_indecomposability/elementary_redrawings.lean#L96-L100) |
| Lemma 3(ii) | [`Papers.Polytopes.redrawing_zero_of_two_neighbors`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_indecomposability/reading/cubical_indecomposability/neighbor_redrawings.lean#L77-L80) |
| Proposition 5: the full auxiliary block statement | [`Block.proposition_five`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_indecomposability/reading/cubical_indecomposability/block/main.lean#L35-L50) |
