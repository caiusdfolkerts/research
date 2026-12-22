# Explicit nonpolytopal Bier spheres

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-bier.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-bier.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/bier-spheres/bier-spheres-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/nonpolytopal_examples.lean#L38-L41) · [Result index](#main-results)

This project contains the full Lean4 formalisation for all principal results in my paper *Explicit nonpolytopal Bier spheres*.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `Bier`.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1, principal example | [`principal_example`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/nonpolytopal_examples.lean#L38-L41) |
| Theorem 1 and §4.1, removing the ghost | [`all_labels_example`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/isolated_nonpolytopal.lean#L31-L35) |
| Theorem 1 and §4.2, self-dual input | [`self_dual_example`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/nonpolytopal_examples.lean#L108-L113) |
| Theorem 1 and §4.3, input dimension three | [`three_dimensional_example`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/nonpolytopal_examples.lean#L56-L61) |
| Theorem 2, fixed positive face cardinality | [`ghost_signRank_bound_fixedCard`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/obstruction.lean#L73-L79) |
| Theorem 2, arbitrary face cardinalities | [`ghost_signRank_bound_arbitrary`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/obstruction.lean#L87-L93) |
| Lemma 3 | [`exists_core_schur_realization`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/obstruction.lean#L21-L29) |
| Lemma 4 | [`paddedPrincipalInverse_span_finrank`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/padded_inverse_span.lean#L267-L270) |
| Forster [2, Theorem 2.2] | [`Forster.signRank_spectral`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/forster/operator_norm.lean#L53-L55) |
| Hadamard column restriction | [`Forster.hadamard_columnRestriction_signRank`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/forster/hadamard.lean#L59-L61) |
| Bier sphere theorem [1] | [`Complex.bier_isSphere`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/sphere.lean#L62-L63) |
| Exact all-sign matrix rank | [`allColumnSigns_signRank`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/all_signs.lean#L72) |
| Final paragraph of §4.3 | [`general_allSign_construction_unrestricted`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/bier/source/bier/general_construction.lean#L6-L14) |
