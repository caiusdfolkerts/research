# The minimum number of vertices of a conditionally decomposable polytope

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-conditional_decomposability.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-conditional_decomposability.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/conditional-decomposability/conditional-decomposability-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/conditional_decomposability/source/consolidated_dev/conditional_complete_integration.lean#L7832-L7836) · [Result index](#main-results)

[Paper on my website](https://caiusfolkerts.com/research/papers/conditional-decomposability/)

This project contains the full Lean4 formalisation for all principal results in my paper *The minimum number of vertices of a conditionally decomposable polytope*.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-19-000010 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000010&version=1)). The entry covers the sharp vertex threshold (Theorem 1), examples attaining it in every dimension, and determination of decomposability by the face lattice below the threshold.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `Papers.Polytopes`.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1: universal lower bound and all-dimensional attainment | [`conditional_decomposability_sharp`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/conditional_decomposability/source/consolidated_dev/conditional_complete_integration.lean#L7832-L7836) |
| The literal least vertex count | [`conditional_vertex_count_isLeast`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/conditional_decomposability/source/consolidated_dev/conditional_complete_integration.lean#L7845-L7847) |
| Decomposability below the threshold is determined by the face lattice | [`decomposability_determined_by_face_lattice_below_threshold`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/conditional_decomposability/source/consolidated_dev/conditional_complete_integration.lean#L7782-L7786) |
| Decomposability is simultaneous in face-equivalent realizations below the threshold | [`decomposable_iff_of_face_iso_below_threshold`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/conditional_decomposability/source/consolidated_dev/conditional_complete_integration.lean#L7799-L7803) |
| Sharp examples in every dimension | [`conditional_decomposability_attainment`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/conditional_decomposability/source/consolidated_dev/conditional_upper_canonical.lean#L2835-L2837) |
