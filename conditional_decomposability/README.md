# On conditionally decomposable polytopes

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-conditional_decomposability.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-conditional_decomposability.yml)

[Paper on my website](https://caiusfolkerts.com/research/papers/conditional-decomposability/)

This project contains the full Lean4 formalisation for all principal results in my paper *On conditionally decomposable polytopes*. I've included the paper as paper.pdf.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-19-000010 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000010&version=1)). The entry covers the sharp vertex threshold (Theorem 1), examples attaining it in every dimension, and determination of decomposability by the face lattice below the threshold.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `Papers.Polytopes`.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1: universal lower bound and all-dimensional attainment | `conditional_decomposability_sharp` |
| The literal least vertex count | `conditional_vertex_count_isLeast` |
| Decomposability below the threshold is determined by the face lattice | `decomposability_determined_by_face_lattice_below_threshold` |
| Decomposability is simultaneous in face-equivalent realizations below the threshold | `decomposable_iff_of_face_iso_below_threshold` |
| Sharp examples in every dimension | `conditional_decomposability_attainment` |
