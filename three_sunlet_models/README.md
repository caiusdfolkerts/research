# Dimension and identifiability of three-sunlet models

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-three_sunlet_models.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-three_sunlet_models.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/three-sunlet-models/three-sunlet-models-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/main_dimension.lean#L155-L158) · [Result index](#main-results)

[Paper on my website](https://caiusfolkerts.com/research/papers/three-sunlet-models/)

This project contains the full Lean4 formalisation for all principal results in my paper *Dimension and identifiability of three-sunlet models*.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-20-000008 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-20-000008&version=1)). The entry covers the dimension formula (Theorem 1.1), generic identifiability (Theorem 4.2), rational reconstruction from the selected coordinates (Theorem 6.1), and the binary level-one network formula (Corollary 8.1).

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below.

| Paper result | Lean statements | Formal conclusion |
| --- | --- | --- |
| Theorem 1.1 | [`paper_theorem_1_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/main_dimension.lean#L105-L109), [`paper_theorem_1_1_original_coordinates`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/main_dimension.lean#L155-L158) | Dimension 5m−4 for every normalized Latin system of order m≥5, in every characteristic; the original group model is identified explicitly. |
| Theorem 2.3 | [`paper_theorem_2_3_literal`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/distinct_derangements.lean#L56-L64) | Dimension 3m+2c−2 for the stated two transitive families of c nonidentity derangements. |
| Theorem 4.2 | [`generic_unique_unordered_decomposition`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/verified_generic_conclusions.lean#L256-L268), [`normalized_generic_degree`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/verified_generic_conclusions.lean#L380-L383), [`normalizedGaloisUniversalEquiv`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/verified_generic_conclusions.lean#L800-L803), [`paper_theorem_4_2_algebraic_fibers`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/verified_model_fibers.lean#L406-L418), [`model_rational`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/verified_model_fibers.lean#L1136-L1139) | Generic unordered toric decomposition, normalized degree 2c² (c is the order of the loop abelianization), the stated character-wreath Galois group, full general five-family fibers, and rationality over Q. |
| Corollary 5.1 | [`paper_corollary_5_1_degree`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/verified_generic_conclusions.lean#L570-L573), [`paper_corollary_5_1_point_ambiguity`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/verified_model_fibers.lean#L1060-L1073) | Degree two and precisely the two literal normalized parameter points for prime-order nonassociative loops. |
| Theorem 6.1 | [`paper_theorem_6_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/verified_cyclic_paper.lean#L434-L442) | The literal 8m−12 coordinates and a rational inverse to their projection over Q, for every m≥6. |
| Theorem 7.1 | [`paper_theorem_7_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/arbitrary_orbit_classification.lean#L155-L161), [`paper_theorem_7_1_inverse_stable`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/orbit_models.lean#L1320-L1329) | The complete automorphism-orbit and inverse-stable-partition dimension classification, including both exceptional cases. |
| Corollary 7.4 | [`paper_corollary_7_4`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/cyclic_orbit_models.lean#L137-L143) | The cyclic orbit-model formula for every order n≥5 and every automorphism subgroup. |
| Corollary 8.1 | [`paper_corollary_8_1_unrestricted`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/three_sunlet_models/source/sunlet/verified_network_conclusion.lean#L2691-L2696) | The complete dimension formula for actual finite binary level-one graphs, with triangles and the two-leaf edge case. |
