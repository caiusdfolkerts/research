# Indecomposable generalized permutahedra

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-graphical_zonotopes.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-graphical_zonotopes.yml)

[Paper on my website](https://caiusfolkerts.com/research/papers/graphical-zonotopes/)

This project contains the full Lean4 formalisation for all principal results in my paper *Indecomposable generalized permutahedra*. I've included the paper as paper.pdf.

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

## Main results

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `GraphicalZonotopes`.

| Paper result | Lean statement |
| --- | --- |
| **Theorem 3.1**, p. 8 | `Path.principal_path_theorem`, `Path.PrincipalPathClaim` |
| **Theorem 4.1**, p. 11 | `sharp_direction_bounds`, `direction_bounds_polytopal` |
| **Lemma 5.1**, p. 15 | `Separator.induced_separator_capacity_finite` |
| **Theorem 5.4**, p. 18 | `Separator.positive_response_gluing_finite`, `Separator.PositiveResponseGluingConclusion`, `Separator.assembled_boundary_lift_transfer` |
| **Theorem 6.1**, p. 22 | `threeTree_classification_polytopal`, `threeTree_classification_literal`, `admissible_threeTree_lattice_witness`, `admissible_threeTree_construction` |
