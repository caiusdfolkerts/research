# Universal cold spots of E8 and related lattices

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-cold_spots.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-cold_spots.yml)

[Paper on my website](https://caiusfolkerts.com/research/papers/lattice-cold-spots/)

The research index lists this work as [Universal Gaussian minima](https://caiusfolkerts.com/research/papers/universal-gaussian-minima/).

This project contains the full Lean4 formalisation for all principal results in my paper *Universal cold spots of E8 and related lattices*. I've included the paper as paper.pdf.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-19-000011 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000011&version=1)). The entry covers the deep-hole minima of Gaussian lattice sums (Theorem 1.1), their extension to positive mixtures (Corollary 1.2), and the covering-radius table.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below.

| Manuscript result | Lean declarations |
|:---|:---|
| Theorem 1.1 | `lattice_theorem_1_1` |
| Theorem 3.1 | `hyperbolic_geometric_mean_inequality_literal`; `hyperbolic_geometric_mean_equality_literal_iff` |
| Proposition 3.2 | `theta_geometric_mean_inequality_literal`; `theta_geometric_mean_equality_literal_iff` |
| Theorem 3.3 | `dPlusGaussian_minimum`; `dPlusGaussian_eq_min_iff_paperHalfGrid`; `gaussian_E8_minimum_iff_paper_families` |
| Proposition 3.4 | `dPlus_squared_covering_radius`; `isDeepHole_dPlus_iff_paperHalfGrid`; `isDeepHole_E8_iff_paper` |
| Proposition 6.1 | `rational_orthogonal_lattice_projection_transfer` |
| Proposition 7.1 | `lattice_diagonal_gluing` |
| Theorem 6.2 and (26) | `e7Dual_gaussian_minimum`; `e7_covering_radius`; `isE7DeepHole_iff_paper` |
| Section 7, (28) and full root union | `bw16_gaussian_minimum_literal`; `bw16_deepHole_iff_root_union`; `bw16_gaussian_equality_iff_root_union` |
| Proposition 8.1 | `eisenstein_cubic_identity`; `eisenstein_product_minimum`; `eisenstein_product_equality_iff` |
| Section 8.3 and (32) | `e6_gaussian_minimum`; `e6_cold_spot_description`; `e6_deep_hole_description` |
| Introduction tables | `lattice_covering_radius_table`; `lattice_translation_class_table` |
| Corollary 1.2 | `lattice_corollary_1_2`; `lattice_corollary_1_2_extended` |
| Affine-isometry orbits | `dn_deep_holes_single_affine_orbit`; `e7_deep_holes_single_affine_orbit` |
| Affine Weyl orbit of E8 holes | `e8_deep_holes_single_affine_weyl_orbit` |
