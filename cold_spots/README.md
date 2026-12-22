# Universal Gaussian minima of Dₙ⁺

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-cold_spots.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-cold_spots.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/universal-gaussian-minima/universal-gaussian-minima-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L2327-L2337) · [Result index](#main-results)

[Paper on my website](https://caiusfolkerts.com/research/papers/universal-gaussian-minima/)

This project contains the full Lean4 formalisation for all principal results in my paper *Universal Gaussian minima of Dₙ⁺*.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-19-000011 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000011&version=1)). The entry covers the deep-hole minima of Gaussian lattice sums (Theorem 1.1), their extension to positive mixtures (Corollary 1.2), and the covering-radius table.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below.

| Manuscript result | Lean declarations |
|:---|:---|
| Theorem 1.1 | [`lattice_theorem_1_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L2327-L2337) |
| Theorem 3.1 | [`hyperbolic_geometric_mean_inequality_literal`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice002.lean#L3062-L3066); [`hyperbolic_geometric_mean_equality_literal_iff`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice002.lean#L3083-L3087) |
| Proposition 3.2 | [`theta_geometric_mean_inequality_literal`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice004.lean#L537-L541); [`theta_geometric_mean_equality_literal_iff`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice004.lean#L947-L951) |
| Theorem 3.3 | [`dPlusGaussian_minimum`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice004.lean#L1205-L1208); [`dPlusGaussian_eq_min_iff_paperHalfGrid`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice004.lean#L604-L607); [`gaussian_E8_minimum_iff_paper_families`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L1664-L1665) |
| Proposition 3.4 | [`dPlus_squared_covering_radius`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice003.lean#L1305-L1307); [`isDeepHole_dPlus_iff_paperHalfGrid`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice003.lean#L1549-L1550); [`isDeepHole_E8_iff_paper`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice004.lean#L2731-L2732) |
| Proposition 6.1 | [`rational_orthogonal_lattice_projection_transfer`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice008.lean#L2010-L2029) |
| Proposition 7.1 | [`lattice_diagonal_gluing`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice008.lean#L1312-L1329) |
| Theorem 6.2 and (26) | [`e7Dual_gaussian_minimum`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice004.lean#L1856-L1860); [`e7_covering_radius`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice004.lean#L1738-L1739); [`isE7DeepHole_iff_paper`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L1484-L1485) |
| Section 7, (28) and full root union | [`bw16_gaussian_minimum_literal`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice006.lean#L360-L365); [`bw16_deepHole_iff_root_union`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice006.lean#L1715-L1720); [`bw16_gaussian_equality_iff_root_union`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice006.lean#L1724-L1729) |
| Proposition 8.1 | [`eisenstein_cubic_identity`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L2673-L2680); [`eisenstein_product_minimum`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L2689-L2692); [`eisenstein_product_equality_iff`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L2700-L2704) |
| Section 8.3 and (32) | [`e6_gaussian_minimum`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice005.lean#L3145-L3149); [`e6_cold_spot_description`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice005.lean#L3480-L3481); [`e6_deep_hole_description`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice005.lean#L3486-L3487) |
| Introduction tables | [`lattice_covering_radius_table`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L2345-L2356); [`lattice_translation_class_table`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L2368-L2374) |
| Corollary 1.2 | [`lattice_corollary_1_2`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L2381-L2392); [`lattice_corollary_1_2_extended`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/paper_verification/lattice007.lean#L2255-L2271) |
| Affine-isometry orbits | [`dn_deep_holes_single_affine_orbit`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/coordinate_orbits.lean#L214-L217); [`e7_deep_holes_single_affine_orbit`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/e7_orbits.lean#L240-L243) |
| Affine Weyl orbit of E8 holes | [`e8_deep_holes_single_affine_weyl_orbit`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cold_spots/source/e8_orbits.lean#L433-L436) |
