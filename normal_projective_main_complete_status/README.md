# Normal–projective equivalence and the exact cube bound

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-normal_projective.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-normal_projective.yml)

This project contains the full Lean4 formalisation for all principal results in my paper *Normal–projective equivalence and the exact cube bound*. I've included the paper as paper.pdf.

## Verification

On 19 November 2026, [Palomar run 44595956333](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/44595956333)
verified [commit `0d89eeda08ce`](https://github.com/caiusdfolkerts/research/commit/0d89eeda08cec430f698640c94676f16b061a346).
Comparator checked all 18 theorem targets in [the configuration](comparator.json),
including Corollary 7. Both NanoDa and Lean’s default kernel accepted the solution.
An earlier attempt failed while elaborating the final proof of Corollary 7.
The verified version uses explicit pointwise extensionality in that proof.

To build the project locally with Elan and Git, run the following in this directory.

```sh
lake exe cache get
lake build
```

## Main results

The table lists the principal results and their Lean declarations, including related
formulations in the source. The [Comparator configuration](comparator.json) gives
the precise selection. Declaration names use `NormalProjective` except where
another namespace is given.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1: PN classes are exactly the connected components of the affine quotient | `CanonicalModel.Realization.pnRelated_iff_same_component` |
| Lemma 4: local bound of at most `2d` moves | `normalized_matrix_local_word`, `CanonicalModel.Realization.local_word_neighbourhood` |
| Corollary 2: every simple convex 3-polytope is PN-unique | `simple_three_pn_unique`, `simple_three_presentations_pn`, `simple_three_faceOrderIso_pn` |
| Theorem 3: upper bound with separate projective and normal counts | `CubeUpper.every_cube_exact_word` |
| Theorem 3: upper bound from an arbitrary actual face-order isomorphism | `CubeUpper.every_cube_exact_word_of_faceOrderIso` |
| Theorem 3: lower bound for every cyclic member and every target cube labelling | `CubeTargetLabels.cyclic_to_geometric_cube_lower_bound` |
| Theorem 3: exact largest distance `2d - 3`, for every `d ≥ 2` | `CubeTargetLabels.geometric_largest_PN_distance` |
| Corollary 7, recognition of a labelled crosspolytope from paired segments | `PalomarNormalCorollary7.paired_segment_crosspolytope` |

The complete source retains `PolarCorrection.boundary_origin_counterexample` in
`source/normal_projective/polar_correction.lean` as an unselected boundary-hypothesis
check. It is not a recorded research result or a mathematical proof dependency
of the selected theorems. The original README is preserved in
`provenance/baseline-README.md`.

For Corollary 7, suppose the convex hull of the paired points has nonempty
interior and each open paired segment meets that interior. The theorem proves
that the labelling is injective and that the labelled points are precisely the
extreme points. The nonempty proper exposed faces are exactly the convex hulls
of nonempty subsets containing at most one label from each pair.
