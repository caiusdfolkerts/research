# A rank-three obstruction to prescribed projection volumes

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-rank_three_projection_volumes.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-rank_three_projection_volumes.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/rank-three-projection-volumes/rank-three-projection-volumes-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/combined.lean#L1968-L1983) · [Result index](#main-results)

[Paper on my website](https://caiusfolkerts.com/research/papers/rank-three-projection-volumes/)

This project contains the full Lean4 formalisation for all principal results in my paper *A rank-three obstruction to prescribed projection volumes*.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-19-000024 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000024&version=1)). The entry covers the rank-three obstruction (Theorem 1.1) and the compactification by marked segments, including its affine-dimension bound (Theorem 3.1).

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `RankThreeProjection`.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1.1, all conclusions | [`theorem11`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/combined.lean#L1968-L1983) |
| Theorem 1.1 in canonical Euclidean coordinates | [`theorem11_euclidean`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/combined.lean#L2014-L2029) |
| Rank-three exclusion from the actual closure | [`rank_three_projection_exclusion`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/combined.lean#L1960-L1962) |
| Direct limit statement for strict counterexamples | [`rank_three_limit_strict_counterexamples`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/combined.lean#L1990-L1992) |
| Nonempty open family in every dimension at least five | [`exists_open_counterexamples`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/combined.lean#L2004-L2007) |
| Proposition 4.2, with full-dimensional rigidity supplied | [`full_dimensional_obstruction`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/combined.lean#L1907-L1912) |
| Theorem 3.1, closure formula for every `1 ≤ k < n` | [`theorem31`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/compactification.lean#L4362-L4364) |
| Theorem 3.1 with the exact affine-dimension bound | [`theorem31_with_dimension`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/compactification.lean#L4375-L4379) |
| Replacement of every marked representation with the dimension bound | [`theorem31_renormalize_dimension`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/compactification.lean#L4385-L4388) |
| Theorem 3.1 with Euclidean bodies, volumes, and dimension | [`theorem31_euclidean`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/compactification.lean#L5515-L5519) |
| Theorem 3.1 with unrestricted Euclidean representations | [`theorem31_euclidean_closure`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/compactification.lean#L5496-L5500) |
| Replacement of every Euclidean representation with the dimension bound | [`theorem31_euclidean_renormalize_dimension`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/compactification.lean#L5535-L5540) |
| Signature as positive, negative, and zero diagonal counts | [`signature_iff_diagonal_sign_counts`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/rank_three_projection_volumes/source/development/compactification.lean#L5577-L5584) |
