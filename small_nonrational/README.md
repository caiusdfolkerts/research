# Small nonrational four-polytopes

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-small_nonrational.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-small_nonrational.yml)

[Paper on my website](https://caiusfolkerts.com/research/papers/nonrational-four-polytopes/)

This project contains the full Lean4 formalisation for all principal results in my paper *Small nonrational four-polytopes*. I've included the paper as paper.pdf.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-19-000009 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000009&version=1)). The entry covers the realization fields of the seventeen-vertex example (Theorem 1), its nonrationality, and preservation of realization fields and density of rational realizations under simple-vertex deletion (Theorem 3).

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `Papers.SmallNonrational`.

| Paper result | Lean declaration | Conclusion |
| --- | --- | --- |
| Theorem 1 | `theoremOne` | A seventeen-vertex four-polytope realizable over a real subfield exactly when that field contains √5. |
| Theorem 2 | `theoremTwo` | Every four-polytope with at most ten vertices is rationally realizable. |
| Theorem 3 | `theoremThree` | Simple-vertex deletion preserves the intrinsic deleted type, realization fields and rational density, in every dimension under the paper’s hypotheses. |
| Corollary 4 | `corollaryFour` | Every eleven-vertex four-polytope with a simple vertex is rationally realizable. |
| Proposition 7 | `propositionSeven` | The incidence and height reconstruction criterion gives density of the whole combinatorial type. |
| Proposition 8 | `propositionEight_i`, `propositionEight_ii`, `propositionEight_iii` | The three density criteria, including the global conclusion from one realization admitting at most eight relation rows. |
| Proposition 9 | `propositionNine` | Every residual ten-vertex type satisfies the projection criterion or is an explicit Appendix B alternative. |
| Lemma 11 | `lemmaEleven` | The full rank-four rational-density classification, with its golden exception. |
| Lemma 12 | `lemmaTwelve` | Rational approximation of multiaffine zeros, including singular original zeros. |
| Vertex bounds | `seventeenVertexNonrational`, `nonrationalVertexLowerBound`, `vertexBounds`, `minimumVertexBounds` | Existence and attainment of the minimum, with 11 ≤ N ≤ 17. |
