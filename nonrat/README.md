# A nonrational four-polytope with fifteen vertices

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-nonrat.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-nonrat.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/fifteen-vertex-nonrational-polytope/fifteen-vertex-nonrational-polytope-tex.zip) · [Paper page](https://caiusfolkerts.com/research/papers/fifteen-vertex-nonrational-polytope/) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/nonrat/Fifteen.lean#L64-L65) · [Result index](#main-results)

This project contains the Lean 4 formalisation of my paper *A nonrational four-polytope with fifteen vertices*. We construct a convex four-polytope with fifteen vertices whose face lattice can be realised over a subfield of the reals exactly when that field contains the square root of five.

## Verification

If you have Elan and Git installed, run these commands from this directory.

```sh
lake exe cache get
lake build
```

The default build checks the proofs and their axiom dependencies. See [Verification.lean](Verification.lean).

## Main results

| Result in the current manuscript | Lean declaration |
| --- | --- |
| Theorem 1.1. Existence and characterisation of the realisation fields | [`theoremOne`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/nonrat/Fifteen.lean#L64-L65) |
| Proposition 3.1. The explicit construction, its faces and the projected rays | [`propositionTwo`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/nonrat/Fifteen/Projection.lean#L86-L94), [`projected_rays`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/nonrat/Fifteen/PaperCoordinates.lean#L48-L51) |
| The explicit polytope has no rational realisation | [`not_rationallyRealizable`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/nonrat/Fifteen.lean#L73) |

## Palomar

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-26-000039 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000039&version=1)). The registered comparison checks the explicit fifteen-ray construction and its realisation-field criterion using [`explicitFifteenVertexField`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/nonrat/Solution.lean#L21-L25). [Palomar verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/45771504346)

The [Challenge module](Challenge.lean#L107) states the result for Comparator. It can be built separately with `lake build Challenge`.
