# Normality and quadratic generation for smooth lattice polytopes

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-toric_quadratic_generation.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-toric_quadratic_generation.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/toric-quadratic-generation/toric-quadratic-generation-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/toric_quadratic_generation/source/toric_quadratic.lean#L50-L55) · [Result index](#main-results)

[Paper on my website](https://caiusfolkerts.com/research/papers/toric-quadratic-generation/)

This project contains the full Lean4 formalisation for all principal results in my paper *Normality and quadratic generation for smooth lattice polytopes*.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-19-000012 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000012&version=1)). The entry covers the integer decomposition property and quadratic generation (Theorem 1.1), and the polytope forms of the prescribed-parity and adjoint Minkowski results (Theorems 1.2 and 1.3).

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1.1 | [`ToricQuadratic.normal_and_quadratic`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/toric_quadratic_generation/source/toric_quadratic.lean#L50-L55) |
| Theorem 1.2, polytope form | [`ToricQuadratic.prescribed_parity`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/toric_quadratic_generation/source/toric_quadratic.lean#L60-L68) |
| Theorem 1.2, divisor form | [`ToricQuadratic.toric_paper_theorem_1_2`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/toric_quadratic_generation/source/toric_quadratic.lean#L107-L122) |
| Theorem 1.3, polytope form | [`ToricQuadratic.adjoint_decomposition`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/toric_quadratic_generation/source/toric_quadratic.lean#L74-L80) |
| Theorem 1.3, divisor form | [`ToricQuadratic.toric_paper_theorem_1_3`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/toric_quadratic_generation/source/toric_quadratic.lean#L128-L143) |
