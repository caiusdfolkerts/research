# Normality and quadratic generation for smooth lattice polytopes

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-toric_quadratic_generation.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-toric_quadratic_generation.yml)

[Paper on my website](https://caiusfolkerts.com/research/papers/toric-quadratic-generation/)

This project contains the full Lean4 formalisation for all principal results in my paper *Normality and quadratic generation for smooth lattice polytopes*. I've included the paper as paper.pdf.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-11-19-000012 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000012&version=1)). The entry covers the integer decomposition property and quadratic generation (Theorem 1.1), and the polytope forms of the prescribed-parity and adjoint Minkowski results (Theorems 1.2 and 1.3).

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1.1 | `ToricQuadratic.normal_and_quadratic` |
| Theorem 1.2, polytope form | `ToricQuadratic.prescribed_parity` |
| Theorem 1.2, divisor form | `ToricQuadratic.toric_paper_theorem_1_2` |
| Theorem 1.3, polytope form | `ToricQuadratic.adjoint_decomposition` |
| Theorem 1.3, divisor form | `ToricQuadratic.toric_paper_theorem_1_3` |
