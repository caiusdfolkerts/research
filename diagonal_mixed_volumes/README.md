# Volume polynomials and the Heine–Shephard problem

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-diagonal_mixed_volumes.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-diagonal_mixed_volumes.yml)

This project contains the Lean4 formalisation of the main characterization in my paper *Volume polynomials and the Heine–Shephard problem*. I've included the paper as paper.pdf.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Here's a guide to help you navigate this repo! The table below lists the Lean4 declarations for the characterization. Note declaration names use `Diagonal.Geometry`.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1, sharp diagonal inequalities | `polynomial_iff_sharp` |
| Theorem 1, attainment and sufficiency of the full numerator | `sharpConstant_attained`, `mixedLocus_iff_full_sharp` |
| Theorem 1, finite-grid bounds and convergence | `geometric_grid_bracket`, `geometric_grid_limits`, `realizes_iff_upper_grid_tests` |
| Enumerable rational characterization, including degree zero and zero variables | `polynomial_iff` |

For positive degree and at least one variable, recognition uses nonnegative mixed entries and the enumerated rational quadratic inequalities. In degree zero the polynomial must equal 1. In positive degree with zero variables it must equal 0.

The grid theorems bound the sharp constants using geometric mixed volumes of lattice polytopes and prove convergence. The executable rational enumerator has its own compared recognition theorem. The paper also describes an exact rational calculation of the finite grid bounds. The comparison does not identify the output of an exact rational grid evaluator with those geometric bounds.
