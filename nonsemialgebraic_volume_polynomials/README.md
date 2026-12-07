# Nonsemialgebraicity of volume polynomials

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-nonsemialgebraic_volume_polynomials.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-nonsemialgebraic_volume_polynomials.yml)

This project contains the Lean4 formalisation of the main results in my paper *Nonsemialgebraicity of volume polynomials*. I've included the paper as paper.pdf.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `VolumePolynomials`.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1.1, sharp threshold | `Main.semialgebraicity_iff` |
| Theorem 1.1, full-dimensional polytopes | `Main.polytope_locus_not_semialgebraic` |
| Theorem 5.5, logarithmic boundary gap | `PlanarInteraction.normalized_threshold_gap` |
| Proposition A.1, two-body realization | `BinarySimplex.appendix_A_realization_iff` |
