# Convex bodies determined by mixed volumes

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-mixed_volume_shape_forcing.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-mixed_volume_shape_forcing.yml)

This project contains the Lean4 formalisation of the main results in my paper *Convex bodies determined by mixed volumes*. I've included the paper as paper.pdf.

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
| Theorem 1.1, shape forcing, planar area series, and cubic coefficient | `PalomarVolumePolynomials.shape_forcing` |
| Existence of a volume polynomial with no semialgebraic realization | `Holonomy.exists_no_semialgebraic_realization` |
| Theorem 3.3, unique forced body | `Holonomy.existsUnique_forced_body` |
| Theorem 3.3, Minkowski series | `Holonomy.forcedBody_eq_minkowski_series` |
| Theorem 3.3, natural boundary and rational Taylor coefficients | `Holonomy.theorem_7_3_analytic` |
| Theorem 3.3, transcendence | `Holonomy.theorem_7_3_transcendentalRatFunc` |

The compared statement identifies the planar Lebesgue area of the normalized forced set with the sine series and with the ordinary coefficient of the monomial with two copies of A and one copy of E₃. In the paper’s mixed-volume normalization this coefficient is 3m_AAE₃.
