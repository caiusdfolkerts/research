# A volume polynomial with no semialgebraic realisation

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-mixed_volume_shape_forcing.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-mixed_volume_shape_forcing.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/convex-bodies-determined-by-mixed-volumes/convex-bodies-determined-by-mixed-volumes-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/mixed_volume_shape_forcing/reading/volume_polynomials/main_shape.lean#L57-L60) · [Result index](#main-results)

This project contains the Lean4 formalisation of the main results in my paper *A volume polynomial with no semialgebraic realisation*.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `VolumePolynomials`.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1.1, shape forcing | [`Main.shape_forcing`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/mixed_volume_shape_forcing/reading/volume_polynomials/main_shape.lean#L91-L117) |
| Existence of a volume polynomial with no semialgebraic realization | [`Holonomy.exists_no_semialgebraic_realization`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/mixed_volume_shape_forcing/reading/volume_polynomials/main_shape.lean#L57-L60) |
| Theorem 3.3, unique forced body | [`Holonomy.existsUnique_forced_body`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/mixed_volume_shape_forcing/reading/volume_polynomials/theorem73.lean#L46-L48) |
| Theorem 3.3, Minkowski series | [`Holonomy.forcedBody_eq_minkowski_series`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/mixed_volume_shape_forcing/reading/volume_polynomials/theorem73.lean#L29-L32) |
| Theorem 3.3, natural boundary and rational Taylor coefficients | [`Holonomy.theorem_7_3_analytic`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/mixed_volume_shape_forcing/reading/volume_polynomials/theorem73.lean#L72-L79) |
| Theorem 3.3, transcendence | [`Holonomy.theorem_7_3_transcendentalRatFunc`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/mixed_volume_shape_forcing/reading/volume_polynomials/theorem73.lean#L88-L91) |
