# Volume polynomials and the Heine–Shephard problem

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-diagonal_mixed_volumes.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-diagonal_mixed_volumes.yml)

[Paper (PDF)](paper.pdf) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/diagonal_mixed_volumes/source/diagonal_mixed_volumes/all.lean#L14509-L14516) · [Result index](#main-results)

This project contains the Lean4 formalisation of the main characterization in my paper *Volume polynomials and the Heine–Shephard problem*.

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
| Theorem 1, sharp diagonal inequalities | [`polynomial_iff_sharp`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/diagonal_mixed_volumes/source/diagonal_mixed_volumes/all.lean#L14463-L14469) |
| Theorem 1, attainment and sufficiency of the full numerator | [`sharpConstant_attained`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/diagonal_mixed_volumes/source/diagonal_mixed_volumes/all.lean#L12819-L12822), [`mixedLocus_iff_full_sharp`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/diagonal_mixed_volumes/source/diagonal_mixed_volumes/all.lean#L12883-L12888) |
| Theorem 1, finite-grid bounds and convergence | [`geometric_grid_bracket`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/diagonal_mixed_volumes/source/diagonal_mixed_volumes/all.lean#L13999-L14002), [`geometric_grid_limits`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/diagonal_mixed_volumes/source/diagonal_mixed_volumes/all.lean#L14007-L14010), [`realizes_iff_upper_grid_tests`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/diagonal_mixed_volumes/source/diagonal_mixed_volumes/all.lean#L14019-L14024) |
| Enumerable rational characterization, including degree zero and zero variables | [`polynomial_iff`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/diagonal_mixed_volumes/source/diagonal_mixed_volumes/all.lean#L14509-L14516) |
