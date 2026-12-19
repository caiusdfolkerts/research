# The Heine–Shephard problem

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/palomar.yml?branch=palomar%2Fvolume_polynomials_status_revised&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/palomar.yml?query=branch%3Apalomar%2Fvolume_polynomials_status_revised)

This branch contains the revised [Lean4 formalisation](volume_polynomials_status/) of my paper [*The Heine–Shephard problem*](volume_polynomials_status/paper.pdf). The project is prepared as an update to [PALOMAR-2026-11-20-000005](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-20-000005).

## Verification

With Elan and Git installed, run the following commands from this directory.

```sh
cd volume_polynomials_status
lake exe cache get
lake build
```

## Main results

The [table of results](volume_polynomials_status/README.md#main-results) links each paper result to the corresponding Lean4 declaration. The [statement index](volume_polynomials_status/reading/Index.md) also links the paper pages, [Comparator targets](volume_polynomials_status/comparator.json) and underlying proofs.

For the scope of this revision, AI assistance with the formalisation and the sources of supporting code, see [formalization.yaml](volume_polynomials_status/formalization.yaml). The badge reports mechanical preflight. Registration is a separate step.
