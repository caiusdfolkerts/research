# Face numbers of cubical polytopes

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-cubical_lower_bound.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-cubical_lower_bound.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/cubical-polytopes/cubical-polytopes-tex.zip) · Lean [Edges](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/main.lean#L25-L27) · [Faces](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/face_bounds.lean#L83-L87) · [Facets](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/face_bounds.lean#L106-L109) · [Result index](#main-results)

[Paper on my website](https://caiusfolkerts.com/research/papers/cubical-polytopes/)

This project contains the Lean 4 formalisation of the lower bounds and their sharpness for stacked cubical polytopes in the [bundled manuscript](paper.pdf). The expanded manuscript on my website also proves the converse equality characterization and the dimension-seven cone result; these additions are not covered by the formalisation here.

This formalisation has been independently verified with Palomar ([PALOMAR-2026-12-06-000027 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000027&version=1)). The entry covers the v9 manuscript’s edge bound (Theorem 1.1), higher-face bounds, equality for stacked cubical polytopes, and the strengthened edge bound for closed bipartite cubical homology manifolds.

## Verification

If you have Elan and Git installed, run below commands from this directory. If not, you'll have to install them first!

```sh
lake exe cache get
lake build
```

## Main results

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1, `d ≥ 3` | [`IsCubical.edge_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/main.lean#L25-L27), [`IsCubical.edge_bound_nat`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/main.lean#L13-L15) |
| Theorem 1, strengthened, `d ≥ 4` | [`IsCubical.strengthened_edge_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/main_higher.lean#L57-L61), [`IsCubical.strengthened_edge_bound_nat`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/main_higher.lean#L29-L33) |
| Bipartition for convex cubical `d ≥ 3` | [`IsCubical.bipartite`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/cube_face_geometry.lean#L138-L139) |
| Lemma 2 | [`IsCubical.generic_local_propagation`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/generic_theorems.lean#L91-L97) |
| Proposition 3 | [`IsCubical.generic_facet_determination`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/generic_theorems.lean#L103-L113) |
| Corollary 4, all finite cubical PL spheres in the stated range | [`cubical_pl_lower_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/pl/lower_bound.lean#L128-L133), [`strengthened_edge_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/pl/lower_bound.lean#L100-L104) |
| Corollary 5, every `1 ≤ i ≤ d−2`, `d ≥ 3` | [`IsCubical.face_lower_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/face_bounds.lean#L83-L87) |
| Corollary 5, facets | [`IsCubical.facet_lower_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/face_bounds.lean#L106-L109) |
| Final strengthened face/facet formulas | [`IsCubical.strengthened_face_lower_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/face_bounds.lean#L131-L137), [`IsCubical.strengthened_facet_lower_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/face_bounds.lean#L165-L171) |
| Complete cube f-vector and equality cases | [`standardCube_faceNumber`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/cube_enumerations.lean#L31-L32), [`standardCube_face_equality`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/cube_enumerations.lean#L68-L71), [`standardCube_facet_equality`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/cube_enumerations.lean#L79-L82) |
| Stacking preserves cubicality | [`FacetStacking.isCubical`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/stacking_cubical.lean#L19-L20), [`IsStackedCubical.isCubical`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/stacking_cubical.lean#L82-L83) |
| Every finite realized stacking sequence attains the bounds | [`IsStackedCubical.edge_equality_real`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/stacking_sharpness_real.lean#L17-L19), [`IsStackedCubical.face_equality_real`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/stacking_sharpness_real.lean#L31-L34), [`IsStackedCubical.facet_equality_real`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/cubical_lower_bound/source/cubical/polytope/stacking_sharpness_real.lean#L51-L54) |
