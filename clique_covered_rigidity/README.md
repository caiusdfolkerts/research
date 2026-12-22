# Generic rigidity of clique-covered graphs in three dimensions

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-clique_covered_rigidity.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-clique_covered_rigidity.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/clique-covered-rigidity/clique-covered-rigidity-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/clique_covered_rigidity/source/consolidated/rigidity_main_recovery01.lean#L11601-L11604) · [Result index](#main-results)

This project contains the full Lean4 formalisation for all principal results in my paper *Generic rigidity of clique-covered graphs in three dimensions*.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `Papers.Rigidity`.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1.1 | [`sixConnected_k4Covered_rigid`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/clique_covered_rigidity/source/consolidated/rigidity_main_recovery01.lean#L11601-L11604) |
| Corollary 1.2, edge cover | [`sixConnected_rigidSubgraphCovered_rigid`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/clique_covered_rigidity/source/consolidated/rigidity_main_recovery01.lean#L11616-L11619) |
| Corollary 1.2, completion | [`rigidCluster_completion_sixConnected_rigid`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/clique_covered_rigidity/source/consolidated/rigidity_main_recovery01.lean#L11621-L11624) |
| Theorem 5.1, all three clauses | [`PairPinGraph.defect_theorem_at_algebraicallyGeneric_pins`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/clique_covered_rigidity/source/consolidated/rigidity_combined02.lean#L20834-L20840) |
| Theorem 5.1, maximum-rank form | [`PairPinGraph.defect_at_maximal_rank_pins`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/clique_covered_rigidity/source/consolidated/rigidity_combined02.lean#L20929-L20935) |
| Sharpness of six-connectivity | [`fiveConnected_k4Covered_flexible_exists`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/clique_covered_rigidity/source/consolidated/rigidity_main_recovery01.lean#L12532-L12535) |
| Lemma 2.1, literal uniform priorities | [`SupportedCode.uniform_priority_expectation_le_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/clique_covered_rigidity/source/consolidated/rigidity_priority_expectation01.lean#L241-L244) |
| Lemma 2.1, equality examples | [`SupportedCode.exists_code_attaining_uniform_priority_bound`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/clique_covered_rigidity/source/consolidated/rigidity_priority_expectation01.lean#L252-L257) |
