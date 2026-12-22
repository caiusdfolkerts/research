# Rank formulas for homological shifts of polymatroidal ideals

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-homological_shifts.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-homological_shifts.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/polymatroidal-homological-shifts/polymatroidal-homological-shifts-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17186-L17189) · [Result index](#main-results)

This project contains the full Lean4 formalisation for all principal results in my paper *Rank formulas for homological shifts of polymatroidal ideals*.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `FourPapers.Homological`.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1.1, stabilization and generation | [`theorem_1_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17163-L17166), [`theorem_1_1_twisted`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17170-L17174), [`theorem_1_1_generation`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17178-L17180) |
| Theorem 1.2, exact rank and canonicality | [`theorem_1_2`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17186-L17189), [`theorem_1_2_canonical`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17194-L17199) |
| Corollary 4.1, mixed powers and generation | [`corollary_4_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17323-L17330), [`corollary_4_1_generation`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17334-L17338) |
| Proposition 4.2, sharpness | [`proposition_4_2`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17204-L17212) |
| Corollary 4.3, actual projective dimension | [`corollary_4_3`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17219-L17223), [`corollary_4_3_eventual`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17227-L17231) |
| Theorem 4.4, exact generator interval | [`theorem_4_4_zero`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17235-L17237), [`theorem_4_4`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17242-L17259), [`theorem_4_4_threshold_formula`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17267-L17271) |
| Theorem 5.1, total actual-Tor support | [`theorem_5_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17278-L17294), [`theorem_5_1_rank`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17298-L17300), [`theorem_5_1_field_independent`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17306-L17309) |
| Theorem 6.1 and Corollary 6.2, integral closure | [`theorem_6_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17313-L17315), [`corollary_6_2`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/homological_shifts/source/four_papers/homological/complete.lean#L17342-L17345) |
