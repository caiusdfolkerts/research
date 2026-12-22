# Hilbert series of exterior algebras modulo two quadrics

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-alternating_forms.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-alternating_forms.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/exterior-algebra-two-quadrics/exterior-algebra-two-quadrics-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/main_statements1.lean#L36-L49) · [Result index](#guide)

This project contains the full Lean4 formalisation to Theorems 1.1, 1.3 and most algebraic results in Sections 5 and 7 from my paper *Hilbert series of exterior algebras modulo two quadrics*. I’m still working on the formalisation of the general geometric statement of Theorem 1.2 and parts of Theorem 4.1, but I expect them to be ready in a few days.

## Verification

If you have Elan and Git installed, run below commands from this directory. 

```sh
lake exe cache get
lake build
```

## Guide

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `PaperVerification.AlternatingForms`.

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

| Paper result | Lean statement |
| --- | --- |
| Theorem 1.1, pp. 1–2 | [`paper_theorem_1_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal004.lean#L642-L660), [`paper_theorem_1_1_hilbertSeries`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal004.lean#L794-L804) |
| Theorem 1.1, combined reader-facing form | [`PaperVerification.MainStatements.genericHilbertSeriesAndVanishing`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/main_statements1.lean#L36-L49) |
| Theorem 1.3, combined statement | [`paper_theorem_1_3_fully_graded`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/final_theorem_one_three1.lean#L47-L78) |
| Theorem 1.3, exterior basis, p. 3 | [`paper_theorem_1_3_exterior_basis`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal003.lean#L10947-L10950) |
| Theorem 1.3, algebraic and section-ring clauses | [`paper_theorem_1_3`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal005.lean#L3121-L3126), [`paper_theorem_1_3_complete_section_ring`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal005.lean#L9232-L9237) |
| Proposition 5.1, p. 16 | [`paper_proposition_5_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal011.lean#L2747-L2751) |
| Corollary 5.2, p. 16 | [`TopRepresentation.paper_corollary_5_2`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal007.lean#L7354-L7360) |
| Proposition 5.3, p. 17 | [`paper_proposition_5_3_koszul_classification`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal010.lean#L3176-L3184) |
| Proposition 5.3, quadratic dual | [`paper_proposition_5_3_dual_clause`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal008.lean#L1010-L1032) |
| Proposition 5.4, pp. 17–18 | [`paper_proposition_5_4`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal012.lean#L787-L799), [`paper_proposition_5_4_origin`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal012.lean#L1192-L1204), [`exteriorOriginBettiPolynomial_is_ordinary`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal012.lean#L1214-L1215) |
| Lie-cohomology formulas after Proposition 5.4, p. 18 | [`PaperVerification.TwoStepOriginalLieCohomology.paper_lie_cohomology_poincare`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/ce_integrated1.lean#L3184-L3188), [`PaperVerification.TwoStepOriginalLieCohomology.paper_lie_cohomology_degree`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/ce_integrated1.lean#L3192-L3197), [`PaperVerification.TwoStepOriginalLieCohomology.total_dimension_four`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/ce_integrated1.lean#L3225-L3227) |
| Theorem 7.1, p. 20 | [`paper_theorem_7_1_exterior_basis`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal011.lean#L192-L197), [`paper_theorem_7_1_initial_ideal`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal010.lean#L3957-L3962), [`paper_theorem_7_1_initial_ideal_one_plane`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal011.lean#L1438-L1442), [`paper_theorem_7_1_full_hilbert`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal011.lean#L544-L547) |
| Integral extension after Theorem 7.1, p. 20 | [`IntegralOdd.paper_theorem_7_1_integral_full_basis`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal011.lean#L1275-L1276), [`IntegralOdd.paper_theorem_7_1_integral_arbitrary_base_change`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal011.lean#L1355-L1361), [`IntegralOdd.paper_theorem_7_1_integral_arbitrary_base_change_apply`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal011.lean#L1371-L1378) |
| Theorem 7.2, pp. 20–21 | [`paper_theorem_7_2`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/alternating_forms/source/paper_verification/literal012.lean#L2117-L2123) |
