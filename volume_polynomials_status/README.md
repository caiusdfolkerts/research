# The Heine–Shephard problem

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/palomar.yml?branch=palomar%2Fvolume_polynomials_status_revised&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/palomar.yml?query=branch%3Apalomar%2Fvolume_polynomials_status_revised)

This project contains the Lean4 formalisation of the principal results and numbered supporting results in my paper *The Heine–Shephard problem*. I've included the paper as [paper.pdf](paper.pdf).

## Verification

With Elan and Git installed, run the following commands from this directory.

```sh
lake exe cache get
lake build
```

The default build includes the proofs, [axiom checks](source/verification/Assertions.lean) and [certificate tests](source/verification/Examples.lean). For Comparator and the full audit see the [verification record](verification/REPORT.md) and [reproduction guide](docs/Reproduce.md).

## Main results

The table links the paper to the corresponding Lean4 declarations. The 29 compared names use the prefix `HeineShephard.Entry.Results`. The [index](reading/Index.md) gives the independent statements, proofs and paper pages for all 29 compared results. The [concordance](reading/Concordance.md) explains the intermediate arguments.

| Paper result | Lean statement |
| --- | --- |
| Equation (1.1) | [`minkowski`](source/Solution.lean#L114) |
| Theorem 1(i) | [`elementary`](source/Solution.lean#L120), [`binary`](source/Solution.lean#L124), [`simplex_witness`](source/Solution.lean#L131), [`planar`](source/Solution.lean#L135), [`fifteen`](source/Solution.lean#L145) |
| Theorem 1(ii) | [`semialgebraic`](source/Solution.lean#L216), [`ordered_field`](source/Solution.lean#L220), [`analytic_threshold`](source/Solution.lean#L232) |
| Theorem 1(iii) | [`hierarchy`](source/Solution.lean#L560) |
| Theorem 2 | [`one_function`](source/Solution.lean#L237), [`obstruction`](source/Solution.lean#L244), [`predicate_alone`](source/Solution.lean#L226), [`membership`](source/Solution.lean#L433) |
| Theorem 3 | [`hierarchy`](source/Solution.lean#L560), [`linear_positivity`](source/Solution.lean#L665), [`linear_ball`](source/Solution.lean#L670), [`linear_rejection`](source/Solution.lean#L674) |
| Equation (1.2) | [`quadratics`](source/Solution.lean#L411), [`uniform_enumeration`](source/Solution.lean#L417), [`covers_all_balls`](source/Solution.lean#L420) |
| Corollary on Hilbert’s tenth problem | [`hilbert`](source/Solution.lean#L448), [`covers_all_polynomials`](source/Solution.lean#L445), [`hilbert_and_rejection_complete`](source/HeineShephard/Diophantine/Equivalence.lean#L47) |
| Lemma 2.1 | [`normalize_summands`](source/HeineShephard/Foundations/Normalization.lean#L143) |
| Lemma 2.2 | [`block_degree`](source/HeineShephard/Foundations/Normalization.lean#L159) |
| Theorem 3.1 | [`binary`](source/Solution.lean#L124), [`simplex_witness`](source/Solution.lean#L131) |
| Theorem 3.2 | [`planar`](source/Solution.lean#L135), [`planar_array`](source/Solution.lean#L140), [`fifteen`](source/Solution.lean#L145) |
| Lemma 3.3 | [`cumulative_lengths`](source/HeineShephard/Planar/SlopeIntegral.lean#L156) |
| Proposition 3.4 | [`heine`](source/HeineShephard/Planar/Heine.lean#L127), [`heine_three`](source/HeineShephard/Planar/HeineDeterminant.lean#L107) |
| Proposition 3.5 | [`four_singular`](source/HeineShephard/Planar/Four.lean#L115), [`four_equality`](source/HeineShephard/Planar/Equality.lean#L46), [`signature_test`](source/HeineShephard/Planar/SignatureTest.lean#L76) |
| Decidability in the small cases | [`four_sign_table`](source/HeineShephard/Planar/Decision.lean#L66), [`small_decision`](source/Solution.lean#L429) |
| Lemma 4.1 | [`average_harmonic`](source/HeineShephard/Curvature/Spectrum.lean#L82), [`Valid.rotation_error`](source/HeineShephard/Curvature/RecoveryUniform.lean#L49), [`multiplier_computable`](source/HeineShephard/Curvature/EffectiveTables.lean#L59) |
| Theorem 4.2 | [`curvature_completion`](source/HeineShephard/Curvature/CurvatureCompletion.lean#L103), [`Compatible.recovery`](source/HeineShephard/Curvature/RecoveryUniform.lean#L116) |
| Lemma 4.3 | [`basis_certificate_iff`](source/HeineShephard/Certificates/Characterization.lean#L50), [`linear_positivity`](source/Solution.lean#L665) |
| Lemma 5.1 | [`interaction_law`](source/HeineShephard/Planar/InteractionLaw.lean#L102) |
| Corollary 5.2 | [`semialgebraic`](source/Solution.lean#L216) |
| Proposition 5.3 | [`scaling_limit`](source/HeineShephard/Planar/ScalingLimit.lean#L27), [`Λ_definable`](source/HeineShephard/Planar/DefinableLambda.lean#L72) |
| Proposition 5.4 | [`convolution_and_exp`](source/Solution.lean#L279) |
| Theorem 5.5 | [`leading_root`](source/Solution.lean#L288), [`oscillatory_term`](source/Solution.lean#L292) |
| Lemma 5.6 | [`lemma_5_6`](source/HeineShephard/Spectral/Lemma56.lean#L44) |
| Proposition 5.7 | [`one_function`](source/Solution.lean#L237), [`obstruction`](source/Solution.lean#L244) |
| Corollary 5.8 | [`analytic_threshold`](source/Solution.lean#L232) |
| Proposition 6.1 | [`predicate_alone`](source/Solution.lean#L226) |
| Lemma 6.2 | [`section_iff`](source/HeineShephard/Arithmetic/Shear.lean#L127) |
| Lemma 6.3 | [`stabilization`](source/HeineShephard/Arithmetic/Stabilization.lean#L113) |
| Theorem 6.4 | [`membership`](source/Solution.lean#L433), [`covers_all_arrays`](source/Solution.lean#L425) |
| State recovery on p. 33 | [`recover_realization`](source/HeineShephard/Arithmetic/General/StateRecovery.lean#L134) |
| Bounds following Question 2 | [`cubic_threshold`](source/Solution.lean#L441) |

## Further details

The [statement file](source/Challenge.lean) imports only Mathlib. Its 29 proof placeholders specify exactly the theorems selected by [Comparator](comparator.json). All definitions are supplied. The [solution](source/Solution.lean) and its imports contain no placeholders or project axioms. The [verification record](verification/REPORT.md) covers the private declarations as well.

The [reading guide](reading/Concordance.md) explains the scope of the results and the alternative proofs used in places, especially §5.4. Questions 1 and 2 remain open here.

I wrote the paper and am responsible for the formalisation. I used OpenAI Codex (GPT-6) for the Lean proofs, porting earlier code, checking the statements and preparing the verification materials. The [metadata](formalization.yaml) and [source notes](docs/Provenance.md) record the division of work and credit the earlier libraries. The code is [Apache-2.0](LICENSE).
