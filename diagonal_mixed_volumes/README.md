# The Heine–Shephard problem

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-heine_shephard.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-heine_shephard.yml)

[Paper (PDF)](../heine_shephard/paper.pdf) · [Lean project](../heine_shephard/) · [Lean statement](../heine_shephard/source/Solution.lean#L216) · [Result index](#main-results)

This project contains the Lean4 formalisation of the principal results and numbered supporting results in my paper *The Heine–Shephard problem*.

## Verification

With Elan and Git installed, run the following commands from the [project directory](../heine_shephard/).

```sh
lake exe cache get
lake build
```

The default build includes the proofs, [axiom checks](../heine_shephard/source/verification/Assertions.lean) and [certificate tests](../heine_shephard/source/verification/Examples.lean). For Comparator and the full audit see the [verification record](../heine_shephard/verification/REPORT.md) and [reproduction guide](../heine_shephard/docs/Reproduce.md).

## Main results

The table links the paper to the corresponding Lean4 declarations. The 29 compared names use the prefix `HeineShephard.Entry.Results`.

| Paper result | Lean statement |
| --- | --- |
| Equation (1.1) | [`minkowski`](../heine_shephard/source/Solution.lean#L114) |
| Theorem 1(i) | [`elementary`](../heine_shephard/source/Solution.lean#L120), [`binary`](../heine_shephard/source/Solution.lean#L124), [`simplex_witness`](../heine_shephard/source/Solution.lean#L131), [`planar`](../heine_shephard/source/Solution.lean#L135), [`fifteen`](../heine_shephard/source/Solution.lean#L145) |
| Theorem 1(ii) | [`semialgebraic`](../heine_shephard/source/Solution.lean#L216), [`ordered_field`](../heine_shephard/source/Solution.lean#L220), [`analytic_threshold`](../heine_shephard/source/Solution.lean#L232) |
| Theorem 1(iii) | [`hierarchy`](../heine_shephard/source/Solution.lean#L560) |
| Theorem 2 | [`one_function`](../heine_shephard/source/Solution.lean#L237), [`obstruction`](../heine_shephard/source/Solution.lean#L244), [`predicate_alone`](../heine_shephard/source/Solution.lean#L226), [`membership`](../heine_shephard/source/Solution.lean#L433) |
| Theorem 3 | [`hierarchy`](../heine_shephard/source/Solution.lean#L560), [`linear_positivity`](../heine_shephard/source/Solution.lean#L665), [`linear_ball`](../heine_shephard/source/Solution.lean#L670), [`linear_rejection`](../heine_shephard/source/Solution.lean#L674) |
| Equation (1.2) | [`quadratics`](../heine_shephard/source/Solution.lean#L411), [`uniform_enumeration`](../heine_shephard/source/Solution.lean#L417), [`covers_all_balls`](../heine_shephard/source/Solution.lean#L420) |
| Corollary on Hilbert’s tenth problem | [`hilbert`](../heine_shephard/source/Solution.lean#L448), [`covers_all_polynomials`](../heine_shephard/source/Solution.lean#L445), [`hilbert_and_rejection_complete`](../heine_shephard/source/HeineShephard/Diophantine/Equivalence.lean#L47) |
| Lemma 2.1 | [`normalize_summands`](../heine_shephard/source/HeineShephard/Foundations/Normalization.lean#L143) |
| Lemma 2.2 | [`block_degree`](../heine_shephard/source/HeineShephard/Foundations/Normalization.lean#L159) |
| Theorem 3.1 | [`binary`](../heine_shephard/source/Solution.lean#L124), [`simplex_witness`](../heine_shephard/source/Solution.lean#L131) |
| Theorem 3.2 | [`planar`](../heine_shephard/source/Solution.lean#L135), [`planar_array`](../heine_shephard/source/Solution.lean#L140), [`fifteen`](../heine_shephard/source/Solution.lean#L145) |
| Lemma 3.3 | [`cumulative_lengths`](../heine_shephard/source/HeineShephard/Planar/SlopeIntegral.lean#L156) |
| Proposition 3.4 | [`heine`](../heine_shephard/source/HeineShephard/Planar/Heine.lean#L127), [`heine_three`](../heine_shephard/source/HeineShephard/Planar/HeineDeterminant.lean#L107) |
| Proposition 3.5 | [`four_singular`](../heine_shephard/source/HeineShephard/Planar/Four.lean#L115), [`four_equality`](../heine_shephard/source/HeineShephard/Planar/Equality.lean#L46), [`signature_test`](../heine_shephard/source/HeineShephard/Planar/SignatureTest.lean#L76) |
| Decidability in the small cases | [`four_sign_table`](../heine_shephard/source/HeineShephard/Planar/Decision.lean#L66), [`small_decision`](../heine_shephard/source/Solution.lean#L429) |
| Lemma 4.1 | [`average_harmonic`](../heine_shephard/source/HeineShephard/Curvature/Spectrum.lean#L82), [`Valid.rotation_error`](../heine_shephard/source/HeineShephard/Curvature/RecoveryUniform.lean#L49), [`multiplier_computable`](../heine_shephard/source/HeineShephard/Curvature/EffectiveTables.lean#L59) |
| Theorem 4.2 | [`curvature_completion`](../heine_shephard/source/HeineShephard/Curvature/CurvatureCompletion.lean#L103), [`Compatible.recovery`](../heine_shephard/source/HeineShephard/Curvature/RecoveryUniform.lean#L116) |
| Lemma 4.3 | [`basis_certificate_iff`](../heine_shephard/source/HeineShephard/Certificates/Characterization.lean#L50), [`linear_positivity`](../heine_shephard/source/Solution.lean#L665) |
| Lemma 5.1 | [`interaction_law`](../heine_shephard/source/HeineShephard/Planar/InteractionLaw.lean#L102) |
| Corollary 5.2 | [`semialgebraic`](../heine_shephard/source/Solution.lean#L216) |
| Proposition 5.3 | [`scaling_limit`](../heine_shephard/source/HeineShephard/Planar/ScalingLimit.lean#L27), [`Λ_definable`](../heine_shephard/source/HeineShephard/Planar/DefinableLambda.lean#L72) |
| Proposition 5.4 | [`convolution_and_exp`](../heine_shephard/source/Solution.lean#L279) |
| Theorem 5.5 | [`leading_root`](../heine_shephard/source/Solution.lean#L288), [`oscillatory_term`](../heine_shephard/source/Solution.lean#L292) |
| Lemma 5.6 | [`lemma_5_6`](../heine_shephard/source/HeineShephard/Spectral/Lemma56.lean#L44) |
| Proposition 5.7 | [`one_function`](../heine_shephard/source/Solution.lean#L237), [`obstruction`](../heine_shephard/source/Solution.lean#L244) |
| Corollary 5.8 | [`analytic_threshold`](../heine_shephard/source/Solution.lean#L232) |
| Proposition 6.1 | [`predicate_alone`](../heine_shephard/source/Solution.lean#L226) |
| Lemma 6.2 | [`section_iff`](../heine_shephard/source/HeineShephard/Arithmetic/Shear.lean#L127) |
| Lemma 6.3 | [`stabilization`](../heine_shephard/source/HeineShephard/Arithmetic/Stabilization.lean#L113) |
| Theorem 6.4 | [`membership`](../heine_shephard/source/Solution.lean#L433), [`covers_all_arrays`](../heine_shephard/source/Solution.lean#L425) |
| State recovery on p. 33 | [`recover_realization`](../heine_shephard/source/HeineShephard/Arithmetic/General/StateRecovery.lean#L134) |
| Bounds following Question 2 | [`cubic_threshold`](../heine_shephard/source/Solution.lean#L441) |

## Some notes

The [statement file](../heine_shephard/source/Challenge.lean) imports only Mathlib. Its 29 proof placeholders specify exactly the theorems selected by [Comparator](../heine_shephard/comparator.json). All definitions are supplied. The [solution](../heine_shephard/source/Solution.lean) and its imports contain no placeholders or project axioms. The [verification record](../heine_shephard/verification/REPORT.md) covers the private declarations as well.

Questions 1 and 2 remain open here.
