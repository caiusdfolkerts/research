# Declaration index

All public names have prefix `HeineShephard.Entry.Results`. Click a name for the independent Mathlib-only statement. The proof column opens the corresponding theorem in the separate solution environment. Numbers in the paper column refer to the included [PDF](../paper.pdf).

The last column gives starting points in the proof library. The [concordance](Concordance.md) explains how the supporting results fit together. The [configuration](../comparator.json) contains these 29 targets in precisely this order.

| Statement | Proof | Paper | Supporting declarations |
|---|---|---|---|
| [`minkowski`](../source/Challenge.lean#L133) | [Proof](../source/Solution.lean#L114) | [(1.1) · p. 2](../paper.pdf#page=2) | [`exists_nonnegative_volume_polynomial`](../source/VolumePolynomials/VolumePolynomialExistence.lean#L86), [`Realizes.unique`](../source/VolumePolynomials/Definitions.lean#L145) |
| [`elementary`](../source/Challenge.lean#L137) | [Proof](../source/Solution.lean#L120) | [1(i) · p. 2](../paper.pdf#page=2) | [`elementary_cases`](../source/HeineShephard/Foundations/Elementary.lean#L76) |
| [`binary`](../source/Challenge.lean#L141) | [Proof](../source/Solution.lean#L124) | [1(i), 3.1 · p. 5](../paper.pdf#page=5) | [`binary_criterion`](../source/HeineShephard/Foundations/Elementary.lean#L105) |
| [`simplex_witness`](../source/Challenge.lean#L148) | [Proof](../source/Solution.lean#L131) | [1(i), 3.1 · p. 5](../paper.pdf#page=5) | [`binary_simplices`](../source/HeineShephard/Foundations/Elementary.lean#L112) |
| [`planar`](../source/Challenge.lean#L152) | [Proof](../source/Solution.lean#L135) | [1(i), 3.2 · p. 6](../paper.pdf#page=6) | [`ordered_gram_criterion`](../source/HeineShephard/Planar/MixedArea.lean#L96), [`OrderedGram.polygon_rank`](../source/HeineShephard/Planar/Directions.lean#L123) |
| [`planar_array`](../source/Challenge.lean#L157) | [Proof](../source/Solution.lean#L140) | [3.2 · p. 6](../paper.pdf#page=6) | [`ordered_gram_locus`](../source/HeineShephard/Planar/MixedArea.lean#L105) |
| [`fifteen`](../source/Challenge.lean#L162) | [Proof](../source/Solution.lean#L145) | [3.2 · p. 6](../paper.pdf#page=6) | [`four_body_bound`](../source/HeineShephard/Planar/Directions.lean#L134) |
| [`semialgebraic`](../source/Challenge.lean#L318) | [Proof](../source/Solution.lean#L216) | [1(ii), 5.2 · p. 3](../paper.pdf#page=3) | [`semialgebraic_iff`](../source/HeineShephard/Foundations/Classification.lean#L28) |
| [`ordered_field`](../source/Challenge.lean#L322) | [Proof](../source/Solution.lean#L220) | [§1 · p. 2](../paper.pdf#page=2) | [`ordered_field_iff`](../source/HeineShephard/Foundations/Classification.lean#L40) |
| [`predicate_alone`](../source/Challenge.lean#L328) | [Proof](../source/Solution.lean#L226) | [2, 6.1 · p. 28](../paper.pdf#page=28) | [`predicate_defines_integers`](../source/HeineShephard/Formal/Four.lean#L17) |
| [`analytic_threshold`](../source/Challenge.lean#L334) | [Proof](../source/Solution.lean#L232) | [1(ii), 5.8 · p. 27](../paper.pdf#page=27) | [`anExp_iff`](../source/HeineShephard/Formal/Classification.lean#L53) |
| [`one_function`](../source/Challenge.lean#L339) | [Proof](../source/Solution.lean#L237) | [2, 5.7 · p. 27](../paper.pdf#page=27) | [`single_cutoff`](../source/HeineShephard/Formal/Classification.lean#L31) |
| [`obstruction`](../source/Challenge.lean#L346) | [Proof](../source/Solution.lean#L244) | [2, 5.7 · p. 27](../paper.pdf#page=27) | [`no_ominimal_expansion`](../source/HeineShephard/Formal/Classification.lean#L42) |
| [`convolution_and_exp`](../source/Challenge.lean#L383) | [Proof](../source/Solution.lean#L279) | [5.3, 5.4 · p. 20](../paper.pdf#page=20) | [`Λ_definable`](../source/HeineShephard/Planar/DefinableLambda.lean#L72), [`exp_definable`](../source/HeineShephard/Planar/DefinableExp.lean#L81) |
| [`leading_root`](../source/Challenge.lean#L391) | [Proof](../source/Solution.lean#L288) | [5.5 · p. 22](../paper.pdf#page=22) | [`first_root_unique`](../source/HeineShephard/Analysis/Expansion.lean#L33) |
| [`oscillatory_term`](../source/Challenge.lean#L395) | [Proof](../source/Solution.lean#L292) | [5.5 · p. 22](../paper.pdf#page=22) | [`convolution_asymptotics`](../source/HeineShephard/Analysis/Expansion.lean#L38) |
| [`quadratics`](../source/Challenge.lean#L514) | [Proof](../source/Solution.lean#L411) | [3, (1.2) · p. 3](../paper.pdf#page=3) | [`equation_1_2`](../source/HeineShephard/Certificates/Balls.lean#L142) |
| [`uniform_enumeration`](../source/Challenge.lean#L520) | [Proof](../source/Solution.lean#L417) | [3 · p. 3](../paper.pdf#page=3) | [`exterior_balls_re`](../source/HeineShephard/Curvature/CertificateEnumeration.lean#L90) |
| [`covers_all_balls`](../source/Challenge.lean#L523) | [Proof](../source/Solution.lean#L420) | [3 · p. 3](../paper.pdf#page=3) | [`all_centers`](../source/HeineShephard/Uniform/Enumeration.lean#L26) |
| [`covers_all_arrays`](../source/Challenge.lean#L528) | [Proof](../source/Solution.lean#L425) | [2, 6.4 · p. 30](../paper.pdf#page=30) | [`rationalDecode_surjective`](../source/HeineShephard/Effective/CoefficientCoding.lean#L64) |
| [`small_decision`](../source/Challenge.lean#L532) | [Proof](../source/Solution.lean#L429) | [§3 · p. 10](../paper.pdf#page=10) | [`small_primrec`](../source/HeineShephard/Decision/Threshold.lean#L73) |
| [`membership`](../source/Challenge.lean#L536) | [Proof](../source/Solution.lean#L433) | [2, 6.4 · p. 30](../paper.pdf#page=30) | [`signed_complete`](../source/HeineShephard/Arithmetic/General/Theorem64.lean#L74) |
| [`cubic_threshold`](../source/Challenge.lean#L542) | [Proof](../source/Solution.lean#L441) | [Question 2 · p. 34](../paper.pdf#page=34) | [`question_two_bounds`](../source/HeineShephard/Arithmetic/Threshold.lean#L103) |
| [`covers_all_polynomials`](../source/Challenge.lean#L546) | [Proof](../source/Solution.lean#L445) | [After 3 · p. 3](../paper.pdf#page=3) | [`polynomial_surjective`](../source/HeineShephard/Diophantine/Equations.lean#L59) |
| [`hilbert`](../source/Challenge.lean#L549) | [Proof](../source/Solution.lean#L448) | [After 3 · p. 3](../paper.pdf#page=3) | [`hilbert_equivalence`](../source/HeineShephard/Diophantine/Equivalence.lean#L38) |
| [`hierarchy`](../source/Challenge.lean#L890) | [Proof](../source/Solution.lean#L560) | [1(iii), 3, 4.2–4.3 · p. 13](../paper.pdf#page=13) | [`Tables.finite_completion`](../source/HeineShephard/Registry/Recovery.lean#L50), [`curvature_completion`](../source/HeineShephard/Curvature/CurvatureCompletion.lean#L103), [`basis_certificate_iff`](../source/HeineShephard/Certificates/Characterization.lean#L50) |
| [`linear_positivity`](../source/Challenge.lean#L917) | [Proof](../source/Solution.lean#L665) | [3, 4.3 · p. 14](../paper.pdf#page=14) | [`linear_certificate_iff`](../source/HeineShephard/Certificates/Levels.lean#L115) |
| [`linear_ball`](../source/Challenge.lean#L922) | [Proof](../source/Solution.lean#L670) | [3 · p. 14](../paper.pdf#page=14) | [`certified_ball_iff`](../source/HeineShephard/Certificates/Characterization.lean#L79) |
| [`linear_rejection`](../source/Challenge.lean#L926) | [Proof](../source/Solution.lean#L674) | [3 · p. 15](../paper.pdf#page=15) | [`rational_nonmember_iff`](../source/HeineShephard/Certificates/Characterization.lean#L89) |

## What each statement says

| Paper | Statement | Meaning |
|---|---|---|
| (1.1) | [`minkowski`](../source/Challenge.lean#L133) | Every tuple has a unique real coefficient array for all nonnegative weights. Its entries are nonnegative. |
| 1(i) | [`elementary`](../source/Challenge.lean#L137) | For one body or in dimension one, precisely the nonnegative arrays occur. |
| 1(i), 3.1 | [`binary`](../source/Challenge.lean#L141) | Divide the binary coefficients by the binomial coefficients. Require nonnegativity and all the inequalities for 1 ≤ i ≤ j < d. |
| 1(i), 3.1 | [`simplex_witness`](../source/Challenge.lean#L148) | Two hulls of d+1 points suffice. Repetition and affine dependence include lower-dimensional simplices and the zero form. |
| 1(i), 3.2 | [`planar`](../source/Challenge.lean#L152) | For symmetric B, the ordered Gram equations characterize realizability. At rank r > 0, polygons need at most (r+2 choose 2) common oriented directions. |
| 3.2 | [`planar_array`](../source/Challenge.lean#L157) | If c represents the symmetric form tᵀBt, its membership is equivalent to the same factorization. |
| 3.2 | [`fifteen`](../source/Challenge.lean#L162) | Fifteen oriented directions suffice jointly for four bodies, including B = 0. |
| 1(ii), 5.2 | [`semialgebraic`](../source/Challenge.lean#L318) | Finite Boolean combinations of real polynomial signs characterize the locus exactly when min(n,d) ≤ 2. |
| §1 | [`ordered_field`](../source/Challenge.lean#L322) | Allowing quantification over auxiliary real variables and arbitrary real parameters gives the same threshold. |
| 2, 6.1 | [`predicate_alone`](../source/Challenge.lean#L328) | At n ≥ 4 and d ≥ 3 the ordered field with just the locus predicate defines ℤ without parameters. |
| 1(ii), 5.8 | [`analytic_threshold`](../source/Challenge.lean#L334) | Definability with real parameters in the field with all restricted analytic functions and exp holds exactly when min(n,d) ≤ 2. |
| 2, 5.7 | [`one_function`](../source/Challenge.lean#L339) | A single restricted analytic unary function works for every n,d ≥ 3. Together with the predicate it defines ℤ without parameters. |
| 2, 5.7 | [`obstruction`](../source/Challenge.lean#L346) | For n,d ≥ 3 every o-minimal expansion defining the ordered field and the restricted analytic functions fails to define the locus, even with parameters. |
| 5.3, 5.4 | [`convolution_and_exp`](../source/Challenge.lean#L383) | For n,d ≥ 3 definability of the locus gives Λ on positive pairs, λ on positive inputs and exp on all reals, over the same parameters. |
| 5.5 | [`leading_root`](../source/Challenge.lean#L391) | There is a unique first-quadrant root of sin z = −z with smallest imaginary part. |
| 5.5 | [`oscillatory_term`](../source/Challenge.lean#L395) | The residual after subtracting the analytic part of λ(L/2) has the stated exponentially small sinusoid with nonzero amplitude and a vanishing error inside the braces. |
| 3, (1.2) | [`quadratics`](../source/Challenge.lean#L514) | For every real array, membership is equivalent to nonnegativity and all the homogeneous inequalities from exterior balls. |
| 3 | [`uniform_enumeration`](../source/Challenge.lean#L520) | The positive-radius rational closed balls missing the normalized slice form one recursively enumerable family with n and d among the inputs. |
| 3 | [`covers_all_balls`](../source/Challenge.lean#L523) | Every rational center and radius can be used as input to that procedure. |
| 2, 6.4 | [`covers_all_arrays`](../source/Challenge.lean#L528) | The fixed-size decoding covers every rational array, including arrays with negative entries. |
| §3 | [`small_decision`](../source/Challenge.lean#L532) | At each fixed positive pair with min(n,d) ≤ 2, a primitive recursive predicate decides rational membership. |
| 2, 6.4 | [`membership`](../source/Challenge.lean#L536) | For each fixed n ≥ 17 and d ≥ 3 rational membership has recursively enumerable complement, is many-one hard for all such predicates, and is undecidable. |
| Question 2 | [`cubic_threshold`](../source/Challenge.lean#L542) | Cubic undecidability starts at a single integer m with 3 ≤ m ≤ 17 and persists for all larger n. Its exact value remains open. |
| After 3 | [`covers_all_polynomials`](../source/Challenge.lean#L546) | Finite sums of monomials with integer coefficients encode every polynomial in finitely many indexed variables. |
| After 3 | [`hilbert`](../source/Challenge.lean#L549) | For n ≥ 17 and d ≥ 3 rational nonrealizability and solvability of integer polynomial equations over ℤ reduce computably to one another. |
| 1(iii), 3, 4.2–4.3 | [`hierarchy`](../source/Challenge.lean#L890) | In d ≥ 2 a computable family of finite systems characterizes normalized membership. Every compatible completion recovers a unique centered tuple. Rational certificates characterize strict positivity and exterior balls and detect rational rejection. |
| 3, 4.3 | [`linear_positivity`](../source/Challenge.lean#L917) | In dimension one a polynomial is strictly positive on the unit-sum slice exactly when it has a rational certificate on the simplex. |
| 3 | [`linear_ball`](../source/Challenge.lean#L922) | In dimension one exterior balls are exactly those with positive radius and a certificate for the squared-distance polynomial. |
| 3 | [`linear_rejection`](../source/Challenge.lean#L926) | In dimension one nonrealizability of a rational input is exactly a negative entry or strict violation of a certified quadratic. |
