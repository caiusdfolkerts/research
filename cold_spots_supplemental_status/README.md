# Exact cold-spot minima and translation classes

This supplement states the exact Gaussian minimum values, printed equality loci, and deep-hole translation-class counts for E6, E8, E7 dual, BW16, and every even D_n plus in the paper's range.

The separate `cold_spots` entry covers Theorem1.1, Corollary1.2, and the squared covering radii. Its verified, submitted snapshot is unchanged. This entry supplies the quantitative conclusions omitted from that entry's comparison scope.

`Challenge.lean` imports only pinned canonical Mathlib and defines all lattice sets, squared Euclidean distances, Gaussian series, coordinate families and translation quotients literally. `Solution.lean` repeats those definitions and applies the substantive proofs imported through `release_all`. The complete original proof source and paper are included. The 18 theorem placeholders in the Challenge specify 12 mathematical conclusions and six supporting proofs. The Solution supplies all 18 proofs.

| Paper result | Compared conclusions |
|---|---|
| Introduction table | E6:2, E8:135, E7 dual:36, BW16:120, D_n plus:choose(n,n/2) for every even n>8 |
| Theorem3.3 and Equation10 | Attained minimum in every even n>=8; exact half-grid equality set for n>8; all three dimension-eight coordinate families |
| Theorem6.2 and Equation26 | E7 dual minimum formula and complete equality/deep-hole descriptions in the actual zero-sum hyperplane |
| Equation28 and Section7.5 | BW16 attained minimum and full equality/deep-hole union over every actual E8 root |
| Equation32 and Section8.3 | E6 attained minimum and complete equality/deep-hole loci from permutations and lattice translations of the Eisenstein witness |

Every Gaussian parameter is positive. No bounded coordinate enumeration or selected finite set replaces an ambient equality locus. The dimension conditions of each result are retained.

The class counts use the ambient additive quotient by the closure of the explicit lattice set, restricted to classes containing an actual real deep hole. The Solution proves that each closure equals the source's actual lattice subgroup. Thus these are counts of full translation classes, rather than counts of an asserted list of representatives.

All semantic definitions have their displayed mathematical values. Six additional compared theorems supply the proof fields for the integer embedding, zero-sum subspace and orthogonal projection. There are no definition holes.

The proof source comes from `caiusdfolkerts/research` baseline `e0696fddcd3d10b5d6461e62e9b2f02c4195be37`, through the already verified Cold Spots snapshot `9fcbca1143471e6e25c337def9897b58377e0b4c`. That source snapshot's supporting proof-field normalization and optional audit-report persistence repairs are retained. These do not imply verification of the new independent Challenge or its wrappers. The paper retains its original copyright; code is Apache-2.0, with original notices preserved.

The paper discloses GPT-6 Astra, GPT-5.6 Sol and Kimi K3 assistance in developing its proofs. OpenAI Codex assisted this packaging and scope audit. Full earlier prompt history was not reconstructed.

## Verification history

Run `lake build Challenge Solution` with the pinned Lean and Mathlib versions to build both modules locally.

The first check (run 44360360113) tested only the Challenge. The initial full build then rejected two closure-transport proofs in the Solution. The repaired proofs use explicit carrier equalities and closure congruence, with all of Mathlib imported in the Solution. The statements stayed the same.

The repaired supplement passed the full workflow at commit `fdc698b2eba9e01784ab2d2be125279a154de5c3` (run 44381728971). On 19 November 2026, Palomar also verified [commit `7108b76a391a75119ffecd0431226e2f5dc08f8e`](https://github.com/caiusdfolkerts/research/commit/7108b76a391a75119ffecd0431226e2f5dc08f8e), including the Solution wrappers, Comparator and independent kernel checks ([run 44605770903](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/44605770903)). These reports apply to the named commits. Later revisions have separate verification reports.
