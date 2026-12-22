# Provenance and adaptations

## Paper and formalisation

Caius Folkerts wrote [The Heine–Shephard problem](formalised.pdf). The manuscript is the mathematical source for this version. It is identified by SHA-256 `3184cfe7056eaf0b26020127087cb0c5a14e5dc3845e4e1413a36d78051d2fe4`.

Folkerts directed the formalisation and identified the earlier work. A lead OpenAI Codex agent and three subagents using GPT-6 wrote the Lean statements and proofs, ported and selected existing modules, compared statements across the project and prepared the verification tools and documentation. Some proofs in Lean take a different route from the one in the paper, especially in §§4, 5.2 and 5.4. The resulting review is an internal agent review. See the [structured disclosure](../formalization.yaml) for the automation and review fields.

The objective of this revision is to formalise the included paper. Its comparison targets replace those of the earlier Heine–Shephard version. The historical version keeps the claims specific to its manuscript. No transfer of its verification or review to this version is assumed.

## Reading the source records

All paths in the PaperLib, Tau Ceti and earlier Folkerts source manifests are relative to [source](../source/), except for original filenames in the explicitly identified input snapshots. Source hashes in historical manifests identify **inputs**. To verify the files as distributed use [CHECKSUMS.sha256](../CHECKSUMS.sha256). A change in an import or module header also changes a file's digest.

| Source | Selection and role | Record |
| --- | --- | --- |
| [Folkerts' earlier volume-polynomial code](https://github.com/caiusdfolkerts/research/tree/e0696fddcd3d10b5d6461e62e9b2f02c4195be37/volume_polynomials) | The related public development supplies context for the original local volume-polynomial snapshot. The 219 input files give, among other results, mixed-volume calculus, normalization, compactness, binary polynomials, oriented edge data, corner measures and nonsemialgebraicity. The port also has a foundation import module and a planar comparison module. | [Original file hashes](../licenses/previous-source.json) |
| [Folkerts' source modules](https://github.com/caiusdfolkerts/research/tree/e0696fddcd3d10b5d6461e62e9b2f02c4195be37/mixed_volume_realization/source) | 37 `matrix_mortality` and four `mixed_volume` files supply computability and finite-machine arguments. The snapshot preserves 32 byte for byte. The other nine have adaptation notices. | [Input hashes](../licenses/automata-source.json) |
| Folkerts' local `MixedVolume/Computability` sources | Thirteen files ported to [HeineShephard/Effective](../source/HeineShephard/Effective). The record uses the original paths. These supply rational coding, complement enumeration and the reduction framework. | [Input hashes](../licenses/effective-source.json) |
| [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) | 102 unmodified PaperLib files, including o-minimality of ℝan,exp, Diophantine representation, rearrangement, mixed volumes, harmonic analysis and orthogonal Haar moments. | [Hashes](../licenses/source-manifest.json) · [licence](../licenses/PaperLib/LICENSE) |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) | 735 unmodified files plus one adapted proof. This includes dependencies of PaperLib and real algebra, analysis and geometric tools used directly. | [Hashes](../licenses/source-manifest.json) · [adaptation](../licenses/adapted-source.json) · [licence](../licenses/TauCeti/LICENSE) |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | The sole direct import of the statement module. Fetched by Lake with its dependencies. | [Manifest](../lake-manifest.json) |

## Changes to supporting code

* The older geometry files use Lean's module system, explicit visibility and direct imports. They have been ported to Lean 4.36.0. Proofs and API calls were updated and redundant imports and diagnostics removed. The earlier source snapshot is distinct from the assembled public repository, so its original digests are recorded separately.
* Eight files in [Planar](../source/HeineShephard/Planar) adapt the earlier cubic-slice and lift proofs. `Cubic` and the seven `Lift` modules record their sources in the headers. The coefficients b and c are now independent. `RootSigns`, `SharedSigns` and `RationalCAD` adapt Tau Ceti's real-algebra arguments to retain rational polynomials on real inputs.
* [UniformMoments](../source/HeineShephard/Curvature/UniformMoments.lean) adapts part of the Google DeepMind development. [DirichletMoments](../source/HeineShephard/Curvature/DirichletMoments.lean) adapts Tau Ceti. The statement file follows the libraries' conventions for the Boolean algebra of polynomial signs, real expansions and o-minimality.
* In [Winding](../source/TauCeti/Analysis/Contour/Cycle/Winding.lean#L163) the statement is unchanged. The revised proof takes a common neighborhood for the finitely many curves in the support before summing the winding numbers. This allowed the independent kernel to replay the full library within available memory. The original and revised hashes are both recorded.
* The earlier geometry code also adapts [OpenAI projection-volume proofs](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/ProjectionVolume) in `PolytopeFoundation`, `PolytopeFacetGeometry` and `FiniteRepresentedPolygons`. See the [file record](../licenses/openai-polytope.json) and [licence](../licenses/vendor/openai_math/license). `ExponentialFourier` incorporates [earlier Tau Ceti material](https://github.com/TauCetiProject/TauCeti/tree/06d5bb4e3ebb737dc6538567f5c53bf8800b9362) listed in [its own record](../licenses/tauceti-exponential-fourier.json).

The solution imports only the selected modules and their dependencies. The [audit](../source/verification/Audit.lean) includes all local modules, including support code outside the main namespace. No cited theorem is installed as a project axiom. Individual source notices and [NOTICE](../NOTICE) remain in force. The code and accompanying documentation use the [Apache License 2.0](../LICENSE). The manuscript retains its copyright.
