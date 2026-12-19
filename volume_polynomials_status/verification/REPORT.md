# Verification record

19 December 2026 · Linux x86-64 · Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)

The purpose of these checks is to separate three questions. Does the project compile? Do the proofs establish the independently stated claims? Which axioms occur anywhere in the selected proof library? The mathematical comparison with the [manuscript](../paper.pdf) is recorded separately in the [concordance](../reading/Concordance.md).

## Results

| Check | Observation |
| --- | --- |
| Source and metadata | 1,696 Lean files with module headers. Longest file 1,497 lines. The metadata passed the Palomar contract and the upstream v0.4 schema. |
| Fresh project build | `lake build` completed 21,639 jobs with the pinned dependency cache, including the named axiom queries and certificate checks. No proof warnings. A separate build of Solution and Challenge completed with the 29 expected Challenge warnings. |
| Public comparison | All 29 theorem names have identical statement texts. No definition holes. The sandboxed Comparator accepted the exports. |
| Named checks | [566 distinct axiom queries](evidence/named.txt), beginning with all 29 public results. Only the three permitted axioms occur. |
| Whole proof library | [All 1,692 modules](evidence/modules.txt) present in Solution. 44,788 project declarations including 11,181 private names. No project axiom. |
| Exact example | At n = d = 1 the submitted certificate was accepted for margin 3/4 and rejected at margin 1. The accompanying theorem characterizes acceptance for every rational margin. |
| Render | The pinned Verso renderer produced a largest file of 1,342,452 bytes, below 8 MiB. |

**Size advisory.** [Challenge.lean](../source/Challenge.lean) is 932 lines and 41,981 bytes. This exceeds the recommended 300 lines or 32 KiB and stays within the [binding limits](https://github.com/PalomarRegistry/PalomarPolicy/blob/2b00c548f7876b418fef2527635f158a73c07948/CONTRIBUTING.md#22-challenge-and-solution-modules) of 1,000 lines and 100 KiB. The definitions of the geometry, input codes, first-order languages and finite curvature systems are visible to the reader within that one file. Its only direct import is Mathlib.

## What was checked

The [audit](../source/verification/Audit.lean) loads Solution at private visibility with trust level zero and without loading elaborator extensions. It rejects any import of Challenge and any axiom declared by a project module. Ownership is taken from the module table. This includes local results in external namespaces, privately imported libraries and unused declarations in a module. The [source checker](../scripts/preflight.py) independently compares the owner list to every Lean proof file under `source/`, excluding the statement and verification files.

The traversal reads the transitive type and body dependencies of every local declaration. Among the roots are 37,317 theorem declarations. The traversal reached 162,460 distinct declarations. Its only axioms were `propext`, `Classical.choice` and `Quot.sound`. See the [audit output](evidence/audit.txt).

The 129 [compiler-generated implementations](evidence/runtime.txt) are constructor indices or recursion implementations. The audit rejects any logical dependency on unsafe or partial code, then checks these implementations separately. They are not additional axioms. The full logical export takes the remaining 44,659 project declarations as roots and includes their dependencies. Imported Mathlib and Lean declarations outside this closure are outside the check.

## Replay

Both the public Solution export and the full logical export were independently replayed. The latter also covers results in the library that do not occur in the proof of any compared theorem.

| Tool | Public proof export | Full library export |
| --- | --- | --- |
| Lean default kernel | Pass | Pass |
| `leanchecker-paranoid` | Pass | Pass |
| `lean4lean` | Pass | Pass |
| Bundled `con-ron --verified` | Pass | Pass |
| Palomar-pinned `con-ron --verified` | Pass | Pass |
| Bundled Nanoda | Pass | Pass |

The [replay transcripts](evidence/replays.txt) preserve the checkers' own count conventions, which differ in their treatment of built-ins and generated records. The two `con-ron` rows are different builds of the same checker. The [Palomar pin](https://github.com/PalomarRegistry/PalomarSubmission/blob/376657d4d8127a301358b3f10bbcf535307ef954/checker-revisions.json) uses v4.37.0-rc2 for the submitted v4.36.0 sources. Its binary SHA-256 is `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`. The [Verso pin](https://github.com/PalomarRegistry/PalomarSubmission/blob/376657d4d8127a301358b3f10bbcf535307ef954/verso-toolchains.json) is `6674cf83c82a2c260bf5827d44e58f26568f7cbe`.

The host build and export ran on a RunPod instance. The host does not provide nested user namespaces. The final [Comparator check](evidence/comparison.txt) on the exported graphs therefore ran with Bubblewrap in a disposable offline Linux guest, using the original Comparator configuration and the two precomputed exports. The guest had no network or external disks. A separate unsandboxed diagnostic on the host was excluded as evidence of isolation. The public exports from the fresh build match the previously compared pair byte for byte. The page 33 reconstruction and the completeness corollary are supporting results and are included in the new full-library replay. The official GitHub workflow performs its own checkout, build, isolation and verification.

## Identifying the checked objects

| Object | SHA-256 |
| --- | --- |
| Challenge export | `0d362f1a7e94f567669127f5a024ee0f6f77dda563d21319bf80e3a9fea55a97` |
| Solution export | `6a9ccaed0c6812d48a1bb243bef52fde3303823c75c0d142c501e5ecc67bfafd` |
| Entire logical export | `99e5d3be58983b15495610f08ffb67322c9a7d3c710291527ccec4cd80b84605` |
| Comparator configuration | `05dbb9c631068678f97153d173e5ff03d9afe2357e6ad9c8b2ce61d6e5d528d4` |

The exported graphs are reproducible from source and are omitted from Git. [CHECKSUMS.sha256](../CHECKSUMS.sha256) identifies the distributed project files. The [build extract](evidence/build.txt) records the two successful builds, the warnings and the example. See [Reproduction](../docs/Reproduce.md) for commands. This report describes local checks and makes no claim of registry acceptance.
