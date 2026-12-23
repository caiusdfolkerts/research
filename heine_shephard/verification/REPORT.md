# Verification record

19 December 2026 · Linux x86-64 · Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)

The purpose of these checks is to separate three questions. Does the project compile? Do the proofs establish the independently stated claims? Which axioms occur anywhere in the selected proof library?

## Results

| Check | Observation |
| --- | --- |
| Source and metadata | 1,697 Lean files with module headers. Longest file 1,497 lines. The metadata passed the Palomar contract and the upstream v0.4 schema. |
| Fresh project build | `lake build` completed 21,639 jobs with the pinned dependency cache, including the named axiom queries and certificate checks. No proof warnings. A separate build of Solution and Challenge completed with the 29 expected Challenge warnings. |
| Public comparison | The 29 statements agree textually. Both the Lake and direct builds agree with Solution on all 29 theorem types and all 35,741 supporting declarations in the statement export. No definition holes. |
| Named checks | [566 distinct axiom queries](evidence/named.txt), beginning with all 29 public results. Only the three permitted axioms occur. |
| Whole proof library | [All 1,692 modules](evidence/modules.txt) present in Solution. 44,788 project declarations including 11,181 private names. No project axiom. |
| Exact example | At n = d = 1 the submitted certificate was accepted for margin 3/4 and rejected at margin 1. The accompanying theorem characterizes acceptance for every rational margin. |
| Render | The pinned Verso renderer produced a largest file of 1,343,149 bytes, below 8 MiB. |

**Size advisory.** [Challenge.lean](../source/Challenge.lean) is 933 lines and 42,009 bytes. This exceeds the recommended 300 lines or 32 KiB and stays within the [binding limits](https://github.com/PalomarRegistry/PalomarPolicy/blob/2b00c548f7876b418fef2527635f158a73c07948/CONTRIBUTING.md#22-challenge-and-solution-modules) of 1,000 lines and 100 KiB. The definitions of the geometry, input codes, first-order languages and finite curvature systems are visible to the reader within that one file. Its only direct import is Mathlib.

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

## Independent statement builds

The [comparison](evidence/comparison.txt) checks two ways of building the statement file against one Solution export. The first uses Lake. The second invokes Lean directly against the pinned packages, without access to the project build directory through its search path. This matters because Palomar compiles the independent statement separately. The source selects the same synchronous elaboration as the project so that generated declarations for finite types and first-order structures agree. No theorem statement or definition changes between builds.

The [diagnostic](../source/verification/Compare.lean) checks the types and universe parameters of all target theorems and the full exported declarations of the other dependencies. Only the 29 theorem bodies and the placeholder constant they use on the statement side are excluded. The diagnostic rejects the placeholder constant anywhere in the Solution export. The two statement file exports can differ in the source locations of their placeholders.

The host build, export and replay checks ran on a RunPod instance. The reconstruction of the state bodies and the explicit completeness corollary are supporting results included in the full-library replay. The [official preflight](https://github.com/caiusdfolkerts/research/actions/runs/50533636582) passed on the [submitted revision](https://github.com/caiusdfolkerts/research/tree/349341936a9c67a4664ffdf4340971cfb0ba38f6/volume_polynomials_status). Its Lean sources, Comparator configuration and dependency pins are identical to the ones here.

## Identifying the checked objects

| Object | SHA-256 |
| --- | --- |
| Challenge export via Lake | `47314eeb8e7b943698806659d959ddd04031b39dff3ab3c540d31f4f74ecb009` |
| Direct Challenge export | `f40a215925f32ad35f8f4c3336114650d8e8f90e06b53ad78a781114f185267c` |
| Direct Challenge.olean | `e5788177cbf3576b23aae8b823e939a8ba048d2e8a5685d0677b7420714167a1` |
| Solution export | `6a9ccaed0c6812d48a1bb243bef52fde3303823c75c0d142c501e5ecc67bfafd` |
| Entire logical export | `99e5d3be58983b15495610f08ffb67322c9a7d3c710291527ccec4cd80b84605` |
| Comparator configuration | `05dbb9c631068678f97153d173e5ff03d9afe2357e6ad9c8b2ce61d6e5d528d4` |

The exported graphs are reproducible from source and are omitted from Git. [CHECKSUMS.sha256](../CHECKSUMS.sha256) identifies the distributed project files. The [build extract](evidence/build.txt) records the two successful builds, the warnings and the example. See [Reproduction](../docs/Reproduce.md) for commands. This report describes local checks and makes no claim of registry acceptance.
