# Reproducing the checks

Run commands from the directory containing [lakefile.toml](../lakefile.toml). The source tree has no build cache. Use Git, Elan, Bash and Python 3.8 or later. The [toolchain](../lean-toolchain) selects Lean 4.36.0. The [manifest](../lake-manifest.json) pins Mathlib and its transitive dependencies. Keep these pins when reproducing the report.

## Source integrity

The first command checks every release digest, including the paper, and the coverage of the statement and library manifests. Use it on an unmodified project. Git metadata, Lake's build directory and Python bytecode caches are excluded.

```sh
python3 scripts/preflight.py --release
lake exe cache get
lake build
```

The cache step needs network access. The default build checks the proof library, Solution, the named axiom queries and the exact certificate example. The Challenge contains the 29 deliberate theorem placeholders. Building it separately will therefore issue 29 warnings. No file in the proof library imports Challenge.

## Selecting a check

Run one of the following commands according to the desired coverage. Each mode includes the proof build, example, named checks, whole-project audit and comparison of module owners with the source tree.

| Command | Additional work |
| --- | --- |
| `bash scripts/verify.sh --audit` | No isolation or independent replay required |
| `bash scripts/verify.sh` | Run Lake's Comparator in its standard sandbox |
| `bash scripts/verify.sh --all` | Also export every logical declaration and replay that graph with the five bundled tools |

The last two commands require a Linux environment supporting Lean's Bubblewrap sandbox. Use an appropriate host if the environment does not support isolation. The full export alone occupies about 1.81 GB. Leave room also for Lean, its dependencies, cached objects and Comparator's temporary files. Replays in the script run sequentially to limit peak memory. Reduce the number of Lake workers with `LEAN_NUM_THREADS` if appropriate. The project runs each individual Lean elaboration with one thread and kernel checking enabled.

## Checking a direct statement build

Palomar compiles the statement file separately from the project. Lean 4.36 can generate different auxiliary names during asynchronous elaboration, including those for derived finite types. The statement file explicitly sets `Elab.async` to `false` to match the Lake build. The kernel is enabled in both cases.

To compare both elaborations with the same Solution export after the default build, run

```sh
lake build Solution Challenge
python3 scripts/compare.py
```

The [script](../scripts/compare.py) invokes Lean directly with only the toolchain and the pinned dependencies on its search path. It also exports the regular Lake build. For each variant [Compare.lean](../source/verification/Compare.lean) checks every target type, compares the full exported declarations of its dependencies and rejects any placeholder dependency in Solution. The only allowed proof changes are the 29 listed theorem bodies. The direct build emits the same 29 expected warnings. Temporary files under `.lake` need about 1.6 GB. The [output](../verification/evidence/comparison.txt) records the check. Use the official preflight for the isolated comparison and provenance checks.

## Inspecting a result

[Solution.lean](../source/Solution.lean) can be imported without [Challenge.lean](../source/Challenge.lean). A minimal file for inspection is

```lean
module
import Solution

#check HeineShephard.Entry.Results.hierarchy
#print axioms HeineShephard.Entry.Results.hierarchy
#print axioms HeineShephard.Entry.Results.membership
```

The full sequence of 566 named queries is in [Assertions.lean](../source/verification/Assertions.lean). For the exhaustive audit alone after building, run

```sh
mkdir -p .lake/heine-shephard-checks
lake env lean --run source/verification/Audit.lean \
  .lake/heine-shephard-checks/owners.txt \
  .lake/heine-shephard-checks/runtime.txt
python3 scripts/preflight.py --owners .lake/heine-shephard-checks/owners.txt
```

An optional third filename after `runtime.txt` requests an NDJSON logical export. See [verify.sh](../scripts/verify.sh) for the five replay commands. A sixth run in the [report](../verification/REPORT.md) used Palomar's separately pinned `con-ron` binary. For a separate installation of that exact binary, verify the digest shown in the report and use the following after the full export.

```sh
"$PINNED_CON_RON" --jobs=2 --verified .lake/heine-shephard-checks/library.ndjson
```

## Scope of a pass

The source checker is a hygiene test. It catches packaging errors and checks the two statement texts and target lists. The private environment audit checks actual declarations, including constants accessible only in proof bodies. The independent replays check exported logical terms. Comparator compares what the two modules mean. None of these programs decides whether the English manuscript is faithfully represented.

The [preflight workflow](https://github.com/caiusdfolkerts/research/blob/349341936a9c67a4664ffdf4340971cfb0ba38f6/.github/workflows/palomar.yml) ran the official reusable workflow on the [submitted revision](https://github.com/caiusdfolkerts/research/actions/runs/50533636582). The local report does not establish a registry decision.
