# Replaying the main proofs

The default `lake build` runs [verification/check.lean](source/verification/check.lean) after compiling the library. It checks the types of Theorems 1.1 and 1.2 against the public statements and expands the quantifiers, motion-space dimensions and polynomial conditions in separate examples.

The axiom audit examines the dependencies of every declaration in the imported `Rigidity` modules. It admits the standard Lean axioms for propositional extensionality, classical choice and the quotient construction. There are no assumptions for the polar signature, the two work identities or a rigidity theorem in another dimension.

## Export and replay

After building, the following commands export the named declarations together with all of their dependencies and check them from the export. Run them in the project directory. The temporary file takes about 240 MiB.

```sh
proof_file="$(mktemp)"
lake env leanexport Rigidity -- \
  ProjectiveRigidity.theorem_1_1 \
  ProjectiveRigidity.theorem_1_1_near \
  ProjectiveRigidity.theorem_1_2 \
  ProjectiveRigidity.component_nullity_ten \
  ProjectiveRigidity.Framework.generic_euclidean \
  ProjectiveRigidity.Framework.rigid_images_near \
  ProjectiveRigidity.Framework.projective_open \
  ProjectiveRigidity.Framework.component_open \
  ProjectiveRigidity.Framework.realized_component > "$proof_file"

lake env leanchecker --from-export "$proof_file"
lake env leanchecker-paranoid --from-export "$proof_file"
lake env lean4lean --import "$proof_file"
```

The two Lean kernel checks and the separate Lean4Lean check used the same export. Lean4Lean reads the exported expressions directly, so it need not read Lean's binary module files. The checkers are optional for building the project.

## Checked results

| Check | Result with the pinned toolchain |
|---|---|
| Local declaration audit | 1,201 declarations |
| Axioms in the exported dependency closure | `propext`, `Quot.sound`, `Classical.choice` |
| `leanchecker --from-export` | Accepted |
| `leanchecker-paranoid --from-export` | Accepted |
| `lean4lean --import` | 36,500 declarations checked |

The counts refer to different sets. The local audit includes auxiliary results outside the main proof. The export contains the dependencies of the nine named results, including the Lean and mathlib declarations they use. Replay checks the formal deductions. The correspondence of the statements to the paper can be reviewed in [Main.lean](source/Rigidity/Main.lean), [System.lean](source/Rigidity/System.lean), [Statements.lean](source/Rigidity/Statements.lean) and [Components.lean](source/Rigidity/Components.lean).
