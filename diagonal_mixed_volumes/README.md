# Diagonal inequalities for mixed volumes

Lean 4 formalization in progress for Caius Folkerts, [*Diagonal inequalities for mixed volumes*](paper.pdf).
The project uses the sibling [volume_polynomials](../volume_polynomials/) package and its pinned version of Mathlib.

## Verification

From this directory in a checkout of the research repository:

```sh
lake exe cache get
lake build
```

The default target compiles the proofs and checks their transitive axiom dependencies against `propext`, `Classical.choice`, and `Quot.sound`.
