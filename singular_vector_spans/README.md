# Generic tensors and singular rank-one tensors

Theorem 1.3 of Caius Folkerts, [*Singular-vector spans beyond boundary format*](paper.pdf),
answers a question that remains meaningful even when singular rank-one tensors
span less than the expected space. Does their span still contain the original tensor?
For generic tensors the answer is yes, in every format and characteristic.

## Statements

Fix an algebraically closed field. In a product of vector spaces with chosen
coordinates, contract a tensor against a tuple of vectors in every slot but one,
using the coordinate bilinear forms. A tuple is singular if every vector is
nonzero and each resulting contraction is a scalar multiple of the corresponding
vector. The scalar may vanish. No normalisation or nonisotropy is required.

The [Challenge](Challenge.lean) contains three claims in
`SingularTensor.PrincipalTensor`.

* `theorem_1_3` gives a nonzero polynomial in the tensor entries and a tensor at
  which it is nonzero. Wherever the polynomial is nonzero, the given tensor lies
  in the linear span of the pure tensors arising from its own singular tuples.
  Any positive number of factors is allowed, including one-dimensional factors.
* `theorem_1_3_finite_linear_combination` expresses the same conclusion as a
  finite sum with coefficients in the field. The summands satisfy the contraction
  equations individually. The number of terms can depend on the tensor.
* `theorem_1_3_all_arities` extends the span statement to the empty product.
  There are then no contraction equations, and pure tensors span the whole space.

The first proof is in [TensorSpan](modules/SegreVerified/Stage030/TensorSpan.lean).
The other two are in [Stage032](modules/SegreVerified/Stage032.lean). The full
proof library is present. The remaining paper results fall outside this comparison.
A previous combined preflight failed on a definition in the separate symmetric
power rank statement. This comparison uses only definitions needed by Theorem 1.3.

## Verification and provenance

Run `lake exe cache get` and `lake build Challenge Solution` in this directory.
The Challenge contains three placeholders. The Solution imports the substantive
proof library and applies its corresponding theorems directly. The definitions
in `TensorStatements.lean` are reproduced in the Challenge so that the reader
can inspect the entire claim without importing any project code. The [Comparator configuration](comparator.json) permits only
`propext`, `Quot.sound` and `Classical.choice`.

Caius Folkerts maintains the Apache-2.0 development. [NOTICE](NOTICE) describes
the Tau Ceti contributions and the packaging of the proof and audit code.
[The metadata](formalization.yaml) identifies the original revision, AI assistance
and review status. Novelty has not been assessed.
