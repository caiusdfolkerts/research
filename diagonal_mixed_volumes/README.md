# Diagonal inequalities for mixed volumes

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-diagonal_mixed_volumes.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-diagonal_mixed_volumes.yml)

Lean 4 formalization of the main characterization in Caius Folkerts, [*Diagonal inequalities for mixed volumes*](paper.pdf).

A homogeneous polynomial of degree $d$ in $n$ variables is a volume polynomial if there are nonempty compact convex sets $K_1,\ldots,K_n$ in $\mathbb{R}^d$ whose weighted Minkowski sum has volume $p(t)$ for every $t\geq 0$. The theorem gives an enumerable family of rational inequalities on the full mixed-volume array $v$. Each coordinate is the corresponding coefficient of $p$ divided by its multinomial multiplicity. For positive $n,d$, realizability is equivalent to coordinatewise nonnegativity and all the tests

$$
\left(\sum_{\alpha\in J} v_\alpha\right)^2
\leq a\sum_\alpha w_\alpha v_\alpha^2.
$$

The declaration `RationalTests.enumerate` takes $n,d$ and a natural-number index. Each successful output specifies a finite set $J$, positive rational weights $w$, a nonnegative rational bound $a$, and a finite certificate. Soundness and completeness hold for real input coefficients, including zeros and repeated mixed volumes. The realizing sets may have any affine dimension.

## Main results

Declaration names below are in the namespace `Diagonal.Geometry`.

| Result | Lean declaration |
| --- | --- |
| **Main characterization for all $n,d$**, including the endpoints | [**`polynomial_iff`**](source/Diagonal/Geometry/Polynomials.lean#L83) |
| Necessary and sufficient enumerable rational inequalities for a polynomial | [`polynomial_iff_enumerated`](source/Diagonal/Geometry/Polynomials.lean) |
| The sharp diagonal inequalities for a polynomial | [`polynomial_iff_sharp`](source/Diagonal/Geometry/Polynomials.lean) |
| Attainment of each sharp constant and sufficiency of the full numerator | [`sharpConstant_attained`, `mixedLocus_iff_full_sharp`](source/Diagonal/Geometry.lean) |
| Finite geometric grid bounds and convergence | [`geometric_grid_bracket`, `geometric_grid_limits`](source/Diagonal/Geometry/Mesh.lean) |
| Executable enumeration and its correctness on coefficient arrays | [`RationalTests.enumerate`, `RationalTests.realizes_iff_enumerated`](source/Diagonal/Geometry/Rationality.lean) |
| Degree zero gives the constant one. With zero variables and positive degree, the polynomial is zero. | [`polynomial_zero_dim`, `polynomial_no_labels`](source/Diagonal/Geometry/Polynomials.lean) |

The enumeration uses certified rational interval bounds on finite coefficient nets from the earlier [volume-polynomial formalization](../volume_polynomials/). The geometric mesh estimates are proved separately. This proves computable enumeration independently of the paper’s exact volume algorithm for rational grid polytopes.

## Verification

With Git and Elan installed, run the following from the root of this repository.

```sh
cd diagonal_mixed_volumes
lake exe cache get
lake build
```

The package pins Lean and its dependencies. The default target builds the geometric proofs and runs an [axiom audit](source/Diagonal/Audit.lean) over the project declarations and their dependencies. It accepts only `propext`, `Classical.choice`, and `Quot.sound`.
