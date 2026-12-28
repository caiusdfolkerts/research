module
public import Mathlib

/-!
# A generic tensor lies in the span of its singular rank-one tensors

Theorem 1.3 of *Singular-vector spans beyond boundary format*. The coordinates
below use the standard bases and bilinear pairings. Generic means that the
conclusion holds throughout some nonempty principal open in these coordinates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators TensorProduct

namespace SingularTensor.Staircase

variable {I : Type*} [Fintype I]

/-- Indices for the tensor entries in format (nᵢ + 1). -/
abbrev Cell (n : I → ℕ) := ∀ i, Fin (n i + 1)

end SingularTensor.Staircase

namespace SingularTensor.TangentKernel

open scoped Classical
variable {R : Type*} [CommRing R]

/-- The coordinate bilinear form as a linear functional in its second argument. -/
def pairing {S : Type*} [Fintype S] (v : S → R) : (S → R) →ₗ[R] R where
  toFun w := ∑ a, v a * w a
  map_add' w z := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_left_comm _ _ _

end SingularTensor.TangentKernel

namespace SingularTensor.ActualTensorSpan

open scoped Classical

variable (K : Type*) [Field K] {I : Type*} [Fintype I] [DecidableEq I]
variable (σ : I → Type*) [∀ i,Fintype (σ i)]

/-- The paper's tensor space, using the actual universal tensor product. -/
abbrev Tensor := ⨂[K] i, (σ i → K)

/-- The actual tensor product of the standard coordinate bases. -/
def tensorBasis : Module.Basis (∀ i,σ i) K (Tensor K σ) :=
  Basis.piTensorProduct (fun i => Pi.basisFun K (σ i))

/-- Every tensor entry, in the tensor product of the original coordinate bases. -/
def coefficients : Tensor K σ ≃ₗ[K] ((∀ i,σ i) → K) :=
  (tensorBasis K σ).equivFun

/-- Literal contraction: all other slots are evaluated against their
coordinate bilinear pairings, and the remaining slot against a coordinate
functional. This uses the actual tensor product of dual maps. -/
def tensorContraction (v : ∀ i,σ i → K) (i : I) :
    Tensor K σ →ₗ[K] (σ i → K) :=
  LinearMap.pi (fun a => PiTensorProduct.dualDistrib
    (PiTensorProduct.tprod K
      (Function.update (fun j => TangentKernel.pairing (v j)) i
        (LinearMap.proj a : (σ i → K) →ₗ[K] K))))

/-- All original nonzero factor vectors satisfy every genuine tensor
contraction proportionality condition. -/
def IsSingularTuple (T : Tensor K σ) (v : ∀ i,σ i → K) : Prop :=
  (∀ i,v i≠0) ∧ ∀ i,∃ c : K,tensorContraction K σ v i T=c • v i

/-- Actual singular rank-one tensors in the actual tensor product. -/
def singularRankOneSet (T : Tensor K σ) : Set (Tensor K σ) :=
  {B | ∃ v : ∀ i,σ i → K,IsSingularTuple K σ T v ∧ B=PiTensorProduct.tprod K v}

/-- Their ordinary linear span inside the original tensor product. -/
def singularSpan (T : Tensor K σ) : Submodule K (Tensor K σ) :=
  Submodule.span K (singularRankOneSet K σ T)

end SingularTensor.ActualTensorSpan

namespace SingularTensor.PrincipalTensor

open Staircase

/-- Theorem 1.3 for every nonempty format over an algebraically closed field. -/
def GenericSpan (K : Type) [Field K] (r : ℕ) (n : Fin (r+1) → ℕ) : Prop :=
    ∃ p : MvPolynomial (Cell n) K, p ≠ 0 ∧
      (∃ T : ActualTensorSpan.Tensor K (fun i => Fin (n i+1)),
        MvPolynomial.eval (ActualTensorSpan.coefficients K (fun i => Fin (n i+1)) T) p ≠ 0) ∧
      ∀ T : ActualTensorSpan.Tensor K (fun i => Fin (n i+1)),
        MvPolynomial.eval (ActualTensorSpan.coefficients K (fun i => Fin (n i+1)) T) p ≠ 0 →
          T ∈ ActualTensorSpan.singularSpan K (fun i => Fin (n i+1)) T

/-- Explicit finite sum of singular pure tensors for every tensor on a nonempty principal open. -/
def GenericFiniteSum (K : Type) [Field K] (r : ℕ) (n : Fin (r + 1) → ℕ) : Prop :=
    ∃ p : MvPolynomial (Cell n) K, p ≠ 0 ∧
      (∃ T : ActualTensorSpan.Tensor K (fun i => Fin (n i + 1)),
        MvPolynomial.eval
          (ActualTensorSpan.coefficients K (fun i => Fin (n i + 1)) T) p ≠ 0) ∧
      ∀ T : ActualTensorSpan.Tensor K (fun i => Fin (n i + 1)),
        MvPolynomial.eval
          (ActualTensorSpan.coefficients K (fun i => Fin (n i + 1)) T) p ≠ 0 →
        ∃ (m : ℕ) (v : Fin m → (∀ i, Fin (n i + 1) → K)) (c : Fin m → K),
          (∀ j i, v j i ≠ 0) ∧
          (∀ j i, ∃ a : K,
            ActualTensorSpan.tensorContraction K (fun i => Fin (n i + 1))
              (v j) i T = a • v j i) ∧
          T = ∑ j, c j • PiTensorProduct.tprod K (v j)

/-- Extension to all arities, including the empty tensor product. -/
def GenericSpanAllArities (K : Type) [Field K] (r : ℕ) (n : Fin r → ℕ) : Prop :=
    ∃ p : MvPolynomial (Cell n) K, p ≠ 0 ∧
      (∃ T : ActualTensorSpan.Tensor K (fun i => Fin (n i + 1)),
        MvPolynomial.eval
          (ActualTensorSpan.coefficients K (fun i => Fin (n i + 1)) T) p ≠ 0) ∧
      ∀ T : ActualTensorSpan.Tensor K (fun i => Fin (n i + 1)),
        MvPolynomial.eval
          (ActualTensorSpan.coefficients K (fun i => Fin (n i + 1)) T) p ≠ 0 →
          T ∈ ActualTensorSpan.singularSpan K (fun i => Fin (n i + 1)) T

/-- Theorem 1.3 for every nonempty format over an algebraically closed field. -/
theorem theorem_1_3 (K : Type) [Field K] [IsAlgClosed K]
    (r : ℕ) (n : Fin (r+1) → ℕ) : GenericSpan K r n := by
  sorry

/-- Explicit finite sum of singular pure tensors for every tensor on a nonempty principal open. -/
theorem theorem_1_3_finite_linear_combination (K : Type) [Field K] [IsAlgClosed K]
    (r : ℕ) (n : Fin (r + 1) → ℕ) : GenericFiniteSum K r n := by
  sorry

/-- Extension to all arities, including the empty tensor product. -/
theorem theorem_1_3_all_arities (K : Type) [Field K] [IsAlgClosed K]
    (r : ℕ) (n : Fin r → ℕ) : GenericSpanAllArities K r n := by
  sorry

end SingularTensor.PrincipalTensor
