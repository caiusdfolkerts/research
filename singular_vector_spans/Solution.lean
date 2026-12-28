module
public import TensorStatements
public import SegreVerified

/-!
The independent vocabulary in TensorStatements is identical to the definitions
in Challenge. We apply the original results directly, using definitional equality.
-/

public section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace SingularTensor.PrincipalTensor

/-- Theorem 1.3 for every nonempty format over an algebraically closed field. -/
theorem theorem_1_3 (K : Type) [Field K] [IsAlgClosed K]
    (r : ℕ) (n : Fin (r+1) → ℕ) : GenericSpan K r n := by
  unfold GenericSpan
  exact PaperVerification.Segre.PrincipalTensor.theorem_1_3 (K := K) r n

/-- Explicit finite sum of singular pure tensors for every tensor on a nonempty principal open. -/
theorem theorem_1_3_finite_linear_combination (K : Type) [Field K] [IsAlgClosed K]
    (r : ℕ) (n : Fin (r + 1) → ℕ) : GenericFiniteSum K r n := by
  unfold GenericFiniteSum
  exact PaperVerification.Segre.PrincipalTensor.theorem_1_3_finite_linear_combination (K := K) r n

/-- Extension to all arities, including the empty tensor product. -/
theorem theorem_1_3_all_arities (K : Type) [Field K] [IsAlgClosed K]
    (r : ℕ) (n : Fin r → ℕ) : GenericSpanAllArities K r n := by
  unfold GenericSpanAllArities
  exact PaperVerification.Segre.PrincipalTensor.theorem_1_3_all_arities (K := K) r n

end SingularTensor.PrincipalTensor
