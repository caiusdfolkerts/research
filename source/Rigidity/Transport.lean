module
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace ProjectiveRigidity
variable {E V : Type*} [AddCommGroup E] [Module ℝ E]

/-- Homogeneous positions and bar covectors in the new affine chart (§2.1). -/
noncomputable def transportPoint (g : E ≃ₗ[ℝ] E) (s : ℝ) (x : E) := s⁻¹ • g x
noncomputable def transportCovector (g : E ≃ₗ[ℝ] E) (s : ℝ) (a : Module.Dual ℝ E) :=
  s⁻¹ • a.comp g.symm.toLinearMap

theorem transportPair (g : E ≃ₗ[ℝ] E) (s t : ℝ) (a : Module.Dual ℝ E) (x : E) :
    transportCovector g s a (transportPoint g t x) = s⁻¹*t⁻¹*a x := by
  simp [transportPoint,transportCovector,mul_assoc,mul_left_comm]

theorem projectiveBarIff (g : E ≃ₗ[ℝ] E) (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0)
    (a b : Module.Dual ℝ E) (x y : E) :
    transportCovector g s a (transportPoint g t y) +
      transportCovector g t b (transportPoint g s x) = 0 ↔ a y + b x = 0 := by
  rw [transportPair, transportPair, mul_comm t⁻¹ s⁻¹, ← mul_add]
  simp [hs, ht]

theorem transportDependence [Fintype V] (g : E ≃ₗ[ℝ] E) (s c : V → ℝ)
    (x : V → E) (hs : ∀ i, s i ≠ 0) :
    (∑ i, (s i*c i) • transportPoint g (s i) (x i)) = g (∑ i, c i • x i) := by
  simp only [transportPoint, smul_smul, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (s i), mul_assoc, mul_inv_cancel₀ (hs i), mul_one]

end ProjectiveRigidity
