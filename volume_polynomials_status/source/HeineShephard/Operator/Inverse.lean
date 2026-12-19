module

public import HeineShephard.Operator.Reduced

/-! # Positive comparison of the reduced resolvent with twice B⁻¹ -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H} {f : Signal L}

theorem B_coercive (hL : long L) (hh : small h) : IsCoercive (B L h) :=
  ⟨gap L,hL.gap_pos,fun u => by simpa only [sq,mul_assoc] using B_bound symbol_laws base_transform hL hh u⟩

def inverseB (hL : long L) (hh : small h) : Signal L ≃L[ℝ] Signal L :=
  (B_coercive hL hh).continuousLinearEquivOfBilin.symm

theorem inverseB_apply (hL : long L) (hh : small h) (u v : Signal L) :
    B L h (inverseB hL hh u) v = ⟪u,v⟫ := by
  rw [← (B_coercive hL hh).continuousLinearEquivOfBilin_apply]
  unfold inverseB
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem Principal.reduced_form (hf : Principal h f) (hL : long L) (hh : small h)
    (u : Signal L) :
    J L h (reduced f hL hh u) (reduced f hL hh u) = ⟪u,reduced f hL hh u⟫ := by
  rw [hf.reduced_equation,offPrincipal_selfAdjoint,offPrincipal_fix (hf.reduced_orthogonal _ _ _)]

/-- The inverse comparison as an inequality of quadratic forms.
The zero extension of R to the principal line allows every test vector. -/
theorem Principal.reduced_bounds (hf : Principal h f) (hL : long L) (hh : small h)
    (u : Signal L) :
    0 ≤ ⟪u,reduced f hL hh u⟫ ∧
      ⟪u,reduced f hL hh u⟫ ≤ 2 * ⟪u,inverseB hL hh u⟫ := by
  let z := reduced f hL hh u
  let w := inverseB hL hh u
  have hq : B L h z z ≤ 2 * ⟪u,z⟫ := by
    rw [← hf.reduced_form]
    exact hf.orthogonal_estimate hL hh (hf.reduced_orthogonal _ _ _)
  constructor
  · linarith [B_nonneg symbol_laws base_transform hL hh z]
  have hs := B_nonneg symbol_laws base_transform hL hh (z-(2:ℝ) • w)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul] at hs
  rw [B_symm h z w,inverseB_apply,inverseB_apply] at hs
  linarith

end HeineShephard.Spectral
