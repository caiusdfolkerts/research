module
public import Rigidity.System
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open scoped RealInnerProductSpace
variable {d : ℕ}

/-- Choice of the pole normal for the algebraic witness. -/
structure Axis (d : ℕ) where
  e : Space d
  unit : ⟪e,e⟫ = 1

namespace Axis

theorem avoiding {V : Type*} [Finite V] [Nonempty V] (p : V → Space d)
    (nz : ∀ i, p i ≠ 0) : ∃ h : Axis d, ∀ i, ⟪h.e,p i⟫ ≠ 0 := by
  obtain ⟨L,hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) p nz
  let v := (InnerProductSpace.toDual ℝ (Space d)).symm L.toContinuousLinearMap
  have ne (i : V) : ⟪v,p i⟫ ≠ 0 := by
    unfold v
    rw [InnerProductSpace.toDual_symm_apply]
    exact hL i
  have hv : v ≠ 0 := by
    intro hz
    exact ne (Classical.choice ‹Nonempty V›) (by rw [hz,inner_zero_left])
  have hn := norm_ne_zero_iff.mpr hv
  refine ⟨⟨‖v‖⁻¹ • v, ?_⟩, ?_⟩
  · rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hn, one_pow]
  · intro i
    exact (real_inner_smul_left _ _ _).trans_ne (mul_ne_zero (inv_ne_zero hn) (ne i))

variable (h : Axis d)

def proj : Module.End ℝ (Space d) :=
  LinearMap.id - (innerₗ _ h.e).smulRight h.e

theorem proj_apply (x : Space d) : h.proj x = x - ⟪h.e,x⟫ • h.e := rfl

@[simp] theorem orth (x : Space d) : ⟪h.e,h.proj x⟫ = 0 := by
  rw [proj_apply, inner_sub_right, real_inner_smul_right, unit, mul_one, sub_self]

@[simp] theorem orth' (x : Space d) : ⟪h.proj x,h.e⟫ = 0 := by
  rw [real_inner_comm, orth]

@[simp] theorem proj_e : h.proj h.e = 0 := by rw [proj_apply, unit, one_smul, sub_self]

@[simp] theorem proj_proj (x : Space d) : h.proj (h.proj x) = h.proj x := by
  rw [proj_apply, orth, zero_smul, sub_zero]

theorem symmetric (x y : Space d) : ⟪h.proj x,y⟫ = ⟪x,h.proj y⟫ := by
  rw [proj_apply, proj_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x h.e, mul_comm]

@[simp] theorem paired (x y : Space d) : ⟪h.proj x,h.proj y⟫ = ⟪x,h.proj y⟫ := by
  rw [symmetric, proj_proj]

theorem decompose (x : Space d) : h.proj x + ⟪h.e,x⟫ • h.e = x := sub_add_cancel _ _

theorem resolve {x y : Space d} (hp : h.proj x = h.proj y) (ha : ⟪h.e,x⟫ = ⟪h.e,y⟫) :
    x = y := by
  calc
    x = h.proj x + ⟪h.e,x⟫ • h.e := (h.decompose x).symm
    _ = y := by rw [hp, ha, decompose]

end Axis
end ProjectiveRigidity
