module
public import Rigidity.Polarization

@[expose] public section
namespace ProjectiveRigidity
open Matrix

/-- Equilibrium of each virtual polar stress row (3.6), derived from the
telescoping oriented edge vectors of its polygon. -/
theorem virtualEquilibrium {I : Type*} [Fintype I] (next : Equiv.Perm I)
    (p : Vec3) (q v : I → Vec3) (μ : I → ℝ) (pp : p ⬝ᵥ p ≠ 0)
    (edges : ∀ i, v (next i)-v i = μ i • (p ⨯₃ q i)) :
    (-(∑ i, μ i*((p ⬝ᵥ q i)/(p ⬝ᵥ p)))) • p + ∑ i, μ i • q i = 0 := by
  let y := ∑ i, μ i • q i
  have py : p ⨯₃ y = 0 := by
    simp only [y,map_sum,map_smul,← edges,Finset.sum_sub_distrib,Equiv.sum_comp next,sub_self]
  have hy := cross_cross_eq_smul_sub_smul' p p y
  rw [py,map_zero] at hy
  replace hy := sub_eq_zero.mp hy.symm
  have yh := congrArg (fun z : Vec3 => (p ⬝ᵥ p)⁻¹ • z) hy.symm
  have ys : y = ((p ⬝ᵥ y)/(p ⬝ᵥ p)) • p := by
    simpa [smul_smul,pp,div_eq_inv_mul] using yh
  have coeff : (p ⬝ᵥ y)/(p ⬝ᵥ p) = ∑ i, μ i*((p ⬝ᵥ q i)/(p ⬝ᵥ p)) := by
    simp [y,dotProduct_sum,dotProduct_smul,Finset.sum_div,mul_div_assoc]
  rw [coeff] at ys
  change _ + y = 0
  rw [ys, neg_smul, neg_add_cancel]

end ProjectiveRigidity
