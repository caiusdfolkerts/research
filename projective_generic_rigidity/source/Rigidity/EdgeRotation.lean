module
public import Rigidity.Polarization

@[expose] public section
namespace ProjectiveRigidity
open Matrix

/-- A vector with zero cross product with a nonzero axis is its scalar multiple. -/
theorem parallelAxis (p z : Vec3) (pp : p ⬝ᵥ p ≠ 0) (h : p ⨯₃ z = 0) :
    z = ((z ⬝ᵥ p)/(p ⬝ᵥ p)) • p := by
  have h' := cross_cross_eq_smul_sub_smul' p p z
  rw [h, map_zero] at h'
  replace h' := sub_eq_zero.mp h'.symm
  rw [dotProduct_comm p z] at h'
  have hh := congrArg (fun w : Vec3 => (p ⬝ᵥ p)⁻¹ • w) h'.symm
  simpa [smul_smul, pp, div_eq_inv_mul] using hh

/-- Existence and uniqueness of the edge rotation (5.1) from the radial and
original bar equations. Independence of the endpoint rays makes the axis nonzero. -/
theorem edgeRotation (p q u v : Vec3) (pp : p ⬝ᵥ p ≠ 0)
    (nn : (p ⨯₃ q) ⬝ᵥ (p ⨯₃ q) ≠ 0)
    (pu : p ⬝ᵥ u = 0) (qv : q ⬝ᵥ v = 0)
    (bar : (p-q) ⬝ᵥ (u-v) = 0) :
    ∃! ρ : Vec3, ρ ⨯₃ p = u ∧ ρ ⨯₃ q = v := by
  let n := p ⨯₃ q
  let r := (p ⬝ᵥ p)⁻¹ • (p ⨯₃ u)
  have rp : r ⨯₃ p = u := by
    simp [r,cross_cross_eq_smul_sub_smul,dotProduct_comm u p,pu,smul_smul,pp]
  let z := v - r ⨯₃ q
  have qz : q ⬝ᵥ z = 0 := by simp [z,dotProduct_sub,qv]
  have pz : p ⬝ᵥ z = 0 := by
    have rot : p ⬝ᵥ (r ⨯₃ q) = -(q ⬝ᵥ u) := by
      rw [← rp, triple_product_permutation p r q, triple_product_permutation q r p,
        ← dotProduct_neg, cross_anticomm]
    simp only [sub_dotProduct,dotProduct_sub,pu,qv] at bar
    simp only [z,dotProduct_sub,rot]
    linarith
  have nz : n ⨯₃ z = 0 := by simp [n,cross_cross_eq_smul_sub_smul,pz,qz]
  let k := (z ⬝ᵥ n)/(n ⬝ᵥ n)
  have zk : z = k • n := parallelAxis n z nn nz
  let ρ := r + k • p
  have pos : ρ ⨯₃ p = u := by simp [ρ,rp]
  have endp : ρ ⨯₃ q = v := by
    change v - r ⨯₃ q = k • (p ⨯₃ q) at zk
    simp only [ρ,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    rw [← zk]
    abel
  refine ⟨ρ,⟨pos,endp⟩,?_⟩
  rintro σ ⟨sp,sq⟩
  let δ := σ - ρ
  have dp : δ ⨯₃ p = 0 := by simp [δ,sp,pos]
  have dq : δ ⨯₃ q = 0 := by simp [δ,sq,endp]
  have pd : p ⨯₃ δ = 0 := by rw [← cross_anticomm,dp,neg_zero]
  have par := parallelAxis p δ pp pd
  have kn := congrArg (fun a : Vec3 => (a ⨯₃ q) ⬝ᵥ n) par
  simp only [dq,zero_dotProduct,map_smul,LinearMap.smul_apply,smul_dotProduct,
    smul_eq_mul] at kn
  have k0 := (mul_eq_zero.mp kn.symm).resolve_right nn
  rw [k0,zero_smul] at par
  exact sub_eq_zero.mp par
end ProjectiveRigidity
