module
public import Rigidity.RadialWork

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

/-- Coefficients reconstructing the polar centroid from the centroids
of its facets. They may be signed. -/
theorem center_affine {T : P.Face} (hd : 0 < dim T) :
    ∃ r : Link T → ℝ, (∑ j, r j) = 1 ∧ ∑ j, r j • center j.val = center T := by
  obtain ⟨i⟩ := link_nonempty hd
  let u := center T - center i.val
  have hu : u ∈ tangent T := by
    simpa only [sub_sub_sub_cancel_right] using
      (tangent T).sub_mem (center_mem T) (center_sub_mem i.property.1)
  let r (j : Link T) := (mass T)⁻¹ * (mass j.val * ⟪b j,u⟫)
  refine ⟨fun j => (if j = i then 1 else 0) + r j,?_,?_⟩
  · simp [r,Finset.sum_add_distrib,← Finset.mul_sum,(balance T).scalar]
  have e : (∑ j, r j • center j.val) = u := by
    unfold r
    simp only [← smul_smul (mass T)⁻¹,← Finset.smul_sum,divergence T u hu,
      inv_smul_smul₀ (mass_pos T).ne']
  simp [add_smul,Finset.sum_add_distrib,e,ite_smul,u]

/-- Compatibility at the top faces gives compatibility at the centroid
of every face, even when the vertex equations have dependencies. -/
theorem moment_lift (q : Link S → Space d) (β : Link S → ℝ)
    (linear : ∀ T : P.Face, dim T = 0 → ∃ y : Space d, ∀ i : Link S, i.val ≤ T →
      ⟪point T - point S,q i⟫ - β i = ⟪site i,y⟫) (T : P.Face) :
    ∃ y : Space d, ∀ i : Link S, i.val ≤ T →
      ⟪center T - point S,q i⟫ - β i = ⟪site i,y⟫ := by
  induction T using (measure (dim (P := P))).wf.induction with
  | h T ih =>
    by_cases hd : dim T = 0
    · rw [center_zero hd]
      exact linear T hd
    have low (j : Link T) := ih j.val (dim_lt j.property.lt)
    choose y hy using low
    obtain ⟨r,one,recover⟩ := center_affine (Nat.pos_of_ne_zero hd)
    refine ⟨∑ j, r j • y j,fun i hi => ?_⟩
    rw [inner_sum]
    simp only [real_inner_smul_right,← fun j => hy j i (hi.trans j.property.1),
      inner_sub_left,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul]
    rw [← recover,sum_inner]
    simp only [real_inner_smul_left]

end ProjectiveRigidity.Polytope
