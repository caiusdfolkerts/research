module
public import Rigidity.ConeRestriction

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

theorem cancel_flags (f : ∀ i : Link S, Link i.val → ℝ)
    (anti : ∀ i U, f (other i U) (back i U) = -f i U) :
    ∑ i, ∑ U, f i U = 0 := by
  have swap := sum_reverse S f
  simp only [anti,Finset.sum_neg_distrib] at swap
  linarith

theorem switch_flags (f g : ∀ i : Link S, Link i.val → ℝ)
    (eq : ∀ i U, f (other i U) (back i U) - g (other i U) (back i U) = -(f i U - g i U)) :
    (∑ i, ∑ U, f i U) = ∑ i, ∑ U, g i U := by
  simpa only [Finset.sum_sub_distrib,sub_eq_zero] using
    cancel_flags (fun i U => f i U - g i U) eq

/-- Move a vector restriction across the two ends of each edge. -/
theorem vectorCut_exchange (X : Link S → Space d) (y : P.Face → Space d) :
    (∑ i : Link S, ∑ U : Link i.val, ∑ W : Link U.val,
      mass W.val * ⟪b W,vectorCut i X U⟫ * ⟪b i,y W.val⟫) =
    ∑ i : Link S, ∑ U : Link i.val, ∑ W : Link U.val,
      mass W.val * ⟪b U,y W.val⟫ * ⟪b W,X i⟫ := by
  apply switch_flags
  intro i U
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [vectorCut_pair,vectorCut_pair,cut,cut,pair_upper i U,pair_back i U,
    other_back,cosine_back,sine_back]
  ring!

theorem Tangential.angular_zero {X : Link S → Space d} (h : Tangential X) (y : P.Face → Space d) :
    ∑ i : Link S, ∑ U : Link i.val, ∑ W : Link U.val,
      mass W.val * ⟪b W,vectorCut i X U⟫ * ⟪b i,y W.val⟫ = 0 := by
  rw [vectorCut_exchange]
  have swap (i : Link S) := wedge_scalar i.val y (fun _ => X i) mass
  simp only [swap]
  apply cancel_flags
  intro i U
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [h.reverse]
  ring!

/-- Angular work for the stress. The correction in the edge restriction
places it in the tangent space where the first moment formula applies. -/
theorem angular_work (u : Link S → Space d) (hu : ConeField site u Adj)
    (ht : ∀ i, u i ∈ tangent S) (q : Link S → Space d) (β : Link S → ℝ)
    (linear : ∀ T : P.Face, dim T = 0 → ∃ y : Space d, ∀ i : Link S, i.val ≤ T →
      ⟪point T - point S,q i⟫ - β i = ⟪site i,y⟫) :
    ∑ i, ⟪stressAction (M mass) u i,q i⟫ = 0 := by
  choose y hy using moment_lift q β linear
  have h := scaled_tangential u hu ht
  apply Eq.trans _ (h.angular_zero y)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M_vector,real_inner_smul_left,sum_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [h.moment i U (q i) (β i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [hy W.val i (U.property.1.trans W.property.1),← height_pair i (y W.val)]
  ring!

end ProjectiveRigidity.Polytope
