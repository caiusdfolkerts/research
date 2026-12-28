module
public import Rigidity.Main
public import Rigidity.PrincipalDensity

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open Set MvPolynomial
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

/-- The given convex realization lies on at least one of the components
quantified over in the component assertion. -/
theorem realized_component (h : P.ConvexRealization) :
    ∃ Z, isRealComponent Z P.componentLocus ∧ P.coordinates ∈ Z := by
  apply component_through (realClosure_idem _)
  apply subset_realClosure
  exact h

variable [Fintype V] [Fintype F]

/-- The good principal open is dense in Z, and its convex realizations
alone are Zariski dense in Z. The nullity assertion holds on the whole
principal open, including its nonconvex points. -/
theorem component_open (hd : 3 ≤ d) (Z : Set (Coordinates d V F → ℝ))
    (hZ : isRealComponent Z P.componentLocus) :
    ∃ p : MvPolynomial (Coordinates d V F) ℝ,
      (∃ x ∈ Z, (P.atCoordinates x).ConvexRealization ∧ eval x p ≠ 0) ∧
      realZariskiClosure {x | x ∈ Z ∧ eval x p ≠ 0} = Z ∧
      realZariskiClosure {x | x ∈ Z ∧ (P.atCoordinates x).ConvexRealization ∧ eval x p ≠ 0} = Z ∧
      ∀ x ∈ Z, eval x p ≠ 0 → (P.atCoordinates x).nullity = (d+1).choose 2 := by
  obtain ⟨p,hp,rigid⟩ := P.generic_components hd Z hZ
  let C := {x | (P.atCoordinates x).ConvexRealization}
  have dense : Z ⊆ realZariskiClosure (C ∩ Z) := component_density hZ
  refine ⟨p,?_,principal_dense hZ.1 p hp (Subset.refl _) (subset_realClosure _),?_,rigid⟩
  · obtain ⟨x,hx,he⟩ := hp
    by_contra! h
    exact he (dense hx p fun y hy => h y hy.2 hy.1)
  · have eq : {x | x ∈ Z ∧ (P.atCoordinates x).ConvexRealization ∧ eval x p ≠ 0} =
        {x | x ∈ C ∩ Z ∧ eval x p ≠ 0} := by
      ext x
      simp only [C,mem_ofPred_eq,mem_inter_iff]
      exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
    rw [eq]
    exact principal_dense hZ.1 p hp inter_subset_right dense

end ProjectiveRigidity.Framework
