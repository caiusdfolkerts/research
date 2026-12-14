module
public import Rigidity.Statements

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
open Set
variable {V F : Type*} {d : ℕ} [Fintype V] (P : Framework d V F)

def centroid : Space d := (Fintype.card V : ℝ)⁻¹ • ∑ i, P.p i

/-- For each genuine facet the vertex centroid lies strictly below its plane.
This gives a simultaneous support-one normalization without extra assumptions. -/
theorem centroidBelow (h : P.ConvexRealization) (f : F) :
    ⟪P.a f,P.centroid⟫ < ⟪P.a f,P.p (P.root f)⟫ := by
  classical
  obtain ⟨_,spanP,_,_,_,faces,_⟩ := h
  obtain ⟨unit,face,_⟩ := faces f
  have hr : P.root f ∈ P.facetLabels f := P.root_incident f
  rw [face] at hr
  let b := ⟪P.a f,P.p (P.root f)⟫
  have leq (i : V) : ⟪P.a f,P.p i⟫ ≤ b := hr i
  have strict : ∃ i, ⟪P.a f,P.p i⟫ < b := by
    by_contra! hall
    have constant (x : Space d) : ⟪P.a f,x⟫ = b := by
      have mem : x ∈ affineSpan ℝ (range P.p) := by simp [spanP]
      refine affineSpan_induction mem ?_ ?_
      · rintro _ ⟨i,rfl⟩
        exact (leq i).antisymm (hall i)
      · intro c u v w hu hv hw
        simp [vsub_eq_sub, vadd_eq_add,inner_add_right,real_inner_smul_right,inner_sub_right,hu,hv,hw]
    have hz := constant 0
    have hn := constant (P.a f)
    simp at hz
    rw [← hz, inner_self_eq_zero] at hn
    simp [hn] at unit
  obtain ⟨i,hi⟩ := strict
  have hs := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => leq j) ⟨i,by simp,hi⟩
  have : Nonempty V := ⟨i⟩
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  change ⟪P.a f,P.centroid⟫ < b
  rw [centroid,real_inner_smul_right,inner_sum,← div_eq_inv_mul,div_lt_iff₀ hn]
  simpa [mul_comm] using hs

theorem supportOne (h : P.ConvexRealization) (f : F) :
    ∃ a : Space d, (∀ i, P.incident f i → ⟪a,P.p i-P.centroid⟫ = 1) ∧
      ∀ i, ¬ P.incident f i → ⟪a,P.p i-P.centroid⟫ < 1 := by
  have height := sub_pos.mpr (P.centroidBelow h f)
  obtain ⟨_,_,_,_,_,faces,_⟩ := h
  have face := (faces f).2.1
  have hr : P.root f ∈ P.facetLabels f := P.root_incident f
  rw [face] at hr
  refine ⟨(⟪P.a f,P.p (P.root f)⟫ - ⟪P.a f,P.centroid⟫)⁻¹ • P.a f, ?_, ?_⟩
  · intro i hi
    change i ∈ P.facetLabels f at hi
    rw [face] at hi
    rw [real_inner_smul_left,inner_sub_right,(hr i).antisymm (hi (P.root f)),inv_mul_cancel₀ height.ne']
  · intro i hi
    have lt : ⟪P.a f,P.p i⟫ < ⟪P.a f,P.p (P.root f)⟫ := by
      refine lt_of_le_of_ne (hr i) ?_
      intro he
      apply hi
      change i ∈ P.facetLabels f
      rw [face]
      intro j
      exact he.symm ▸ hr j
    rw [real_inner_smul_left,inner_sub_right,← div_eq_inv_mul,div_lt_one height]
    linarith
end ProjectiveRigidity.Framework
