module
public import Rigidity.Statements

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open Matrix
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} (P : Framework d V F) {g : HomMatrix d}

theorem image_lift (hg : P.Admissible g) (i : V) :
    g *ᵥ P.homogeneous i =
      P.denominator g i • (P.projectiveImage g).homogeneous i := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [homogeneous, denominator]
  · simp [homogeneous, projectiveImage, mul_div_cancel₀ _ (hg.2 i).ne']

theorem pullback_form (hg : P.Admissible g) (i : V) (w : Fin (d+1) → ℝ) :
    P.homogeneous i ⬝ᵥ (g.transpose *ᵥ w) =
      P.denominator g i * ((P.projectiveImage g).homogeneous i ⬝ᵥ w) := by
  rw [dotProduct_transpose_mulVec, P.image_lift hg, dotProduct_smul, dotProduct_comm w]
  rfl

theorem pushforward_form (hg : P.Admissible g) (i : V) (w : Fin (d+1) → ℝ) :
    P.denominator g i * ((P.projectiveImage g).homogeneous i ⬝ᵥ (g⁻¹.transpose *ᵥ w)) =
      P.homogeneous i ⬝ᵥ w := by
  rw [← P.pullback_form hg, mulVec_mulVec, ← transpose_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.1), transpose_one, one_mulVec]

def spatialPart (w : Fin (d+1) → ℝ) : Space d :=
  WithLp.toLp 2 fun k => w k.castSucc

theorem lift_pairing (i : V) (w : Fin (d+1) → ℝ) :
    P.homogeneous i ⬝ᵥ w = ⟪spatialPart w, P.p i⟫ + w (Fin.last d) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  simp [homogeneous, spatialPart]

def supportForm (a : Space d) (i : V) : Fin (d+1) → ℝ :=
  Fin.snoc (fun k => a k) (-⟪a,P.p i⟫)

theorem support_pairing (a : Space d) (i j : V) :
    P.homogeneous j ⬝ᵥ P.supportForm a i = ⟪a,P.p j⟫ - ⟪a,P.p i⟫ := by
  rw [P.lift_pairing]
  have eq : spatialPart (P.supportForm a i) = a := by ext; simp [spatialPart, supportForm]
  rw [eq]
  simp [supportForm, sub_eq_add_neg]

theorem support_zero_set (w : Fin (d+1) → ℝ) (i : V)
    (hi : P.homogeneous i ⬝ᵥ w = 0) (hn : ∀ j, P.homogeneous j ⬝ᵥ w ≤ 0) :
    P.supportVertices (spatialPart w) = {j | P.homogeneous j ⬝ᵥ w = 0} := by
  ext j
  change (∀ k, ⟪spatialPart w,P.p k⟫ ≤ ⟪spatialPart w,P.p j⟫) ↔ _
  simp only [Set.mem_ofPred_eq, lift_pairing] at hi hn ⊢
  constructor
  · intro h
    linarith [h i, hn j]
  · intro h k
    linarith [hn k]

theorem support_at_max (a : Space d) {i : V} (hi : i ∈ P.supportVertices a) :
    P.supportVertices a = {j | P.homogeneous j ⬝ᵥ P.supportForm a i = 0} := by
  ext j
  simp only [Set.mem_ofPred_eq, P.support_pairing, sub_eq_zero]
  exact ⟨fun h => le_antisymm (hi j) (h i), fun h k => (hi k).trans h.ge⟩

theorem image_support (hg : P.Admissible g) (a : Space d) {i : V}
    (hi : i ∈ P.supportVertices a) :
    (P.projectiveImage g).supportVertices (spatialPart (g⁻¹.transpose *ᵥ P.supportForm a i)) =
      P.supportVertices a := by
  rw [(P.projectiveImage g).support_zero_set _ i, P.support_at_max a hi]
  · ext j
    simp only [Set.mem_ofPred_eq, ← P.pushforward_form hg j (P.supportForm a i),
      mul_eq_zero, (hg.2 j).ne', false_or]
  · apply (mul_eq_zero_iff_left (hg.2 i).ne').mp
    rw [P.pushforward_form hg, P.support_pairing, sub_self]
  · intro j
    apply nonpos_of_mul_nonpos_right _ (hg.2 j)
    rw [P.pushforward_form hg, P.support_pairing]
    exact sub_nonpos.mpr (hi j)

theorem preimage_support (hg : P.Admissible g) (a : Space d) {i : V}
    (hi : i ∈ (P.projectiveImage g).supportVertices a) :
    P.supportVertices (spatialPart (g.transpose *ᵥ (P.projectiveImage g).supportForm a i)) =
      (P.projectiveImage g).supportVertices a := by
  rw [P.support_zero_set _ i, (P.projectiveImage g).support_at_max a hi]
  · ext j
    simp only [Set.mem_ofPred_eq, P.pullback_form hg, mul_eq_zero, (hg.2 j).ne', false_or]
  · rw [P.pullback_form hg, support_pairing, sub_self, mul_zero]
  · intro j
    rw [P.pullback_form hg, support_pairing]
    exact mul_nonpos_of_nonneg_of_nonpos (hg.2 j).le (sub_nonpos.mpr (hi j))

end ProjectiveRigidity.Framework
