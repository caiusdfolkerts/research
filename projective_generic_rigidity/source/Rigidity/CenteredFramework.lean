module
public import Rigidity.Centering
public import Rigidity.NormalVelocity
public import Rigidity.ImageFaces

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
open Set
variable {d : ℕ} {V F : Type*} [Fintype V] (P : Framework d V F)

def centered (i : V) := P.p i - P.centroid
def height (f : F) := ⟪P.a f,P.centered (P.root f)⟫
def outward (f : F) := (P.height f)⁻¹ • P.a f

theorem height_pos (h : P.ConvexRealization) (f : F) : 0 < P.height f := by
  rw [height, centered, inner_sub_right]
  exact sub_pos.mpr (P.centroidBelow h f)

theorem normal_scale (h : P.ConvexRealization) (f : F) :
    P.a f = P.height f • P.outward f :=
  (smul_inv_smul₀ (P.height_pos h f).ne' _).symm

theorem outward_eq (h : P.ConvexRealization) (f : F) (i : V) (hi : P.incident f i) :
    ⟪P.centered i,P.outward f⟫ = 1 := by
  have eq := (h.2.2.2.2.2.1 f).2.1
  have hr : P.root f ∈ P.facetLabels f := P.root_incident f
  change i ∈ P.facetLabels f at hi
  rw [eq] at hr hi
  rw [real_inner_comm, outward, real_inner_smul_left]
  have same : ⟪P.a f,P.centered i⟫ = P.height f := by
    rw [height,centered,centered,inner_sub_right,inner_sub_right,(hr i).antisymm (hi _)]
  rw [same, inv_mul_cancel₀ (P.height_pos h f).ne']

theorem outward_lt (h : P.ConvexRealization) (f : F) (i : V) (hi : ¬P.incident f i) :
    ⟪P.centered i,P.outward f⟫ < 1 := by
  have eq := (h.2.2.2.2.2.1 f).2.1
  have hr : P.root f ∈ P.facetLabels f := P.root_incident f
  rw [eq] at hr
  rw [real_inner_comm, outward, real_inner_smul_left, ← div_eq_inv_mul,
    div_lt_one (P.height_pos h f), height, centered, centered, inner_sub_right,
    inner_sub_right, sub_lt_sub_iff_right]
  apply lt_of_le_of_ne (hr i)
  intro he
  apply hi
  change i ∈ P.facetLabels f
  rw [eq]
  intro j
  exact (hr j).trans he.ge

/-- Linear functionals on the centered rays of a facet are determined by
their values there, since the support plane misses the new origin. -/
theorem centered_facet_total (h : P.ConvexRealization) (f : F) (v : Space d)
    (hv : ∀ i, P.incident f i → ⟪P.centered i,v⟫ = 0) : v = 0 := by
  have orth : vectorSpan ℝ (P.p '' P.facetLabels f) ≤ (innerₗ _ v).ker := by
    have root : P.root f ∈ P.facetLabels f := P.root_incident f
    rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem P.p root), Submodule.span_le]
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    change ⟪v,P.p i - P.p (P.root f)⟫ = 0
    rw [real_inner_comm, ← sub_sub_sub_cancel_right (P.p i) (P.p (P.root f)) P.centroid,
      inner_sub_left]
    exact sub_eq_zero.mpr ((hv i hi).trans (hv _ root).symm)
  let r := P.centered (P.root f)
  let k := ⟪P.a f,v⟫ / P.height f
  have mem : v - k • r ∈ vectorSpan ℝ (P.p '' P.facetLabels f) := by
    rw [P.facetDirections h]
    change ⟪P.a f,v - k • r⟫ = 0
    rw [inner_sub_right, real_inner_smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (P.height_pos h f).ne').symm
  have eq : ⟪v,v - k • r⟫ = 0 := orth mem
  have zr : ⟪v,r⟫ = 0 := (real_inner_comm r v).trans (hv _ (P.root_incident f))
  rw [inner_sub_right, real_inner_smul_right, zr, mul_zero, sub_zero, inner_self_eq_zero] at eq
  exact eq

end ProjectiveRigidity.Framework
