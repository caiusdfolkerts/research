module
public import Rigidity.Statements

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

def rescale (r : ℝ) (s : F → ℝ) : Framework d V F :=
  {P with p := fun i => r • P.p i, a := fun f => s f • P.a f}

def rescaleMotion (r : ℝ) (s : F → ℝ) : P.motions →ₗ[ℝ] (P.rescale r s).motions where
  toFun v := ⟨(fun i => r • v.val.1 i, fun f => s f • v.val.2 f), by
    obtain ⟨bars,faces,unit⟩ := v.property
    refine ⟨?_,?_,?_⟩
    · intro i j e
      simp [rescale, ← smul_sub, real_inner_smul_left, real_inner_smul_right, bars i j e]
    · intro f i h
      simp [rescale, ← smul_sub, real_inner_smul_left, real_inner_smul_right,
        ← mul_add, faces f i h]
    · intro f
      simp [rescale, real_inner_smul_left, real_inner_smul_right, unit]⟩
  map_add' := by
    intros
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [smul_add]
  map_smul' := by
    intro c v
    apply Subtype.ext
    apply Prod.ext
    · exact funext fun i => smul_comm r c (v.val.1 i)
    · exact funext fun f => smul_comm (s f) c (v.val.2 f)

variable [Fintype V] [Fintype F]

theorem rescale_lower {r : ℝ} {s : F → ℝ} (hr : r ≠ 0) (hs : ∀ f, s f ≠ 0) :
    P.nullity ≤ (P.rescale r s).nullity := by
  apply LinearMap.finrank_le_finrank_of_injective (f := P.rescaleMotion r s)
  intro v w h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact (smul_right_injective _ hr) (congrArg (fun z => z.val.1 i) h)
  · funext f
    exact (smul_right_injective _ (hs f)) (congrArg (fun z => z.val.2 f) h)

/-- Rescaling all positions by a common factor and each normal independently
preserves the dimension of the full motion space. -/
theorem rescale_nullity {r : ℝ} {s : F → ℝ} (hr : r ≠ 0) (hs : ∀ f, s f ≠ 0) :
    (P.rescale r s).nullity = P.nullity := by
  have eq : (P.rescale r s).rescale r⁻¹ (fun f => (s f)⁻¹) = P := by
    simp [rescale, inv_smul_smul₀ hr, inv_smul_smul₀ (hs _)]
  apply le_antisymm _ (P.rescale_lower hr hs)
  have le := (P.rescale r s).rescale_lower (inv_ne_zero hr) (fun f => inv_ne_zero (hs f))
  rwa [eq] at le

end ProjectiveRigidity.Framework
