module

public import HeineShephard.Planar.DefinableSlice

/-! One-sided limits of partial graphs expressed inside the real field expansion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

namespace FO

def Near (R : ℝ → ℝ → Prop) (y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℝ, t ∈ Ioo (0:ℝ) δ → ∃ z, R t z ∧ |z-y| < ε

theorem near_iff {R : ℝ → ℝ → Prop} {F : ℝ → ℝ} {u y : ℝ}
    (hR : ∀ᶠ t in 𝓝[>] 0, ∀ z, R t z ↔ F t = z) (h : Tendsto F (𝓝[>] 0) (𝓝 u)) :
    u = y ↔ Near R y := by
  constructor
  · rintro rfl ε hε
    obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hR.and (Metric.tendsto_nhds.mp h ε hε))
    refine ⟨δ,hδ,fun t ht => ⟨F t,((hδ' ht).1 _).mpr rfl,?_⟩⟩
    simpa only [Real.dist_eq] using (hδ' ht).2
  · intro hy
    apply tendsto_nhds_unique h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := hy ε hε
    filter_upwards [hR,mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,Subset.rfl⟩] with t ht hdt
    obtain ⟨z,hz,hz'⟩ := hδ' t hdt
    rw [Real.dist_eq,(ht z).mp hz]
    exact hz'

variable {L : FirstOrder.Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {ι : Type} {e f z t : (ι → ℝ) → ℝ}

theorem near_def {R : (ι → ℝ) → ℝ → ℝ → Prop}
    (hR : ∀ {κ : Type} (g : ι → κ) (t z : (κ → ℝ) → ℝ),
      A.DefinableFun L t → A.DefinableFun L z →
        A.Definable L {x | R (x ∘ g) (t x) (z x)})
    (he : A.DefinableFun L e) :
    A.Definable L {x | Near (R x) (e x)} := by
  unfold Near
  apply Definable.forall_real
  apply Definable.imp (DefinableFun.zero.lt (DefinableFun.proj L))
  apply Definable.exists_real
  apply both (DefinableFun.zero.lt (DefinableFun.proj L))
  apply Definable.forall_real
  apply Definable.imp (Ioo_def DefinableFun.zero (DefinableFun.proj L) (DefinableFun.proj L))
  apply Definable.exists_real
  apply both (hR (fun i => some (some (some (some i)))) _ _
    (DefinableFun.proj L) (DefinableFun.proj L))
  exact abs_lt_def ((DefinableFun.proj L).sub (he.reindex (fun i => some (some (some (some i))))))
    (DefinableFun.proj L)


end FO
end HeineShephard.Interaction
