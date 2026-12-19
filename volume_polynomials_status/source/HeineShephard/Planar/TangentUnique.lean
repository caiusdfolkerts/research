module

public import HeineShephard.Planar.TangentSectors

/-! The oriented tangent-length measure is canonical, continuous and additive. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

def axisPart (f : Dir → ℝ) (v : Dir) :=
  (f (dirX 0) + f (dirX 1)) / 2 * |v.val.1| + (f (dirX 0) - f (dirX 1)) / 2 * v.val.1 +
  ((f (dirY 0) + f (dirY 1)) / 2 * |v.val.2| + (f (dirY 0) - f (dirY 1)) / 2 * v.val.2)

theorem continuous_axisPart (f : Dir → ℝ) : Continuous (axisPart f) := by
  unfold axisPart
  fun_prop

theorem vanish_sub_axis (f : Dir → ℝ) : VanishAxes (f - axisPart f) := by
  intro d hd
  have hh := d.property
  have hm : d = dirX 0 ∨ d = dirX 1 ∨ d = dirY 0 ∨ d = dirY 1 := by
    rcases hd with hx|hy
    · rw [hx] at hh
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ (show d.val.2 ^ 2 = (1:ℝ)^2 by linarith) with h|h
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext (Prod.ext hx h))))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext (Prod.ext hx h))))
    · rw [hy] at hh
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ (show d.val.1 ^ 2 = (1:ℝ)^2 by linarith) with h|h
      · exact Or.inl (Subtype.ext (Prod.ext h hy))
      · exact Or.inr (Or.inl (Subtype.ext (Prod.ext h hy)))
  rcases hm with rfl|rfl|rfl|rfl <;> norm_num [axisPart,dirX,dirY,signOf] <;> ring

variable {K A : Shape} {τ υ : FiniteMeasure Dir}

theorem Tangent.axis_integral (h : Tangent K τ) (f : Dir → ℝ) :
    (∫ v, axisPart f v ∂(τ : Measure Dir)) =
      width K * (f (dirX 0) + f (dirX 1)) + height K * (f (dirY 0) + f (dirY 1)) := by
  unfold axisPart
  rw [integral_add (dir_integrable τ (by fun_prop)) (dir_integrable τ (by fun_prop)),
    integral_add (dir_integrable τ (by fun_prop)) (dir_integrable τ (by fun_prop)),
    integral_add (dir_integrable τ (by fun_prop)) (dir_integrable τ (by fun_prop))]
  simp only [integral_const_mul,h.balance.1,h.balance.2,h.variation.1,h.variation.2]
  ring

theorem Tangent.unique (h : Tangent K τ) (g : Tangent K υ) : τ = υ := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have hf := f.continuous.sub (continuous_axisPart f)
  have he : (∫ v, ((f : Dir → ℝ) - axisPart f) v ∂(τ : Measure Dir)) =
      ∫ v, ((f : Dir → ℝ) - axisPart f) v ∂(υ : Measure Dir) := by
    rw [sum_sectors τ hf (vanish_sub_axis f),sum_sectors υ hf (vanish_sub_axis f),
      h.unique_corners g]
  simp only [Pi.sub_apply] at he
  rw [integral_sub (dir_integrable τ f.continuous) (dir_integrable τ (continuous_axisPart f)),
      integral_sub (dir_integrable υ f.continuous) (dir_integrable υ (continuous_axisPart f)),
      h.axis_integral,g.axis_integral] at he
  linarith only [he]

theorem continuous_tangent : Continuous tangent := by
  rw [continuous_iff_continuousAt]
  intro K
  apply tendsto_of_subseq_tendsto
  intro p hp
  obtain ⟨τ,hτ,φ,_,ht⟩ := tangent_subsequence hp (fun n => tangent_spec (p n))
  rw [hτ.unique (tangent_spec K)] at ht
  exact ⟨φ,ht⟩

theorem Tangent.add (h : Tangent K τ) (g : Tangent A υ) : Tangent (K+A) (τ+υ) := by
  intro B
  have hc : Continuous (fun v : Dir => edgeSupport B v.val) := (continuous_edgeSupport B).comp continuous_subtype_val
  rw [mixedArea_symm,mixedArea_add_left,mixedArea_symm _ K,mixedArea_symm _ A,
    mul_add,h B,g B,FiniteMeasure.toMeasure_add]
  exact (integral_add_measure (dir_integrable τ hc) (dir_integrable υ hc)).symm

theorem tangent_add (K A : Shape) : tangent (K+A) = tangent K + tangent A :=
  (tangent_spec _).unique ((tangent_spec K).add (tangent_spec A))

theorem corners_add (K A : Shape) : corners (K+A) = corners K + corners A := by
  unfold corners
  rw [tangent_add]
  ext i j : 1
  simp only [cornerPush,FiniteMeasure.toMeasure_add,withDensity_add_measure,Matrix.add_apply]
  exact Measure.map_add _ _ (measurable_slope.comp measurable_subtype_coe)

end HeineShephard.Interaction
