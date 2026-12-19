module

public import HeineShephard.Curvature.CosetPolynomial
public import HeineShephard.Curvature.Zonal

/-!
# The rotation average as a spherical kernel

The identity is first proved for the first coordinate vector by integrating
over its stabilizer and then over O(d). Conjugation invariance gives the
formula at any unit vector. All measures are probability measures.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Metric Matrix.OrthogonalGroup
open scoped RealInnerProductSpace Polynomial

variable {d : ℕ}

theorem integral_insert_tail {f : Rotation (d + 1) → ℝ} (hf : Continuous f) :
    (∫ U, f U ∂haar (d + 1)) =
      ∫ U, ∫ B, f (U * tail d B) ∂haar d ∂haar (d + 1) := by
  let F := fun p : Rotation (d + 1) × Rotation d => p.1 * tail d p.2
  have hF : Continuous F := continuous_fst.mul ((continuous_tail d).comp continuous_snd)
  have hm : ((haar (d + 1)).prod (haar d)).map F = haar (d + 1) :=
    map_mul_fromBlocksTail_haarProbMeasure (d + 1)
  conv_lhs => rw [← hm, integral_map hF.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod (f ∘ F) ((hf.comp hF).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem integral_orbit (u : Sphere d) {f : Sphere d → ℝ} (hf : Continuous f) :
    (∫ v, f v ∂σ d) = ∫ U, f (actSphere U u) ∂haar d := by
  have : NeZero d := by
    refine ⟨fun hd => ?_⟩
    subst d
    exact sphere_ne_zero u (Subsingleton.elim _ _)
  rw [σ, ← map_actSphere_haarProbMeasure d u,
    integral_map (continuous_actSphere_left u).aemeasurable hf.aestronglyMeasurable]

theorem integral_average_axis (j : Fin d) (k : ℕ) {h : Sphere (d + 1) → ℝ} (hc : Continuous h) :
    (∫ U, peak U ^ k * h (actSphere U (axis 0)) ∂haar (d + 1)) =
      ∫ v, (cosetPolynomial j k).eval ⟪(axis 0).val, v.val⟫ * h v ∂σ (d + 1) := by
  rw [integral_insert_tail (by fun_prop), integral_orbit (axis 0) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [actSphere_mul, tail_fixes, integral_mul_const, inner_axis, column_action]
  rw [← cosetWeight_polynomial]
  rfl

theorem average_commutes (k : ℕ) (h : Sphere d → ℝ) (A : Rotation d) (u : Sphere d) :
    average k h (actSphere A u) = average k (h ∘ actSphere A) u := by
  unfold average
  congr 1
  conv_lhs => rw [← integral_mul_left_eq_self _ A]
  conv_rhs => rw [← integral_mul_right_eq_self _ A]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [Function.comp_apply, actSphere_mul, peak_comm A U]

theorem integral_average (j : Fin d) (k : ℕ) {h : Sphere (d + 1) → ℝ} (hc : Continuous h)
    (u : Sphere (d + 1)) :
    average k h u = (mass (d + 1) k)⁻¹ *
      ∫ v, (cosetPolynomial j k).eval ⟪u.val, v.val⟫ * h v ∂σ (d + 1) := by
  obtain ⟨A, rfl⟩ := exists_act (axis 0) u
  rw [average_commutes, average, integral_average_axis j k (hc.comp (continuous_actSphere_right A))]
  have hm : (σ (d + 1)).map (actSphere A) = σ (d + 1) := (measurePreserving_actSphere A).map_eq
  conv_rhs =>
    rw [← hm, integral_map
      (measurePreserving_actSphere A).measurable.aemeasurable (by fun_prop)]
  simp only [Function.comp_apply, inner_actSphere]

end HeineShephard.Curvature
