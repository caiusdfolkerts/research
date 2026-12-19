module

public import HeineShephard.Planar.Tangent

/-! The weighted pushforward of the oriented tangent-length measure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

def weight (i j : Fin 2) (v : Plane) : ℝ :=
  if signIndex v.1 = i ∧ signIndex v.2 = j then (atomWeight v : ℝ) else 0

theorem weight_nonneg (i j : Fin 2) (v : Plane) : 0 ≤ weight i j v := by
  unfold weight
  split <;> positivity

theorem sign_eventually {x : ℝ} (hx : x ≠ 0) :
    ∀ᶠ t in 𝓝 x, signIndex t = signIndex x := by
  rcases hx.lt_or_gt with hx|hx
  · filter_upwards [gt_mem_nhds hx] with t ht
    simp [signIndex, not_le.mpr ht, not_le.mpr hx]
  · filter_upwards [lt_mem_nhds hx] with t ht
    simp [signIndex, le_of_lt ht, hx.le]

theorem continuous_weighted (i j : Fin 2) (f : ℝ →ᵇ ℝ) :
    Continuous (fun v : Plane => weight i j v * f (atomSlope v)) := by
  rw [continuous_iff_continuousAt]
  intro v
  have hc : Continuous (fun v : Plane => Real.sqrt (|v.1| * |v.2|)) := by fun_prop
  by_cases h : v.1 = 0 ∨ v.2 = 0
  · have hv : Real.sqrt (|v.1| * |v.2|) = 0 := by rcases h with h|h <;> simp [h]
    have hv' : weight i j v = 0 := by simp [weight, atomWeight, hv]
    rw [ContinuousAt, hv', zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun u =>
      Real.sqrt (|u.1| * |u.2|) * ‖f‖) ?_ ?_
    · intro u
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _ _)]
      exact mul_le_mul (by unfold weight atomWeight; split; exact le_rfl; exact Real.sqrt_nonneg _)
        (f.norm_coe_le_norm _) (norm_nonneg _) (Real.sqrt_nonneg _)
    · simpa only [hv,zero_mul] using (hc.tendsto v).mul_const ‖f‖
  push Not at h
  have hs : ContinuousAt atomSlope v := by
    unfold atomSlope
    exact ((continuous_snd.abs.continuousAt.div continuous_fst.abs.continuousAt
      (abs_ne_zero.mpr h.1))).log (div_ne_zero (abs_ne_zero.mpr h.2) (abs_ne_zero.mpr h.1))
  have hw : ContinuousAt (weight i j) v := by
    have he : weight i j =ᶠ[𝓝 v] fun u =>
        if signIndex v.1 = i ∧ signIndex v.2 = j then Real.sqrt (|u.1| * |u.2|) else 0 := by
      filter_upwards [(continuous_fst.tendsto v).eventually (sign_eventually h.1),
        (continuous_snd.tendsto v).eventually (sign_eventually h.2)] with u hu hv
      simp only [weight, hu, hv]
      rfl
    refine ContinuousAt.congr ?_ he.symm
    split_ifs
    · exact hc.continuousAt
    · exact continuousAt_const
  exact hw.mul (f.continuous.continuousAt.comp hs)

theorem continuous_weight (i j : Fin 2) : Continuous (weight i j) := by
  simpa using continuous_weighted i j (1 : ℝ →ᵇ ℝ)

theorem measurable_slope : Measurable atomSlope := by unfold atomSlope; fun_prop

/-- On the tangent circle multiply by √(|u||v|) in the sign sector and push the
resulting measure forward by log |v/u|. The slope on an axis is immaterial. -/
def cornerPush (τ : FiniteMeasure Dir) : Slope := fun i j =>
  ((τ : Measure Dir).withDensity (fun v => ENNReal.ofReal (weight i j v.val))).map
    (fun v => atomSlope v.val)

instance finite_cornerPush (τ : FiniteMeasure Dir) (i j : Fin 2) :
    IsFiniteMeasure (cornerPush τ i j) := by
  let g : Dir →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨_,(continuous_weight i j).comp continuous_subtype_val⟩
  have hi : Integrable (fun v : Dir => weight i j v.val) (τ : Measure Dir) := g.integrable _
  let := isFiniteMeasure_withDensity_ofReal hi.2
  unfold cornerPush
  infer_instance

theorem integral_cornerPush (τ : FiniteMeasure Dir) (i j : Fin 2) {f : ℝ → ℝ}
    (hf : Measurable f) :
    (∫ s, f s ∂(cornerPush τ i j)) =
      ∫ v, weight i j v.val * f (atomSlope v.val) ∂(τ : Measure Dir) := by
  erw [cornerPush, integral_map (measurable_slope.comp measurable_subtype_coe).aemeasurable
    hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      ((continuous_weight i j).measurable.comp measurable_subtype_coe).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (weight_nonneg _ _ _), smul_eq_mul]

def asFinite (μ : Measure ℝ) [IsFiniteMeasure μ] : FiniteMeasure ℝ := ⟨μ,inferInstance⟩

theorem continuous_cornerPush (i j : Fin 2) :
    Continuous (fun τ : FiniteMeasure Dir => asFinite (cornerPush τ i j)) := by
  rw [continuous_iff_continuousAt]
  intro τ
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [asFinite, FiniteMeasure.toMeasure_mk, integral_cornerPush _ _ _ f.continuous.measurable]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id
    (BoundedContinuousFunction.mkOfCompact
      ⟨_, (continuous_weighted i j f).comp continuous_subtype_val⟩)

theorem weighted_smul (i j : Fin 2) (v : Plane) (f : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    weight i j (r • v) * f (atomSlope (r • v)) = r * (weight i j v * f (atomSlope v)) := by
  rcases hr.eq_or_lt with hr|hr
  · simp [←hr, weight, atomWeight]
  have hw : (atomWeight (r • v) : ℝ) = r * (atomWeight v : ℝ) := by
    simp only [atomWeight, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      abs_mul, abs_of_pos hr]
    change Real.sqrt (r * |v.1| * (r * |v.2|)) = r * Real.sqrt (|v.1| * |v.2|)
    rw [show r * |v.1| * (r * |v.2|) = r ^ 2 * (|v.1| * |v.2|) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  have hs : atomSlope (r • v) = atomSlope v := by
    simp only [atomSlope, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      abs_mul, abs_of_pos hr, mul_div_mul_left _ _ hr.ne']
  simp only [hs, weight, hw, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    signIndex_pos_mul hr]
  split <;> ring

theorem cornerPush_polygon {ι : Type} [Fintype ι] (e : ι → Plane) :
    cornerPush (tangentMeasure e) = cornerMatrix e := by
  ext i j : 1
  suffices asFinite (cornerPush (tangentMeasure e) i j) = asFinite (cornerMatrix e i j) from
    congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ)) this
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  simp only [asFinite,FiniteMeasure.toMeasure_mk, integral_cornerPush _ _ _ f.continuous.measurable,
    integral_tangentMeasure, cornerMatrix]
  rw [integral_finsetSum_measure fun k _ => integrable_cornerAtom (e k) i j f]
  apply Finset.sum_congr rfl
  intro k _
  rw [← weighted_smul _ _ _ _ _ (length_nonneg _),smul_unit]
  unfold cornerAtom weight
  split
  · exact (integral_slopeAtom (e k) f).symm
  · simp

end HeineShephard.Interaction
