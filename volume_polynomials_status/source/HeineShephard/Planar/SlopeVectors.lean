module

public import HeineShephard.Planar.Minkowski

/-! Inverting the nonaxial slope transform before adding the four deficits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

def signOf (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem signOf_abs (i : Fin 2) : |signOf i| = 1 := by unfold signOf; split <;> simp

theorem signOf_sq (i : Fin 2) : signOf i ^ 2 = 1 := by unfold signOf; split <;> simp

theorem signOf_index (i : Fin 2) : signIndex (signOf i) = i := by
  fin_cases i <;> norm_num [signOf,signIndex]

def xVal (s : ℝ) := Real.exp ((-1 / 2 : ℝ)*s)
def yVal (s : ℝ) := Real.exp ((1 / 2 : ℝ)*s)

def vector (i j : Fin 2) (s : ℝ) : Plane :=
  (xVal s * signOf i,yVal s * signOf j)

theorem vector_abs_x (i j : Fin 2) (s : ℝ) : |(vector i j s).1| = xVal s := by
  simp [vector,abs_mul,signOf_abs,xVal]

theorem vector_abs_y (i j : Fin 2) (s : ℝ) : |(vector i j s).2| = yVal s := by
  simp [vector,abs_mul,signOf_abs,yVal]

theorem vector_slope (i j : Fin 2) (s : ℝ) : atomSlope (vector i j s) = s := by
  rw [atomSlope,vector_abs_x,vector_abs_y,xVal,yVal,← Real.exp_sub,Real.log_exp]
  ring

theorem vector_weight (i j k l : Fin 2) (s : ℝ) :
    weight k l (vector i j s) = if i = k ∧ j = l then 1 else 0 := by
  have hw : (atomWeight (vector i j s) : ℝ) = 1 := by
    change Real.sqrt (|(vector i j s).1| * |(vector i j s).2|) = 1
    rw [vector_abs_x,vector_abs_y,xVal,yVal,← Real.exp_add,
      show (-1 / 2:ℝ) * s + 1 / 2 * s = 0 by ring,Real.exp_zero,Real.sqrt_one]
  have hx : 0 < xVal s := Real.exp_pos _
  have hy : 0 < yVal s := Real.exp_pos _
  rw [weight,hw]
  simp only [vector,signIndex_pos_mul hx,signIndex_pos_mul hy,signOf_index]

theorem measurable_unit : Measurable unit := by
  have hc : Continuous length := by unfold length; fun_prop
  apply Measurable.subtype_mk (f := fun v => (unit v).val)
  have he (v : Plane) : (unit v).val = if length v = 0 then (1,0) else (length v)⁻¹ • v := by
    unfold unit
    split_ifs <;> rfl
  simp only [he]
  exact Measurable.ite (measurableSet_eq_fun hc.measurable measurable_const)
    measurable_const (hc.measurable.inv.smul measurable_id)

theorem continuous_vector (i j : Fin 2) : Continuous (vector i j) := by
  unfold vector xVal yVal
  fun_prop

def arm (μ : Measure ℝ) (i j : Fin 2) : Measure Dir :=
  (μ.withDensity (fun s => ENNReal.ofReal (length (vector i j s)))).map
    (fun s => unit (vector i j s))

variable {w h : ℝ} {ρ : Slope}

theorem Admissible.xInt (ha : Admissible w h ρ) (i j : Fin 2) :
    Integrable xVal (ρ i j) :=
  slopeExponentialMoment_integrable ((ha.row i j).trans_lt ENNReal.ofReal_lt_top)

theorem Admissible.yInt (ha : Admissible w h ρ) (i j : Fin 2) :
    Integrable yVal (ρ i j) :=
  slopeExponentialMoment_integrable ((ha.col i j).trans_lt ENNReal.ofReal_lt_top)

theorem Admissible.arm_finite (ha : Admissible w h ρ) (i j : Fin 2) :
    IsFiniteMeasure (arm (ρ i j) i j) := by
  have hl : Integrable (fun s => length (vector i j s)) (ρ i j) := by
    refine ((ha.xInt i j).add (ha.yInt i j)).mono' ?_ (.of_forall fun s => ?_)
    · exact ((show Continuous length by unfold length; fun_prop).comp
        (continuous_vector i j)).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_nonneg (length_nonneg _)]
      simpa only [vector_abs_x,vector_abs_y,Pi.add_apply] using length_le (vector i j s)
  let := isFiniteMeasure_withDensity_ofReal hl.2
  unfold arm
  infer_instance

theorem integral_arm (μ : Measure ℝ) (i j : Fin 2) {f : Dir → ℝ} (hf : Measurable f) :
    (∫ v, f v ∂arm μ i j) =
      ∫ s, length (vector i j s) * f (unit (vector i j s)) ∂μ := by
  have hc : Continuous length := by unfold length; fun_prop
  erw [arm, integral_map (measurable_unit.comp (continuous_vector i j).measurable).aemeasurable
    hf.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul
      ((hc.comp (continuous_vector i j)).measurable.ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (length_nonneg _), smul_eq_mul]

theorem arm_corner (μ : Measure ℝ) (i j k l : Fin 2) (f : ℝ →ᵇ ℝ) :
    (∫ v, weight k l v.val * f (atomSlope v.val) ∂arm μ i j) =
      if i = k ∧ j = l then ∫ s, f s ∂μ else 0 := by
  erw [integral_arm _ _ _ ((continuous_weighted k l f).comp continuous_subtype_val).measurable]
  simp only [Function.comp_apply,← weighted_smul _ _ _ _ _ (length_nonneg _),smul_unit,
    vector_slope,vector_weight]
  split <;> simp_all

end HeineShephard.Interaction
