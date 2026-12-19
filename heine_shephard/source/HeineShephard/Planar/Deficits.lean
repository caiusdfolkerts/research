module

public import HeineShephard.Planar.SlopeVectors
public import HeineShephard.Planar.MomentClosure

/-! The inverse slope transform fills all four axial deficits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

def xMass (μ : Measure ℝ) := ∫ s, xVal s ∂μ
def yMass (μ : Measure ℝ) := ∫ s, yVal s ∂μ

theorem xMass_nonneg (μ : Measure ℝ) : 0 ≤ xMass μ :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem yMass_nonneg (μ : Measure ℝ) : 0 ≤ yMass μ :=
  integral_nonneg fun _ => (Real.exp_pos _).le

variable {w h : ℝ} {ρ : Slope}

theorem Admissible.row_bound (ha : Admissible w h ρ) (hw : 0 ≤ w) (i : Fin 2) :
    ∑ j, xMass (ρ i j) ≤ w := by
  rw [← ENNReal.ofReal_le_ofReal_iff hw,ENNReal.ofReal_sum_of_nonneg (fun j _ => xMass_nonneg _)]
  have he (j : Fin 2) : ENNReal.ofReal (xMass (ρ i j)) =
      slopeExponentialMoment (ρ i j) (-1/2) :=
    ofReal_integral_eq_lintegral_ofReal (ha.xInt i j) (.of_forall fun _ => (Real.exp_pos _).le)
  simp only [he]
  exact ha.1 i

theorem Admissible.col_bound (ha : Admissible w h ρ) (hh : 0 ≤ h) (j : Fin 2) :
    ∑ i, yMass (ρ i j) ≤ h := by
  rw [← ENNReal.ofReal_le_ofReal_iff hh,ENNReal.ofReal_sum_of_nonneg (fun i _ => yMass_nonneg _)]
  have he (i : Fin 2) : ENNReal.ofReal (yMass (ρ i j)) =
      slopeExponentialMoment (ρ i j) (1/2) :=
    ofReal_integral_eq_lintegral_ofReal (ha.yInt i j) (.of_forall fun _ => (Real.exp_pos _).le)
  simp only [he]
  exact ha.2 j

def dirX (i : Fin 2) : Dir := ⟨(signOf i,0), by simp [signOf_sq]⟩
def dirY (j : Fin 2) : Dir := ⟨(0,signOf j), by simp [signOf_sq]⟩

def deficitX (ρ : Slope) (w : ℝ) (i : Fin 2) := w - ∑ j, xMass (ρ i j)
def deficitY (ρ : Slope) (h : ℝ) (j : Fin 2) := h - ∑ i, yMass (ρ i j)

def atom (d : Dir) (c : ℝ) : Measure Dir := ENNReal.ofReal c • Measure.dirac d

instance finite_atom (d : Dir) (c : ℝ) : IsFiniteMeasure (atom d c) :=
  ⟨by simp [atom]⟩

def Admissible.directions (ha : Admissible w h ρ) : FiniteMeasure Dir :=
  ⟨(∑ i, ∑ j, arm (ρ i j) i j) +
    (∑ i, atom (dirX i) (deficitX ρ w i)) + (∑ j, atom (dirY j) (deficitY ρ h j)), by
      let := ha.arm_finite
      infer_instance⟩

theorem Admissible.integral (ha : Admissible w h ρ) (hw : 0 ≤ w) (hh : 0 ≤ h)
    {f : Dir → ℝ} (hf : Continuous f) :
    (∫ v, f v ∂(ha.directions : Measure Dir)) =
      (∑ i, ∑ j, ∫ v, f v ∂arm (ρ i j) i j) +
      (∑ i, deficitX ρ w i * f (dirX i)) + (∑ j, deficitY ρ h j * f (dirY j)) := by
  let := ha.arm_finite
  have hi (μ : Measure Dir) [IsFiniteMeasure μ] : Integrable f μ :=
    dir_integrable ⟨μ,inferInstance⟩ hf
  have hx (i : Fin 2) : 0 ≤ deficitX ρ w i := sub_nonneg.mpr (ha.row_bound hw i)
  have hy (j : Fin 2) : 0 ≤ deficitY ρ h j := sub_nonneg.mpr (ha.col_bound hh j)
  simp only [Admissible.directions,FiniteMeasure.toMeasure_mk,
    integral_add_measure (hi _) (hi _),integral_finsetSum_measure (fun _ _ => hi _)]
  simp only [atom,integral_smul_measure,integral_dirac,smul_eq_mul,
    ENNReal.toReal_ofReal (hx _), ENNReal.toReal_ofReal (hy _)]

theorem arm_x (μ : Measure ℝ) (i j : Fin 2) :
    (∫ v, v.val.1 ∂arm μ i j) = xMass μ * signOf i := by
  rw [integral_arm _ _ _ (f := fun v => v.val.1) (by fun_prop),xMass,← integral_mul_const]
  apply integral_congr_ae
  exact .of_forall fun s => congrArg Prod.fst (smul_unit (vector i j s))

theorem arm_y (μ : Measure ℝ) (i j : Fin 2) :
    (∫ v, v.val.2 ∂arm μ i j) = yMass μ * signOf j := by
  rw [integral_arm _ _ _ (f := fun v => v.val.2) (by fun_prop),yMass,← integral_mul_const]
  apply integral_congr_ae
  exact .of_forall fun s => congrArg Prod.snd (smul_unit (vector i j s))

theorem arm_abs_x (μ : Measure ℝ) (i j : Fin 2) :
    (∫ v, |v.val.1| ∂arm μ i j) = xMass μ := by
  rw [integral_arm _ _ _ (f := fun v => |v.val.1|) (by fun_prop),xMass]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  rw [← vector_abs_x i j s]
  change length (vector i j s) * |(unit (vector i j s)).val.1| = _
  simpa only [Prod.smul_fst, smul_eq_mul,abs_mul,abs_of_nonneg (length_nonneg _)] using
    congrArg (fun e : Plane => |e.1|) (smul_unit (vector i j s))

theorem arm_abs_y (μ : Measure ℝ) (i j : Fin 2) :
    (∫ v, |v.val.2| ∂arm μ i j) = yMass μ := by
  rw [integral_arm _ _ _ (f := fun v => |v.val.2|) (by fun_prop),yMass]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  rw [← vector_abs_y i j s]
  change length (vector i j s) * |(unit (vector i j s)).val.2| = _
  simpa only [Prod.smul_snd, smul_eq_mul,abs_mul,abs_of_nonneg (length_nonneg _)] using
    congrArg (fun e : Plane => |e.2|) (smul_unit (vector i j s))

end HeineShephard.Interaction
