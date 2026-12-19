module

public import HeineShephard.Planar.TangentCompact
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! Approximation of balanced measures by finite balanced lists of directed edges. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

theorem length_smul (r : ℝ) (hr : 0 ≤ r) (v : Dir) :
    length (r • v.val) = r := by
  simp only [length,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,← mul_add,
    v.property,mul_one,Real.sqrt_sq hr]

theorem unit_smul (r : ℝ) (hr : 0 ≤ r) (v : Dir) (f : Dir → ℝ) :
    length (r • v.val) * f (unit (r • v.val)) = r * f v := by
  rw [length_smul r hr]
  rcases hr.eq_or_lt with hr|hr
  · simp [←hr]
  have he := smul_unit (r • v.val)
  rw [length_smul r hr.le] at he
  exact congrArg (fun u : Dir => r * f u) (Subtype.ext (smul_right_injective _ hr.ne' he))

/-- A simple map on directions produces one edge for each value. -/
def simpleEdge (τ : FiniteMeasure Dir) (g : SimpleFunc Dir Dir) (k : ↥g.range) : Plane :=
  (τ : Measure Dir).real (g ⁻¹' {k.val}) • k.val.val

theorem integral_simple (τ : FiniteMeasure Dir) (g : SimpleFunc Dir Dir) (f : Dir → ℝ) :
    (∫ v, f (g v) ∂(τ : Measure Dir)) =
    ∑ k : ↥g.range, (τ : Measure Dir).real (g ⁻¹' {k.val}) * f k.val := by
  classical
  trans ∑ k ∈ g.range, (τ : Measure Dir).real (g ⁻¹' {k}) * f k
  swap
  · exact (Finset.sum_attach g.range (fun k => (τ : Measure Dir).real (g ⁻¹' {k}) * f k)).symm
  have he (v : Dir) : f (g v) = ∑ k ∈ g.range,
      (g ⁻¹' {k}).indicator (fun _ => f k) v := by
    rw [Finset.sum_eq_single_of_mem (g v) (g.mem_range_self v)]
    · simp
    · intro k _ hne
      simp [hne.symm]
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ =>
    (integrable_const (f k)).indicator (g.measurableSet_preimage {k}))]
  exact Finset.sum_congr rfl fun k _ => by
    rw [integral_indicator (g.measurableSet_preimage {k}),setIntegral_const,smul_eq_mul]

def disc (n : ℕ) : SimpleFunc Dir Dir :=
  SimpleFunc.approxOn id measurable_id univ (unit 0) (mem_univ _) n

theorem disc_lim (v : Dir) : Tendsto (fun n => disc n v) atTop (𝓝 v) :=
  SimpleFunc.tendsto_approxOn measurable_id (mem_univ (unit 0)) (by simp : id v ∈ closure univ)

theorem integral_disc_lim (τ : FiniteMeasure Dir) {f : Dir → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ v, f (disc n v) ∂(τ : Measure Dir)) atTop
      (𝓝 (∫ v, f v ∂(τ : Measure Dir))) := by
  let g := BoundedContinuousFunction.mkOfCompact (⟨f,hf⟩ : C(Dir,ℝ))
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => (hf.measurable.comp (disc n).measurable).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall fun v => g.norm_coe_le_norm (disc n v))
    (Eventually.of_forall fun v => hf.continuousAt.tendsto.comp (disc_lim v))

def residual (τ : FiniteMeasure Dir) (n : ℕ) : Plane := -∑ k, simpleEdge τ (disc n) k

def finiteList (τ : FiniteMeasure Dir) (n : ℕ) : Option ↥(disc n).range → Plane
  | none => residual τ n
  | some k => simpleEdge τ (disc n) k

theorem finiteList_sum (τ : FiniteMeasure Dir) (n : ℕ) :
    ∑ k, finiteList τ n k = 0 := by
  rw [Fintype.sum_option]
  simp [finiteList,residual]

theorem Balanced.residual_lim {τ : FiniteMeasure Dir} (h : Balanced τ) :
    Tendsto (residual τ) atTop (𝓝 0) := by
  have hx := integral_disc_lim τ (f := fun v => v.val.1) (by fun_prop)
  have hy := integral_disc_lim τ (f := fun v => v.val.2) (by fun_prop)
  rw [h.1] at hx
  rw [h.2] at hy
  simp_rw [integral_simple τ _ (fun v => v.val.1)] at hx
  simp_rw [integral_simple τ _ (fun v => v.val.2)] at hy
  rw [nhds_prod_eq, Filter.tendsto_prod_iff']
  simp only [residual,Prod.fst_neg,Prod.snd_neg,Prod.fst_sum,Prod.snd_sum,
    simpleEdge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_zero,Prod.snd_zero]
  exact ⟨by simpa using hx.neg,by simpa using hy.neg⟩

theorem Balanced.weak_limit {τ : FiniteMeasure Dir} (h : Balanced τ) :
    Tendsto (fun n => tangentMeasure (finiteList τ n)) atTop (𝓝 τ) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hc : Continuous length := by unfold length; fun_prop
  have hl : Tendsto (fun n => length (residual τ n) * f (unit (residual τ n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n => length (residual τ n) * ‖f‖)
      (fun n => ?_) ?_
    · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (length_nonneg _)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (length_nonneg _)
    · simpa only [Function.comp_def,(length_eq_zero 0).mpr rfl,zero_mul] using
        (hc.continuousAt.tendsto.comp h.residual_lim).mul_const ‖f‖
  simp only [integral_tangentMeasure,Fintype.sum_option,finiteList,simpleEdge,
    unit_smul _ measureReal_nonneg,← integral_simple]
  simpa only [zero_add] using hl.add (integral_disc_lim τ f.continuous)

end HeineShephard.Interaction
