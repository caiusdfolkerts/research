module

public import HeineShephard.Planar.AdmissibleRealization

/-! Recovering the four open sectors of the tangent measure from the corner measures. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

theorem signOf_mul_abs (x : ℝ) : |x| * signOf (signIndex x) = x := by
  rcases le_or_gt 0 x with hx|hx
  · simp [signIndex,hx,abs_of_nonneg hx,signOf]
  · simp [signIndex,hx.not_ge,abs_of_neg hx,signOf]

theorem recover_vector (v : Plane) (hx : v.1 ≠ 0) (hy : v.2 ≠ 0) :
    (atomWeight v : ℝ) • vector (signIndex v.1) (signIndex v.2) (atomSlope v) = v := by
  have he := HalfZonotope.atom_exponential_moments (abs_pos.mpr hx) (abs_pos.mpr hy)
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,vector,atomSlope,atomWeight,
    NNReal.coe_mk,smul_eq_mul,xVal,yVal,← mul_assoc,
    show ∀ s : ℝ, (-1/2) * s = -s/2 from fun _ => by ring,
    show ∀ s : ℝ, (1/2) * s = s/2 from fun _ => by ring,
    he.1,he.2,signOf_mul_abs]

theorem recover_unit (d : Dir) (hx : d.val.1 ≠ 0) (hy : d.val.2 ≠ 0) :
    let v := vector (signIndex d.val.1) (signIndex d.val.2) (atomSlope d.val)
    (atomWeight d.val : ℝ) * length v = 1 ∧ unit v = d := by
  let v := vector (signIndex d.val.1) (signIndex d.val.2) (atomSlope d.val)
  have he : (atomWeight d.val : ℝ) • v = d.val := recover_vector _ hx hy
  have hl : (atomWeight d.val : ℝ) * length v = 1 := by
    have hm := congrArg length he
    simp only [length,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,← mul_add,
      d.property,Real.sqrt_one] at hm
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg _)] at hm
    exact hm
  refine ⟨hl,Subtype.ext ?_⟩
  change (unit v).val = d.val
  calc
    _ = ((atomWeight d.val : ℝ) * length v) • (unit v).val := by rw [hl,one_smul]
    _ = _ := by rw [mul_smul,smul_unit,he]

def sector (i j : Fin 2) : Set Dir :=
  {v | signIndex v.val.1 = i ∧ signIndex v.val.2 = j}

theorem measurable_sector (i j : Fin 2) : MeasurableSet (sector i j) := by
  have hm : Measurable signIndex :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  exact (measurableSet_eq_fun (hm.comp (by fun_prop : Measurable fun v : Dir => v.val.1))
    measurable_const).inter (measurableSet_eq_fun
      (hm.comp (by fun_prop : Measurable fun v : Dir => v.val.2)) measurable_const)

def VanishAxes (f : Dir → ℝ) := ∀ d : Dir, d.val.1 = 0 ∨ d.val.2 = 0 → f d = 0

theorem sector_integral (τ : FiniteMeasure Dir) (i j : Fin 2) {f : Dir → ℝ}
    (hf : Measurable f) (hz : VanishAxes f) :
    (∫ v in sector i j, f v ∂(τ : Measure Dir)) =
      ∫ s, length (vector i j s) * f (unit (vector i j s)) ∂cornerPush τ i j := by
  have hl : Continuous length := by unfold length; fun_prop
  have hm := (continuous_vector i j).measurable
  rw [integral_cornerPush τ i j (f := fun s => length (vector i j s) * f (unit (vector i j s))) ((hl.measurable.comp hm).mul (hf.comp (measurable_unit.comp hm))),
    ← integral_indicator (measurable_sector _ _)]
  apply integral_congr_ae
  refine .of_forall ?_
  intro d
  dsimp only
  by_cases hd : d ∈ sector i j
  · rw [Set.indicator_of_mem hd]
    obtain ⟨rfl,rfl⟩ := hd
    rw [weight,ite_eq_left (And.intro rfl rfl)]
    by_cases hx : d.val.1 = 0
    · simp [hz d (.inl hx),atomWeight,hx]
    by_cases hy : d.val.2 = 0
    · simp [hz d (.inr hy),atomWeight,hy]
    obtain ⟨h₁,h₂⟩ := recover_unit d hx hy
    rw [← mul_assoc,h₁,h₂,one_mul]
  · rw [Set.indicator_of_notMem hd,weight]
    change ¬ (signIndex d.val.1 = i ∧ signIndex d.val.2 = j) at hd
    rw [ite_eq_right hd,zero_mul]

theorem sum_sectors (τ : FiniteMeasure Dir) {f : Dir → ℝ}
    (hf : Continuous f) (hz : VanishAxes f) :
    (∫ v, f v ∂(τ : Measure Dir)) = ∑ i, ∑ j,
      ∫ s, length (vector i j s) * f (unit (vector i j s)) ∂cornerPush τ i j := by
  have hi (i j) := (dir_integrable τ hf).indicator (measurable_sector i j)
  have hi' (i) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  have he (v : Dir) : f v = ∑ i, ∑ j, (sector i j).indicator f v := by
    simp only [Set.indicator,sector,Set.mem_ofPred_eq]
    have h01 (x : Fin 2) : x = 0 ∨ x = 1 := by omega
    rcases h01 (signIndex v.val.1) with h|h <;>
      rcases h01 (signIndex v.val.2) with g|g <;> simp [h,g]
  calc
    _ = ∫ v, ∑ i, ∑ j, (sector i j).indicator f v ∂(τ : Measure Dir) :=
      integral_congr_ae (.of_forall he)
    _ = _ := by
      rw [integral_finsetSum _ fun i _ => hi' i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hi i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_indicator (measurable_sector i j),sector_integral _ _ _ hf.measurable hz]

end HeineShephard.Interaction
