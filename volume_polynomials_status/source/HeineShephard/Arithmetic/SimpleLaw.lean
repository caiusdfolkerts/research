module

public import HeineShephard.Arithmetic.Distribution
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Finite-valued approximations of a real probability law

All approximation steps retain the first-moment information needed
to pass to the limit in the support function and both energies. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset VolumePolynomials VolumePolynomials.BodySupport
open scoped Topology

namespace HeineShephard.Arithmetic.Shear

def quant (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ _) n

theorem quant_limit (x : ℝ) : Tendsto (fun n => quant n x) atTop (𝓝 x) :=
  SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ (0:ℝ))
    (x := x) (by simp)

theorem quant_bound (x : ℝ) (n : ℕ) : |quant n x| ≤ |x| + |x| :=
  SimpleFunc.norm_approxOn_zero_le measurable_id (Set.mem_univ (0:ℝ)) x n

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def index (s : SimpleFunc ℝ ℝ) (x : ℝ) : s.range := ⟨s x,s.mem_range_self x⟩

theorem measurable_index (s : SimpleFunc ℝ ℝ) : Measurable (index s) :=
  s.measurable.subtype_mk

def freq (μ : Measure ℝ) (s : SimpleFunc ℝ ℝ) (i : s.range) := (μ.map (index s)).real {i}

theorem freq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ)
    (f : ℝ → ℝ) : (∫ x, f (s x) ∂μ) = ∑ i, freq μ s i * f i := by
  let F := fun i : s.range => f i
  let ν := μ.map (index s)
  have hi : Integrable F ν := Integrable.of_finite
  have hv := integral_map (measurable_index s).aemeasurable hi.aestronglyMeasurable
  rw [integral_fintype hi] at hv
  exact hv.symm

theorem freq_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ) :
    Law (freq μ s) := by
  refine ⟨fun _ => measureReal_nonneg,?_⟩
  simpa using (freq_integral μ s (fun _ => 1)).symm

theorem freq_pair (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ)
    (f : ℝ × ℝ → ℝ) :
    (∫ x, f (s x.1,s x.2) ∂μ.prod μ) = ∑ i, ∑ j, freq μ s i * freq μ s j * f (i,j) := by
  let F := fun i : s.range × s.range => f (i.1,i.2)
  let ν := μ.map (index s)
  have hi : Integrable F (ν.prod ν) := Integrable.of_finite
  have hv := integral_fintype hi
  rw [Fintype.sum_prod_type] at hv
  have hm := measurable_index s
  have he : ν.prod ν = (μ.prod μ).map (Prod.map (index s) (index s)) :=
    Measure.map_prod_map μ μ hm hm
  rw [he] at hi
  conv_lhs at hv => rw [he,integral_map (hm.prodMap hm).aemeasurable hi.aestronglyMeasurable]
  apply hv.trans
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← Set.singleton_prod_singleton,measureReal_prod_prod]
  rfl

def simpleBody (μ : Measure ℝ) (s : SimpleFunc ℝ ℝ) := zonogon (freq μ s) Subtype.val

theorem simpleBody_support (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ) (l : L2) :
    support (simpleBody μ s) l = ∫ x, |l (s x,1)|/2 ∂μ := by
  rw [freq_integral μ s (fun t => |l (t,1)|/2),simpleBody,zonogon,
    MixedVolume.SeriesSupport.support_sum]
  apply sum_congr rfl
  intro i _
  rw [MixedVolume.SeriesSupport.support_smul _ _ ((freq_law μ s).1 i),support_bar]

theorem simpleBody_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ) :
    0 ∈ simpleBody μ s := by
  rw [mem_iff_le_support]
  intro l
  rw [map_zero,simpleBody_support]
  exact integral_nonneg (fun _ => by positivity)

theorem simpleBody_area (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ) :
    2 * area (simpleBody μ s) = ∫ x, |s x.1 - s x.2| ∂μ.prod μ := by
  rw [freq_pair μ s (fun x => |x.1 - x.2|),simpleBody,(freq_law μ s).area_zonogon]
  rfl

theorem simpleBody_mixed (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ) :
    2 * (mixed (simpleBody μ s) - area (simpleBody μ s)) =
      ∫ x, tent (s x.1 - s x.2) ∂μ.prod μ := by
  rw [freq_pair μ s (fun x => tent (x.1-x.2)),simpleBody,mul_sub,(freq_law μ s).mixed_zonogon,
    (freq_law μ s).area_zonogon,add_sub_cancel_left]
  rfl

theorem simpleBody_bound (hμ : Integrable (fun x => x) μ) (n : ℕ) :
    (simpleBody μ (quant n) : Set P2) ⊆ Metric.closedBall 0 ((∫ x, |x| ∂μ)+1) := by
  intro x hx
  have hf : Integrable (fun x => |quant n x|/2) μ := by
    have he : Integrable (fun i : (quant n).range => |(i.val:ℝ)|/2) (μ.map (index (quant n))) :=
      Integrable.of_finite
    exact he.comp_measurable (measurable_index _)
  have hbound : (∫ x, |quant n x|/2 ∂μ) ≤ ∫ x, |x| ∂μ :=
    integral_mono hf hμ.abs (fun x => by linarith [quant_bound x n])
  have hx₁ := le_support _ xAxis hx
  have hx₂ := le_support _ (-xAxis) hx
  have hy₁ := le_support _ yAxis hx
  have hy₂ := le_support _ (-yAxis) hx
  simp only [simpleBody_support,neg_apply,xAxis_apply,yAxis_apply,abs_neg,
    abs_one,integral_const,probReal_univ,one_smul] at hx₁ hx₂ hy₁ hy₂
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    max_le_iff,abs_le,abs_le]
  have hp : 0 ≤ ∫ x, |x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  constructor <;> constructor <;> linarith

end HeineShephard.Arithmetic.Shear
