module

public import HeineShephard.Arithmetic.SimpleLaw

/-! # The Minkowski integral of the centered generators

The support functions of the simple zonogons converge in every
direction. The same approximations recover the two real-law energies
from the area and the mixed area with the unit shear. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter VolumePolynomials VolumePolynomials.BodySupport
open scoped Topology

namespace HeineShephard.Arithmetic.Shear

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem quant_support (hμ : Integrable (fun x => x) μ) (l : L2) :
    Tendsto (fun n => support (simpleBody μ (quant n)) l)
      atTop (𝓝 (∫ x, |l (x,1)|/2 ∂μ)) := by
  simp_rw [simpleBody_support]
  apply tendsto_integral_of_dominated_convergence
    (fun x => ‖l‖ * (|x|+|x|+1))
  · intro n
    have := (quant n).measurable
    fun_prop
  · exact ((hμ.abs.add hμ.abs).add (integrable_const _)).const_mul _
  · intro n
    apply Eventually.of_forall
    intro x
    have h : ‖(quant n x,(1:ℝ))‖ ≤ |x|+|x|+1 := by
      rw [Prod.norm_def,norm_one,Real.norm_eq_abs,max_le_iff]
      constructor <;> linarith [quant_bound x n,abs_nonneg x]
    have hp := (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg l))
    rw [Real.norm_eq_abs] at hp
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith [abs_nonneg (l (quant n x,1))]
  apply Eventually.of_forall
  intro x
  exact (show Continuous (fun x : ℝ => |l (x,1)|/2) by fun_prop).continuousAt.tendsto.comp
    (quant_limit x)

theorem quant_area (hμ : Integrable (fun x => x) μ) :
    Tendsto (fun n => 2 * area (simpleBody μ (quant n)))
      atTop (𝓝 (∫ x, |x.1-x.2| ∂μ.prod μ)) := by
  simp_rw [simpleBody_area]
  apply tendsto_integral_of_dominated_convergence
    (fun x : ℝ × ℝ => 2 * (|x.1|+|x.2|))
  · intro n
    have := (quant n).measurable
    fun_prop
  · exact ((hμ.abs.comp_fst μ).add (hμ.abs.comp_snd μ)).const_mul _
  · intro n
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_abs]
    linarith [abs_sub (quant n x.1) (quant n x.2),quant_bound x.1 n,quant_bound x.2 n]
  exact Eventually.of_forall fun x => ((quant_limit x.1).sub (quant_limit x.2)).abs

theorem quant_mixed (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n => 2 * (mixed (simpleBody μ (quant n)) - area (simpleBody μ (quant n))))
      atTop (𝓝 (∫ x, tent (x.1-x.2) ∂μ.prod μ)) := by
  simp_rw [simpleBody_mixed]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    have := (quant n).measurable
    unfold tent
    fun_prop
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,tent,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
  apply Eventually.of_forall
  intro x
  exact (show Continuous tent by unfold tent; fun_prop).continuousAt.tendsto.comp
    ((quant_limit x.1).sub (quant_limit x.2))

theorem support_continuous (l : L2) : Continuous (fun K : K2 => support K l) := by
  apply (LipschitzWith.of_dist_le_mul (K := ‖l‖₊) _).continuous
  intro K L
  rw [Real.dist_eq,abs_le,coe_nnNorm]
  constructor <;> linarith [support_le_add_norm_mul_dist K L l,support_le_add_norm_mul_dist L K l,
    show ‖l‖*dist L K = ‖l‖*dist K L by rw [dist_comm]]

/-- For every Borel law with finite first moment, one compact convex
body simultaneously realizes the centered integral of the segments
in all directions and the energy and collision formulas. -/
theorem centered_integral (hμ : Integrable (fun x => x) μ) :
    ∃ K : K2, ht K = 1 ∧ (∀ l : L2, support K l = ∫ x, |l (x,1)|/2 ∂μ) ∧
      2 * area K = (∫ x, |x.1-x.2| ∂μ.prod μ) ∧
      2 * (mixed K - area K) = ∫ x, tent (x.1-x.2) ∂μ.prod μ := by
  let A := (∫ x, |x| ∂μ)+1
  have hc := isCompact_bodies_in_compact (isCompact_closedBall (0 : P2) A)
  obtain ⟨K,-,φ,hφ,hK⟩ := hc.tendsto_subseq (x := fun n => simpleBody μ (quant n))
    (fun n => ⟨simpleBody_zero _ _,simpleBody_bound hμ n⟩)
  have hs (l : L2) : support K l = ∫ x, |l (x,1)|/2 ∂μ :=
    tendsto_nhds_unique ((support_continuous l).continuousAt.tendsto.comp hK)
      ((quant_support hμ l).comp hφ.tendsto_atTop)
  have ha := area_continuous.continuousAt.tendsto.comp hK
  have hm := mixed_continuous.continuousAt.tendsto.comp hK
  refine ⟨K,?_,hs,tendsto_nhds_unique (ha.const_mul 2) ((quant_area hμ).comp hφ.tendsto_atTop),
    tendsto_nhds_unique ((hm.sub ha).const_mul 2) ((quant_mixed μ).comp hφ.tendsto_atTop)⟩
  rw [ht,breadth,hs,hs]
  norm_num

variable {l : ℝ}

theorem lawCost_lower (hl : 0 < l) (hμ : Integrable (fun x => x) μ) : 2*g l ≤ lawCost l μ := by
  obtain ⟨K,hK,-,ha,hm⟩ := centered_integral hμ
  have he := g_le_cost hl hK
  rw [lawCost_formula hμ,← ha,← hm]
  unfold cost at he
  linarith

/-- Equality of the geometric problem and the problem over all
Borel probability laws on the line with finite first moment. -/
theorem real_law_minimum (hl : 0 < l) :
    IsLeast {z | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      Integrable (fun x => x) μ ∧ z = lawCost l μ} (2*g l) := by
  obtain ⟨n,u,hu⟩ := exists_optimal hl
  let t : Fin n → ℝ := fun i => i.val
  let w := weights n u
  have hw : Law w := hu.toPath.law
  refine ⟨⟨atomic w t,hw.atomic_probability t,atomic_integrable _,?_⟩,?_⟩
  · have he := hu.toPath.padded_score (hw.path (fun i => i.isLt))
      (k := 0) (by omega) (fun j hj => by rw [Nat.zero_add,hu.toPath.cumulative_eq hj]) l
    rw [hu.value hl,he,hw.atomic_price,collision_nat w (fun i => i.isLt),
      energy_nat hw (fun i => i.isLt),score]
    ring
  rintro _ ⟨μ,hμ,hi,rfl⟩
  exact lawCost_lower hl hi

end HeineShephard.Arithmetic.Shear
