module

public import HeineShephard.Arithmetic.RealLaw
public import Mathlib.Probability.CDF

/-! The distribution-function identities in the proof of Proposition 6.1.
The half-open intervals here are chosen to include laws with atoms. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace HeineShephard.Arithmetic.Shear

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem integrate_length (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (s : ℝ → Set ℝ) (hs : ∀ t, MeasurableSet (s t))
    (r : ℝ → Set ℝ) (hr : ∀ t, MeasurableSet (r t))
    (he : ∀ x : ℝ × ℝ, ∀ t, t ∈ Ico (a x) (b x) ↔ x ∈ s t ×ˢ r t)
    (hi : Integrable (fun x => max (b x - a x) 0) (μ.prod μ)) :
    (∫ x, max (b x - a x) 0 ∂μ.prod μ) = ∫ t, μ.real (s t) * μ.real (r t) := by
  let f := fun x : ℝ × ℝ => (Ico (a x) (b x)).indicator (1 : ℝ → ℝ)
  have hm : Measurable (Function.uncurry f) := by
    let E := {p : (ℝ × ℝ) × ℝ | a p.1 ≤ p.2} ∩ {p | p.2 < b p.1}
    have hE : MeasurableSet E :=
      (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (hb.comp measurable_fst))
    exact measurable_one.indicator hE
  have hp (x : ℝ × ℝ) (t : ℝ) : ‖f x t‖ = f x t := by
    by_cases h : t ∈ Ico (a x) (b x) <;> simp [f,h]
  have hv (x : ℝ × ℝ) : (∫ t, f x t) = max (b x - a x) 0 := by
    rw [show f x = _ from rfl,integral_indicator_one measurableSet_Ico,Real.volume_real_Ico]
  have hm' : Integrable (Function.uncurry f) ((μ.prod μ).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · apply Eventually.of_forall
      intro x
      change Integrable ((Ico (a x) (b x)).indicator (1 : ℝ → ℝ)) volume
      rw [integrable_indicator_iff measurableSet_Ico]
      exact integrableOn_const (C := (1 : ℝ)) (μ := volume) (s := Ico (a x) (b x)) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    simp only [Function.uncurry_apply_pair,hp,hv]
    exact hi
  have he' (t : ℝ) : (fun x => f x t) = (s t ×ˢ r t).indicator (1 : ℝ × ℝ → ℝ) := by
    funext x
    by_cases h : t ∈ Ico (a x) (b x)
    · simp [f,h,(he x t).mp h]
    simp [f,h,mt (he x t).mpr h]
  have hu := integral_integral_swap hm'
  have hv' (t : ℝ) : (∫ x, f x t ∂μ.prod μ) = μ.real (s t) * μ.real (r t) := by
    rw [he' t,integral_indicator_one ((hs t).prod (hr t)),measureReal_prod_prod]
  simp_rw [hv,hv'] at hu
  exact hu

theorem tent_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ x, tent (x.1-x.2) ∂μ.prod μ) = ∫ t, (cdf μ (t+1) - cdf μ t)^2 := by
  let a := fun x : ℝ × ℝ => max x.1 x.2 - 1
  let b := fun x : ℝ × ℝ => min x.1 x.2
  let s := fun t : ℝ => Ioc t (t+1)
  have hs (t : ℝ) : MeasurableSet (s t) := measurableSet_Ioc
  have he (x : ℝ × ℝ) (t : ℝ) : t ∈ Ico (a x) (b x) ↔ x ∈ s t ×ˢ s t := by
    simp only [a,b,s,mem_Ico,sub_le_iff_le_add,max_le_iff,lt_min_iff,mem_prod,mem_Ioc]
    tauto
  have ht (x : ℝ × ℝ) : tent (x.1-x.2) = max (b x - a x) 0 := by
    unfold tent a b
    rcases le_total x.1 x.2 with h|h
    · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring_nf
    rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring_nf
  have hm (t : ℝ) : μ.real (s t) = cdf μ (t+1) - cdf μ t := by
    rw [cdf_eq_real,cdf_eq_real,← measureReal_sdiff (Iic_subset_Iic.mpr (show t ≤ t+1 by linarith))
      measurableSet_Iic]
    congr 1
    ext x
    simp [s]
  have hi : Integrable (fun x => max (b x - a x) 0) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' (by unfold a b; fun_prop)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),← ht]
      exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
  simp_rw [ht]
  rw [integrate_length a b (by unfold a; fun_prop) (by unfold b; fun_prop) s hs s hs he hi]
  simp_rw [hm,sq]

theorem distance_cdf (hμ : Integrable (fun x => x) μ) :
    (∫ x, |x.1-x.2| ∂μ.prod μ) = 2 * ∫ t, cdf μ t * (1 - cdf μ t) := by
  let f := fun x : ℝ × ℝ => max (x.2-x.1) 0
  have hv : Integrable f (μ.prod μ) :=
    ((hμ.comp_snd μ).sub (hμ.comp_fst μ)).sup (integrable_const 0)
  have he : (∫ x, f x ∂μ.prod μ) = ∫ t, cdf μ t * (1-cdf μ t) := by
    rw [integrate_length Prod.fst Prod.snd measurable_fst measurable_snd Iic (fun _ => measurableSet_Iic)
      (fun t => (Iic t)ᶜ) (fun _ => measurableSet_Iic.compl) (by intro x t; simp) hv]
    simp_rw [probReal_compl_eq_one_sub measurableSet_Iic,cdf_eq_real]
  have h' (x : ℝ × ℝ) : |x.1-x.2| = f x + f x.swap := by
    simp only [f,Prod.fst_swap,Prod.snd_swap,abs_eq_max_neg]
    grind
  simp_rw [h']
  have hv' : Integrable (fun x => f x.swap) (μ.prod μ) := hv.swap
  rw [integral_add hv hv',integral_prod_swap,he,two_mul]

end HeineShephard.Arithmetic.Shear
