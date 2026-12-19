module

public import HeineShephard.Scaling.Extremum

/-! # Truncation of the smoothed profiles -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter

namespace HeineShephard.Scaling
open Spectral

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem sqrt_add (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Real.sqrt (sqNorm (f+g)) ≤ Real.sqrt (sqNorm f) + Real.sqrt (sqNorm g) := by
  rw [← toLp_sq (hf.add hg), ← toLp_sq hf, ← toLp_sq hg, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), MemLp.toLp_add]
  exact norm_add_le _ _

theorem truncate_mem (a : ℝ) (hf : MemLp f 2 volume) :
    Window (-a) a ((Icc (-a) a).indicator f) :=
  ⟨hf.indicator measurableSet_Icc.nullMeasurableSet, Eventually.of_forall fun _ h => indicator_of_notMem h _⟩

theorem truncate_sq (a : ℝ) (hf : MemLp f 2 volume) :
    sqNorm ((Icc (-a) a).indicator f) ≤ sqNorm f := by
  refine integral_mono (truncate_mem a hf).mem.integrable_sq hf.integrable_sq ?_
  intro x
  by_cases h : x ∈ Icc (-a) a
  · simp only [indicator_of_mem h, le_refl]
  · simp only [indicator_of_notMem h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sq_nonneg]

theorem truncate_one (a : ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hif : Integrable f) :
    Real.sqrt (sqNorm (conv f g)) ≤
      Real.sqrt (sqNorm (conv ((Icc (-a) a).indicator f) g)) +
      (∫ x in (Icc (-a) a)ᶜ, |f x|) * Real.sqrt (sqNorm g) := by
  let S := Icc (-a) a
  have hm : MeasurableSet S := measurableSet_Icc
  have hi := hf.indicator hm.nullMeasurableSet
  have ho := hf.indicator hm.compl.nullMeasurableSet
  have hu := conv_mem hg hi (hif.indicator hm)
  have hv := conv_mem hg ho (hif.indicator hm.compl)
  have he : conv f g = conv g (S.indicator f) + conv g (Sᶜ.indicator f) := by
    rw [← conv_add_right hi ho hg, indicator_self_add_compl, conv_comm]
  rw [he, conv_comm ((Icc (-a) a).indicator f)]
  refine (sqrt_add hu hv).trans (add_le_add le_rfl ?_)
  apply (Real.sqrt_le_iff.mpr ⟨mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (Real.sqrt_nonneg _), ?_⟩)
  have hh := young hg ho (hif.indicator hm.compl)
  have h : (∫ x, |Sᶜ.indicator f x|) = ∫ x in Sᶜ, |f x| := by
    rw [← integral_indicator hm.compl]
    exact integral_congr_ae (.of_forall fun x => by by_cases h : x ∈ Sᶜ <;> simp [h])
  rw [mul_pow,Real.sq_sqrt (sqNorm_nonneg _),mul_comm]
  rwa [h] at hh

theorem conv_tail (ha : 0 < a) (hb : 0 < b) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hif : Integrable f) (hig : Integrable g) :
    Real.sqrt (sqNorm (conv f g)) ≤ Real.sqrt (Λ a b * sqNorm f * sqNorm g) +
      (∫ x in (Icc (-a) a)ᶜ, |f x|) * Real.sqrt (sqNorm g) +
      (∫ x in (Icc (-b) b)ᶜ, |g x|) * Real.sqrt (sqNorm f) := by
  have hu := truncate_mem a hf
  have hv := truncate_mem b hg
  refine (truncate_one a hf hg hif).trans ?_
  rw [add_right_comm,conv_comm ((Icc (-a) a).indicator f)]
  refine add_le_add ((truncate_one b hg hu.mem hig).trans ?_) le_rfl
  rw [conv_comm ((Icc (-b) b).indicator g)]
  refine add_le_add (Real.sqrt_le_sqrt ((conv_le_Λ ha hb hu hv).trans ?_))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (truncate_sq a hf))
      (integral_nonneg fun _ => abs_nonneg _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (truncate_sq a hf) (Λ_nonneg ha hb))
    (truncate_sq b hg) (sqNorm_nonneg _) (mul_nonneg (Λ_nonneg ha hb) (sqNorm_nonneg _))

end HeineShephard.Scaling

