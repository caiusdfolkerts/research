module

public import HeineShephard.Spectral.Variational
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Attainment of the centered convolution Rayleigh quotient

For arbitrary even short profiles the top eigenvalue exists on every
positive-length interval. Weak sequential compactness suffices because
weak convergence on a bounded ball implies pointwise convergence of the
convolutions, with an integrable majorant for the squared values.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace ENNReal

namespace HeineShephard.Spectral
namespace GeneralPeak

theorem weak_subsequence {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {f : ℕ → E} (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ v : E, ‖v‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ y : E, Tendsto (fun n => ⟪f (φ n),y⟫) atTop (𝓝 ⟪v,y⟫) := by
  let z : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (toDual ℝ E (f n))
  have hz (n : ℕ) : z n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    rw [mem_preimage,Metric.mem_closedBall,dist_zero_right]
    change ‖toDual ℝ E (f n)‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact hf n
  obtain ⟨x,hx,φ,hφ,ht⟩ := WeakDual.isSeqCompact_closedBall ℝ E 0 1 hz
  obtain ⟨v,hv⟩ := (toDual ℝ E).surjective x.toStrongDual
  rw [mem_preimage,Metric.mem_closedBall,dist_zero_right,← hv,LinearIsometryEquiv.norm_map] at hx
  refine ⟨v,hx,φ,hφ,fun y => ?_⟩
  rw [← toDual_apply_apply (x := v),hv]
  exact ((WeakDual.eval_continuous y).tendsto x).comp ht

variable {a b : ℝ} {g : ℝ → ℝ} {f : ℕ → Band a b} {v : Band a b}

def value (g : ℝ → ℝ) (v : Band a b) := sqNorm (conv v.val g)

theorem conv_limit (hg : Window (-1) 1 g)
    (hw : ∀ y : Band a b, Tendsto (fun n => ⟪f n,y⟫) atTop (𝓝 ⟪v,y⟫)) (x : ℝ) :
    Tendsto (fun n => conv (f n).val g x) atTop (𝓝 (conv v.val g x)) := by
  have hm : MemLp (fun t => g (x-t)) 2 volume :=
    hg.mem.comp_measurePreserving (volume.measurePreserving_sub_left x)
  have he (z : Band a b) :
      conv z.val g x = ⟪z,compress a b (fun t => g (x-t)) hm⟫ := by
    rw [real_inner_comm,compress_inner,product_symm]
    rfl
  simp_rw [he]
  exact hw _

theorem value_limit (hg : Window (-1) 1 g) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hw : ∀ y : Band a b, Tendsto (fun n => ⟪f n,y⟫) atTop (𝓝 ⟪v,y⟫)) :
    Tendsto (fun n => value g (f n)) atTop (𝓝 (value g v)) := by
  unfold value sqNorm
  let I := Icc (a+ -1) (b+1)
  apply tendsto_integral_of_dominated_convergence (I.indicator (fun _ => sqNorm g))
  · exact fun n => (((f n).window.convolve hg).mem.integrable_sq).aestronglyMeasurable
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  · intro n
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      refine (conv_sq_bound (f n).window.mem hg.mem x).trans ?_
      rw [Band.norm_sq]
      exact mul_le_of_le_one_left (sqNorm_nonneg _)
        (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf n) 2)
    · rw [indicator_of_notMem hx,(f n).window.conv_out hg hx]
      simp
  · exact Eventually.of_forall fun x => (conv_limit hg hw x).pow 2

def ballValues (w : Band a b) (g : ℝ → ℝ) : Set ℝ :=
  {r | ∃ z : Band a b, ⟪z,w⟫ = 0 ∧ ‖z‖ ≤ 1 ∧ value g z = r}

theorem ballValues_compact (w : Band a b) (hg : Window (-1) 1 g) :
    IsCompact (ballValues w g) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology L2R := by infer_instance
  apply IsSeqCompact.isCompact
  intro x hx
  change ∀ n, ∃ z : Band a b, ⟪z,w⟫ = 0 ∧ ‖z‖ ≤ 1 ∧ value g z = x n at hx
  choose u hu hn he using hx
  obtain ⟨v,hv,φ,hφ,hw⟩ := weak_subsequence hn
  have hm : ⟪v,w⟫ = 0 := tendsto_nhds_unique (hw w) (by simp [hu])
  refine ⟨_,⟨v,hm,hv,rfl⟩,φ,hφ,?_⟩
  refine (value_limit hg (f := u ∘ φ) (fun n => hn _) hw).congr' ?_
  exact Eventually.of_forall fun n => he _

theorem value_scale (g : ℝ → ℝ) (z : Band a b) (c : ℝ) :
    value g (c • z) = c^2 * value g z := by
  have he : (c • z : Band a b).val =ᵐ[volume] c • (z.val : ℝ → ℝ) :=
    Lp.coeFn_smul _ _
  rw [value,value,conv_congr he (EventuallyEq.refl _ _),conv_scale_left,sqNorm_scale]

@[simp] theorem value_zero (a b : ℝ) (g : ℝ → ℝ) : value g (0 : Band a b) = 0 := by
  simpa using value_scale g (0 : Band a b) 0

theorem constrained_max (w : Band a b) (hg : Window (-1) 1 g)
    (hne : ∃ z : Band a b, z ≠ 0 ∧ ⟪z,w⟫ = 0) :
    ∃ (u : Band a b) (t : ℝ), u ≠ 0 ∧ ⟪u,w⟫ = 0 ∧ value g u = t * ‖u‖^2 ∧
      ∀ z : Band a b, ⟪z,w⟫ = 0 → value g z ≤ t * ‖z‖^2 := by
  have hz : 0 ∈ ballValues w g := ⟨0,by simp,by simp,by simp⟩
  obtain ⟨t,⟨u,hu,hn,he⟩,ht⟩ := (ballValues_compact w hg).exists_isGreatest ⟨_,hz⟩
  have ht₀ : 0 ≤ t := ht hz
  have hm (z : Band a b) (ho : ⟪z,w⟫ = 0) : value g z ≤ t * ‖z‖^2 := by
    by_cases hf : z = 0
    · simp [hf]
    have hpos := norm_pos_iff.mpr hf
    have hh : value g (‖z‖⁻¹ • z) ≤ t := by
      apply ht
      exact ⟨_,by rw [real_inner_smul_left,ho,mul_zero],
        (norm_smul_inv_norm (𝕜 := ℝ) hf).le,rfl⟩
    rw [value_scale,inv_pow,← div_eq_inv_mul] at hh
    exact (div_le_iff₀ (by positivity)).mp hh
  by_cases h : u = 0
  · obtain ⟨z,hz,ho⟩ := hne
    rw [h,value_zero] at he
    refine ⟨z,t,hz,ho,le_antisymm (hm z ho) ?_,hm⟩
    rw [← he,zero_mul]
    exact sqNorm_nonneg _
  refine ⟨u,t,h,hu,le_antisymm (hm u hu) ?_,hm⟩
  rw [he]
  exact mul_le_of_le_one_right ht₀ (by simpa using pow_le_pow_left₀ (norm_nonneg _) hn 2)

end GeneralPeak
end HeineShephard.Spectral
