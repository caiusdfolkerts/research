module

public import HeineShephard.Scaling.Young

/-!
# The extremum on two intervals

The lower bound needed for the escaping frequencies follows by applying
Cauchy–Schwarz to the convolution of the two normalized indicators on
the full interval sum.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter

namespace HeineShephard.Scaling
open Spectral

variable {a b a' b' : ℝ} {f g : ℝ → ℝ}

theorem unit_indicator (ha : 0 < a) :
    ∃ f, UnitProfile a f ∧ (∫ x, f x)^2 = 2 * a := by
  let v := (Icc (-a) a).indicator (fun _ => (1 : ℝ))
  have h : Window (-a) a v := by
    refine ⟨memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet _
      (.inr measure_Icc_lt_top.ne), ?_⟩
    exact Eventually.of_forall (fun _ ht => indicator_of_notMem ht _)
  have he : sqNorm v = 2 * a := by
    have hi : (fun x => (v x)^2) = v := by
      funext x
      by_cases ht : x ∈ Icc (-a) a <;> simp [v, ht]
    rw [sqNorm, hi]
    simp only [v,integral_indicator measurableSet_Icc,setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith : -a ≤ a),smul_eq_mul]
    ring
  refine ⟨unit v,unit_window h (he.symm ▸ (by positivity : 0 < 2*a)), ?_⟩
  have hv : ∀ x, |v x| = v x := fun x => abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)
  simp only [unit, he, hv, integral_const_mul, v, integral_indicator measurableSet_Icc,
    setIntegral_const,Real.volume_real_Icc_of_le (by linarith : -a ≤ a),smul_eq_mul,mul_one,
    mul_pow,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*a)]
  field_simp
  ring

theorem unit_le (hb : 0 < b) (hf : UnitProfile a f) (hg : UnitProfile b g) :
    sqNorm (conv f g) ≤ Λ a b := by
  unfold Λ
  apply le_csSup (a := sqNorm (conv f g))
  · refine ⟨2*b, ?_⟩
    rintro _ ⟨u,v,hu,hv,rfl⟩
    have h := (unit_mem hu).young_length (unit_mem hv) (by linarith)
    rw [show sqNorm u = 1 from hu.2.2.2, show sqNorm v = 1 from hv.2.2.2] at h
    change sqNorm (conv u v) ≤ 2 * b
    linarith
  · exact ⟨f,g,hf,hg,rfl⟩

theorem Λ_le {c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ f g, UnitProfile a f → UnitProfile b g → sqNorm (conv f g) ≤ c) : Λ a b ≤ c := by
  obtain ⟨f,hf,_⟩ := unit_indicator ha
  obtain ⟨g,hg,_⟩ := unit_indicator hb
  unfold Λ
  refine csSup_le ⟨_,f,g,hf,hg,rfl⟩ ?_
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact h u v hu hv

theorem Λ_lower (ha : 0 < a) (hb : 0 < b) : 2*a*b/(a+b) ≤ Λ a b := by
  obtain ⟨f,hf,ef⟩ := unit_indicator ha
  obtain ⟨g,hg,eg⟩ := unit_indicator hb
  have hh := ((unit_mem hf).convolve (unit_mem hg)).mean_bound (by linarith)
  rw [integral_conv (unit_mem hf).integrable (unit_mem hg).integrable, mul_pow, ef, eg] at hh
  refine le_trans ?_ (unit_le hb hf hg)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem Λ_pos (ha : 0 < a) (hb : 0 < b) : 0 < Λ a b :=
  lt_of_lt_of_le (by positivity) (Λ_lower ha hb)

theorem Λ_nonneg (ha : 0 < a) (hb : 0 < b) : 0 ≤ Λ a b := (Λ_pos ha hb).le

theorem Λ_symm (a b : ℝ) : Λ a b = Λ b a := by
  unfold Λ
  congr 1
  ext y
  constructor
  · rintro ⟨f,g,hf,hg,rfl⟩
    exact ⟨g,f,hg,hf,by rw [conv_comm]⟩
  · rintro ⟨f,g,hf,hg,rfl⟩
    exact ⟨g,f,hg,hf,by rw [conv_comm]⟩

theorem enlarge (hf : UnitProfile a f) (h : a ≤ a') : UnitProfile a' f :=
  ⟨hf.1,hf.2.1,((unit_mem hf).mono (neg_le_neg h) h).supp,hf.2.2.2⟩

theorem Λ_mono (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ a') (hb' : b ≤ b') :
    Λ a b ≤ Λ a' b' := by
  refine Λ_le ha hb fun _ _ hf hg => ?_
  exact unit_le (hb.trans_le hb') (enlarge hf ha') (enlarge hg hb')

theorem conv_le_Λ (_ha : 0 < a) (hb : 0 < b) (hf : Window (-a) a f) (hg : Window (-b) b g) :
    sqNorm (conv f g) ≤ Λ a b * sqNorm f * sqNorm g := by
  rcases (sqNorm_nonneg f).eq_or_lt with hh|hh
  · have h := hf.young hg
    rw [← hh,zero_mul] at h
    rwa [← hh,mul_zero,zero_mul]
  rcases (sqNorm_nonneg g).eq_or_lt with hi|hi
  · have h := hg.young hf
    rw [conv_comm, ← hi,zero_mul] at h
    rwa [← hi,mul_zero]
  rw [mul_assoc, ← div_le_iff₀ (mul_pos hh hi)]
  exact (conv_unit_bound hf hg).trans (unit_le hb (unit_window hf hh) (unit_window hg hi))

end HeineShephard.Scaling

