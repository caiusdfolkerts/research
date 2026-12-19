module

public import HeineShephard.Planar.SmoothingSquare

/-! Iteration of the smoothing kernel and the exact loss of interaction energy. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Scaling Spectral

def smoothMeasure (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ
  | n+1 => smoothMeasure μ n ∗ H

def profile (μ : Measure ℝ) (n : ℕ) := smoothed (smoothMeasure μ n)

variable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

instance smooth_finite (n : ℕ) : IsFiniteMeasure (smoothMeasure μ n) := by
  induction n with
  | zero => rw [smoothMeasure]; infer_instance
  | succ n ih => rw [smoothMeasure]; infer_instance

theorem smooth_charFun (n : ℕ) (ξ : ℝ) :
    charFun (smoothMeasure μ n) ξ = charFun μ ξ * charFun H ξ ^ n := by
  induction n with
  | zero => simp [smoothMeasure]
  | succ n ih => rw [smoothMeasure,charFun_conv,ih,pow_succ,mul_assoc]

theorem smooth_mass (n : ℕ) : (smoothMeasure μ n).real univ = μ.real univ := by
  have h := smooth_charFun μ n 0
  simpa only [charFun_zero,probReal_univ,Complex.ofReal_one,one_pow,mul_one,
    Complex.ofReal_inj] using h

theorem smooth_conv (m n : ℕ) :
    smoothMeasure μ m ∗ smoothMeasure ν n = smoothMeasure (μ ∗ ν) (m+n) := by
  apply Measure.ext_of_charFun
  funext ξ
  simp only [charFun_conv,smooth_charFun,pow_add]
  ring

theorem profile_int (n : ℕ) : Integrable (profile μ n) := smoothed_int _

omit [IsFiniteMeasure μ] in
theorem profile_pos (n : ℕ) (x : ℝ) : 0 ≤ profile μ n x := smoothed_nonneg _ _

theorem profile_mass (n : ℕ) : (∫ x, profile μ n x) = μ.real univ :=
  (integral_smoothed _).trans (smooth_mass μ n)

theorem profile_mem (n : ℕ) : MemLp (profile μ n) 2 volume := smoothed_mem _

theorem profile_density (n : ℕ) : density (profile μ n) = smoothMeasure μ (n+1) :=
  density_smoothed _

theorem profile_sq (n : ℕ) : sqNorm (profile μ n) = scalar (smoothMeasure μ n) / 4 := by
  rw [scalar_sqNorm,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  rfl

theorem profile_conv_sq (n : ℕ) :
    4 * sqNorm (conv (profile μ n) (profile ν n)) = scalar (smoothMeasure (μ ∗ ν) (2*n+1)) := by
  have hp (m : Measure ℝ) (k : ℕ) : ∀ᵐ x, 0 ≤ profile m k x :=
    .of_forall (profile_pos m k)
  have he : density (conv (profile μ n) (profile ν n)) = density (profile (μ ∗ ν) (2*n+1)) := by
    rw [density_conv (profile_int μ n) (profile_int ν n) (hp _ _) (hp _ _),
      profile_density,profile_density,profile_density,smooth_conv,
      show n+1+(n+1) = 2*n+1+1 by omega]
  rw [sqNorm_density (conv_L1 (profile_int μ n) (profile_int ν n))
      (profile_int (μ ∗ ν) _) (.of_forall (conv_nonneg (hp _ _) (hp _ _))) (hp _ _) he,
    profile_sq,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]

theorem smooth_frequency (n : ℕ) (ξ : ℝ) :
    Complex.normSq (charFun (smoothMeasure μ n) ξ) ≤ Complex.normSq (charFun μ ξ) := by
  rw [smooth_charFun,map_mul,map_pow]
  apply mul_le_of_le_one_right (Complex.normSq_nonneg _)
  exact pow_le_one₀ (Complex.normSq_nonneg _) (by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _))

theorem smooth_decreasing (n : ℕ) : scalar (smoothMeasure μ n) ≤ scalar μ := by
  rw [scalar_spectral,scalar_spectral]
  exact integral_mono (integrable_spectral_normSq _) (integrable_spectral_normSq _)
    (smooth_frequency μ n)

theorem smooth_anti : Antitone (fun n => scalar (smoothMeasure μ n)) := by
  apply antitone_nat_of_succ_le
  intro n
  exact smooth_decreasing (smoothMeasure μ n) 1

theorem smooth_loss (n : ℕ) :
    scalar (μ ∗ ν) - scalar (smoothMeasure (μ ∗ ν) n) ≤
      μ.real univ ^ 2 * (scalar ν - scalar (smoothMeasure ν n)) := by
  have hi := (integrable_spectral_normSq ν).sub (integrable_spectral_normSq (smoothMeasure ν n))
  rw [scalar_spectral,scalar_spectral,scalar_spectral,scalar_spectral,
    ← integral_sub (integrable_spectral_normSq _) (integrable_spectral_normSq _),
    ← integral_sub (integrable_spectral_normSq _) (integrable_spectral_normSq _),← integral_const_mul]
  apply integral_mono ((integrable_spectral_normSq _).sub (integrable_spectral_normSq _))
    (hi.const_mul _)
  intro ξ
  have he : charFun (smoothMeasure (μ ∗ ν) n) ξ =
      charFun μ ξ * charFun (smoothMeasure ν n) ξ := by
    rw [smooth_charFun,smooth_charFun,charFun_conv,mul_assoc]
  simp only [Pi.sub_apply,he,charFun_conv,map_mul,← mul_sub]
  exact mul_le_mul_of_nonneg_right
    (by rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le _) _)
    (sub_nonneg.mpr (smooth_frequency ν n ξ))

end HeineShephard.Interaction
