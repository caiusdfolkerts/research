module

public import HeineShephard.Analysis.Inputs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.Convolution

/-! # Compactly supported real L² functions

The intervals are closed. All support conditions are almost everywhere,
so in particular both possible endpoint conventions agree. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

structure Window (a b : ℝ) (f : ℝ → ℝ) : Prop where
  mem : MemLp f 2 volume
  supp : ∀ᵐ x : ℝ, x ∉ Icc a b → f x = 0

def sqNorm (f : ℝ → ℝ) := ∫ x : ℝ, (f x)^2

def product (f g : ℝ → ℝ) := ∫ x : ℝ, f x * g x

theorem product_self (f : ℝ → ℝ) : product f f = sqNorm f := by simp [product,sqNorm,sq]

theorem product_symm (f g : ℝ → ℝ) : product f g = product g f := by
  simp [product,mul_comm]

theorem sqNorm_nonneg (f : ℝ → ℝ) : 0 ≤ sqNorm f :=
  integral_nonneg fun _ => sq_nonneg _

theorem product_inner (f g : L2R) : product f g = ⟪f,g⟫ := by
  simp [product,L2.inner_def,mul_comm]

theorem sqNorm_L2R (f : L2R) : sqNorm f = ‖f‖ ^ 2 := by
  rw [← product_self,product_inner,real_inner_self_eq_norm_sq]

theorem ae_sqNorm {f g : ℝ → ℝ} (he : f =ᵐ[volume] g) : sqNorm f = sqNorm g :=
  integral_congr_ae (he.pow_const 2)

theorem toLp_sq {f : ℝ → ℝ} (hf : MemLp f 2 volume) : ‖hf.toLp f‖ ^ 2 = sqNorm f :=
  (sqNorm_L2R _).symm.trans (ae_sqNorm hf.coeFn_toLp)

theorem product_bound {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (product f g)^2 ≤ sqNorm f * sqNorm g := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)) 2
  rw [sq_abs,mul_pow,toLp_sq,toLp_sq,← product_inner] at h
  have he : product (hf.toLp f) (hg.toLp g) = product f g :=
    integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  rwa [he] at h

variable {a b c d : ℝ} {f g : ℝ → ℝ}

theorem Window.integrable (hf : Window a b f) : Integrable f := by
  have hi : MemLp ((Icc a b).indicator (fun _ => (1:ℝ))) 2 volume :=
    memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet _ (.inr measure_Icc_lt_top.ne)
  apply (hf.mem.integrable_mul hi).congr
  filter_upwards [hf.supp] with x hx
  by_cases h : x ∈ Icc a b <;> simp [h,hx]

theorem Window.mono (hf : Window a b f) (h₁ : c ≤ a) (h₂ : b ≤ d) : Window c d f := by
  refine ⟨hf.mem,?_⟩
  filter_upwards [hf.supp] with x hx h
  exact hx (fun hm => h (Icc_subset_Icc h₁ h₂ hm))

theorem Window.congr (hf : Window a b f) (h : f =ᵐ[volume] g) : Window a b g := by
  refine ⟨hf.mem.ae_eq h,?_⟩
  filter_upwards [hf.supp,h] with x hx he h
  exact he.symm.trans (hx h)

theorem Window.abs (hf : Window a b f) : Window a b (fun x => |f x|) := by
  refine ⟨?_,?_⟩
  · simpa only [Real.norm_eq_abs] using hf.mem.norm
  · filter_upwards [hf.supp] with x hx h
    simp [hx h]

theorem Window.scale (hf : Window a b f) (r : ℝ) : Window a b (fun x => r * f x) := by
  refine ⟨hf.mem.const_mul r,?_⟩
  filter_upwards [hf.supp] with x hx h
  simp [hx h]

theorem Window.add (hf : Window a b f) (hg : Window a b g) :
    Window a b (fun x => f x + g x) := by
  refine ⟨hf.mem.add hg.mem,?_⟩
  filter_upwards [hf.supp,hg.supp] with x hx hy h
  simp [hx h,hy h]

theorem Window.diff (hf : Window a b f) (hg : Window a b g) :
    Window a b (fun x => f x - g x) := by
  refine ⟨hf.mem.sub hg.mem,?_⟩
  filter_upwards [hf.supp,hg.supp] with x hx hy h
  simp [hx h,hy h]

theorem Window.mean_bound (hf : Window a b f) (hab : a ≤ b) :
    (∫ x : ℝ, f x)^2 ≤ (b-a) * sqNorm f := by
  let e := (Icc a b).indicator (fun _ => (1:ℝ))
  have hi : MemLp e 2 volume :=
    memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet _ (.inr measure_Icc_lt_top.ne)
  have he : sqNorm e = b-a := by
    have : ∀ x, (e x)^2 = e x := by
      intro x
      by_cases h : x ∈ Icc a b <;> simp [e,h]
    simp only [sqNorm,this,e,integral_indicator measurableSet_Icc,setIntegral_const,
      smul_eq_mul,mul_one,Real.volume_real_Icc_of_le hab]
  have hh : product e f = ∫ x, f x := by
    apply integral_congr_ae
    filter_upwards [hf.supp] with x hx
    by_cases h : x ∈ Icc a b <;> simp [e,h,hx]
  rw [← hh,← he]
  exact product_bound hi hf.mem

end HeineShephard.Spectral
