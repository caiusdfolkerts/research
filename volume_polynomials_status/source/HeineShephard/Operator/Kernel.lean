module

public import HeineShephard.Operator.Weak

/-!
# From a maximum to a compressed convolution eigenfunction

The restricted form identity supplies the Cauchy–Schwarz bound for the
image of a maximizing vector. The image lies in the same orthogonal
complement if the vector defining that complement is an eigenvector.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral.GeneralPeak

variable {a b : ℝ} {g : ℝ → ℝ}

def applyKernel (hg : Window (-1) 1 g) (z : Band a b) : Band a b :=
  compress a b (conv (conv g g) z.val) (((hg.convolve hg).convolve z.window).mem)

theorem pairing (hg : Window (-1) 1 g) (he : ∀ᵐ x : ℝ, g (-x) = g x) (z y : Band a b) :
    ⟪applyKernel hg z,y⟫ = product (conv z.val g) (conv y.val g) := by
  rw [applyKernel,compress_inner,z.window.even_inner hg y.window he]

theorem kernel_norm (hg : Window (-1) 1 g) (he : ∀ᵐ x : ℝ, g (-x) = g x)
    {z : Band a b} {t : ℝ} (hz : value g z = t * ‖z‖^2)
    (hu : value g (applyKernel hg z) ≤ t * ‖applyKernel hg z‖^2) :
    ‖applyKernel hg z‖^2 ≤ t^2 * ‖z‖^2 := by
  let y := applyKernel hg z
  have hs : (‖y‖^2)^2 ≤ value g z * value g y := by
    rw [← real_inner_self_eq_norm_sq y,pairing hg he z y]
    exact product_bound (z.window.convolve hg).mem (y.window.convolve hg).mem
  have hx := mul_le_mul_of_nonneg_left hu (show 0 ≤ value g z from sqNorm_nonneg _)
  have hb : ‖y‖^2 * ‖y‖^2 ≤ t^2 * ‖z‖^2 * ‖y‖^2 := by
    rw [← sq]
    refine (hs.trans hx).trans_eq ?_
    rw [hz]
    change t * ‖z‖^2 * (t * ‖y‖^2) = _
    ring
  by_cases hn : y = 0
  · change ‖y‖^2 ≤ _
    rw [hn,norm_zero,zero_pow (by decide)]
    positivity
  exact le_of_mul_le_mul_right hb (by positivity)

theorem max_equation (hg : Window (-1) 1 g) (he : ∀ᵐ x : ℝ, g (-x) = g x)
    {z : Band a b} {t : ℝ} (hz : value g z = t * ‖z‖^2)
    (hu : value g (applyKernel hg z) ≤ t * ‖applyKernel hg z‖^2) :
    applyKernel hg z = t • z := by
  have hq : ⟪applyKernel hg z,z⟫ = t * ‖z‖^2 := by
    rw [pairing hg he,product_self]
    exact hz
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real,real_inner_smul_right (applyKernel hg z) z t,hq,norm_smul t z,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith [kernel_norm hg he hz hu]

theorem eigen_equation (hg : Window (-1) 1 g)
    {z : Band a b} {t : ℝ} (hz : applyKernel hg z = t • z) :
    ∀ᵐ x : ℝ, x ∈ Icc a b → conv (conv g g) z.val x = t * z.val x := by
  apply compressed_equation (((hg.convolve hg).convolve z.window).mem) z t
  intro y
  rw [← compress_inner (((hg.convolve hg).convolve z.window).mem),← real_inner_smul_left]
  exact congrArg (fun u => ⟪u,y⟫) hz

theorem constrained_eigen (w : Band a b) (hg : Window (-1) 1 g)
    (he : ∀ᵐ x : ℝ, g (-x) = g x) (hne : ∃ z : Band a b, z ≠ 0 ∧ ⟪z,w⟫ = 0)
    (hinv : ∀ z : Band a b, ⟪z,w⟫ = 0 → ⟪applyKernel hg z,w⟫ = 0) :
    ∃ (u : Band a b) (t : ℝ), u ≠ 0 ∧ ⟪u,w⟫ = 0 ∧ value g u = t * ‖u‖^2 ∧
      applyKernel hg u = t • u ∧
      ∀ z : Band a b, ⟪z,w⟫ = 0 → value g z ≤ t * ‖z‖^2 := by
  obtain ⟨u,t,hu,ho,hv,hm⟩ := constrained_max w hg hne
  exact ⟨u,t,hu,ho,hv,max_equation hg he hv (hm _ (hinv u ho)),hm⟩

end HeineShephard.Spectral.GeneralPeak
