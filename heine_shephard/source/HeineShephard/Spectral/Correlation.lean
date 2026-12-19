module

public import HeineShephard.Spectral.Channel

/-! Associativity on compact L² windows. This gives both the Euler
equation of a maximizing vector and the autocorrelation comparison
used to make the short profile even. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace HeineShephard.Spectral

def mirror (f : ℝ → ℝ) (x : ℝ) := f (-x)

def corr (f : ℝ → ℝ) := conv f (mirror f)

variable {a b c d e p : ℝ} {f g v : ℝ → ℝ}

theorem Window.mirror_mem (hf : Window a b f) : Window (-b) (-a) (mirror f) := by
  refine ⟨hf.mem.comp_measurePreserving volume.measurePreserving_neg,?_⟩
  filter_upwards [ae_negate hf.supp] with x hx h
  apply hx
  simp only [mem_Icc] at h ⊢
  grind

theorem Window.mirror_box (hf : Window (-a) a f) : Window (-a) a (mirror f) := by
  simpa using hf.mirror_mem

theorem Window.corr_mem (hf : Window a b f) : Window (a + -b) (b + -a) (corr f) :=
  hf.convolve hf.mirror_mem

theorem mirror_involutive (f : ℝ → ℝ) : mirror (mirror f) = f := by
  ext x
  simp [mirror]

theorem mirror_conv (f g : ℝ → ℝ) : mirror (conv f g) = conv (mirror f) (mirror g) := by
  funext x
  unfold mirror conv
  rw [← integral_neg_eq_self (fun t => f t * g (-x-t))]
  simp [sub_eq_add_neg,add_comm]

theorem mirror_corr (f : ℝ → ℝ) : mirror (corr f) = corr f := by
  rw [corr,mirror_conv,mirror_involutive,conv_comm]

theorem product_conv (f g : ℝ → ℝ) : product f g = conv f (mirror g) 0 := by
  simp [product,conv,mirror]

theorem Window.assoc (hf : Window a b f) (hg : Window c d g) (hv : Window e p v) :
    conv (conv f g) v = conv f (conv g v) := by
  let M := ContinuousLinearMap.mul ℝ ℝ
  funext x
  have hf' : MemLp (fun t => ‖f t‖) 2 volume := hf.mem.norm
  have hg' : MemLp (fun t => ‖g t‖) 2 volume := hg.mem.norm
  have hv' : MemLp (fun t => ‖v t‖) 2 volume := hv.mem.norm
  have hgv : MemLp (conv (fun t => ‖g t‖) (fun t => ‖v t‖)) 2 volume := by
    simp only [Real.norm_eq_abs]
    exact (hg.abs.convolve hv.abs).mem
  exact MeasureTheory.convolution_assoc M M M M
    (fun r s t => mul_assoc r s t)
    hf.mem.aestronglyMeasurable hg.mem.aestronglyMeasurable hv.mem.aestronglyMeasurable
    (Eventually.of_forall (conv_integrable hf.mem hg.mem))
    (Eventually.of_forall (conv_integrable hg' hv'))
    (conv_integrable hf' hgv x)

theorem Window.conv_inner (hf : Window a b f) (hg : Window c d g) (hv : Window e p v) :
    product (conv f g) (conv v g) = product (conv (corr g) f) v := by
  rw [product_conv,product_conv,mirror_conv,conv_comm (mirror v),
    ← (hf.convolve hg).assoc hg.mirror_mem hv.mirror_mem,
    hf.assoc hg hg.mirror_mem,corr,conv_comm f (conv g (mirror g))]

theorem Window.autocorrelation (hf : Window a b f) (hg : Window c d g) :
    sqNorm (conv f g) = product (corr f) (corr g) := by
  rw [← product_self,hf.conv_inner hg hf,product_conv,product_conv,
    mirror_corr,hg.corr_mem.assoc hf hf.mirror_mem,← corr,conv_comm]

theorem Window.even_inner (hf : Window a b f) (hg : Window c d g) (hv : Window e p v)
    (he : ∀ᵐ x : ℝ, g (-x) = g x) :
    product (conv f g) (conv v g) = product (conv (conv g g) f) v := by
  have h : corr g = conv g g :=
    conv_congr (EventuallyEq.refl _ _) (show mirror g =ᵐ[volume] g from he)
  rw [hf.conv_inner hg hv,h]

end HeineShephard.Spectral
