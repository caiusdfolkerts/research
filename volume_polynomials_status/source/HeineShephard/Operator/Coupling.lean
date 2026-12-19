module

public import HeineShephard.Operator.Frequency

/-!
# The mixed compressed operator

For w = u+h and d in H, C_d is convolution by w ∗ d on the long
window, followed by compression back to the same window. We use both
this integral representation and the factorization of its bilinear
form through the two ordinary convolution maps.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H} {f g : Signal L}

theorem changeMap_ae (d : H) (f : Signal L) :
    changeMap L d f =ᵐ[volume] conv f.val d.val := channel_ae (perturbBand d) f

theorem changeMap_norm_sq (d : H) (f : Signal L) :
    ‖changeMap L d f‖^2 = sqNorm (conv f.val d.val) := by
  rw [← sqNorm_L2R,ae_sqNorm (changeMap_ae d f)]

theorem mixed_convolution (f g : Signal L) {v w : ℝ → ℝ}
    (hv : Window (-1) 1 v) (hw : Window (-1) 1 w) (he : ∀ᵐ x : ℝ, w (-x) = w x) :
    product (conv f.val v) (conv g.val w) = product (conv (conv v w) f.val) g.val := by
  have h : conv v (mirror w) = conv v w :=
    conv_congr (EventuallyEq.refl _ _) (show mirror w =ᵐ[volume] w from he)
  rw [product_conv,product_conv,mirror_conv,conv_comm (mirror g.val),
    ← (f.window.convolve hv).assoc hw.mirror_mem g.window.mirror_mem,
    f.window.assoc hv hw.mirror_mem,h,conv_comm f.val (conv v w)]

def mixedForm (L : ℝ) (h d : H) : Form L :=
  (innerSL ℝ).bilinearComp (synthesis L h) (changeMap L d)

def mixedOperator (L : ℝ) (h d : H) : Signal L →L[ℝ] Signal L :=
  Peak.riesz.symm.toContinuousLinearMap.comp (mixedForm L h d)

theorem mixed_apply (h d : H) (f g : Signal L) :
    ⟪mixedOperator L h d f,g⟫ = ⟪synthesis L h f,changeMap L d g⟫ := by
  rw [← Peak.riesz_apply]
  exact congrArg (fun k : Signal L →L[ℝ] ℝ => k g)
    (Peak.riesz.apply_symm_apply (mixedForm L h d f))

theorem mixed_pairing (h d : H) (f g : Signal L) :
    ⟪mixedOperator L h d f,g⟫ = product (conv (conv (profile h) d.val) f.val) g.val := by
  rw [mixed_apply,← product_inner,← mixed_convolution f g (profile_window h)
    (perturbation_window d) d.even]
  exact integral_congr_ae ((synthesis_ae h f).mul (changeMap_ae d g))

theorem mixed_integral (h d : H) (f : Signal L) :
    (mixedOperator L h d f).val =ᵐ[volume]
      truncate 0 L (conv (conv (profile h) d.val) f.val) := by
  have hm := (((profile_window h).convolve (perturbation_window d)).convolve f.window).mem
  have he : mixedOperator L h d f = compress 0 L _ hm := by
    apply ext_inner_right ℝ
    intro g
    rw [mixed_pairing,compress_inner]
  rw [he]
  exact compress_ae _ _ _

theorem mixed_flip (h d : H) (f g : Signal L) :
    ⟪changeMap L d f,synthesis L h g⟫ = ⟪mixedOperator L h d f,g⟫ := by
  rw [mixed_pairing,← product_inner,conv_comm (profile h),
    ← mixed_convolution f g (perturbation_window d) (profile_window h) (profile_even h)]
  exact integral_congr_ae ((changeMap_ae d f).mul (synthesis_ae h g))

theorem mixed_symmetry (h d : H) (f g : Signal L) :
    ⟪mixedOperator L h d f,g⟫ = ⟪mixedOperator L h d g,f⟫ := by
  rw [← mixed_flip,mixed_apply h d g,real_inner_comm]

theorem variation_mixed (h d : H) (f : Signal L) :
    variation h d f = 2 * ⟪mixedOperator L h d f,f⟫ := by rw [variation,mixed_apply]

end HeineShephard.Spectral
