module

public import HeineShephard.Spectral.Direction

/-! Compressed convolution in the short variable. Translating the
long member leaves its autocorrelation unchanged. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H} {f : Signal L} {P : Short}

theorem translated_corr (t : ℝ) (u : ℝ → ℝ) : corr (translate t u) = corr u := by
  funext x
  unfold corr conv mirror translate
  rw [← integral_add_right_eq_self (fun y => u y * u (-(x-y))) t]
  simp only [show ∀ y : ℝ, -(x-(y+t)) = -(x-y)+t by intro y;ring]

theorem corr_centered (hf : AeUnimodal 0 (translate (L/2) f.val)) :
    corr f.val = conv (translate (L/2) f.val) (translate (L/2) f.val) := by
  rw [← translated_corr (L/2) f.val,corr]
  exact conv_congr (EventuallyEq.refl _ _) hf.even

theorem corr_unimodal (hf : AeUnimodal 0 (translate (L/2) f.val)) :
    Unimodal 0 (corr f.val) := by
  rw [corr_centered hf]
  simpa only [zero_add] using hf.convolve hf f.window.center.mem f.window.center.mem

def shortOp (h : H) (f : Signal L) : ℝ → ℝ := conv (corr f.val) (profile h)

theorem shortOp_mem (h : H) (f : Signal L) : MemLp (shortOp h f) 2 volume :=
  (f.window.corr_mem.convolve (profile_window h)).mem

theorem shortOp_inner (h : H) (f : Signal L) (v : Short) :
    product (shortOp h f) v.val = ⟪synthesis L h f, channel L v f⟫ := by
  rw [shortOp,← (profile_window h).conv_inner f.window v.window,
    conv_comm (profile h),conv_comm v.val,← product_inner]
  exact integral_congr_ae ((synthesis_ae h f).mul (channel_ae v f)).symm

theorem shortOp_unimodal (hh : AeUnimodal 0 (profile h))
    (hf : AeUnimodal 0 (translate (L/2) f.val)) : Unimodal 0 (shortOp h f) := by
  simpa only [shortOp,zero_add] using
    (corr_unimodal hf).ae.convolve hh f.window.corr_mem.mem (profile_memLp h)

theorem short_image_exists (hh : AeUnimodal 0 (profile h))
    (hf : AeUnimodal 0 (translate (L/2) f.val)) :
    ∃ P : Short, ShortImage h f P ∧ AeUnimodal 0 P.val := by
  have hu := shortOp_unimodal hh hf
  refine ⟨compress (-1) 1 _ (shortOp_mem h f),?_,?_⟩
  · exact fun v => (compress_inner _ v).trans (shortOp_inner h f v)
  · exact (hu.truncate (by norm_num : (-1+1:ℝ)/2 = 0)).ae.congr
      (compress_ae _ _ _).symm

theorem ShortImage.equation (hp : ShortImage h f P) (he : P = shortValue h f • short h) :
    ∀ᵐ x : ℝ, x ∈ Icc (-1:ℝ) 1 → shortOp h f x = shortValue h f * profile h x := by
  have hu (v : Short) : product (shortOp h f) v.val = shortValue h f * ⟪short h,v⟫ := by
    rw [shortOp_inner,← hp v,he,real_inner_smul_left (short h) v (shortValue h f)]
  have hx := compressed_equation (shortOp_mem h f) (short h) (shortValue h f) hu
  filter_upwards [hx,short_eq h] with x h₁ h₂ hmem
  rw [h₁ hmem,h₂]

end HeineShephard.Spectral
