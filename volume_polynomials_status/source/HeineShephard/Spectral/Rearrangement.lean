module

public import HeineShephard.Spectral.Unimodal

/-! Closure of the symmetric decreasing cone under convolution. We
pair the two points in each orbit of a reflection about the midpoint
of the proposed comparison. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

def OrderedPair (a b A B : ℝ) : Prop := (a ≤ b → B ≤ A) ∧ (b ≤ a → A ≤ B)

theorem paired_compare {a b c d A B C D : ℝ} (hf : OrderedPair a b A B)
    (hg : OrderedPair c d C D) (hs : 0 ≤ (b-a) * (d-c)) :
    A*D + B*C ≤ A*C + B*D := by
  rcases lt_trichotomy a b with ha|ha|ha
  · have hc : c ≤ d := by
      by_contra! h
      exact hs.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr h))
    linarith [mul_nonneg (sub_nonneg.mpr (hf.1 ha.le)) (sub_nonneg.mpr (hg.1 hc))]
  · have he := le_antisymm (hf.2 ha.ge) (hf.1 ha.le)
    rw [he,add_comm]
  · have hc : d ≤ c := by
      by_contra! h
      exact hs.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub_pos.mpr h))
    linarith [mul_nonneg (sub_nonneg.mpr (hf.2 ha.le)) (sub_nonneg.mpr (hg.2 hc))]

variable {a b c d t x y : ℝ} {f g : ℝ → ℝ}

theorem AeUnimodal.paired (hf : AeUnimodal c f) (u : ℝ) :
    ∀ᵐ t : ℝ, OrderedPair ((t-c)^2) ((u-t-c)^2) (f t) (f (u-t)) := by
  filter_upwards [hf.reflect u,ae_reflect (hf.reflect u) u] with t h₁ h₂
  rw [sub_sub_cancel] at h₂
  exact ⟨h₁,h₂⟩

theorem distance_product (hx : (x-(c+d))^2 ≤ (y-(c+d))^2)
    (hu : t = x+y-2*d) (z : ℝ) :
    0 ≤ ((t-z-c)^2 - (z-c)^2) * ((x-(t-z)-d)^2 - (x-z-d)^2) := by
  have he : ((t-z-c)^2 - (z-c)^2) * ((x-(t-z)-d)^2 - (x-z-d)^2) =
      ((y-(c+d))^2 - (x-(c+d))^2) * (t-2*z)^2 := by rw [hu]; ring
  rw [he]
  exact mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)

theorem AeUnimodal.comparison (hf : AeUnimodal c f) (hg : AeUnimodal d g)
    (hx : (x-(c+d))^2 ≤ (y-(c+d))^2) (hu : t = x+y-2*d) :
    ∀ᵐ z : ℝ, f z * g (y-z) + f (t-z) * g (y-(t-z)) ≤
      f z * g (x-z) + f (t-z) * g (x-(t-z)) := by
  filter_upwards [hf.paired t,ae_reflect (hg.paired (2*x-t)) x,
    ae_reflect hg.symmetry x,ae_reflect hg.symmetry y] with z h₁ h₂ h₃ h₄
  rw [show 2*x-t-(x-z) = x-(t-z) by ring] at h₂
  rw [show 2*d-(x-z) = y-(t-z) by linarith] at h₃
  rw [show 2*d-(y-z) = x-(t-z) by linarith] at h₄
  rw [h₃,← h₄]
  exact paired_compare h₁ h₂ (distance_product hx hu z)

theorem integrable_reflect {v : ℝ → ℝ} (hv : Integrable v) (t : ℝ) :
    Integrable (fun z => v (t-z)) :=
  (volume.measurePreserving_sub_left t).integrable_comp_of_integrable hv

theorem reflected_integrable {v : ℝ → ℝ} (hv : Integrable v) (t : ℝ) :
    Integrable (fun z => v z + v (t-z)) :=
  hv.add (integrable_reflect hv t)

theorem integral_reflected {v : ℝ → ℝ} (hv : Integrable v) (t : ℝ) :
    (∫ z, v z + v (t-z)) = 2 * ∫ z, v z := by
  rw [integral_add hv (integrable_reflect hv t),
    integral_sub_left_eq_self,two_mul]

theorem AeUnimodal.convolve (hf : AeUnimodal c f) (hg : AeUnimodal d g)
    (hf' : MemLp f 2 volume) (hg' : MemLp g 2 volume) :
    Unimodal (c+d) (conv f g) := by
  constructor
  · intro x
    apply integral_nonneg_of_ae
    filter_upwards [hf.nonneg,ae_reflect hg.nonneg x] with t ht ht' using mul_nonneg ht ht'
  intro x y hx
  let u := x+y-2*d
  have hs := integral_mono_ae (reflected_integrable (conv_integrable hf' hg' y) u)
    (reflected_integrable (conv_integrable hf' hg' x) u) (hf.comparison hg hx rfl)
  rw [integral_reflected (conv_integrable hf' hg' y),
    integral_reflected (conv_integrable hf' hg' x)] at hs
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp hs

theorem conv_continuous (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Continuous (conv f g) := by
  rw [← conv_congr hf.coeFn_toLp hg.coeFn_toLp]
  simp_rw [show conv (hf.toLp f) (hg.toLp g) = fun x => ⟪hf.toLp f,shift x (hg.toLp g)⟫ from
    funext fun x => (inner_shift_eq_conv _ _ x).symm]
  exact continuous_const.inner (continuous_shift _)

end HeineShephard.Spectral
