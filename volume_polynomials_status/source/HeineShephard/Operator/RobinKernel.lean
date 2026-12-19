module

public import HeineShephard.Spectral.SineTest
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The comparison operator in Lemma 5.6

For s > 0 the Green kernel is exp(−|x|/s)/(2s). Split its convolution
into two weighted primitives at the evaluation point. The signs in
the second primitive encode integration from r back to x.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HeineShephard.Spectral.Robin

def green (s x : ℝ) := exp (-|x|/s)/(2*s)

def transport (s a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  exp (-x/s) * ∫ y in a..x, exp (y/s) * f y

def response (r s : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (transport s (-r) f x - transport (-s) r f x) / (2*s)

def rate (r s : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -(transport s (-r) f x + transport (-s) r f x) / (2*s^2)

/-- The full multiplier operator prior to compression. -/
def multiplier (s : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (f x - conv f (green s) x) / s^2

/-- Both input and output are restricted to the window. -/
def compression (r s : ℝ) (f : ℝ → ℝ) :=
  truncate (-r) r (multiplier s (truncate (-r) r f))

variable {r s x : ℝ} {f g : ℝ → ℝ}

theorem continuous_green (s : ℝ) : Continuous (green s) := by
  unfold green
  fun_prop

theorem omit_truncation (hf : Window (-r) r f) :
    truncate (-r) r f =ᵐ[volume] f := by
  filter_upwards [hf.supp] with x hx
  by_cases h : x ∈ Icc (-r) r <;> simp [truncate,h,hx]

theorem compression_eq (hf : Window (-r) r f) (s : ℝ) :
    compression r s f =ᵐ[volume] truncate (-r) r (multiplier s f) := by
  have he := omit_truncation hf
  filter_upwards [he] with x hx
  by_cases h : x ∈ Icc (-r) r
  · simp only [compression,truncate,indicator_of_mem h]
    change multiplier s (truncate (-r) r f) x = _
    rw [multiplier,multiplier,hx,conv_congr he (EventuallyEq.refl _ _)]
  · rw [compression,truncate,indicator_of_notMem h,truncate,indicator_of_notMem h]

theorem transport_eq (s a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    transport s a f x = ∫ y in a..x, f y * exp (-(x-y)/s) := by
  rw [transport,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [← mul_assoc,← exp_add,show -x/s+y/s = -(x-y)/s by ring,mul_comm]

theorem conv_eq (hf : Window (-r) r f) (s : ℝ) (hx : x ∈ Icc (-r) r) :
    conv f (green s) x = response r s f x := by
  let F := fun y => f y * exp (-|x-y|/s)
  have hi (a b : ℝ) : IntervalIntegrable F volume a b :=
    hf.integrable.intervalIntegrable.mul_continuousOn (by fun_prop)
  have he : conv f (green s) x = (∫ y in (-r)..r, F y)/(2*s) := by
    have hs : ∀ᵐ y, y ∉ Icc (-r) r → F y = 0 := by
      filter_upwards [hf.supp] with y hy h
      simp [F,hy h]
    rw [support_intervalIntegral (hx.1.trans hx.2) hs,← integral_div]
    unfold conv
    exact integral_congr_ae (Eventually.of_forall fun y => by simp [F,green,mul_div_assoc])
  rw [he,← intervalIntegral.integral_add_adjacent_intervals (hi _ x) (hi x _),
    response,transport_eq,transport_eq,intervalIntegral.integral_symm x r,sub_neg_eq_add]
  congr 2
  · apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp only [F,abs_of_nonneg (sub_nonneg.mpr hy.2)]
  · apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.2] at hy
    simp [F,abs_of_nonpos (sub_nonpos.mpr hy.1),div_neg]
    left
    ring

theorem response_congr (he : ∀ᵐ y, y ∈ Icc (-r) r → f y = g y) (s : ℝ)
    (hx : x ∈ Icc (-r) r) : response r s f x = response r s g x := by
  have h (a b : ℝ) (ha : a ∈ Icc (-r) r) : transport b a f x = transport b a g x := by
    unfold transport
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with y hy hm
    rw [hy (by
      simp only [mem_uIoc,mem_Icc] at hm ha hx ⊢
      grind)]
  rw [response,response,h _ _ ⟨le_rfl,hx.1.trans hx.2⟩,h _ _ ⟨hx.1.trans hx.2,le_rfl⟩]

end HeineShephard.Spectral.Robin
