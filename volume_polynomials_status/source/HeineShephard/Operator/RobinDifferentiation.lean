module

public import HeineShephard.Operator.RobinKernel

/-!
# Green equation and boundary conditions

Weighted primitives give global continuity on locally integrable inputs.
The equations hold almost everywhere by Lebesgue differentiation, and
everywhere on continuous inputs. Both Robin conditions hold at the
actual endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HeineShephard.Spectral.Robin

variable {r s a x : ℝ} {f : ℝ → ℝ}

theorem weighted_local (hf : LocallyIntegrable f volume) (s : ℝ) :
    LocallyIntegrable (fun y => exp (y/s) * f y) volume :=
  LocallyIntegrable.continuous_mul (by fun_prop) hf

theorem continuous_transport (hf : LocallyIntegrable f volume) (s a : ℝ) :
    Continuous (transport s a f) := by
  have hi (x y : ℝ) : IntervalIntegrable (fun t => exp (t/s) * f t) volume x y :=
    intervalIntegrable_iff.mpr (((weighted_local hf s).integrableOn_isCompact
      isCompact_uIcc).mono_set uIoc_subset_uIcc)
  exact Continuous.mul (by fun_prop) (intervalIntegral.continuous_primitive hi a)

theorem continuous_response (hf : LocallyIntegrable f volume) (r s : ℝ) :
    Continuous (response r s f) :=
  ((continuous_transport hf s (-r)).sub (continuous_transport hf (-s) r)).div_const _

theorem continuous_rate (hf : LocallyIntegrable f volume) (r s : ℝ) :
    Continuous (rate r s f) :=
  ((continuous_transport hf s (-r)).add (continuous_transport hf (-s) r)).neg.div_const _

theorem derivative_transport
    (hp : HasDerivAt (fun x => ∫ y in a..x, exp (y/s) * f y) (exp (x/s) * f x) x) :
    HasDerivAt (transport s a f) (f x - transport s a f x / s) x := by
  have h := (((hasDerivAt_id' x).neg.div_const s).exp).mul hp
  have he : exp (-x/s) * (exp (x/s) * f x) = f x := by
    rw [← mul_assoc,← exp_add,show -x/s+x/s = 0 by ring,exp_zero,one_mul]
  simp only [Pi.neg_apply,he] at h
  convert h using 1 <;> try rfl
  unfold transport
  ring

theorem derivative_transport_ae (hf : LocallyIntegrable f volume) (s a : ℝ) :
    ∀ᵐ x, HasDerivAt (transport s a f) (f x - transport s a f x / s) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (weighted_local hf s)] with x hx
  exact derivative_transport (hx a)

theorem derivative_transport_of_continuous (hf : Continuous f) (s a x : ℝ) :
    HasDerivAt (transport s a f) (f x - transport s a f x / s) x := by
  have hc : Continuous (fun y => exp (y/s) * f y) := by fun_prop
  exact derivative_transport (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)

theorem green_equation (hs : 0 < s)
    (hl : HasDerivAt (transport s (-r) f) (f x - transport s (-r) f x / s) x)
    (hr : HasDerivAt (transport (-s) r f) (f x - transport (-s) r f x / -s) x) :
    HasDerivAt (response r s f) (rate r s f x) x ∧
      HasDerivAt (rate r s f) ((response r s f x - f x)/s^2) x := by
  constructor
  · convert (hl.sub hr).div_const (2*s) using 1 <;> try rfl
    rw [rate]
    field_simp
    ring
  · convert (hl.add hr).neg.div_const (2*s^2) using 1 <;> try rfl
    rw [response]
    field_simp
    ring

theorem green_equation_ae (hs : 0 < s) (hf : LocallyIntegrable f volume) (r : ℝ) :
    ∀ᵐ x, HasDerivAt (response r s f) (rate r s f x) x ∧
      HasDerivAt (rate r s f) ((response r s f x - f x)/s^2) x := by
  filter_upwards [derivative_transport_ae hf s (-r),derivative_transport_ae hf (-s) r]
    with x hl hr
  exact green_equation hs hl hr

theorem green_equation_continuous (hs : 0 < s) (hf : Continuous f) (r x : ℝ) :
    HasDerivAt (response r s f) (rate r s f x) x ∧
      HasDerivAt (rate r s f) ((response r s f x - f x)/s^2) x :=
  green_equation hs (derivative_transport_of_continuous hf s (-r) x)
    (derivative_transport_of_continuous hf (-s) r x)

theorem left_condition (hs : 0 < s) (r : ℝ) (f : ℝ → ℝ) :
    s * rate r s f (-r) = response r s f (-r) := by
  have h₀ : transport s (-r) f (-r) = 0 := by simp [transport]
  rw [rate,response,h₀]
  field_simp
  ring

theorem right_condition (hs : 0 < s) (r : ℝ) (f : ℝ → ℝ) :
    s * rate r s f r = -response r s f r := by
  have h₀ : transport (-s) r f r = 0 := by simp [transport]
  rw [rate,response,h₀]
  field_simp
  ring

end HeineShephard.Spectral.Robin
