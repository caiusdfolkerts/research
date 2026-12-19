module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Group.Measure
public import HeineShephard.Sections.Body
public import HeineShephard.Sections.Moment

/-! # Reflection of the upper graph and its ordinary derivative -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

open HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

abbrev leftLaw (K : K2) := slopes (ht K) (lower K)
abbrev rightLaw (K : K2) := slopes (ht K) (upper K)

theorem reflection (H : ℝ) :
    MeasurePreserving (fun x => H-x) (volume.restrict (Icc 0 H)) (volume.restrict (Icc 0 H)) := by
  have he : (fun x => H-x) ⁻¹' Icc 0 H = Icc 0 H := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have h := (volume.measurePreserving_sub_left H).restrict_preimage
    (measurableSet_Icc (a := 0) (b := H))
  rwa [he] at h

theorem upper_deriv (K : K2) :
    deriv (upper K) = deriv (lower (turn K)) ∘ (fun x => ht K-x) := by
  funext x
  change deriv (-(fun z => lower (turn K) (ht K-z))) x =
    deriv (lower (turn K)) (ht K-x)
  rw [deriv.neg,deriv_comp_const_sub,neg_neg]

theorem right_eq_left_turn (K : K2) : rightLaw K = leftLaw (turn K) := by
  unfold rightLaw leftLaw slopes
  rw [upper_deriv,turn_ht,← Measure.map_map (measurable_deriv _)
    (reflection (ht K)).measurable,(reflection (ht K)).map_eq]

variable {K : K2}

theorem turn_curve (hK : 0 < ht K) : Curve (ht K) (lower (turn K)) := by
  rw [← turn_ht K]
  exact lower_curve (by rw [turn_ht]; exact hK)

theorem upper_continuous (hK : 0 < ht K) : ContinuousOn (upper K) (Icc 0 (ht K)) := by
  have hm : MapsTo (fun x => ht K - x) (Icc 0 (ht K)) (Icc 0 (ht K)) :=
    fun _ hx => ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  exact ((turn_curve hK).cont.comp (by fun_prop) hm).neg

theorem upper_ae (hK : 0 < ht K) :
    ∀ᵐ x ∂volume.restrict (Icc 0 (ht K)), DifferentiableAt ℝ (upper K) x := by
  have ha := (reflection (ht K)).quasiMeasurePreserving.tendsto_ae.eventually
    (turn_curve hK).ae_diff
  filter_upwards [ha] with x hx
  exact (hx.comp x (differentiableAt_const _ |>.sub differentiableAt_id)).neg

theorem left_moment (hK : 0 < ht K) : Integrable (fun x => x) (leftLaw K) :=
  (lower_curve hK).first_moment

theorem right_moment (hK : 0 < ht K) : Integrable (fun x => x) (rightLaw K) := by
  rw [right_eq_left_turn]
  exact left_moment (by rw [turn_ht]; exact hK)

theorem upper_integrable (hK : 0 < ht K) : IntegrableOn (deriv (upper K)) (Icc 0 (ht K)) := by
  rw [upper_deriv]
  exact ((reflection _).integrable_comp (measurable_deriv _).aestronglyMeasurable).mpr
    (turn_curve hK).integrableOn

theorem upper_integral (K : K2) :
    (∫ t in (0:ℝ)..ht K, upper K t) = -∫ t in (0:ℝ)..ht K, lower (turn K) t := by
  unfold upper
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

theorem right_distance (hK : 0 < ht K) :
    E (rightLaw K) =
      4 * (∫ t in (0:ℝ)..ht K, upper K t) - 2 * ht K * (upper K 0 + upper K (ht K)) := by
  rw [right_eq_left_turn,leftLaw,turn_ht,(turn_curve hK).distance_formula,upper_integral,
    upper,upper,sub_zero,sub_self]
  ring

end HeineShephard.Sections
