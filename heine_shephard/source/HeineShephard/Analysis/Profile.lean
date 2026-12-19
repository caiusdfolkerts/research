module

public import HeineShephard.Convolution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Hilbert space of short-profile perturbations

Everything is embedded by zero extension into real L² on the whole
line. The definition uses equality almost everywhere for support and
reflection, and the inner product for the mean.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

abbrev L2R := Lp ℝ 2 (volume : Measure ℝ)

def box : Set ℝ := Icc (-1) 1

theorem box_measurable : MeasurableSet box := measurableSet_Icc

theorem box_finite : volume box ≠ ⊤ := measure_Icc_lt_top.ne

def ones : L2R := indicatorConstLp 2 box_measurable box_finite 1

def refl : L2R →ₗᵢ[ℝ] L2R :=
  Lp.compMeasurePreservingₗᵢ ℝ Neg.neg (Measure.measurePreserving_neg volume)

def perturbations : Submodule ℝ L2R where
  carrier := {h | (∀ᵐ x : ℝ, x ∉ box → h x = 0) ∧ refl h = h ∧ ⟪ones, h⟫ = 0}
  zero_mem' := by
    refine ⟨?_, map_zero _, inner_zero_right _⟩
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))]
      with x hx using fun _ => hx
  add_mem' := by
    rintro f g ⟨hf, hfe, hfi⟩ ⟨hg, hge, hgi⟩
    refine ⟨?_, by rw [map_add, hfe, hge], by rw [inner_add_right, hfi, hgi, add_zero]⟩
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hx hfx hgx h
    rw [hx, Pi.add_apply, hfx h, hgx h, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, hfe, hfi⟩
    refine ⟨?_, by rw [map_smul, hfe], by rw [inner_smul_right, hfi, mul_zero]⟩
    filter_upwards [Lp.coeFn_smul c f, hf] with x hx hfx h
    rw [hx, Pi.smul_apply, hfx h, smul_zero]

abbrev H := ↥perturbations

def uniform (x : ℝ) : ℝ := box.indicator (fun _ => (Real.sqrt 2)⁻¹) x

def profile (h : H) (x : ℝ) : ℝ := uniform x + (h.val x)

def kernel (h : H) : ℝ → ℝ := conv (profile h) (profile h)

/-- Positive sign in the transform. The argument is an angular frequency. -/
def hat (f : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * w * (x : ℂ)) * (f x : ℂ)

def symbol (h : H) (t : ℝ) : ℝ := (hat (kernel h) t).re

theorem perturbations_closed : IsClosed (perturbations : Set L2R) := by
  change IsClosed ({f : L2R | ∀ᵐ x : ℝ, x ∉ box → f x = 0} ∩
    ({f : L2R | refl f = f} ∩ {f : L2R | ⟪ones, f⟫ = 0}))
  refine IsClosed.inter ?_ ((isClosed_eq refl.continuous continuous_id).inter
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
  apply IsSeqClosed.isClosed
  intro u f hu hf
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have he : ∀ᵐ x : ℝ, ∀ k, x ∉ box → u k x = 0 := ae_all_iff.mpr hu
  filter_upwards [hφ, he] with x hx hh hs
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (hh (φ i) hs).symm))

instance : CompleteSpace H := perturbations_closed.completeSpace_coe

theorem H.support (h : H) : ∀ᵐ x : ℝ, x ∉ box → h.val x = 0 := h.property.1

theorem H.even (h : H) : ∀ᵐ x : ℝ, h.val (-x) = h.val x := by
  have he := Lp.coeFn_compMeasurePreserving h.val
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  change (⇑(refl h.val)) =ᵐ[volume] _ at he
  rw [h.property.2.1] at he
  exact he.symm

theorem H.mean (h : H) : ∫ x in box, h.val x = 0 := by
  rw [← L2.inner_indicatorConstLp_one box_measurable box_finite]
  exact h.property.2.2

end HeineShephard.Spectral
