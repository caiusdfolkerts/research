module

public import HeineShephard.Uniform.Indices

/-! # Executable bounds for arbitrary arity and dimension -/

@[expose] public section

namespace HeineShephard.Uniform

open MixedVolume Represented UniformInterpolation VolumePolynomials
open VolumePolynomials.RationalCoefficientNets

variable {α : Type} [Representation α] {n d k : α → ℕ}

@[fun_prop] theorem primitive_weight_bound (hn : Primitive n) (hd : Primitive d) :
    Primitive (fun x => interpolationWeightBound (n x) (d x)) := by
  have hp : Primitive (fun x => (1 : ℚ) + ((List.range (interpolationSize (n x) (d x))).map
      fun j => ((List.range (n x)).map (sampleWeight (d x + 2) j)).sum).sum) := by
    fun_prop
  apply hp.of_eq
  intro x
  simp only [range_sum, interpolationWeightBound]
  rfl

@[fun_prop] theorem primitive_extraction_bound (hn : Primitive n) (hd : Primitive d) :
    Primitive (fun x => coefficientExtractionBound (n x) (d x)) := by
  have hp : Primitive (fun x => ((codes (n x) (d x)).map fun a =>
      ((List.range (interpolationSize (n x) (d x))).map fun j =>
        |extractionWeight (interpolationSize (n x) (d x)) j a|).sum).sum) := by
    fun_prop
  apply hp.of_eq
  intro x
  rw [sum_codes]
  simp only [range_sum, extractionWeight_eq, coefficientExtractionBound]

@[fun_prop] theorem primitive_tolerance (hk : Primitive k) :
    Primitive (fun x => samplingTolerance (k x)) := by
  unfold samplingTolerance
  fun_prop

@[fun_prop] theorem primitive_error (hn : Primitive n) (hd : Primitive d) (hk : Primitive k) :
    Primitive (fun x => netError (n x) (d x) (d x) (k x)) := by
  unfold netError coordinateBudget coefficientModulus
  fun_prop

theorem effective_resolution (hn : Primitive n) (hd : Primitive d) (hk : Primitive k) :
    Effective (fun x => resolution (n x) (d x) (k x)) := by
  have hp : Primitive (fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) := by fun_prop
  exact hp.effective.comp
    ((Effective.ceil.comp (primitive_weight_bound hn hd).effective).pair hk.effective)

end HeineShephard.Uniform
