module

public import HeineShephard.Analysis.Profile
public import Mathlib.Analysis.Analytic.Constructions

/-! # Symbol factorization

For real θ,h put μ = K̂(θ). The positive half-line factor of
(1 − K̂(w)/μ)/(w² − θ²) is C(w)/(1 − iw). The product is stated after
clearing denominators so the identity holds on the entire complex plane.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Complex Filter MeasureTheory
open scoped Topology ComplexConjugate

abbrev Parameter := ℝ × H

def denom (p : Parameter) (w : ℂ) :=
  1 - hat (kernel p.2) w / (symbol p.2 p.1 : ℂ)

structure IsFactor (p : Parameter) (C : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ C
  reality : ∀ w, C (-conj w) = conj (C w)
  bound : ∀ w : ℂ, 0 ≤ w.im → ‖C w - 1‖ ≤ 1 / 2
  factor : ∀ w : ℂ, (w ^ 2 - (p.1 : ℂ) ^ 2) * C w * C (-w) =
    (1 + w ^ 2) * denom p w

structure Factorization (C : Parameter → ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℝ (fun x : Parameter × ℂ => C x.1 x.2) 0
  continuous : ∀ z : ℂ, ContinuousAt (fun x : Parameter × ℂ => C x.1 x.2) (0, z)
  valid : ∀ᶠ p in 𝓝 (0 : Parameter), IsFactor p (C p)

end HeineShephard.Spectral
