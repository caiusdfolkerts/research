module

public import HeineShephard.Analysis.Asymptotic
public import HeineShephard.Analysis.Symbol

/-! # Inputs to the analytic maximization argument -/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral

open Filter
open scoped Topology

def score (T : ℝ → H → ℝ) (L : ℝ) (h : H) := T L h / (1 + ‖h‖ ^ 2)

def smoothScore (θ : Parameter → ℝ) (p : Parameter) :=
  symbol p.2 (θ p) / (1 + ‖p.2‖ ^ 2)

def scoreError (T : ℝ → H → ℝ) (θ : Parameter → ℝ) (L : ℝ) (h : H) :=
  score T L h - smoothScore θ (1 / L, h)

/-- A second-order estimate for arbitrary profiles approaching the constant
profile, and a precise exponentially small term on the finer scale. -/
structure PointwiseExpansion (T : ℝ → H → ℝ) (θ : Parameter → ℝ)
    (a : ℂ) (α β : ℝ) : Prop where
  analytic : AnalyticAt ℝ θ 0
  zero : ∀ᶠ h : H in 𝓝 0, θ (0,h) = 0
  coarse : ∀ u : ℝ → H, Tendsto u atTop (𝓝 0) →
    Tendsto (fun L => L ^ 2 * scoreError T θ L (u L)) atTop (𝓝 0)
  fine : ∀ u : ℝ → H, Tendsto u atTop (𝓝 0) →
    Tendsto (fun L => L * ‖u L‖) atTop (𝓝 0) →
    Tendsto (fun L => scoreError T θ L (u L) / Oscillation.scale β L -
      Oscillation.wave a α L) atTop (𝓝 0)

end HeineShephard.Spectral
