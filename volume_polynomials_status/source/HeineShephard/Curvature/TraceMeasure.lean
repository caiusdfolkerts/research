module

public import HeineShephard.Curvature.TracePairing
public import HeineShephard.Curvature.PairingLimits
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Positive finite measures attached to the smooth support functions

A polynomial support function has a nonnegative continuous curvature
trace. Its product with spherical probability measure has the harmonic
pairings (4.2). Its mass is the pairing against the constant harmonic.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory MvPolynomial Filter
open scoped Topology NNReal ENNReal

variable {d l : ℕ} {p q : MvPolynomial (Fin d) ℝ} {K : EBody d}

/-- First area measure specified by all the harmonic pairings in (4.2). -/
def IsCurvatureMeasure (K : EBody d) (μ : FiniteMeasure (Sphere d)) : Prop :=
  ∀ (l : ℕ) (q : MvPolynomial (Fin d) ℝ), q ∈ harmonicSubmodule (Fin d) ℝ l →
    (∫ u, sphereEval q u ∂(μ : Measure (Sphere d))) =
      (traceFactor d l : ℝ) * ∫ u, sphereEval q u * support K u ∂σ d

theorem IsCurvatureMeasure.mass {μ : FiniteMeasure (Sphere d)} (h : IsCurvatureMeasure K μ) :
    (μ.mass : ℝ) = ((d : ℝ) - 1) * ∫ u, support K u ∂σ d := by
  have hm := h 0 1 (one_harmonic d)
  simpa [sphereEval_apply, traceFactor, integral_const, FiniteMeasure.mass] using hm

theorem IsCurvatureMeasure.moment {μ : FiniteMeasure (Sphere d)} (h : IsCurvatureMeasure K μ)
    {r : Poly d} (hr : r ∈ harmonicSubmodule (Fin d) ℚ l) :
    (∫ u, value r u ∂(μ : Measure (Sphere d))) = Curvature.moment l r K := by
  simpa only [sphereEval_cast, Curvature.moment, pairing] using h l _ (cast_harmonic hr)

def traceMeasure (p : MvPolynomial (Fin d) ℝ) : FiniteMeasure (Sphere d) :=
  ⟨(σ d).withDensity (fun u => ENNReal.ofReal (traceValue p u)),
    isFiniteMeasure_withDensity_ofReal
      ((continuous_traceValue p).integrable_of_hasCompactSupport (.of_compactSpace _)).2⟩

theorem integral_traceMeasure (hs : Supports K p) (f : Sphere d → ℝ) :
    (∫ u, f u ∂(traceMeasure p : Measure (Sphere d))) = ∫ u, f u * traceValue p u ∂σ d := by
  change (∫ u, f u ∂(σ d).withDensity (fun u => ENNReal.ofReal (traceValue p u))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_traceValue p).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hs.trace_nonneg u), smul_eq_mul, mul_comm]

theorem TracePairing.measure (ht : TracePairing p) (hs : Supports K p) :
    IsCurvatureMeasure K (traceMeasure p) := by
  intro l q hq
  have he (u : Sphere d) : sphereEval p u = support K u := by
    rw [sphereEval_apply, support, hs]
  rw [integral_traceMeasure hs, ht l q hq]
  simp_rw [he]

namespace Tables

variable {B : Tables d}

theorem Valid.smooth_measure (hB : B.Valid) (K : EBody d) (k : ℕ) :
    IsCurvatureMeasure (smooth hB.pos k K) (traceMeasure (B.fullCandidate K k)) :=
  (hB.tracePairing K k).measure (hB.fullCandidate_supports K k)

theorem Valid.mass_limit (hB : B.Valid) (K : EBody d) :
    Tendsto (fun k => ((traceMeasure (B.fullCandidate K k)).mass : ℝ)) atTop
      (𝓝 (((d : ℝ) - 1) * ∫ u, support K u ∂σ d)) := by
  simp_rw [fun k => (hB.smooth_measure K k).mass]
  simpa only [one_mul] using (tendsto_smooth_integral hB.pos K
    (f := fun _ => (1 : ℝ)) continuous_const).const_mul ((d : ℝ) - 1)

theorem Valid.trace_limit (hB : B.Valid) (K : EBody d)
    (hq : q ∈ harmonicSubmodule (Fin d) ℝ l) :
    Tendsto (fun k => ∫ u, sphereEval q u
      ∂(traceMeasure (B.fullCandidate K k) : Measure (Sphere d))) atTop
      (𝓝 ((traceFactor d l : ℝ) * ∫ u, sphereEval q u * support K u ∂σ d)) := by
  simp_rw [fun k => hB.smooth_measure K k l q hq]
  exact (tendsto_smooth_integral hB.pos K (sphereEval q).continuous).const_mul _

end Tables

end HeineShephard.Curvature
