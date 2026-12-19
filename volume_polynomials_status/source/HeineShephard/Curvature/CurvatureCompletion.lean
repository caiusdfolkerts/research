module

public import HeineShephard.Curvature.Normalization
public import HeineShephard.Curvature.MomentBounds
public import HeineShephard.Curvature.CoefficientBounds
public import HeineShephard.Curvature.Recovery

/-!
# Theorem 4.2, curvature completion

The polynomial tests at every level characterize the literal volume
polynomial locus on the coefficient simplex. Every compatible solution
is the moment array of a unique centered tuple in the given normalization.
The moments here are integrals against positive finite measures.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open VolumePolynomials MvPolynomial MeasureTheory

variable {n d : ℕ}

namespace Tables

variable {B : Tables d} {c : Coefficients n d} {y : B.Moments n} {K : Fin n → EBody d}

theorem Valid.volume_bound (hB : B.Valid) (hc : normalized K = c)
    (hK : ∀ i, Centered (K i) ∧ WithinRadius (K i)) (k : ℕ) (a : MultiIndex n d) :
    (c a - predicted (fun i => B.candidate (B.bodyMoments (K i)) k) (exponent a)) ^ 2 ≤
      (tolerance d : ℝ) ^ 2 * (B.errorSq k : ℝ) := by
  have h := coefficient_error hB.pos (fun i => (hK i).2)
    (fun i => (hK i).2.smooth_bound hB.pos k) (Real.sqrt_nonneg _)
    (fun i => (hK i).2.smooth_error hB.pos k) a
  rw [hc, normalized_of_supports hB.pos (fun i => hB.candidate_supports (hK i).1 k)] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (errorSq_nonneg hB.pos k)] at hh
  rw [hB.errorSq]
  exact hh

theorem Valid.compatible_of_normalized (hB : B.Valid) (hs : InSimplex c) (hc : normalized K = c)
    (hK : ∀ i, Centered (K i) ∧ WithinRadius (K i)) :
    B.Compatible c (fun i => B.bodyMoments (K i)) := by
  intro s
  refine ⟨hs, fun i a _ => hB.bodyMoments_bound (hK i).2 a, ?_,
    fun k _ _ a => hB.volume_bound hc hK k a⟩
  intro i k _ _ j _ _
  exact (admissible_iff _).mpr
    ⟨_, (hK i).2.smooth_bound hB.pos k, hB.candidate_supports (hK i).1 k⟩
    ⟨_, hB.unit j⟩

/-- All degrees except one, paired against the first area measures. -/
def RealizesMoments (B : Tables d) (c : Coefficients n d) (y : B.Moments n)
    (K : Fin n → EBody d) : Prop :=
  normalized K = c ∧ ∀ i, WithinRadius (K i) ∧ Centered (K i) ∧
    ∃ μ : FiniteMeasure (Sphere d), IsCurvatureMeasure (K i) μ ∧
      ∀ a : B.Mode, (∫ u, value (B.basisPoly a) u ∂(μ : Measure (Sphere d))) = y i a

theorem Valid.realizesMoments_iff (hB : B.Valid) :
    B.RealizesMoments c y K ↔ normalized K = c ∧
      ∀ i, WithinRadius (K i) ∧ Centered (K i) ∧ B.bodyMoments (K i) = y i := by
  apply and_congr_right
  intro _
  refine forall_congr' fun i => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨μ, hμ, hy⟩
    exact funext fun a => (hμ.moment (hB.harmonic a)).symm.trans (hy a)
  · intro hy
    obtain ⟨μ, hμ⟩ := hB.exists_measure (K i)
    exact ⟨μ, hμ, fun a => (hμ.moment (hB.harmonic a)).trans (congrFun hy a)⟩

theorem Compatible.unique_realization (h : B.Compatible c y) (hB : B.Valid) :
    ∃! K, B.RealizesMoments c y K := by
  simp_rw [hB.realizesMoments_iff]
  exact h.recover hB

theorem Valid.compatible_iff (hB : B.Valid) :
    B.Compatible c y ↔ InSimplex c ∧ ∃! K, B.RealizesMoments c y K := by
  refine ⟨fun h => ⟨h.simplex, h.unique_realization hB⟩, ?_⟩
  rintro ⟨hs, K, hK, _⟩
  obtain ⟨hc, h⟩ := hB.realizesMoments_iff.mp hK
  have he : (fun i => B.bodyMoments (K i)) = y := funext fun i => (h i).2.2
  rw [← he]
  exact hB.compatible_of_normalized hs hc fun i => ⟨(h i).2.1, (h i).1⟩

theorem Valid.all_feasible_iff (hB : B.Valid) (c : Coefficients n d) :
    (∀ s, B.Feasible c s) ↔ InSimplex c ∧ c ∈ VolumeLocus n d := by
  rw [B.all_feasible_iff_compatible]
  constructor
  · rintro ⟨y, h⟩
    exact ⟨h.simplex, h.realizable hB.pos hB.dense hB.tendsto_errorSq⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨K, hn, hK⟩ := exists_normalized_centered hB.pos hs hc
    exact ⟨_, hB.compatible_of_normalized hs hn hK⟩

end Tables

/-- Theorem 4.2, with one choice of rational tables for all numbers of
bodies, all levels and all coefficient vectors. -/
theorem curvature_completion (hd : 2 ≤ d) :
    ∃ B : Tables d, B.Valid ∧ ∀ n (c : Coefficients n d), InSimplex c →
      (c ∈ VolumeLocus n d ↔ ∀ s, B.Feasible c s) ∧
      ((∀ s, B.Feasible c s) ↔ ∃ y, B.Compatible c y) ∧
      ∀ y, B.Compatible c y ↔ ∃! K, B.RealizesMoments c y K := by
  obtain ⟨B, hB⟩ := Tables.exists_valid hd
  refine ⟨B, hB, fun n c hs => ⟨?_, B.all_feasible_iff_compatible c, ?_⟩⟩
  · rw [hB.all_feasible_iff, and_iff_right hs]
  · intro y
    rw [hB.compatible_iff, and_iff_right hs]

end HeineShephard.Curvature
