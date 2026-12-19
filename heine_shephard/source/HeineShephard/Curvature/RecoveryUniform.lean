module

public import HeineShephard.Curvature.EffectiveTables

/-!
# Quantitative recovery from a compatible array

The finite polynomials (4.6) recover the support functions uniformly, with
a modulus independent of the tuple and the number of bodies. The respective
bodies converge in Hausdorff distance. Their curvature traces converge
weakly to the measures yielding the input array.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open Metric MvPolynomial Filter MeasureTheory VolumePolynomials
open scoped Topology

variable {d n : ℕ}

/-- Estimate the Hausdorff distance by testing only unit vectors. -/
theorem dist_le_of_support {K L : EBody d} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ u : Sphere d, |support K u - support L u| ≤ δ) :
    dist K L ≤ δ := by
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  let x := (InnerProductSpace.toDual ℝ (Euclid d)).symm f
  have hx : ‖x‖ ≤ 1 := by simpa [x] using mem_closedBall_zero_iff.mp hf
  rw [show f = InnerProductSpace.toDual ℝ (Euclid d) x from
      ((InnerProductSpace.toDual ℝ (Euclid d)).apply_symm_apply f).symm,
    ← K.innerSupportFun_eq_supportFun_toDual x, ← L.innerSupportFun_eq_supportFun_toDual x]
  by_cases h₀ : x = 0
  · simpa [h₀, ConvexBody.innerSupportFun_zero] using hδ
  rw [support_direction K x, support_direction L x, ← mul_sub, abs_mul, abs_norm]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (h (unitDir h₀))

namespace Tables

variable {B : Tables d}

/-- Lemma 4.1 for any radius and any body in the ball, allowing zero
radius and bodies missing the origin. -/
theorem Valid.rotation_error (hB : B.Valid) {R : ℝ} {K : EBody d}
    (hK : (K : Set (Euclid d)) ⊆ closedBall 0 R) (k : ℕ) :
    Supports (smooth hB.pos k K) (B.fullCandidate K k) ∧
    dist (smooth hB.pos k K) K ≤ R * Real.sqrt (B.errorSq k : ℝ) ∧
    ∀ u : Sphere d, |average k (support K) u - support K u| ≤ R * Real.sqrt (B.errorSq k : ℝ) := by
  obtain ⟨x, hx⟩ := K.nonempty
  have hr := (norm_nonneg x).trans (mem_closedBall_zero_iff.mp (hK hx))
  rw [hB.errorSq]
  have he := average_error hB.pos k (continuous_spherical_support K) hr
    (fun u v => abs_support_sub_le hK u.val v.val)
  refine ⟨hB.fullCandidate_supports K k, dist_le_of_support (by positivity) ?_, he⟩
  intro u
  rw [support, smooth_support]
  exact he u

theorem Valid.tracePairing_candidate (hB : B.Valid) (z : B.Mode → ℝ) (k : ℕ) :
    TracePairing (B.candidate z k) := by
  apply TracePairing.sum
  intro a _
  apply TracePairing.harmonic (m := a.val.1)
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (cast_harmonic (hB.harmonic a))

variable {c : Coefficients n d} {y : B.Moments n} {K : Fin n → EBody d}

theorem RealizesMoments.candidate_supports (h : B.RealizesMoments c y K) (hB : B.Valid)
    (i : Fin n) (k : ℕ) :
    Supports (smooth hB.pos k (K i)) (B.candidate (y i) k) := by
  obtain ⟨_, hc, hy⟩ := (hB.realizesMoments_iff.mp h).2 i
  rw [← hy]
  exact hB.candidate_supports hc k

theorem RealizesMoments.candidate_error (h : B.RealizesMoments c y K) (hB : B.Valid)
    (i : Fin n) (k : ℕ) (u : Sphere d) :
    |eval u.val (B.candidate (y i) k) - support (K i) u| ≤
      (radius d : ℝ) * Real.sqrt (B.errorSq k : ℝ) := by
  rw [← h.candidate_supports hB i k u, smooth_support]
  exact (hB.rotation_error (h.2 i).1.2 k).2.2 u

theorem RealizesMoments.uniform_recovery (h : B.RealizesMoments c y K) (hB : B.Valid) :
    TendstoUniformly (fun k (x : Fin n × Sphere d) => eval x.2.val (B.candidate (y x.1) k))
      (fun x => Curvature.support (K x.1) x.2) atTop := by
  have ht : Tendsto (fun k => (radius d : ℝ) * Real.sqrt (B.errorSq k : ℝ)) atTop (𝓝 0) := by
    simpa using hB.tendsto_errorSq.sqrt.const_mul (radius d : ℝ)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk x
  rw [dist_comm, Real.dist_eq]
  exact (h.candidate_error hB x.1 k x.2).trans_lt hk

theorem RealizesMoments.hausdorff_recovery (h : B.RealizesMoments c y K) (hB : B.Valid) :
    Tendsto (fun k i => smooth hB.pos k (K i)) atTop (𝓝 K) := by
  apply tendsto_pi_nhds.mpr
  intro i
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => (hB.rotation_error (h.2 i).1.2 k).2.1) ?_
  simpa using hB.tendsto_errorSq.sqrt.const_mul (radius d : ℝ)

theorem RealizesMoments.weak_recovery (h : B.RealizesMoments c y K) (hB : B.Valid) (i : Fin n)
    {μ : FiniteMeasure (Sphere d)} (hμ : IsCurvatureMeasure (K i) μ) :
    Tendsto (fun k => traceMeasure (B.candidate (y i) k)) atTop (𝓝 μ) := by
  refine (hB.tendsto_measure hμ).congr' (Eventually.of_forall fun k => ?_)
  exact (hB.smooth_measure (K i) k).unique hB.pos
    ((hB.tracePairing_candidate (y i) k).measure (h.candidate_supports hB i k))

/-- Recover the support functions and measures from every compatible array.
Both limits use the full sequence of its finite truncations. -/
theorem Compatible.recovery (h : B.Compatible c y) (hB : B.Valid) :
    ∃! K, B.RealizesMoments c y K ∧
      TendstoUniformly (fun k (x : Fin n × Sphere d) => eval x.2.val (B.candidate (y x.1) k))
        (fun x => Curvature.support (K x.1) x.2) atTop ∧
      ∀ i, ∃ μ : FiniteMeasure (Sphere d), IsCurvatureMeasure (K i) μ ∧
        Tendsto (fun k => traceMeasure (B.candidate (y i) k)) atTop (𝓝 μ) ∧
        ∀ a : B.Mode, (∫ u, value (B.basisPoly a) u ∂(μ : Measure (Sphere d))) = y i a := by
  obtain ⟨K, hK, hu⟩ := h.unique_realization hB
  refine ⟨K, ⟨hK, hK.uniform_recovery hB, ?_⟩, fun L hL => hu L hL.1⟩
  intro i
  obtain ⟨μ, hμ, hy⟩ := (hK.2 i).2.2
  exact ⟨μ, hμ, hK.weak_recovery hB i hμ, hy⟩

end Tables

end HeineShephard.Curvature
