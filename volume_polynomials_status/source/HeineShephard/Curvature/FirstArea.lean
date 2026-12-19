module

public import HeineShephard.Curvature.TraceMeasure

/-!
# Existence, uniqueness, and convergence for the first area measure

Finite measures on the compact sphere are weakly compact under a mass
bound. The trace measures of the smooth averages have bounded masses.
The harmonic identities determine every cluster point because the
harmonics span a uniformly dense subspace of the continuous functions.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory MvPolynomial Filter Set
open scoped Topology NNReal

variable {d : ℕ} {μ ν : FiniteMeasure (Sphere d)} {K : EBody d}

private def testFunctional (μ : FiniteMeasure (Sphere d)) : C(Sphere d, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ u, f u ∂(μ : Measure (Sphere d))
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun a f => integral_const_mul _ _ }
    (μ.mass : ℝ) (fun f => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun u => f.norm_coe_le_norm u))

theorem IsCurvatureMeasure.unique (hd : 0 < d) (hμ : IsCurvatureMeasure K μ)
    (hν : IsCurvatureMeasure K ν) : μ = ν := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let T := (testFunctional μ).toLinearMap.eqLocus (testFunctional ν).toLinearMap
  have he : (⨆ l : ℕ, sphericalHarmonicSubmodule (Fin d) l) ≤ T := by
    apply iSup_le
    intro l f hf
    obtain ⟨p, hp, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hf
    exact (hμ l p hp).trans (hν l p hp).symm
  have ht : IsClosed (T : Set C(Sphere d, ℝ)) :=
    isClosed_eq (testFunctional μ).continuous (testFunctional ν).continuous
  have hc := Submodule.topologicalClosure_minimal _ he ht
  rw [topologicalClosure_iSup_sphericalHarmonicSubmodule] at hc
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  exact hc (show f.toContinuousMap ∈ (⊤ : Submodule ℝ C(Sphere d, ℝ)) from Submodule.mem_top)

namespace Tables

variable {B : Tables d}

theorem Valid.cluster_measure (hB : B.Valid)
    (h : MapClusterPt μ atTop (fun k => traceMeasure (B.fullCandidate K k))) :
    IsCurvatureMeasure K μ := by
  intro l p hp
  let M := fun k => traceMeasure (B.fullCandidate K k)
  let I := fun ν : FiniteMeasure (Sphere d) => ∫ u, sphereEval p u ∂(ν : Measure (Sphere d))
  have h₁ : Tendsto I (𝓝 μ) (𝓝 (I μ)) :=
    (FiniteMeasure.continuous_integral_continuousMap (sphereEval p)).tendsto _
  have h₂ : Tendsto I (Filter.map M atTop)
      (𝓝 ((traceFactor d l : ℝ) * ∫ u, sphereEval p u * support K u ∂σ d)) :=
    tendsto_map'_iff.mpr (hB.trace_limit K hp)
  have : NeBot (𝓝 μ ⊓ Filter.map M atTop) := h
  exact tendsto_nhds_unique (h₁.mono_left inf_le_left) (h₂.mono_left inf_le_right)

theorem Valid.mass_bound (hB : B.Valid) (K : EBody d) :
    ∃ C : ℝ≥0, ∀ᶠ k in atTop, (traceMeasure (B.fullCandidate K k)).mass ≤ C := by
  let m := ((d : ℝ) - 1) * ∫ u, support K u ∂σ d
  refine ⟨(m + 1).toNNReal, ?_⟩
  filter_upwards [(hB.mass_limit K).eventually (gt_mem_nhds (lt_add_one m))] with k hk
  exact NNReal.coe_le_coe.mp (le_trans (le_of_lt hk) (Real.le_coe_toNNReal _))

theorem Valid.exists_measure (hB : B.Valid) (K : EBody d) :
    ∃ μ, IsCurvatureMeasure K μ := by
  obtain ⟨C, hC⟩ := hB.mass_bound K
  obtain ⟨μ, _, hμ⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (Sphere d) C).exists_mapClusterPt_of_frequently
      (f := fun k => traceMeasure (B.fullCandidate K k)) hC.frequently
  exact ⟨μ, hB.cluster_measure hμ⟩

theorem Valid.tendsto_measure (hB : B.Valid) (hμ : IsCurvatureMeasure K μ) :
    Tendsto (fun k => traceMeasure (B.fullCandidate K k)) atTop (𝓝 μ) := by
  obtain ⟨C, hC⟩ := hB.mass_bound K
  exact (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (Sphere d) C).tendsto_nhds_of_unique_mapClusterPt
    hC fun ν _ hν => (hB.cluster_measure hν).unique hB.pos hμ

end Tables

theorem exists_unique_curvatureMeasure (hd : 2 ≤ d) (K : EBody d) :
    ∃! μ, IsCurvatureMeasure K μ := by
  obtain ⟨B, hB⟩ := Tables.exists_valid hd
  obtain ⟨μ, hμ⟩ := hB.exists_measure K
  exact ⟨μ, hμ, fun _ h => h.unique hB.pos hμ⟩

end HeineShephard.Curvature
