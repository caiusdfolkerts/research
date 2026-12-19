module

public import HeineShephard.Spectral.Concavity

/-! Attainment of the variational problem at a perturbation tending
to zero, and the spectral input to the long-interval asymptotic. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H}

theorem max_exists (s : SymbolLaws) (b : BaseTransform) (hL : regime L) :
    ∃ h ∈ search L, ∀ k ∈ search L, objective L k ≤ objective L h :=
  objective_maximum s b hL (convex_search L) Metric.isClosed_closedBall
    (Subset.refl _) ⟨0,hL.large.long.zero⟩

theorem objective_attained (s : SymbolLaws) (b : BaseTransform) (hL : regime L) :
    ∃ h ∈ search L, objective L h = lam (L/2) := by
  obtain ⟨h,hh,hm⟩ := max_exists s b hL
  exact ⟨h,hh,value_of_max s b hL.large hh hm⟩

theorem optimal_tends_zero {g : ℝ → H} (hg : ∀ᶠ L in atTop, g L ∈ search L) :
    Tendsto g atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hg.mono (fun _ h => mem_search.mp h)) (tendsto_const_nhds.div_atTop tendsto_id)

theorem eventually_attained (s : SymbolLaws) (b : BaseTransform) :
    ∃ g : ℝ → H, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ L in atTop, peak L (g L) / (1+‖g L‖^2) = lam (L/2) := by
  have he (L : ℝ) : ∃ h : H, regime L → h ∈ search L ∧ objective L h = lam (L/2) := by
    by_cases hL : regime L
    · obtain ⟨h,hh,hm⟩ := objective_attained s b hL
      exact ⟨h,fun _ => ⟨hh,hm⟩⟩
    · exact ⟨0,fun h => False.elim (hL h)⟩
  choose g hg using he
  exact ⟨g,optimal_tends_zero (eventual_regime.mono fun L h => (hg L h).1),
    eventual_regime.mono fun L h => (hg L h).2⟩

theorem peak_law (s : SymbolLaws) (b : BaseTransform) : SpectralLaw peak :=
  ⟨eventually_eigen s b,eventually_lower s b,eventually_attained s b⟩

theorem spectral_law (s : SymbolLaws) (b : BaseTransform) : ∃ T, SpectralLaw T :=
  ⟨peak,peak_law s b⟩

end HeineShephard.Spectral
