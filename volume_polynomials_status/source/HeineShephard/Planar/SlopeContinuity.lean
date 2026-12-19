module

public import HeineShephard.Planar.SlopeEstimates
public import HeineShephard.Planar.Scalar

/-! Weak continuity of the interaction energy, including limits of arbitrary finite measures. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Matrix

variable {α : Type} {l : Filter α}

theorem scalar_limit_charFun [l.IsCountablyGenerated]
    {μ : Measure ℝ} {u : α → Measure ℝ} [IsFiniteMeasure μ] [∀ n, IsFiniteMeasure (u n)]
    (h : ∀ ξ : ℝ, Tendsto (fun n => charFun (u n) ξ) l (𝓝 (charFun μ ξ))) :
    Tendsto (fun n => scalar (u n)) l (𝓝 (scalar μ)) := by
  simp_rw [scalar_spectral]
  have ht (ξ : ℝ) : Tendsto (fun n => Complex.normSq (charFun (u n) ξ)) l
      (𝓝 (Complex.normSq (charFun μ ξ))) := by
    simp only [Complex.normSq_eq_norm_sq]
    exact (h ξ).norm.pow 2
  let C := Complex.normSq (charFun μ 0) + 1
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun _ => (integrable_spectral_normSq _).1)
    ?_ (integrable_const C) (.of_forall ht)
  filter_upwards [(ht 0).eventually (gt_mem_nhds (show _ < C from lt_add_one _))] with n hn
  exact .of_forall fun ξ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _)]
    apply le_trans _ hn.le
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,charFun_zero,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le _) _

variable {r s : α → Slope} {ρ σ : Slope}
    [∀ n i j, IsFiniteMeasure (r n i j)] [∀ n i j, IsFiniteMeasure (s n i j)]
    [∀ i j, IsFiniteMeasure (ρ i j)] [∀ i j, IsFiniteMeasure (σ i j)]

theorem star_charFun_limit
    (hr : ∀ i j, Tendsto (fun n => asFinite (r n i j)) l (𝓝 (asFinite (ρ i j))))
    (hs : ∀ i j, Tendsto (fun n => asFinite (s n i j)) l (𝓝 (asFinite (σ i j))))
    (i j : Fin 2) (ξ : ℝ) :
    Tendsto (fun n => charFun (starConv (r n) (s n) i j) ξ)
      l (𝓝 (charFun (starConv ρ σ i j) ξ)) := by
  change Tendsto (fun n => slopeFourierMatrix (starConv (r n) (s n)) ξ i j)
    l (𝓝 (slopeFourierMatrix (starConv ρ σ) ξ i j))
  simp_rw [slopeFourier_starConv]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,slopeFourierMatrix]
  exact tendsto_finsetSum Finset.univ fun k _ => ((weak_charFun (hr k i) ξ).star).mul (weak_charFun (hs k j) ξ)

theorem interaction_limit [l.IsCountablyGenerated]
    (hr : ∀ i j, Tendsto (fun n => asFinite (r n i j)) l (𝓝 (asFinite (ρ i j))))
    (hs : ∀ i j, Tendsto (fun n => asFinite (s n i j)) l (𝓝 (asFinite (σ i j)))) :
    Tendsto (fun n => I (starConv (r n) (s n))) l (𝓝 (I (starConv ρ σ))) := by
  let := finite_starConv ρ σ
  let _ := fun n => finite_starConv (r n) (s n)
  exact tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    scalar_limit_charFun (star_charFun_limit hr hs i j)

end HeineShephard.Interaction
