module

public import HeineShephard.Planar.CornerArea

/-! The moment conditions (5.2) are weakly closed even with varying widths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

def capExp (a : ℝ) (n : ℕ) : ℝ →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (Real.exp (a*x)).toNNReal (n : ℝ≥0),by fun_prop⟩ (n : ℝ)
    (by
      intro x y
      change dist (min (Real.exp (a*x)).toNNReal (n : ℝ≥0))
        (min (Real.exp (a*y)).toNNReal (n : ℝ≥0)) ≤ (n : ℝ)
      rw [← NNReal.isometry_coe.dist_eq,Real.dist_eq,abs_sub_le_iff]
      have hx : (↑(min (Real.exp (a*x)).toNNReal (n : ℝ≥0)) : ℝ) ≤ n := by
        exact_mod_cast min_le_right (Real.exp (a*x)).toNNReal (n : ℝ≥0)
      have hy : (↑(min (Real.exp (a*y)).toNNReal (n : ℝ≥0)) : ℝ) ≤ n := by
        exact_mod_cast min_le_right (Real.exp (a*y)).toNNReal (n : ℝ≥0)
      exact ⟨(sub_le_self _ (by positivity)).trans hx,(sub_le_self _ (by positivity)).trans hy⟩)

theorem capExp_le (a : ℝ) (n : ℕ) (x : ℝ) :
    (capExp a n x : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (a*x)) :=
  ENNReal.coe_le_coe.mpr (min_le_left _ _)

theorem moment_limit (μ : Measure ℝ) (a : ℝ) :
    Tendsto (fun n => ∫⁻ x, (capExp a n x : ℝ≥0∞) ∂μ) atTop
      (𝓝 (slopeExponentialMoment μ a)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (capExp a n).continuous.measurable.coe_nnreal_ennreal.aemeasurable)
    (.of_forall fun x m n hmn => ?_) (.of_forall fun x => ?_)
  · exact ENNReal.coe_le_coe.mpr (min_le_min_left _ (Nat.cast_le.mpr hmn))
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (Real.exp (a*x)).toNNReal)] with n hn
    exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (min_eq_left hn).symm

theorem moment_closed {α : Type} {l : Filter α} [l.NeBot] (a : ℝ) {w : ℝ} {b : α → ℝ}
    {u : α → Fin 2 → FiniteMeasure ℝ} {μ : Fin 2 → FiniteMeasure ℝ}
    (hb : Tendsto b l (𝓝 w)) (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (μ i)))
    (h : ∀ᶠ n in l, ∑ i, slopeExponentialMoment (u n i) a ≤ ENNReal.ofReal (b n)) :
    ∑ i, slopeExponentialMoment (μ i) a ≤ ENNReal.ofReal w := by
  apply le_of_tendsto (tendsto_finsetSum _ fun i _ => moment_limit (μ i) a)
  apply Eventually.of_forall
  intro n
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun i _ =>
      FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp (hu i) (capExp a n))
    (ENNReal.tendsto_ofReal hb)
  filter_upwards [h] with k hk
  exact (Finset.sum_le_sum fun _ _ => lintegral_mono (capExp_le a n)).trans hk

theorem admissible_closed {α : Type} {l : Filter α} [l.NeBot] {r : α → Slope} {ρ : Slope}
    [∀ n i j, IsFiniteMeasure (r n i j)] [∀ i j, IsFiniteMeasure (ρ i j)]
    {w h : ℝ} {b c : α → ℝ} (hb : Tendsto b l (𝓝 w)) (hc : Tendsto c l (𝓝 h))
    (hr : ∀ i j, Tendsto (fun n => asFinite (r n i j)) l (𝓝 (asFinite (ρ i j))))
    (ha : ∀ᶠ n in l, Admissible (b n) (c n) (r n)) : Admissible w h ρ := by
  constructor
  · intro i
    exact moment_closed (-1/2) (u := fun n j => asFinite (r n i j))
      (μ := fun j => asFinite (ρ i j)) hb (hr i) (ha.mono fun _ hn => hn.1 i)
  · intro j
    exact moment_closed (1/2) (u := fun n i => asFinite (r n i j))
      (μ := fun i => asFinite (ρ i j)) hc (fun i => hr i j) (ha.mono fun _ hn => hn.2 j)

theorem polygon_admissible {ι : Type} [Fintype ι] {e : ι → Plane} {K : Shape}
    (he : Represents K e) : Admissible (width K) (height K) (corners K) := by
  rw [corners_polygon he]
  constructor
  · intro i
    simp_rw [cornerMatrix_moment_eq_ofReal_integral]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg (fun _ => (Real.exp_pos _).le))]
    exact ENNReal.ofReal_le_ofReal (he.row_moment_le_width i)
  · intro j
    simp_rw [cornerMatrix_moment_eq_ofReal_integral]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg (fun _ => (Real.exp_pos _).le))]
    exact ENNReal.ofReal_le_ofReal (he.col_moment_le_height j)

theorem corners_admissible (K : Shape) : Admissible (width K) (height K) (corners K) := by
  obtain ⟨p,φ,_,he,hp⟩ := (tangent_spec K).approximation
  exact admissible_closed (r := fun n => corners (p n)) (ρ := corners K)
    (continuous_width.continuousAt.tendsto.comp hp)
    (continuous_height.continuousAt.tendsto.comp hp)
    (fun i j => (continuous_corners i j).continuousAt.tendsto.comp hp)
    (.of_forall fun n => polygon_admissible (he n))

end HeineShephard.Interaction
