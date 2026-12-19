module

public import HeineShephard.Planar.CornerPush

/-! Weak convergence at both levels and continuity of the corner kernel energy. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

variable {α : Type} {l : Filter α}

theorem weak_charFun {u : α → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    (h : Tendsto u l (𝓝 μ)) (ξ : ℝ) :
    Tendsto (fun n => charFun (u n : Measure ℝ) ξ) l (𝓝 (charFun (μ : Measure ℝ) ξ)) := by
  let f : C(ℝ, ℂ) := ⟨fun s => Complex.exp ((ξ : ℂ) * s * Complex.I),by fun_prop⟩
  have hf (x : ℝ) : ‖f x‖ = 1 := by simp [f,Complex.norm_exp]
  let g : ℝ →ᵇ ℂ := BoundedContinuousFunction.mkOfBound f 2 (fun x y =>
    (dist_le_norm_add_norm _ _).trans (by rw [hf,hf]; norm_num))
  simp only [charFun_apply_real]
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h g

theorem weak_mass {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {u : α → FiniteMeasure X} {μ : FiniteMeasure X}
    (h : Tendsto u l (𝓝 μ)) :
    Tendsto (fun n => (u n : Measure X).real univ) l (𝓝 ((μ : Measure X).real univ)) := by
  simpa using FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h (1 : X →ᵇ ℝ)

theorem pairing_limit [l.IsCountablyGenerated] {u v : α → FiniteMeasure ℝ}
    {μ ν : FiniteMeasure ℝ} (h : Tendsto u l (𝓝 μ)) (g : Tendsto v l (𝓝 ν)) :
    Tendsto (fun n => pairing (u n) (v n)) l (𝓝 (pairing μ ν)) := by
  simp only [pairing, ← real_corner_spectral_pairing]
  let C := (μ : Measure ℝ).real univ * (ν : Measure ℝ).real univ + 1
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun _ => (integrable_real_spectral_pairing _ _).1)
    ?_ (integrable_const C) (.of_forall fun ξ => ?_)
  · filter_upwards [((weak_mass h).mul (weak_mass g)).eventually
      (gt_mem_nhds (show _ < C from lt_add_one _))] with n hn
    exact .of_forall fun ξ => by
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) measureReal_nonneg).trans hn.le
  · exact Complex.continuous_re.continuousAt.tendsto.comp
      (((weak_charFun h ξ).star).mul (weak_charFun g ξ))

theorem bracket_limit [l.IsCountablyGenerated] {r s : α → Slope} {ρ σ : Slope}
    [∀ n i j, IsFiniteMeasure (r n i j)] [∀ n i j, IsFiniteMeasure (s n i j)]
    [∀ i j, IsFiniteMeasure (ρ i j)] [∀ i j, IsFiniteMeasure (σ i j)]
    (hr : ∀ i j, Tendsto (fun n => asFinite (r n i j)) l (𝓝 (asFinite (ρ i j))))
    (hs : ∀ i j, Tendsto (fun n => asFinite (s n i j)) l (𝓝 (asFinite (σ i j)))) :
    Tendsto (fun n => bracket (r n) (s n)) l (𝓝 (bracket ρ σ)) := by
  exact tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => pairing_limit (hr i j) (hs i j)

theorem weak_push {t : α → FiniteMeasure Dir} {τ : FiniteMeasure Dir}
    (ht : Tendsto t l (𝓝 τ)) (i j : Fin 2) :
    Tendsto (fun n => asFinite (cornerPush (t n) i j)) l (𝓝 (asFinite (cornerPush τ i j))) :=
  (continuous_cornerPush i j).continuousAt.tendsto.comp ht

theorem push_bracket_limit [l.IsCountablyGenerated] {t u : α → FiniteMeasure Dir}
    {τ υ : FiniteMeasure Dir} (ht : Tendsto t l (𝓝 τ)) (hu : Tendsto u l (𝓝 υ)) :
    Tendsto (fun n => bracket (cornerPush (t n)) (cornerPush (u n))) l
      (𝓝 (bracket (cornerPush τ) (cornerPush υ))) :=
  bracket_limit (r := fun n => cornerPush (t n)) (s := fun n => cornerPush (u n))
    (ρ := cornerPush τ) (σ := cornerPush υ) (weak_push ht) (weak_push hu)

theorem dir_integrable  
    (τ : FiniteMeasure Dir) {f : Dir → ℝ} (hf : Continuous f) : Integrable f (τ : Measure Dir) :=
  (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩).integrable _

theorem dir_limit {t : α → FiniteMeasure Dir} {τ : FiniteMeasure Dir}
    (ht : Tendsto t l (𝓝 τ)) {f : Dir → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ v, f v ∂(t n : Measure Dir)) l (𝓝 (∫ v, f v ∂(τ : Measure Dir))) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)

theorem tangent_limit [l.NeBot] {t : α → FiniteMeasure Dir} {τ : FiniteMeasure Dir}
    {p : α → Shape} {K : Shape} (ht : Tendsto t l (𝓝 τ)) (hp : Tendsto p l (𝓝 K))
    (h : ∀ᶠ n in l, Tangent (p n) (t n)) : Tangent K τ := by
  intro A
  apply tendsto_nhds_unique_of_eventuallyEq
    (((continuous_mixedArea_right A).continuousAt.tendsto.comp hp).const_mul (2:ℝ))
    (dir_limit ht ((continuous_edgeSupport A).comp continuous_subtype_val))
  exact h.mono fun _ hn => hn A

end HeineShephard.Interaction
