module

public import HeineShephard.Factor.PeakEstimate

/-! # The stationary profile is a uniform strict local maximum -/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Peak

open Filter Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B : ℝ × E → ℝ}

theorem line_deficit {z : ℝ} {k d : E}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ B (z, k + t • d))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1,
      partialH B (z, k + t • d) (t • d) ≤ -(‖t • d‖^2) / 2) :
    B (z, k + d) + ‖d‖ ^ 2 / 4 ≤ B (z,k) := by
  let F : ℝ → ℝ := fun t => B (z, k + t • d) + t ^ 2 * ‖d‖ ^ 2 / 4
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (partialH B (z,k + t • d) d + (2 * t) * ‖d‖ ^ 2 / 4) t := by
    have ht' := (((hasDerivAt_id' t).pow 2).mul_const (‖d‖ ^ 2)).div_const 4
    simpa using! (along_deriv z k d t (hd t ht)).add ht'
  have ha : AntitoneOn F (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hh := interior_subset ht
    rw [(hD t hh).deriv]
    have he := hs t hh
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.1] at he
    rw [interior_Icc] at ht
    exact nonpos_of_mul_nonpos_right (by nlinarith) ht.1
  simpa [F] using ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

variable [CompleteSpace E]

theorem uniform_deficit (ha : AnalyticAt ℝ B 0)
    (he : ∀ᶠ h : E in 𝓝 0, B (0,h) = 2 / (1 + ‖h‖^2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℝ) (h k : E), |z| < ε → ‖h‖ < ε → ‖k‖ < ε →
      gradient B (z,k) = 0 → B (z,h) + ‖h-k‖^2/4 ≤ B (z,k) := by
  obtain ⟨ε,hε,hδ⟩ := uniform_slope ha he
  refine ⟨ε/3, by positivity, ?_⟩
  intro z h k hz hh hk hg
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖k + t • (h-k)‖ < ε := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [norm_sub_le h k, mul_le_of_le_one_left (norm_nonneg (h-k)) ht.2]
  have hline := line_deficit (B := B) (z := z) (k := k) (d := h-k)
    (fun t ht => (hδ z _ k (by linarith) (hseg t ht) (by linarith)).1)
    (fun t ht => by
      have hh' := (hδ z _ k (by linarith) (hseg t ht) (by linarith)).2 hg
      simpa only [add_sub_cancel_left] using hh')
  rwa [add_sub_cancel] at hline

theorem eventual_deficit (ha : AnalyticAt ℝ B 0)
    (he : ∀ᶠ h : E in 𝓝 0, B (0,h) = 2 / (1 + ‖h‖^2))
    {g : ℝ → E} (hg : Tendsto g (𝓝 0) (𝓝 0))
    (hs : ∀ᶠ z in 𝓝 (0 : ℝ), gradient B (z,g z) = 0) :
    ∀ᶠ p : ℝ × E in 𝓝 0, B p + ‖p.2 - g p.1‖^2/4 ≤ B (p.1, g p.1) := by
  obtain ⟨ε,hε,hδ⟩ := uniform_deficit ha he
  have hz : Tendsto Prod.fst (𝓝 (0 : ℝ × E)) (𝓝 0) := continuous_fst.tendsto _
  have hh : Tendsto Prod.snd (𝓝 (0 : ℝ × E)) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [hz (Metric.ball_mem_nhds _ hε), hh (Metric.ball_mem_nhds _ hε),
    (hg.comp hz) (Metric.ball_mem_nhds _ hε), hz.eventually hs] with p hp hp' hp'' hstat
  change dist p.1 0 < ε at hp
  change dist p.2 0 < ε at hp'
  change dist (g p.1) 0 < ε at hp''
  simp only [dist_zero_right, Real.norm_eq_abs] at hp hp' hp''
  exact hδ _ _ _ hp hp' hp'' hstat

end HeineShephard.Spectral.Peak
