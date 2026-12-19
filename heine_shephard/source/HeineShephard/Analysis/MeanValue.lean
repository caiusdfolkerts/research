module

public import HeineShephard.Analysis.FineScale

/-! # Mean value estimates uniform in the short profile -/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Filter Set
open scoped Topology Real Interval

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def partialFreq (F : ℝ × X → ℝ) (p : ℝ × X) := fderiv ℝ F p (1, 0)

variable {F : ℝ × X → ℝ}

theorem partialFreq_analytic (h : AnalyticAt ℝ F 0) : AnalyticAt ℝ (partialFreq F) 0 :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : X))).analyticAt _).comp h.fderiv

theorem partialFreq_deriv {t : ℝ} {v : X} (h : AnalyticAt ℝ F (t, v)) :
    HasDerivAt (fun x => F (x, v)) (partialFreq F (t, v)) t :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t v))

private theorem mean_ordered {x y : ℝ} {h : X} (hxy : x < y)
    (hf : ∀ c ∈ Icc x y, AnalyticAt ℝ F (c, h)) :
    ∃ c ∈ Icc x y, F (x, h) - F (y, h) = (x - y) * partialFreq F (c, h) := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun t => F (t, h))
    (fun t => partialFreq F (t, h)) hxy
    (fun t ht => (partialFreq_deriv (hf t ht)).continuousAt.continuousWithinAt)
    (fun t ht => partialFreq_deriv (hf t (Ioo_subset_Icc_self ht)))
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
  exact ⟨c, Ioo_subset_Icc_self hc, by linarith⟩

theorem mean_freq {x y : ℝ} {h : X} (hf : ∀ c ∈ uIcc x y, AnalyticAt ℝ F (c, h)) :
    ∃ c ∈ uIcc x y, F (x, h) - F (y, h) = (x - y) * partialFreq F (c, h) := by
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · rw [uIcc_of_le hxy.le] at hf ⊢
    exact mean_ordered hxy hf
  · exact ⟨x, left_mem_uIcc, by ring⟩
  · rw [uIcc_of_ge hyx.le] at hf ⊢
    obtain ⟨c, hc, he⟩ := mean_ordered hyx hf
    exact ⟨c, hc, by linarith⟩


theorem choose_tail {Y : Type} [Nonempty Y] {P : ℝ → Y → Prop}
    (h : ∀ᶠ L in atTop, ∃ t, P L t) :
    ∃ c : ℝ → Y, ∀ᶠ L in atTop, P L (c L) := by
  classical
  let c := fun L => if ht : ∃ t, P L t then ht.choose else Classical.arbitrary Y
  refine ⟨c, ?_⟩
  filter_upwards [h] with L hL
  simp only [c, dite_eq_left hL]
  exact hL.choose_spec

theorem mean_path (hf : AnalyticAt ℝ F 0) {x y : ℝ → ℝ} {u : ℝ → X}
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0)) :
    ∃ c : ℝ → ℝ, (∀ᶠ L in atTop, c L ∈ uIcc (x L) (y L)) ∧ ∀ᶠ L in atTop,
      F (x L,u L) - F (y L,u L) = (x L - y L) * partialFreq F (c L,u L) := by
  have ha := hf.eventually_analyticAt
  rw [show (0 : ℝ × X) = (0,0) from rfl, nhds_prod_eq, eventually_prod_iff] at ha
  obtain ⟨P,hp,Q,hq,h⟩ := ha
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp hp
  have hs : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_of_pos hε) hε
  have he : ∀ᶠ L in atTop, ∃ t ∈ uIcc (x L) (y L),
      F (x L,u L) - F (y L,u L) = (x L - y L) * partialFreq F (t,u L) := by
    filter_upwards [hx hs, hy hs, hu.eventually hq] with L h₁ h₂ h₃
    refine mean_freq fun t ht => h (hε' ?_) h₃
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ordConnected_Ioo.uIcc_subset h₁ h₂ ht
  obtain ⟨c,hc⟩ := choose_tail he
  exact ⟨c,hc.mono fun _ hh => hh.1,hc.mono fun _ hh => hh.2⟩

end

theorem between_limit {x y c : ℝ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 a))
    (hc : ∀ᶠ L in atTop, c L ∈ uIcc (x L) (y L)) : Tendsto c atTop (𝓝 a) := by
  have h₁ := hx.min hy
  have h₂ := hx.max hy
  rw [min_self] at h₁
  rw [max_self] at h₂
  exact h₁.squeeze' h₂ (hc.mono fun _ h => h.1) (hc.mono fun _ h => h.2)

theorem between_scaled {x y c : ℝ → ℝ} {a : ℝ}
    (hx : Tendsto (fun L => L * x L) atTop (𝓝 a))
    (hy : Tendsto (fun L => L * y L) atTop (𝓝 a))
    (hc : ∀ᶠ L in atTop, c L ∈ uIcc (x L) (y L)) :
    Tendsto (fun L => L * c L) atTop (𝓝 a) := by
  refine between_limit hx hy ?_
  filter_upwards [hc, eventually_ge_atTop (0 : ℝ)] with L h hL
  rcases mem_uIcc.mp h with h|h
  · exact mem_uIcc.mpr (.inl ⟨mul_le_mul_of_nonneg_left h.1 hL, mul_le_mul_of_nonneg_left h.2 hL⟩)
  · exact mem_uIcc.mpr (.inr ⟨mul_le_mul_of_nonneg_left h.1 hL, mul_le_mul_of_nonneg_left h.2 hL⟩)

end HeineShephard.Spectral

