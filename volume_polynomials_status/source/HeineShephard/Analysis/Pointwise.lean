module

public import HeineShephard.Analysis.Coefficient

/-! # The expansion along varying profiles -/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open Filter
open scoped Topology Real

variable {T : ℝ → H → ℝ} {θ : Parameter → ℝ}

theorem SpectralLaw.path (ht : SpectralLaw T) {u : ℝ → H} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ e : EigenPath, e.u = u ∧ ∀ᶠ L in atTop, T L (u L) = energy (e.p L) := by
  have hh : ∀ᶠ L in atTop, ∃ x : ℝ, ∃ f, T L (u L) = symbol (u L) x ∧
      EigenData L (x, u L) f := (tendsto_id.prodMk hu).eventually ht.eigen
  obtain ⟨x,hx⟩ := choose_tail hh
  obtain ⟨f,hf⟩ := choose_tail hx
  have he : ∀ᶠ L in atTop, EigenData L (x L,u L) (f L) := hf.mono fun _ h => h.2
  have hs : Tendsto x atTop (𝓝 0) := by
    have hl : Tendsto (fun L : ℝ => (3 * π / 2) / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_const_nhds.squeeze' hl (he.mono fun _ h => h.pos.le) ?_
    filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with L h hp
    exact (le_div_iff₀ hp).mpr h.freq
  exact ⟨⟨fun L => (x L,u L), f, hs.prodMk_nhds hu, he⟩, rfl, hf.mono fun _ h => h.1⟩

theorem EigenPath.error (e : EigenPath) (θ : Parameter → ℝ)
    (h : ∀ᶠ L in atTop, T L (e.u L) = energy (e.p L)) :
    ∀ᶠ L in atTop, scoreError T θ L (e.u L) = e.gap θ L := by
  filter_upwards [h] with L hL
  rw [scoreError, score, hL, EigenPath.gap, sub_div]
  rfl

theorem pointwise_expansion (D : Scattering) (b : BaseTransform)
    (ht : SpectralLaw T) (h : PhaseBranch D.C θ) :
    PointwiseExpansion T θ (D.amp 0) D.z.re D.z.im where
  analytic := h.analytic
  zero := h.zero
  coarse u hu := by
    obtain ⟨e, rfl, he⟩ := ht.path hu
    refine (e.gap_coarse D b h).congr' ?_
    filter_upwards [e.error θ he] with L hL using by rw [hL]
  fine u hu hs := by
    obtain ⟨e, rfl, he⟩ := ht.path hu
    refine (e.gap_fine D b h hs).congr' ?_
    filter_upwards [e.error θ he] with L hL
    rw [hL]
    rfl

end HeineShephard.Spectral

