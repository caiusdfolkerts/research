module

public import HeineShephard.Factor.PrincipalBranch

/-! # Analyticity of the actual top eigenvalue and normalized objective -/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral

open Filter Set
open scoped Topology

namespace Singular

variable {L : ℝ} {h : H}

private theorem analytic_post {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {x : X} (L : Y →L[ℝ] Z) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun p => L (f p)) x := (L.analyticAt _).comp hf

theorem synthesis_analytic (L : ℝ) (h : H) : AnalyticAt ℝ (synthesis L) h := by
  have hs : AnalyticAt ℝ short h := analyticAt_const.add (perturbBand.analyticAt _)
  exact analytic_post (Y := Short) (Z := Signal L →L[ℝ] L2R) (channel L) hs

theorem small_interior (hL : large L) (hh : ‖h‖ ≤ 4 / L) : ∀ᶠ k : H in 𝓝 h, small k := by
  have hf : ‖h‖ < 1 / 10000 := hh.trans_lt (by
    rw [div_lt_iff₀ hL.pos]
    linarith [show 100000 ≤ L from hL])
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hf)] with k hk
  exact le_of_lt hk

theorem analytic_value {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x : X} {m : E →L[ℝ] ℝ} {A : X → E →L[ℝ] F} {f : E} {c : ℝ}
    (ha : AnalyticAt ℝ A x) (hf : f ≠ 0) (hm : m f ≠ 0) (hc : c < quotient (A x) f)
    (hb : ∃ u : (E →L[ℝ] F) → E, u (A x) = f ∧ AnalyticAt ℝ u (A x) ∧
      ∀ᶠ C in 𝓝 (A x), euler m (C, u C) = 0)
    (r : X → ℝ)
    (hr : ∀ᶠ y in 𝓝 x, ∀ v : E, euler m (A y,v) = 0 → m v ≠ 0 →
      c < quotient (A y) v → quotient (A y) v = r y) : AnalyticAt ℝ r x := by
  obtain ⟨u,hu,hau,he⟩ := hb
  let g := u ∘ A
  have hg : AnalyticAt ℝ g x := hau.comp ha
  have h0 : g x = f := hu
  have hmean : ContinuousAt (fun k => m (g k)) x :=
    m.continuous.continuousAt.comp hg.continuousAt
  have hn : m (g x) ≠ 0 := h0.symm ▸ hm
  have hq : AnalyticAt ℝ (fun k => quotient (A k) (g k)) x :=
    (quotient_analytic _ (f := g x) (h0.symm ▸ hf)).comp_of_eq (ha.prod hg) rfl
  have hlo : c < quotient (A x) (g x) := h0.symm ▸ hc
  refine hq.congr ?_
  filter_upwards [hr, ha.continuousAt.tendsto.eventually he, hmean.eventually_ne hn,
    hq.continuousAt.eventually (lt_mem_nhds hlo)] with k hk he' hn' hl
  exact hk (g k) he' hn' hl

end Singular

variable {L : ℝ} {h : H}

theorem peak_analytic (s : SymbolLaws) (b : BaseTransform) (hL : large L)
    (hh : ‖h‖ ≤ 4 / L) : AnalyticAt ℝ (peak L) h := by
  have hm := Singular.small_interior hL hh
  obtain ⟨f,hf⟩ := principal_exists s b hL.long hm.self_of_nhds
  have hn : mean L f ≠ 0 := by rw [hf.normalized]; norm_num
  have hc : 2 - 10 * gap L < Singular.quotient (synthesis L h) f := by
    rw [Singular.peak_quotient hf]
    linarith [(peak_bounds s b hL.long hm.self_of_nhds).1, hL.long.gap_pos]
  refine Singular.analytic_value (Singular.synthesis_analytic L h) hf.nonzero hn hc
    (Singular.local_branch s b hL.long hm.self_of_nhds hf) (peak L) ?_
  filter_upwards [hm] with k hk v he hn' hl
  exact Singular.peak_quotient (Singular.principal_of_euler s b hL.long hk he hn' hl)

theorem objective_analytic (s : SymbolLaws) (b : BaseTransform) (hL : large L)
    (hh : ‖h‖ ≤ 4 / L) : AnalyticAt ℝ (objective L) h :=
  (peak_analytic s b hL hh).div (analyticAt_const.add (Peak.normSq_analytic h))
    (by dsimp; positivity)

end HeineShephard.Spectral
