module

public import HeineShephard.Operator.Inverse

/-! # An analytic principal eigenpair over a fixed short-profile ball -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

open Singular

variable {L : ℝ} {h : H} {f : Signal L}

set_option maxHeartbeats 650000 in
/-- The vector is normalized by its mean. The eigenvalue is unchanged under
rescaling, and the final variation formulas use an L²-unit representative. -/
theorem Principal.analytic_family (hf : Principal h f) (hL : long L) (hh : tiny h) :
    ∃ F : H → Signal L, F h = f ∧ AnalyticAt ℝ F h ∧
      (∀ᶠ k in 𝓝 h, Principal k (F k)) ∧ AnalyticAt ℝ (peak L) h := by
  obtain ⟨u,hu,ha,he⟩ := local_branch symbol_laws base_transform hL hh.small hf
  let F := u ∘ synthesis L
  have hx : F h = f := hu
  have hs := synthesis_analytic L h
  have hF : AnalyticAt ℝ F h := ha.comp hs
  have hc : ContinuousAt (fun k => mean L (F k)) h :=
    (mean L).continuous.continuousAt.comp hF.continuousAt
  have hn : mean L (F h) ≠ 0 := by rw [hx,hf.normalized]; norm_num
  have hq : AnalyticAt ℝ (fun k => quotient (synthesis L k) (F k)) h :=
    (quotient_analytic _ (f := F h) (hx.symm ▸ hf.nonzero)).comp_of_eq (hs.prod hF) rfl
  have hlo : 2 - 10 * gap L < quotient (synthesis L h) (F h) := by
    rw [hx,peak_quotient hf]
    linarith [hL.gap_pos,(peak_bounds symbol_laws base_transform hL hh.small).1]
  have hm : ‖h‖ < 1/10000 := lt_of_le_of_lt hh (by norm_num)
  have hp : ∀ᶠ k in 𝓝 h, Principal k (F k) := by
    filter_upwards [hs.continuousAt.tendsto.eventually he,hc.eventually_ne hn,
      hq.continuousAt.eventually (lt_mem_nhds hlo),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hm)] with k hk hne hl hs'
    exact principal_of_euler symbol_laws base_transform hL hs'.le hk hne hl
  refine ⟨F,hx,hF,hp,hq.congr ?_⟩
  filter_upwards [hp] with k hk using peak_quotient hk

namespace Variation

theorem along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : H → E}
    (ha : AnalyticAt ℝ F h) (d : H) :
    HasDerivAt (fun t : ℝ => F (h + t • d)) (fderiv ℝ F h d) 0 :=
  ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (Peak.line_deriv h d 0) (by simp)

theorem line_limit (h d : H) :
    Tendsto (fun t : ℝ => h + t • d) (𝓝 0) (𝓝 h) := by
  simpa using (Peak.line_deriv h d 0).continuousAt.tendsto

theorem change_line (d : H) {G : ℝ → Signal L} {y : Signal L} (hG : HasDerivAt G y 0) :
    HasDerivAt (fun t => changeMap L d (G t)) (changeMap L d y) 0 :=
  (changeMap L d).hasFDerivAt.comp_hasDerivAt (0:ℝ) hG

theorem line_eval {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A B : E →L[ℝ] Y) {G : ℝ → E} {y : E}
    (hG : HasDerivAt G y 0) :
    HasDerivAt (fun t : ℝ => A (G t) + t • B (G t)) (B (G 0) + A y) 0 := by
  have hu := A.hasFDerivAt.comp_hasDerivAt (0:ℝ) hG
  have hv := (hasDerivAt_id' (0:ℝ)).smul (B.hasFDerivAt.comp_hasDerivAt (0:ℝ) hG)
  rw [add_comm]
  simpa only [zero_smul,one_smul,zero_add] using! hu.add hv

theorem synthesis_line (h d : H) {G : ℝ → Signal L} {y : Signal L} (hG : HasDerivAt G y 0) :
    HasDerivAt (fun t : ℝ => synthesis L (h + t • d) (G t))
      (changeMap L d (G 0) + synthesis L h y) 0 := by
  apply (line_eval (synthesis L h) (changeMap L d) hG).congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [synthesis_add,map_smul,smul_apply]

end Variation

end HeineShephard.Spectral
