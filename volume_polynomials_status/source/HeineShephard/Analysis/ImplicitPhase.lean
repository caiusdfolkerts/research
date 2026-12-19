module

public import HeineShephard.Analysis.Phase

/-! # The unperturbed phase equation

Multiplication by the reciprocal length removes the singularity at
infinite length. The derivative in the unknown frequency at the origin
is exactly one.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open Filter Set
open scoped Topology Real

def phaseEquation (C : Parameter → ℂ → ℂ) (x : Parameter × ℝ) :=
  x.2 + x.1.1 * phase C (x.2, x.1.2) - π * x.1.1

structure PhaseBranch (C : Parameter → ℂ → ℂ) (θ : Parameter → ℝ) : Prop where
  analytic : AnalyticAt ℝ θ 0
  origin : θ 0 = 0
  solves : ∀ᶠ p in 𝓝 (0 : Parameter), θ p + p.1 * phase C (θ p, p.2) = π * p.1

variable {C : Parameter → ℂ → ℂ} {θ : Parameter → ℝ}

theorem phase_branch_exists (hc : Factorization C) :
    ∃ θ : Parameter → ℝ, PhaseBranch C θ := by
  have ha : AnalyticAt ℝ (fun x : Parameter × ℝ => (x.2, x.1.2)) (0, 0) :=
    analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst)
  have hb : AnalyticAt ℝ (fun x : Parameter × ℝ => x.1.1) (0, 0) :=
    analyticAt_fst.comp analyticAt_fst
  have hf : AnalyticAt ℝ (phaseEquation C) (0, 0) :=
    (analyticAt_snd.add (hb.mul ((phase_analytic hc).comp_of_eq ha rfl))).sub
      (analyticAt_const.mul hb)
  have he : phaseEquation C (0, 0) = 0 := by simp [phaseEquation]
  have hd : deriv (fun y : ℝ => phaseEquation C (0, y)) 0 ≠ 0 := by
    simp [phaseEquation]
  obtain ⟨U, V, g, ho, h₀, _, _, hg, hg', hgv, heq⟩ :=
    hf.exists_analyticOnNhd_implicit_scalar he hd
  refine ⟨g, hg' _ h₀, hg, ?_⟩
  filter_upwards [ho.mem_nhds h₀] with p hp
  exact sub_eq_zero.mp ((heq p hp (g p) (hgv p hp)).mpr rfl)

theorem PhaseBranch.zero (h : PhaseBranch C θ) : ∀ᶠ v : H in 𝓝 0, θ (0,v) = 0 := by
  have ht : Tendsto (fun v : H => ((0 : ℝ), v)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h.solves] with v hv using by simpa using hv


def phaseModel (θ : Parameter → ℝ) (u : ℝ → H) (L : ℝ) := θ (1 / L, u L)

variable {u : ℝ → H}

theorem reciprocal_pair (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => (1 / L, u L)) atTop (𝓝 (0 : Parameter)) := by
  simp only [one_div]
  exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).prodMk_nhds hu

theorem PhaseBranch.limit (h : PhaseBranch C θ) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (phaseModel θ u) atTop (𝓝 0) :=
  (h.origin ▸ h.analytic.continuousAt.tendsto : Tendsto θ (𝓝 0) (𝓝 0)).comp (reciprocal_pair hu)

theorem PhaseBranch.exact (h : PhaseBranch C θ) (hu : Tendsto u atTop (𝓝 0)) :
    ∀ᶠ L in atTop, L * phaseModel θ u L + phase C (phaseModel θ u L, u L) = π := by
  filter_upwards [(reciprocal_pair hu).eventually h.solves, eventually_gt_atTop (0 : ℝ)]
    with L hL hp
  unfold phaseModel
  field_simp at hL
  linarith

theorem phase_limit (hc : Factorization C) {q : ℝ → Parameter}
    (hq : Tendsto q atTop (𝓝 0)) : Tendsto (fun L => phase C (q L)) atTop (𝓝 0) := by
  have h := (phase_analytic hc).continuousAt.tendsto.comp hq
  rw [show phase C 0 = 0 from phase_zero hc.valid.self_of_nhds] at h
  exact h

theorem PhaseBranch.scaled (h : PhaseBranch C θ) (hc : Factorization C)
    (hu : Tendsto u atTop (𝓝 0)) : Tendsto (fun L => L * phaseModel θ u L) atTop (𝓝 π) := by
  have hl := phase_limit hc ((h.limit hu).prodMk_nhds hu)
  have hr := (tendsto_const_nhds (x := π)).sub hl
  rw [sub_zero] at hr
  refine hr.congr' ?_
  filter_upwards [h.exact hu] with L hL using (sub_eq_iff_eq_add.mpr hL.symm)

end HeineShephard.Spectral

