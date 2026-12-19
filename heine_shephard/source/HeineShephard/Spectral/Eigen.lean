module

public import HeineShephard.Spectral.Euler

/-! The eigenpair used in the exterior Fourier identity. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H}

theorem peak_eigen (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    ∃ θ : ℝ, ∃ f : ℝ → ℝ, peak L h = symbol h θ ∧ EigenData L (θ,h) f := by
  obtain ⟨hl,hu⟩ := peak_bounds s b hL hh
  obtain ⟨θ,he,hp,hθ⟩ := exists_frequency s b hL hh hl hu
  obtain ⟨f,hf⟩ := principal_exists s b hL hh
  have h₁ := peak_large s b hL hh
  have h₂ := hf.equation
  rw [he] at h₁ hu h₂
  refine ⟨θ,f.val,he,?_,h₁,hu,hp,hθ,f.window.mem,f.window.supp,
    hf.symmetry s b hL hh,?_,?_,h₂⟩
  · exact (by norm_num : (4:ℝ) ≤ 200).trans hL
  · rw [← mean_eq,hf.normalized]
  · change sqNorm f.val ≤ 1
    rw [Band.norm_sq]
    exact hf.norm_bound s b hL hh

theorem eventually_small : ∀ᶠ h : H in 𝓝 0, small h := by
  exact ((continuous_norm.tendsto (0:H)).eventually
    (gt_mem_nhds (by simp : ‖(0:H)‖ < 1/10000))).mono fun _ ht => le_of_lt ht

theorem eventually_long : ∀ᶠ L in atTop, long L := eventually_ge_atTop 200

theorem eventually_valid :
    ∀ᶠ x in atTop ×ˢ 𝓝 (0 : H), long x.1 ∧ small x.2 :=
  (tendsto_fst.eventually eventually_long).and (tendsto_snd.eventually eventually_small)

theorem eventually_eigen (s : SymbolLaws) (b : BaseTransform) :
    ∀ᶠ x in atTop ×ˢ 𝓝 (0 : H), ∃ θ : ℝ, ∃ f : ℝ → ℝ,
      peak x.1 x.2 = symbol x.2 θ ∧ EigenData x.1 (θ,x.2) f :=
  eventually_valid.mono fun _ hx => peak_eigen s b hx.1 hx.2

end HeineShephard.Spectral
