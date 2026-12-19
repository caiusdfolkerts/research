module

public import HeineShephard.Spectral.Coercivity

/-! Existence and simplicity of a principal vector, with its integral
fixed to one. -/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

structure Principal {L : ℝ} (h : H) (f : Signal L) : Prop where
  normalized : mean L f = 1
  eigen : ∀ v, J L h f v = 0

variable {L : ℝ} {h : H} {f g : Signal L}

theorem principal_of_minimizer (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) (hm : mean L f = 1)
    (hc : ∀ u : Signal L, mean L u = 0 → J L h f u = 0) :
    Principal h f := by
  have he (g : Signal L) : J L h f g = mean L g * J L h f f := by
    have h₀ := hc (g - mean L g • f) (by rw [map_sub,map_smul,hm,smul_eq_mul,mul_one,sub_self])
    rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h₀
  have hx (g : Signal L) : (mean L g)^2 * J L h f f ≤ J L h g g := by
    have hv := J_nonneg s b hL hh (g - mean L g • f)
    simp only [map_sub,map_smul,sub_apply,
      smul_apply,smul_eq_mul] at hv
    rw [J_symm h g f,he g] at hv
    linarith
  have hz : J L h f f = 0 := by
    apply le_antisymm _ (J_nonneg s b hL hh f)
    by_contra! hf
    let c := min (gap L) (J L h f f)
    have hpos : 0 < c := lt_min hL.gap_pos hf
    have lower (g : Signal L) : c * ‖g‖^2 ≤ J L h g g := by
      rcases le_total (gap L * ‖g‖^2) (J L h g g) with h'|h'
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans h'
      rw [mul_comm]
      exact (mul_le_mul (mean_gap_unit s b hL hh h') (min_le_right _ _)
        hpos.le (sq_nonneg _)).trans (hx g)
    obtain ⟨r,hr,-⟩ := losses_test s b hL hh
    have hu : firstLoss L h + c ≤ firstLoss L h := by
      apply le_csInf (s := losses L h) ⟨r,hr⟩
      rintro _ ⟨g,hg,rfl⟩
      rw [le_div_iff₀ (by positivity)]
      have h₁ := lower g
      rw [J_eq,real_inner_self_eq_norm_sq] at h₁
      linarith
    linarith
  exact ⟨hm,fun v => by rw [he,hz,mul_zero]⟩

theorem principal_exists (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) : ∃ f : Signal L, Principal h f := by
  obtain ⟨f,hm,hc⟩ := constrained_minimizer s b hL hh
  exact ⟨f,principal_of_minimizer s b hL hh hm hc⟩

theorem Principal.nonzero (hf : Principal h f) : f ≠ 0 := by
  intro he
  have h₁ := hf.normalized
  simp [he] at h₁

theorem Principal.Q (hf : Principal h f) (v : Signal L) :
    Q L h f v = peak L h * ⟪f,v⟫ := by
  have he := hf.eigen v
  rw [J_peak] at he
  exact (sub_eq_zero.mp he).symm

theorem Principal.diag (hf : Principal h f) :
    Spectral.Q L h f f = peak L h * ‖f‖^2 := by
  rw [hf.Q,real_inner_self_eq_norm_sq]

theorem Principal.loss (hf : Principal h f) :
    B L h f f = firstLoss L h * ‖f‖^2 := by
  have he := hf.eigen f
  rwa [J_eq,real_inner_self_eq_norm_sq,sub_eq_zero] at he

theorem Principal.norm_bound (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) : ‖f‖^2 ≤ 1 := by
  have h₁ := mean_gap_unit s b hL hh (f := f)
    (by rw [hf.eigen]; exact mul_nonneg hL.gap_pos.le (sq_nonneg _))
  simpa [hf.normalized] using h₁

theorem Principal.unique_normalized (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) (hm : mean L g = 1) (hg : J L h g g = 0) : g = f := by
  have h₀ : mean L (g-f) = 0 := by rw [map_sub,hf.normalized,hm,sub_self]
  have h₁ := J_gap s b hL hh h₀
  simp only [map_sub,sub_apply,hf.eigen,hg,sub_zero] at h₁
  rw [J_symm h g f,hf.eigen,sub_self] at h₁
  by_contra he
  have hu := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))
  exact h₁.not_gt (mul_pos (mul_pos (by norm_num) hL.gap_pos) hu)

end HeineShephard.Spectral
