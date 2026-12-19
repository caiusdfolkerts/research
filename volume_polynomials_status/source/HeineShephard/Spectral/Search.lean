module

public import HeineShephard.Spectral.Rescale

/-! A ball containing the best mean-normalized short profile. Its
radius is in terms of the full length L = 2 r. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace HeineShephard.Spectral

def search (L : ℝ) := Metric.closedBall (0:H) (3/L)

def large (L : ℝ) : Prop := 100000 ≤ L

def tiny (h : H) : Prop := ‖h‖ ≤ 1/20000

variable {L : ℝ} {f g : ℝ → ℝ} {h : H}

theorem large.long (hL : large L) : long L := le_trans (by norm_num) hL

theorem large.pos (hL : large L) : 0 < L := hL.long.pos

theorem tiny.small (hh : tiny h) : small h := le_trans hh (by norm_num)

theorem mem_search : h ∈ search L ↔ ‖h‖ ≤ 3/L := by simp [search]

theorem long.zero (hL : long L) : (0:H) ∈ search L := by
  rw [mem_search,norm_zero]
  exact div_nonneg (by norm_num) hL.pos.le

theorem large.tiny (hL : large L) (hh : h ∈ search L) : tiny h := by
  apply (mem_search.mp hh).trans
  rw [div_le_iff₀ hL.pos]
  linarith [show (100000:ℝ) ≤ L from hL]

theorem search_sq (hh : h ∈ search L) : ‖h‖^2 ≤ 9 * gap L := by
  have hu := pow_le_pow_left₀ (norm_nonneg _) (mem_search.mp hh) 2
  rwa [div_pow,show (3:ℝ)^2 = 9 by norm_num,div_eq_mul_one_div 9] at hu

theorem lt_search (hL : long L) (hh : ‖h‖^2 ≤ 8 * gap L) : ‖h‖ < 3/L := by
  have h₁ : 0 < 3/L := div_pos (by norm_num) hL.pos
  apply lt_of_pow_lt_pow_left₀ 2 h₁.le
  rw [div_pow,show (3:ℝ)^2 = 9 by norm_num,div_eq_mul_one_div 9]
  exact lt_of_le_of_lt hh (mul_lt_mul_of_pos_right (by norm_num) hL.gap_pos)

theorem close_of_favorable (hL : long L) {q : ℝ}
    (hq : 2 - 8 * gap L ≤ q) (hu : q * (1+‖h‖^2) ≤ 2) : ‖h‖^2 ≤ 8 * gap L := by
  have h₁ : 1 ≤ q := by linarith [hL.gap_small]
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖h‖)]

theorem scaled_upper (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) (hf : UnitProfile (L/2) f)
    {c : ℝ} (ha : profile h =ᵐ[volume] c • g) (hc : c^2 = 1 + ‖h‖^2) :
    sqNorm (conv f g) ≤ objective L h := by
  have hu := (unit_mem hf).uncenter
  have h₀ := peak_upper s b hL hh hu.wrap
  rw [Q_diag,conv_congr hu.coe_wrap ha,hu.sq_wrap,conv_translate,sqNorm_translate,
    sqNorm_translate,conv_scale_right,sqNorm_scale,hc,show sqNorm f = 1 from hf.2.2.2,
    mul_one] at h₀
  rw [objective,le_div_iff₀ (by positivity),mul_comm]
  exact h₀

theorem reduction_even (s : SymbolLaws) (b : BaseTransform)
    (hL : large L) (hf : UnitProfile (L/2) f) (hg : UnitProfile 1 g)
    (he : ∀ᵐ x : ℝ, g (-x) = g x) (hq : 2-8*gap L ≤ sqNorm (conv f g)) :
    ∃ h ∈ search L, sqNorm (conv f g) ≤ objective L h := by
  have hu := unit_young hf hg
  have hm : (∫ x, g x) ≠ 0 := fun he => by
    rw [he] at hu
    linarith [hL.long.gap_small]
  obtain ⟨h,c,ha,hc,hc'⟩ := scaled_profile hg he hm
  have h₀ : sqNorm (conv f g) * (1+‖h‖^2) ≤ 2 := by
    rw [← hc,mul_comm,← hc']
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have hh := mem_search.mpr (lt_search hL.long (close_of_favorable hL.long hq h₀)).le
  exact ⟨h,hh,scaled_upper s b hL.long (hL.tiny hh).small hf ha hc⟩

theorem reduction (s : SymbolLaws) (b : BaseTransform)
    (hL : large L) (hf : UnitProfile (L/2) f) (hg : UnitProfile 1 g) :
    ∃ h ∈ search L, sqNorm (conv f g) ≤ objective L h := by
  have hu := unit_evenize hf hg
  rcases le_total (2-8*gap L) (sqNorm (conv f g)) with hq|hq
  · obtain ⟨h,hh,hv⟩ := reduction_even s b hL hf (unit_symmetrized hg)
      (.of_forall (symmetrize_even _)) (hq.trans hu)
    exact ⟨h,hh,hu.trans hv⟩
  · refine ⟨0,hL.long.zero,?_⟩
    simpa [objective] using hq.trans (peak_bounds s b hL.long small_zero).1

theorem value_of_max (s : SymbolLaws) (b : BaseTransform)
    (hL : large L) (hh : h ∈ search L)
    (hm : ∀ k ∈ search L, objective L k ≤ objective L h) :
    objective L h = lam (L/2) := by
  apply le_antisymm (objective_lower s b hL.long (hL.tiny hh).small)
  apply csSup_le
  · refine ⟨_,unit (translate (L/2) (test L)),unit (profile 0),?_,?_,rfl⟩
    · apply unit_window (test_window L).center
      rw [sqNorm_translate,norm_test hL.pos]
      exact half_pos hL.pos
    · apply unit_window (profile_window _)
      rw [profile_sq]
      positivity
  · rintro _ ⟨f,g,hf,hg,rfl⟩
    obtain ⟨k,hk,hu⟩ := reduction s b hL hf hg
    exact hu.trans (hm k hk)

end HeineShephard.Spectral
