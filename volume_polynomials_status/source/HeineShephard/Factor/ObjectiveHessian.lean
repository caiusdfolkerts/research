module

public import HeineShephard.Factor.Hessian
public import HeineShephard.Factor.ObjectiveAnalytic
public import HeineShephard.Spectral.Law

/-!
# Lemma 5.6, the true objective

For the interval of length L = 2r the maximizing perturbation lies
strictly inside the radius 3/L search ball. On this whole ball we
obtain the uniform operator-norm estimate on the Hessian of the
actual normalized top eigenvalue. The optimization compares against
all even short profiles of fixed mean, with no smallness condition
on the competitors.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral

open Filter Set CurvatureEstimate
open scoped Topology RealInnerProductSpace

variable {L : ℝ} {h : H}

theorem objective_hessian (s : SymbolLaws) (b : BaseTransform) (hL : large L) (hh : ‖h‖ ≤ 3 / L) :
    hessianError (objective L) h ≤ 2 * 10^18 * gap L := by
  have hh' : ‖h‖ < 4 / L := hh.trans_lt (div_lt_div_of_pos_right (by norm_num) hL.pos)
  obtain ⟨D, hd, he⟩ := objective_tangent s b hL hh'.le
  rw [mul_assoc]
  refine adjusted_bound (objective_analytic s b hL hh'.le) hd
    (mul_nonneg (by norm_num) hL.long.gap_pos.le) ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hh')] with k hk
  exact he k hk.le

theorem objective_global_bound (hL : long L) (h : H) : objective L h ≤ lam (L/2) := by
  obtain ⟨f,hf⟩ := mean_one_exists hL
  have hfn : f ≠ 0 := by intro he; simp [he] at hf
  rw [objective, peak, div_le_iff₀ (by positivity), sub_le_comm, firstLoss]
  refine le_csInf ⟨_, f, hfn, rfl⟩ ?_
  rintro r ⟨v,hv,rfl⟩
  have hc := v.window.center
  have hn : 0 < sqNorm (translate (L/2) v.val) := by
    rw [sqNorm_translate, Band.norm_sq]
    positivity
  have hp : 0 < sqNorm (profile h) := by rw [profile_sq]; positivity
  have hu := (conv_unit_bound hc (profile_window h)).trans
    (unit_lam_le (unit_window hc hn) (unit_window (profile_window h) hp))
  rw [conv_translate, sqNorm_translate, sqNorm_translate, profile_sq, ← Q_diag,
    Band.norm_sq, div_le_iff₀ (by positivity)] at hu
  rw [B_eq, real_inner_self_eq_norm_sq, le_div_iff₀ (by positivity)]
  linarith

theorem objective_interior (s : SymbolLaws) (b : BaseTransform) (hL : regime L)
    (hh : h ∈ search L) (he : objective L h = lam (L/2)) :
    ‖h‖ < 3 / L := by
  have hz := objective_global_bound hL.large.long 0
  simp only [objective, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, div_one] at hz
  apply lt_search hL.large.long
  apply close_of_favorable hL.large.long
    ((peak_bounds s b hL.large.long small_zero).1.trans hz)
  rw [← he, objective, div_mul_cancel₀ _ (by positivity)]
  linarith [(peak_bounds s b hL.large.long (hL.large.tiny hh).small).2, hL.large.long.gap_pos]

theorem objective_unique (s : SymbolLaws) (b : BaseTransform) (hL : regime L)
    (hh : h ∈ search L) (he : objective L h = lam (L/2))
    {k : H} (hk : k ∈ search L) (he' : objective L k = lam (L/2)) : k = h := by
  have hm := objective_midpoint s b hL hh hk
  have hu := objective_global_bound hL.large.long (midpoint ℝ h k)
  by_contra hn
  linarith [sq_pos_of_pos (dist_pos.mpr (Ne.symm hn))]

/-- The exact variational and operator-norm claims in the variable r. -/
theorem eventually_objective (s : SymbolLaws) (b : BaseTransform) :
    ∀ᶠ r : ℝ in atTop,
      (∃ h : H, ‖h‖ < (3/2) / r ∧ objective (2*r) h = lam r ∧
        ∀ k : H, objective (2*r) k ≤ objective (2*r) h) ∧
      (∀ h : H, ‖h‖ ≤ (3/2) / r →
        AnalyticAt ℝ (objective (2*r)) h ∧
        hessianError (objective (2*r)) h ≤ (10^18 / 2) / r^2) := by
  filter_upwards [eventually_ge_atTop ((10 : ℝ)^10)] with r hr
  have hl : regime (2*r) := by unfold regime; linarith
  have he : (3/2) / r = 3 / (2*r) := by ring
  rw [he]
  constructor
  · obtain ⟨h,hh,hu⟩ := objective_attained s b hl
    refine ⟨h, objective_interior s b hl hh hu, ?_, ?_⟩
    · simpa using hu
    intro k
    rw [hu]
    exact objective_global_bound hl.large.long k
  intro h hh
  refine ⟨objective_analytic s b hl.large
    (hh.trans (div_le_div_of_nonneg_right (by norm_num) hl.large.pos.le)),
    (objective_hessian s b hl.large hh).trans_eq ?_⟩
  rw [gap]
  ring

end HeineShephard.Spectral
