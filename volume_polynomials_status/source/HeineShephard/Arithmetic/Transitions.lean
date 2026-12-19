module

public import HeineShephard.Arithmetic.PhaseDerivative

/-! # The nondifferentiability set of the geometric minimum

The two one-sided derivatives at each cut agree with the expressions
in §6. Off the cuts the phase formula gives differentiability. -/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology

namespace HeineShephard.Arithmetic.Shear

variable {n : ℕ} {l : ℝ}

theorem g_derivative_left (hn : 2 ≤ n) :
    HasDerivWithinAt g ((n:ℝ)/8) (Iic (cut n)) (cut n) := by
  have hlt := cut_lt (by omega : 0 < n) (Nat.lt_succ_self n)
  apply (phase_derivative_left hn).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Iic
  filter_upwards [(lt_mem_nhds hlt).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hu
  exact g_phase hn ht.le hu

theorem g_derivative_right (hn : 2 ≤ n) :
    HasDerivWithinAt g ((n:ℝ)*(1-cut n)/(4*(2-cut n))) (Ici (cut n)) (cut n) := by
  rcases hn.eq_or_lt with rfl|hn
  · rw [cut_two]
    norm_num
    apply (hasDerivAt_const (1:ℝ) (1/2:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _
      self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with t ht using g_large ht
  obtain _|m := n
  · omega
  have hp := phase_derivative_right (by omega : 2 ≤ m)
  have hlt := cut_lt (by omega : 0 < m) (Nat.lt_succ_self m)
  rw [Nat.cast_add,Nat.cast_one]
  apply hp.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [(gt_mem_nhds hlt).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hu
  exact g_phase (by omega : 2 ≤ m) hu ht.le

theorem g_corner (hn : 2 ≤ n) : ¬ DifferentiableAt ℝ g (cut n) := by
  intro hh
  have hp : 0 < n := by omega
  have hu : cut n ≤ 1 := (cut_le (by norm_num) hn).trans_eq cut_two
  have he : (n:ℝ)/8 = (n:ℝ)*(1-cut n)/(4*(2-cut n)) := by
    exact ((uniqueDiffWithinAt_Iic _).eq_deriv _
      (g_derivative_left hn) hh.hasDerivAt.hasDerivWithinAt).trans
      ((uniqueDiffWithinAt_Ici _).eq_deriv _
        hh.hasDerivAt.hasDerivWithinAt (g_derivative_right hn))
  rw [eq_div_iff (by linarith : 4*(2-cut n) ≠ 0)] at he
  linarith only [he,mul_pos (Nat.cast_pos.mpr hp : (0:ℝ)<n) (cut_pos hp)]

theorem g_open_derivative (hn : 2 ≤ n) (h₁ : cut (n+1) < l) (h₂ : l < cut n) :
    HasDerivAt g (phaseSlope n (argument l)) l := by
  apply (phase_derivative_closed hn h₁.le h₂.le).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h₁ h₂] with t ht using g_phase hn ht.1.le ht.2.le

theorem select_phase (hl : 0 < l) (hu : l ≤ 1) :
    ∃ n : ℕ, 2 ≤ n ∧ cut (n+1) < l ∧ l ≤ cut n := by
  rcases lt_or_ge (cut 3) l with h|h
  · exact ⟨2,le_rfl,h,hu.trans_eq cut_two.symm⟩
  rcases lt_or_ge (cut 4) l with h'|h'
  · exact ⟨3,by decide,h',h⟩
  rcases lt_or_ge (cut 5) l with h''|h''
  · exact ⟨4,by decide,h'',h'⟩
  obtain ⟨m,hm,θ,ht,hv,rfl⟩ := find_phase hl (h''.trans_lt cut_five)
  have ha : θ ∈ Icc 0 π := ⟨(angle_pos (Nat.succ_pos m)).le.trans ht.le,
    hv.trans (angle_mem (by omega)).2⟩
  exact ⟨m,by omega,rate_strict (angle_mem (Nat.succ_pos m)) ha ht,
    rate_strict.monotoneOn ha (angle_mem (by omega)) hv⟩

theorem nondifferentiable_iff (hl : 0 < l) :
    ¬ DifferentiableAt ℝ g l ↔ ∃ n : ℕ, 2 ≤ n ∧ l = cut n := by
  constructor
  · intro hc
    rcases le_or_gt l 1 with hu|hu
    · obtain ⟨m,hm,h₁,h₂⟩ := select_phase hl hu
      rcases h₂.eq_or_lt with he|he
      · exact ⟨m,hm,he⟩
      · exact False.elim (hc (g_open_derivative hm h₁ he).differentiableAt)
    · apply False.elim
      apply hc
      apply (hasDerivAt_const l (1/2:ℝ)).congr_of_eventuallyEq _ |>.differentiableAt
      filter_upwards [lt_mem_nhds hu] with t ht using g_large ht.le
  · rintro ⟨m,hm,rfl⟩
    exact g_corner hm

theorem corners_image :
    (fun l => 4 * g l / l) '' {l | 0 < l ∧ l < 1/4 ∧ ¬ DifferentiableAt ℝ g l} =
      {x : ℝ | ∃ n : ℕ, 5 ≤ n ∧ x = n} := by
  have hc (m : ℕ) (hm : 2 ≤ m) : 4 * g (cut m) / cut m = m := by
    rw [g_cut hm,div_eq_iff (cut_pos (by omega : 0 < m)).ne']
    ring
  ext x
  constructor
  · rintro ⟨t,⟨ht,hu,hd⟩,rfl⟩
    obtain ⟨m,hm,rfl⟩ := (nondifferentiable_iff ht).mp hd
    exact ⟨m,small_cut_index (by omega) hu,hc _ hm⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨cut m,⟨cut_pos (by omega),cut_small hm,g_corner (by omega)⟩,hc _ (by omega)⟩

end HeineShephard.Arithmetic.Shear
