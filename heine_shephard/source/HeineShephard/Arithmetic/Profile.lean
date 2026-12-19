module

public import HeineShephard.Arithmetic.Optimum

/-! The exact optimizer and the two equal-price paths at a transition. -/

@[expose] public section
noncomputable section
open Real

namespace HeineShephard.Arithmetic.Shear

def profile (n : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  1/2 + sin (((j : ℝ) - n/2) * θ) / (2 * sin (n * θ / 2))

variable {n : ℕ} {θ : ℝ}

theorem angle_bound (hn : 0 < n) (ht : θ ≤ angle n) : (n : ℝ)*θ ≤ π := by
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp ht

theorem profile_denom (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    0 < 2 * sin (n * θ / 2) := by
  have h := sin_pos_of_pos_of_lt_pi
    (show 0 < (n : ℝ)*θ/2 by positivity) (by linarith [angle_bound hn hu,pi_pos])
  exact mul_pos (by norm_num) h

theorem profile_strict (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    ∀ j < n, 0 < step (profile n θ) j := by
  have hm (j : ℕ) (hj : j ≤ n) :
      ((j : ℝ) - n/2) * θ ∈ Set.Icc (-(π/2)) (π/2) := by
    have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
    have h := mul_le_mul_of_nonneg_right hj' ht.le
    have h' := angle_bound hn hu
    constructor
    · linarith [show 0 ≤ (j:ℝ) * θ by positivity]
    · linarith
  intro j hj
  rw [step, sub_pos]
  apply add_lt_add_right
  apply div_lt_div_of_pos_right _ (profile_denom hn ht hu)
  apply strictMonoOn_sin (hm j hj.le) (hm (j+1) hj)
  apply mul_lt_mul_of_pos_right _ ht
  simp

theorem profile_path (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    Path n (profile n θ) := by
  have hx := (profile_denom hn ht hu).ne'
  have hp : sin (n * θ / 2) ≠ 0 := right_ne_zero_of_mul hx
  refine ⟨?_, ?_, fun j hj => (profile_strict hn ht hu j hj).le⟩
  · rw [profile,Nat.cast_zero,show (0-(n:ℝ)/2)*θ = -(n*θ/2) by ring,sin_neg]
    field_simp
    ring
  · rw [profile,show ((n:ℝ)-n/2)*θ = n*θ/2 by ring]
    field_simp
    ring

theorem profile_stationary : Stationary n (rate θ) (profile n θ) := by
  intro j _
  simp only [step,profile,Nat.cast_add,Nat.cast_one]
  have h := sine_step (((j:ℝ)+1-n/2)*θ) θ
  rw [show ((j:ℝ)+1-n/2)*θ-θ=(j-n/2)*θ by ring,
      show ((j:ℝ)+1-n/2)*θ+θ=(j+1+1-n/2)*θ by ring] at h
  linear_combination (2 * sin (n*θ/2))⁻¹ * h

theorem profile_continuous (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) (j : ℕ) :
    ContinuousAt (fun x => profile n x j) θ := by
  unfold profile
  exact continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop)
    (profile_denom hn ht hu).ne')

theorem profile_area_continuous (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    ContinuousAt (fun x => massArea n (profile n x)) θ := by
  unfold massArea ContinuousAt
  apply tendsto_finsetSum
  intro j _
  exact (profile_continuous hn ht hu j).mul
    (continuousAt_const.sub (profile_continuous hn ht hu j))

theorem profile_optimal (hn : 2 ≤ n) (ht : angle (n+1) ≤ θ) (hu : θ ≤ angle n) :
    Optimal n (rate θ) (profile n θ) := by
  have hn' : 0 < n := by omega
  have hp := (angle_pos (Nat.succ_pos n)).trans_le ht
  have hm : θ ∈ Set.Icc 0 π := ⟨hp.le,hu.trans (angle_mem hn').2⟩
  exact profile_stationary.optimal (profile_path hn' hp hu) hn
    (rate_strict.monotoneOn (angle_mem (Nat.succ_pos n)) hm ht)
    (rate_strict.monotoneOn hm (angle_mem hn') hu)

theorem profile_cut (hn : 0 < n) (j : ℕ) :
    profile n (angle n) j = (1 - cos (j * angle n)) / 2 := by
  rw [profile,show ((j:ℝ)-n/2)*angle n = j*angle n - (n:ℝ)*angle n/2 by ring,
      angle_mul hn,sin_sub,sin_pi_div_two,cos_pi_div_two]
  ring

theorem cut_value (hn : 2 ≤ n) :
    score n (cut n) (profile n (angle n)) = n * cut n / 4 := by
  obtain _|m := n
  · omega
  have h : 0 < m+1 := Nat.succ_pos m
  unfold cut
  rw [profile_stationary.value (profile_path h (angle_pos h) le_rfl)]
  simp only [step,profile_cut h,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,
    cos_zero]
  have hm : ((m:ℝ)+1) * angle (m+1) = π := by
    simpa using angle_mul h
  rw [hm, cos_pi,show (m:ℝ)*angle (m+1) = π - angle (m+1) by linarith,cos_pi_sub]
  unfold rate
  ring_nf

theorem two_optimal (hn : 2 ≤ n) :
    ∃ x, Optimal n (cut n) x ∧
      massArea n x ≠ massArea n (profile n (angle n)) := by
  have hn' : 0 < n := by omega
  have ho := profile_optimal hn (angle_lt hn' (Nat.lt_succ_self n)).le le_rfl
  obtain ⟨x,hx,he,ha⟩ := area_not_unique ho.toPath hn
    (profile_strict hn' (angle_pos hn') le_rfl) (sine_mode hn) profile_stationary
  exact ⟨x,ho.of_same_score hx he,ha⟩

end HeineShephard.Arithmetic.Shear
