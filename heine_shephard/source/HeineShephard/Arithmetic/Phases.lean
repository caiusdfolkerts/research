module

public import HeineShephard.Arithmetic.Attainment

/-! # Formula (6.1)

The phase formula is proved for the geometric infimum over all
height-one bodies, including the two adjoining transition values. -/

@[expose] public section
noncomputable section
open Real Set

namespace HeineShephard.Arithmetic.Shear

def argument (l : ℝ) := arccos (1-l)

def phase (n : ℕ) (l : ℝ) :=
  ((n:ℝ) * l + sin (argument l) * cot (n * argument l / 2)) / 4

variable {n : ℕ} {l θ : ℝ} {u : Vertices}

theorem cut_two : cut 2 = 1 := by norm_num [cut,rate,angle]

theorem argument_cut (hn : 0 < n) : argument (cut n) = angle n := by
  rw [argument,cut,rate,sub_sub_cancel,arccos_cos (angle_mem hn).1 (angle_mem hn).2]

theorem argument_mem (l : ℝ) : argument l ∈ Icc 0 π :=
  ⟨arccos_nonneg _,arccos_le_pi _⟩

theorem rate_argument (h₁ : 0 ≤ l) (h₂ : l ≤ 2) : rate (argument l) = l := by
  rw [argument,rate,cos_arccos (by linarith) (by linarith)]
  ring

theorem phase_arguments (hn : 2 ≤ n) (h₁ : cut (n+1) ≤ l) (h₂ : l ≤ cut n) :
    angle (n+1) ≤ argument l ∧ argument l ≤ angle n ∧ rate (argument l) = l := by
  have hl := (cut_pos (Nat.succ_pos n)).le.trans h₁
  have hu := h₂.trans (cut_le (by norm_num) hn)
  rw [cut_two] at hu
  have he := rate_argument hl (by linarith)
  refine ⟨?_,?_,he⟩
  · apply (rate_strict.le_iff_le (angle_mem (Nat.succ_pos n)) (argument_mem l)).mp
    rw [he];exact h₁
  · apply (rate_strict.le_iff_le (argument_mem l) (angle_mem (by omega : 0 < n))).mp
    rw [he];exact h₂

theorem phase_optimal (hn : 2 ≤ n) (h₁ : cut (n+1) ≤ l) (h₂ : l ≤ cut n) :
    Optimal n l (profile n (argument l)) := by
  obtain ⟨ha,hb,he⟩ := phase_arguments hn h₁ h₂
  simpa only [he] using profile_optimal hn ha hb

theorem profile_weights (n : ℕ) (θ : ℝ) (j : ℕ) :
    step (profile n θ) j =
      sin (θ / 2) / sin (n*θ/2) * cos (((j:ℝ)+1-((n:ℝ)+1)/2)*θ) := by
  simp only [step,profile,Nat.cast_add,Nat.cast_one,add_sub_add_left_eq_sub,← sub_div,
    sin_sub_sin]
  rw [show (((j:ℝ)+1-n/2)*θ-(j-n/2)*θ)/2 = θ/2 by ring,
    show (((j:ℝ)+1-n/2)*θ+(j-n/2)*θ)/2 = (j+1-((n:ℝ)+1)/2)*θ by ring]
  ring

theorem profile_score (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    score n (rate θ) (profile n θ) =
      ((n:ℝ) * rate θ + sin θ * cot (n*θ/2))/4 := by
  obtain _|m := n
  · omega
  have hp := profile_path hn ht hu
  have hs : sin (((m:ℝ)+1)*θ/2) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (right_ne_zero_of_mul (profile_denom hn ht hu).ne')
  rw [profile_stationary.value hp,step,step,hp.start,hp.finish]
  simp only [profile,Nat.cast_add,Nat.cast_one,zero_add,rate,cot_eq_cos_div_sin]
  rw [show (1-((m:ℝ)+1)/2)*θ = θ-(m+1)*θ/2 by ring,
    show ((m:ℝ)-(m+1)/2)*θ = -(θ-(m+1)*θ/2) by ring,sin_neg,sin_sub]
  field_simp
  ring

/-- Equation (6.1), including equality at both ends of the phase. -/
theorem g_phase (hn : 2 ≤ n) (h₁ : cut (n+1) ≤ l) (h₂ : l ≤ cut n) :
    g l = phase n l := by
  have hl := (cut_pos (Nat.succ_pos n)).trans_le h₁
  obtain ⟨ha,hb,he⟩ := phase_arguments hn h₁ h₂
  have ht := (angle_pos (Nat.succ_pos n)).trans_le ha
  have hs := profile_score (by omega : 0 < n) ht hb
  rw [he] at hs
  exact ((phase_optimal hn h₁ h₂).value hl).trans hs

theorem g_cut (hn : 2 ≤ n) : g (cut n) = n * cut n / 4 := by
  have hp : 0 < n := by omega
  exact ((profile_optimal hn (angle_lt hp (Nat.lt_succ_self n)).le le_rfl).value
    (cut_pos hp)).trans (cut_value hn)

theorem Path.one_score (hu : Path 1 u) (l : ℝ) : score 1 l u = 1/2 := by
  norm_num [score,kinetic,massArea,step,hu.start,hu.finish]

theorem singleton_optimal (hu : Path 1 u) (hl : 1 ≤ l) : Optimal 1 l u := by
  refine ⟨hu,?_⟩
  intro m v hv
  induction m generalizing v with
  | zero => exact (lt_irrefl _ hv.pos).elim
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      rw [hu.one_score,hv.one_score]
    have hn : 2 ≤ m+1 := by omega
    have hc := cut_le (by norm_num) hn
    rw [cut_two] at hc
    obtain ⟨w,hw,he⟩ := shorten_by_mode hv hn (sine_mode hn) (hc.trans hl) (by linarith)
    exact (ih w hw).trans he

theorem g_large (hl : 1 ≤ l) : g l = 1/2 := by
  have hu := profile_path (show 0 < 1 by decide) (angle_pos (by decide : 0 < 1)) le_rfl
  exact ((singleton_optimal hu hl).value (by linarith)).trans (hu.one_score _)

end HeineShephard.Arithmetic.Shear
