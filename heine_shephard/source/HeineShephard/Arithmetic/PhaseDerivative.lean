module

public import HeineShephard.Arithmetic.Phases
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Differentiating the explicit formula for the minimum on one
phase. Both derivative limits at a transition follow from the same
calculation. -/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology

namespace HeineShephard.Arithmetic.Shear

variable {n : ℕ} {l θ : ℝ}

theorem argument_derivative (h₁ : 0 < l) (h₂ : l < 2) :
    HasDerivAt argument (1 / sin (argument l)) l := by
  have hd := (hasDerivAt_arccos (show 1-l ≠ -1 by linarith)
    (by linarith : 1-l ≠ 1)).comp l ((hasDerivAt_id' l).const_sub 1)
  change HasDerivAt argument (_ * _) l at hd
  rw [argument,sin_arccos]
  simpa only [neg_mul_neg,mul_one] using hd

theorem cot_derivative (h : sin θ ≠ 0) :
    HasDerivAt cot (-1 / sin θ ^ 2) θ := by
  have hd := (hasDerivAt_cos θ).div (hasDerivAt_sin θ) h
  rw [show cot = (fun x => cos x / sin x) from funext cot_eq_cos_div_sin]
  convert hd using 1
  congr 1
  linarith [sin_sq_add_cos_sq θ]

def phaseSlope (n : ℕ) (θ : ℝ) :=
  ((n:ℝ) + cos θ / sin θ * (cos (n*θ/2) / sin (n*θ/2)) -
    n / (2 * sin (n*θ/2)^2)) / 4

theorem phase_derivative (h₁ : 0 < l) (h₂ : l < 2)
    (hn : sin (n*argument l/2) ≠ 0) :
    HasDerivAt (phase n) (phaseSlope n (argument l)) l := by
  have hp := argument_derivative h₁ h₂
  have hs : sin (argument l) ≠ 0 := by
    have hx : 0 < argument l := arccos_pos.mpr (by linarith)
    have hy : argument l < π := arccos_lt_pi.mpr (by linarith)
    exact (sin_pos_of_pos_of_lt_pi hx hy).ne'
  have hc := (cot_derivative hn).comp l ((hp.const_mul (n:ℝ)).div_const 2)
  have ht := (((hasDerivAt_id' l).const_mul (n:ℝ)).add (hp.sin.mul hc)).div_const 4
  change HasDerivAt (phase n) _ l at ht
  convert ht using 1
  simp only [phaseSlope,Function.comp_apply,cot_eq_cos_div_sin]
  field_simp
  ring

theorem phase_derivative_closed (hn : 2 ≤ n) (h₁ : cut (n+1) ≤ l) (h₂ : l ≤ cut n) :
    HasDerivAt (phase n) (phaseSlope n (argument l)) l := by
  have hl := (cut_pos (Nat.succ_pos n)).trans_le h₁
  have hu := h₂.trans (cut_le (by norm_num) hn)
  rw [cut_two] at hu
  obtain ⟨ha,hb,-⟩ := phase_arguments hn h₁ h₂
  have ht := (angle_pos (Nat.succ_pos n)).trans_le ha
  exact phase_derivative hl (by linarith)
    (right_ne_zero_of_mul (profile_denom (by omega) ht hb).ne')

theorem phase_derivative_left (hn : 2 ≤ n) :
    HasDerivAt (phase n) ((n:ℝ)/8) (cut n) := by
  have hn' : 0 < n := by omega
  have hu := phase_derivative_closed hn (cut_le hn' (Nat.le_succ n)) le_rfl
  rw [argument_cut hn',phaseSlope,angle_mul hn',sin_pi_div_two,cos_pi_div_two] at hu
  convert hu using 1
  ring

theorem phase_derivative_right (hn : 2 ≤ n) :
    HasDerivAt (phase n)
      (((n:ℝ)+1)*(1-cut (n+1)) / (4*(2-cut (n+1)))) (cut (n+1)) := by
  have hp : 0 < n+1 := Nat.succ_pos n
  let t := angle (n+1)
  have hd := phase_derivative_closed hn le_rfl (cut_le (by omega) (Nat.le_succ n))
  rw [argument_cut hp] at hd
  have he : (n:ℝ)*t/2 = π/2-t/2 := by
    have h := angle_mul hp
    rw [Nat.cast_add,Nat.cast_one] at h
    unfold t
    linarith
  have ht : 0 < t := angle_pos hp
  have hu : t < π := by
    have h := angle_lt (by norm_num : 0 < 1) (show 1 < n+1 by omega)
    simpa [t,angle] using h
  have h₁ := (sin_pos_of_pos_of_lt_pi (show 0 < t/2 by positivity) (by linarith)).ne'
  have h₂ := (cos_pos_of_mem_Ioo (show t/2 ∈ Ioo (-(π/2)) (π/2)
    from ⟨by linarith,by linarith⟩)).ne'
  have hc : cos t = 2 * cos (t/2)^2 - 1 := by simpa only [show 2*(t/2) = t by ring] using cos_two_mul (t/2)
  have hs : sin t = 2 * sin (t/2) * cos (t/2) := by simpa only [show 2*(t/2) = t by ring] using sin_two_mul (t/2)
  convert hd using 1
  unfold cut rate phaseSlope
  change ((n:ℝ)+1)*(1-(1-cos t))/(4*(2-(1-cos t))) =
    ((n:ℝ) + cos t / sin t * (cos (n*t/2)/sin (n*t/2)) - n/(2*sin (n*t/2)^2))/4
  rw [he,cos_pi_div_two_sub,sin_pi_div_two_sub,hc,hs,
    show 2-(1-(2*cos (t/2)^2-1)) = 2*cos (t/2)^2 by ring]
  field_simp
  ring

end HeineShephard.Arithmetic.Shear
