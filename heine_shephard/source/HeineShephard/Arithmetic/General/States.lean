module

public import HeineShephard.Arithmetic.General.Ordered

/-! # Positive area without a strict positivity assumption on the initial row -/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.BodySupport

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

def seed (s : ℕ) : K2 := bar (dir ([] : Word s))

theorem seed_breadth (l : L2) :
    breadth (seed s) l = |l (dir ([] : Word s))| := breadth_bar _ _

theorem seed_height : ht (seed s) = 1 := by simp [ht, seed_breadth, dir]

theorem seed_normal : r s * slope ([] : Word s) = 2 := by
  rw [slope_empty,mul_div_cancel₀ _ (r_pos s).ne']

theorem seed_width (a : Letter s) : W (seed s) a = |2-digit a| := by
  simp only [W,seed_breadth,dir,normal_apply,seed_normal,mul_one]

theorem seed_polar (K : K2) : polar (seed s) K = W K (1 : Letter s) / r s := by
  have h : detDir (dir ([] : Word s)) = (-(1/r s)) • normal (1 : Letter s) := by
    apply ContinuousLinearMap.ext
    intro x
    have hr := r_pos s
    simp [dir]
    field_simp
    ring
  rw [seed, bar_polar, h, breadth_scale, W, abs_neg, abs_of_pos (one_div_pos.mpr (r_pos s))]
  ring

theorem seed_zero : polar (seed s) (seed s) = 0 := by simp [polar_self, seed]

theorem moment_image {K : K2} (hK : Cone s K) (a : Letter s) :
    M s (image a K) = M s K + digit a * ht K := by
  have hr := r_pos s
  rcases eq_or_ne a 0 with e|e
  · subst a
    rw [M, W_image_eq, ht_image, digit_first, M, q]
    field_simp
    ring
  · have ha : (0 : Letter s) < a := Fin.pos_of_ne_zero e
    rw [M, W_image_lt ha hK, ht_image, digit_first]
    field_simp
    ring

theorem states_cone {e : Program s m} [Proper e] (he : Empty e) (j : State m) :
    Cone s (states e j) := by
  unfold Cone W ht
  simp only [states_breadth he, series]
  rw [← (term_sum _ _ _).tsum_add (term_sum _ _ _), ← tsum_mul_left]
  apply tsum_congr
  intro w
  simp only [term, normal_apply, dir, digit_first, digit_last, yAxis_apply, mul_one]
  have hl := (div_le_iff₀ (r_pos s)).mp (slope_bounds w).1
  have hu := mul_le_mul_of_nonneg_left (slope_bounds w).2 (r_pos s).le
  rw [abs_of_nonneg (by linarith : 0 ≤ r s*slope w - 1),
    abs_of_nonpos (by linarith : r s*slope w - r s ≤ 0), abs_one]
  ring

theorem states_bar {e : Program s m} [Proper e] (he : Empty e) (j : State m) (w : Word s) :
    (bar ((mass e w j : ℝ) • dir w) : Set P2) ⊆ states e j := by
  have h (u : Word s) : 0 ≤ (mass e u j : ℝ) := Rat.cast_nonneg.mpr (mass_nonneg he u j)
  intro x hx
  apply (mem_iff_le_support _).mpr
  intro l
  apply (le_support _ l hx).trans
  rw [support_bar, states_support he, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (h _)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (term_sum e j l).le_tsum w (fun u _ => mul_nonneg (h _) (abs_nonneg _))

def third (s : ℕ) : Letter s := ⟨2,by omega⟩

theorem third_ne : third s ≠ 1 := by
  intro he
  have h := congrArg Fin.val he
  simp [third] at h

/-- Zero coordinates of the initial probability vector cause no problem.
Every nonempty word gives strictly positive probability in every state.
Use the first and third letters for two distinct directions. -/
theorem retained_area {e : Program s m} [Proper e] (he : Empty e)
    {j : State m} (hj : j ≠ pivot e) : 0 < area (states e j) := by
  have hm : 0 < (mass e [third s] j : ℝ) := Rat.cast_pos.mpr
    (mass_retained e hj _ (reduced_single _ |>.mpr third_ne) (by simp))
  have hn : 0 < (mass e [0] j : ℝ) := Rat.cast_pos.mpr
    (mass_retained e hj _ (by simp) (by simp))
  have h := (polar_mono_left (states_bar he j [third s]) _).trans
    (polar_mono_right (states_bar he j [0]) (states e j))
  rw [polar_bars, polar_self] at h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dir, mul_one] at h
  have hl : slope [0] < slope [third s] :=
    slope_lt (show (0 : Letter s) < third s from by change 0 < (2:ℕ); norm_num) [] []
  have hp := mul_pos (mul_pos hm hn) (sub_pos.mpr hl)
  linarith [(le_abs_self _).trans h]

theorem retained_ht {e : Program s m} [Proper e] (he : Empty e)
    {j : State m} (hj : j ≠ pivot e) : 0 < ht (states e j) := by
  have hm : 0 < (mass e [0] j : ℝ) := Rat.cast_pos.mpr (mass_retained e hj _ (by simp) (by simp))
  rw [ht, states_breadth he]
  apply lt_of_lt_of_le _ ((term_sum e j yAxis).le_tsum [0] ?_)
  · simp only [term, yAxis_apply, dir, abs_one, mul_one]
    exact hm
  · intro u _
    exact mul_nonneg (Rat.cast_nonneg.mpr (mass_nonneg he _ _)) (abs_nonneg _)

end HeineShephard.Arithmetic.General
