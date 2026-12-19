module

public import HeineShephard.Arithmetic.Ordered

/-! The positive state bodies, the seed and the finite directional
data attached to each state. -/

@[expose] public section
noncomputable section

open VolumePolynomials VolumePolynomials.BodySupport
open MatrixMortality.Undecidability

namespace HeineShephard.Arithmetic.Six

def seed : K2 := bar (dir [])

theorem seed_breadth (l : L2) : breadth seed l = |l (dir [])| := breadth_bar _ _

theorem seed_height : ht seed = 1 := by simp [ht, seed_breadth, dir]

theorem seed_width (a : Letter) : W seed a = |2-digit a| := by
  simp [W, seed_breadth, dir]
  norm_num

theorem seed_polar (K : K2) : polar seed K = W K 1 / 4 := by
  have h : detDir (dir []) = (-(1/4):ℝ) • normal 1 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [dir]
    ring
  rw [seed, bar_polar, h, breadth_scale, W, abs_of_neg (by norm_num : (-(1/4):ℝ)<0)]
  ring

theorem seed_zero : polar seed seed = 0 := by simp [polar_self, seed]

theorem moment_image {K : K2} (hK : Cone K) (a : Letter) :
    M (image a K) = M K + digit a * ht K := by
  rcases eq_or_ne a 0 with e|e
  · subst a
    rw [M, W_image_eq, ht_image, digit_first, M]
    ring
  · have ha : (0 : Letter) < a := Fin.pos_of_ne_zero e
    rw [M, W_image_lt ha hK, ht_image, digit_first]
    ring

theorem states_cone {e : Program} (he : ¬ CodeHalts e) (j : State) :
    Cone (states e j) := by
  unfold Cone W ht
  simp only [states_breadth he, series]
  rw [← (term_sum _ _ _).tsum_add (term_sum _ _ _), ← tsum_mul_left]
  apply tsum_congr
  intro w
  simp only [term, normal_apply, dir, digit_first, digit_last, yAxis_apply, mul_one]
  rw [abs_of_nonneg (by linarith [(slope_bounds w).1] : 0 ≤ 4*slope w - 1),
    abs_of_nonpos (by linarith [(slope_bounds w).2] : 4*slope w - 4 ≤ 0), abs_one]
  ring

theorem states_bar {e : Program} (he : ¬ CodeHalts e) (j : State) (w : Word) :
    (bar ((mass e w j : ℝ) • dir w) : Set P2) ⊆ states e j := by
  have h (u : Word) : 0 ≤ (mass e u j : ℝ) := Rat.cast_nonneg.mpr (mass_nonneg he u j)
  intro x hx
  apply (mem_iff_le_support _).mpr
  intro l
  apply (le_support _ l hx).trans
  rw [support_bar, states_support he, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (h _)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (term_sum e j l).le_tsum w (fun u _ => mul_nonneg (h _) (abs_nonneg _))

theorem retained_area {e : Program} (he : ¬ CodeHalts e)
    {j : State} (hj : j ≠ pivot) : 0 < area (states e j) := by
  have hm : 0 < (mass e [] j : ℝ) := Rat.cast_pos.mpr (mass_retained e hj _ reduced_nil)
  have hn : 0 < (mass e [0] j : ℝ) := Rat.cast_pos.mpr
    (mass_retained e hj _ (by simp))
  have h := (polar_mono_left (states_bar he j []) _).trans
    (polar_mono_right (states_bar he j [0]) (states e j))
  rw [polar_bars, polar_self] at h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dir, slope_cons, slope_empty,
    digit_first] at h
  have hpos := (le_abs_self _).trans h
  nlinarith [mul_pos hm hn]

theorem retained_ht {e : Program} (he : ¬ CodeHalts e)
    {j : State} (hj : j ≠ pivot) : 0 < ht (states e j) := by
  have hm : 0 < (mass e [] j : ℝ) := Rat.cast_pos.mpr (mass_retained e hj _ reduced_nil)
  rw [ht, states_breadth he]
  apply lt_of_lt_of_le _ ((term_sum e j yAxis).le_tsum [] ?_)
  · simp only [term, yAxis_apply, dir, abs_one, mul_one]
    exact hm
  · intro u _
    exact mul_nonneg (Rat.cast_nonneg.mpr (mass_nonneg he _ _)) (abs_nonneg _)

end HeineShephard.Arithmetic.Six
