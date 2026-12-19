module

public import HeineShephard.Arithmetic.WordDirections

/-!
# The signed support-function recurrence

Twice the centered support function, or equivalently the directional
width, has the same recurrence as the generating bodies. Working with
widths makes the statement independent of the individual translations
introduced in the reverse geometric argument.
-/

@[expose] public section
noncomputable section

open MatrixMortality.Undecidability
open VolumePolynomials VolumePolynomials.BodySupport
open MixedVolume
open scoped BigOperators

namespace HeineShephard.Arithmetic.Six

def term (e : Program) (j : State) (l : Dual) (w : Word) : ℝ :=
  (mass e w j : ℝ) * |l (dir w)|

theorem term_bound (e : Program) (j : State) (l : Dual) (w : Word) :
    ‖term e j l w‖ ≤ |(mass e w j : ℝ)| * ‖l‖ := by
  rw [Real.norm_eq_abs, term, abs_mul, abs_abs]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs, dir_norm] using l.le_opNorm (dir w)) (abs_nonneg _)

theorem term_sum (e : Program) (j : State) (l : Dual) : Summable (term e j l) :=
  ((summable_mass e j).mul_right ‖l‖).of_norm_bounded (term_bound e j l)

def series (e : Program) (j : State) (l : Dual) : ℝ := ∑' w, term e j l w

theorem series_bound (e : Program) (j : State) (l : Dual) :
    |series e j l| ≤ (∑' w, |(mass e w j : ℝ)|) * ‖l‖ := by
  rw [← Real.norm_eq_abs, series, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (term_sum _ _ _).norm).trans
    ((term_sum e j l).norm.tsum_le_tsum (term_bound e j l) ((summable_mass e j).mul_right _))

def Recurrence (e : Program) (f : State → Dual → ℝ) : Prop :=
  ∀ j l, f j l = (source e j : ℝ) * |l (dir [])| +
    ∑ a, ∑ i, (coeff e a j i : ℝ) * f i (l.comp (branch a))

theorem term_cons (e : Program) (j : State) (l : Dual) (a : Letter) (w : Word) :
    term e j l (a :: w) =
      (∑ i, (coeff e a j i : ℝ) * term e i (l.comp (branch a)) w) -
        if a = 1 ∧ w = [] then ((start j : ℝ) - source e j) * |l (dir [])| else 0 := by
  have h : (mass e (a :: w) j : ℝ) =
      5 * ∑ i, (coeff e a j i : ℝ) * mass e w i -
        if a = 1 ∧ w = [] then ((start j : ℝ) - source e j) else 0 := by
    rw [mass_cons]
    split <;> push_cast <;> rfl
  have hs : (∑ i, (coeff e a j i : ℝ) * term e i (l.comp (branch a)) w) =
      (5 * ∑ i, (coeff e a j i : ℝ) * mass e w i) * |l (dir (a :: w))| := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [term, ContinuousLinearMap.comp_apply, branch_dir, map_smul, smul_eq_mul,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ)<5)]
    ring
  rw [term, h, sub_mul, hs]
  split
  · rename_i he
    rw [he.1, he.2, show dir [1] = dir [] by simp [dir]]
  · rw [zero_mul]

theorem tail_sum (e : Program) (j : State) (l : Dual) (a : Letter) :
    (∑' w : Word, term e j l (a :: w)) =
      (∑ i, (coeff e a j i : ℝ) * series e i (l.comp (branch a))) -
        if a = 1 then ((start j : ℝ) - source e j) * |l (dir [])| else 0 := by
  let C := ((start j : ℝ) - source e j) * |l (dir [])|
  have hs (i : State) :=
    (term_sum e i (l.comp (branch a))).hasSum.mul_left (coeff e a j i : ℝ)
  have hz : HasSum (fun w : Word => if a = 1 ∧ w = [] then C else 0)
      (if a = 1 then C else 0) := by
    by_cases ha : a = 1
    · simpa [ha] using (hasSum_ite_eq ([] : Word) C)
    · simp [ha]
  simp_rw [term_cons]
  exact ((hasSum_sum (s := Finset.univ) (fun i _ => hs i)).sub hz).tsum_eq

theorem series_recurrence (e : Program) : Recurrence e (series e) := by
  intro j l
  rw [series, tsum_words _ (term_sum e j l)]
  simp_rw [tail_sum]
  simp only [ Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, term, mass_nil]
  ring

/-- Actual compact convex state bodies when every word has nonnegative deficit. -/
def states (e : Program) (j : State) : Body2 :=
  IndexedSeries.segmentSeriesBody (fun w => (mass e w j : ℝ) • dir w)
    (by simpa only [norm_smul, dir_norm, Real.norm_eq_abs, mul_one] using summable_mass e j)

theorem states_support {e : Program} (he : ¬ CodeHalts e) (j : State) (l : Dual) :
    support (states e j) l = series e j l / 2 := by
  have h : ∀ w, 0 ≤ (mass e w j : ℝ) := fun w => Rat.cast_nonneg.mpr (mass_nonneg he w j)
  rw [states, SeriesSupport.support_weighted l dir _ h, series, show (∑' w, term e j l w) / 2 = (∑' w, term e j l w) * 2⁻¹ from div_eq_mul_inv _ _, ← tsum_mul_right]
  apply tsum_congr
  intro w
  unfold term
  ring

theorem support_recurrence {e : Program} (he : ¬ CodeHalts e) (j : State) (l : Dual) :
    support (states e j) l = (source e j : ℝ) * (|l (dir [])| / 2) +
      ∑ a, ∑ i, (coeff e a j i : ℝ) * support (states e i) (l.comp (branch a)) := by
  simp_rw [states_support he]
  rw [series_recurrence e j l, add_div, Finset.sum_div]
  simp only [Finset.sum_div, mul_div_assoc]

end HeineShephard.Arithmetic.Six
