module

public import HeineShephard.Arithmetic.General.Reduction

/-!
# The positive states before substitution

These states exist on both sides of the language test. We use a generator
of vertical height one and aggregate all words of a given slope. Relative
to the manuscript's e = (2,r) and normalized starting row, this scales
the states by (1−ρ)/r. The signed deficit is an actual support function
exactly in the empty-language case.
-/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.BodySupport MixedVolume Matrix

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ} (e : Program s m)

def weight (w : Word s) (j : State m) : ℚ :=
  if reduced w then rho e ^ w.length * prob e w j else 0

theorem mass_linear (w : Word s) (j : State m) :
    mass e w j = ∑ i, basis e i j * weight e w i := by
  by_cases h : reduced w
  · simp only [mass, weight, ite_eq_left h, rawWeight, vecMul, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp [mass,weight,h]

variable [Proper e]

theorem weight_nonneg (w : Word s) (j : State m) : 0 ≤ weight e w j := by
  unfold weight
  split
  · exact mul_nonneg (pow_nonneg (rho_pos e).le _) ((prob_laws _ _).2 _)
  · exact le_rfl

theorem weight_pos {w : Word s} (hw : reduced w) (hne : w ≠ []) (j : State m) :
    0 < weight e w j := by
  rw [weight,ite_eq_left hw]
  exact mul_pos (pow_pos (rho_pos e) _) (prob_pos _ _ hne _)

theorem weight_le (w : Word s) (j : State m) : weight e w j ≤ rho e ^ w.length := by
  unfold weight
  split
  · exact mul_le_of_le_one_right (pow_nonneg (rho_pos e).le _) (prob_le _ _ _)
  · exact pow_nonneg (rho_pos e).le _

theorem weight_summable (j : State m) :
    Summable (fun w => ‖(weight e w j : ℝ) • dir w‖) := by
  have hρ := (Rat.cast_pos (K := ℝ)).mpr (rho_pos e)
  apply (summable_pow_length _ hρ.le (rho_contract e)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro w
  rw [norm_smul,dir_norm,mul_one,Real.norm_eq_abs,abs_of_nonneg
    (Rat.cast_nonneg.mpr (weight_nonneg e w j))]
  exact_mod_cast weight_le e w j

def unsigned (j : State m) : K2 :=
  IndexedSeries.segmentSeriesBody _ (weight_summable e j)

theorem weight_term (j : State m) (l : L2) :
    HasSum (fun w => (weight e w j : ℝ) * ((1 / 2 : ℝ) * |l (dir w)|))
      (support (unsigned e j) l) := by
  have h (w : Word s) := (Rat.cast_nonneg (K := ℝ)).mpr (weight_nonneg e w j)
  rw [unsigned,SeriesSupport.support_weighted _ _ _ h]
  exact (SeriesSupport.weighted_support_summable _ _ _ h (weight_summable e j)).hasSum

theorem width_term (j : State m) (l : L2) :
    HasSum (fun w => (weight e w j : ℝ) * |l (dir w)|) (breadth (unsigned e j) l) := by
  apply ((weight_term e j l).add (weight_term e j (-l))).congr_fun
  intro w
  simp
  ring

theorem unsigned_cone (j : State m) : Cone s (unsigned e j) := by
  have hu := (width_term e j (normal (0 : Letter s))).add (width_term e j (normal (last s)))
  have hv := (width_term e j yAxis).mul_left (r s - 1)
  apply hu.unique
  apply hv.congr_fun
  intro w
  simp only [normal_apply,dir,digit_first,digit_last,yAxis_apply,mul_one]
  have hl := (div_le_iff₀ (r_pos s)).mp (slope_bounds w).1
  have hh := mul_le_mul_of_nonneg_left (slope_bounds w).2 (r_pos s).le
  rw [abs_of_nonneg (by linarith : 0 ≤ r s*slope w - 1),
    abs_of_nonpos (by linarith : r s*slope w - r s ≤ 0), abs_one]
  ring

theorem unsigned_bar (j : State m) (w : Word s) :
    (bar ((weight e w j : ℝ) • dir w) : Set P2) ⊆ unsigned e j := by
  have h (u : Word s) := (Rat.cast_nonneg (K := ℝ)).mpr (weight_nonneg e u j)
  intro x hx
  apply (mem_iff_le_support _).mpr
  intro l
  apply (le_support _ l hx).trans
  rw [support_bar, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (h _)]
  have ht := weight_term e j l
  rw [← ht.tsum_eq]
  convert ht.summable.le_tsum w (fun u _ => mul_nonneg (h _) (by positivity)) using 1
  ring

theorem unsigned_area (j : State m) : 0 < area (unsigned e j) := by
  have hm : 0 < (weight e [third s] j : ℝ) := Rat.cast_pos.mpr
    (weight_pos e (reduced_single _ |>.mpr third_ne) (by simp) _)
  have hn : 0 < (weight e [0] j : ℝ) := Rat.cast_pos.mpr
    (weight_pos e (by simp) (by simp) _)
  have h := (polar_mono_left (unsigned_bar e j [third s]) _).trans
    (polar_mono_right (unsigned_bar e j [0]) (unsigned e j))
  rw [polar_bars, polar_self] at h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dir, mul_one] at h
  have hl : slope [0] < slope [third s] :=
    slope_lt (show (0 : Letter s) < third s from by change 0 < (2:ℕ); norm_num) [] []
  have hp := mul_pos (mul_pos hm hn) (sub_pos.mpr hl)
  linarith [(le_abs_self _).trans h]

theorem unsigned_height (j : State m) : 0 < ht (unsigned e j) := by
  have hm : 0 < (weight e [0] j : ℝ) := Rat.cast_pos.mpr
    (weight_pos e (by simp) (by simp) _)
  have hu := width_term e j yAxis
  rw [ht,← hu.tsum_eq]
  apply lt_of_lt_of_le _ (hu.summable.le_tsum [0] ?_)
  · simpa [dir] using hm
  · intro u _
    exact mul_nonneg (Rat.cast_nonneg.mpr (weight_nonneg e _ _)) (abs_nonneg _)

theorem support_linear (j : State m) (l : L2) :
    ∑ i, (basis e i j : ℝ) * support (unsigned e i) l = series e j l / 2 := by
  apply (hasSum_sum (s := Finset.univ) (fun i _ =>
    (weight_term e i l).mul_left (basis e i j : ℝ))).unique
  apply ((term_sum e j l).hasSum.div_const 2).congr_fun
  intro w
  simp only [term,mass_linear,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem deficit_support (l : L2) :
    ∑ i, (deficit e i : ℝ) * support (unsigned e i) l = series e (pivot e) l / 2 := by
  simpa [basis] using support_linear e (pivot e) l

theorem deficit_convex_iff :
    (∃ D : K2, ∀ l : L2, support D l =
      ∑ i, (deficit e i : ℝ) * support (unsigned e i) l) ↔ Empty e := by
  constructor
  · rintro ⟨D,h⟩
    have hb (l : L2) : breadth D l = series e (pivot e) l := by
      rw [breadth,h,h,deficit_support,deficit_support,series_even]
      ring
    exact empty_of_mass (mass_of_breadth hb)
  intro h
  exact ⟨states e (pivot e),fun l => (states_support h _ _).trans (deficit_support e l).symm⟩

end HeineShephard.Arithmetic.General
