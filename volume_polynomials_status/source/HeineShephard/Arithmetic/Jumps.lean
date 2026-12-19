module

public import HeineShephard.Arithmetic.Uniqueness
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Recovering each signed generator

The symmetric second difference of the directional width is nonnegative.
Its quotient by twice the step tends to exactly the coefficient of a
given reduced word. Absolute summability dominates the differences even
if the other directions accumulate at the chosen slope.
-/

@[expose] public section
noncomputable section

open MatrixMortality.Undecidability Filter
open scoped BigOperators Topology

namespace HeineShephard.Arithmetic.Six

def transverse (t : ℝ) : Dual :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - t • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem transverse_apply (t : ℝ) (x : Plane) :
    transverse t x = x.1 - t * x.2 := rfl

theorem transverse_dir (t : ℝ) (w : Word) :
    transverse t (dir w) = slope w - t := by simp [dir]

theorem transverse_convex (K : Body2) (t h : ℝ) :
    0 ≤ breadth K (transverse (t + h)) + breadth K (transverse (t - h)) -
      2 * breadth K (transverse t) := by
  obtain ⟨x,hx,y,hy,eq⟩ := exists_breadth K (transverse t)
  have h₁ := sub_le_breadth K (transverse (t+h)) hx hy
  have h₂ := sub_le_breadth K (transverse (t-h)) hx hy
  simp only [transverse_apply] at eq h₁ h₂
  linarith

def jump (d h : ℝ) : ℝ := (|d-h| + |d+h| - 2*|d|) / (2*h)

theorem jump_bound (d : ℝ) {h : ℝ} (hh : 0 < h) : |jump d h| ≤ 1 := by
  have hl := abs_add_le (d-h) (d+h)
  rw [show (d-h) + (d+h) = 2*d by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hl
  have hr := abs_add_le d (-h)
  rw [← sub_eq_add_neg, abs_neg, abs_of_pos hh] at hr
  have hs := abs_add_le d h
  rw [abs_of_pos hh] at hs
  rw [jump, abs_div, abs_of_pos (by positivity : 0 < 2*h), div_le_iff₀ (by positivity)]
  rw [abs_of_nonneg (by linarith : 0 ≤ |d-h| + |d+h| - 2*|d|)]
  linarith

theorem jump_center {h : ℝ} (hh : 0 < h) : jump 0 h = 1 := by
  rw [jump, zero_sub, zero_add, abs_neg, abs_of_pos hh, abs_zero, div_eq_iff (by positivity)]
  ring

theorem jump_off {d h : ℝ} (hh : 0 < h) (hd : h < |d|) : jump d h = 0 := by
  unfold jump
  rcases _root_.le_total 0 d with h'|h'
  · rw [abs_of_nonneg h'] at hd
    rw [abs_of_nonneg h', abs_of_pos (by linarith : 0 < d-h),
      abs_of_pos (by linarith : 0 < d+h)]
    ring
  · rw [abs_of_nonpos h'] at hd
    rw [abs_of_nonpos h', abs_of_neg (by linarith : d-h < 0),
      abs_of_neg (by linarith : d+h < 0)]
    ring

def atom (e : Program) (j : State) (u : Word) (h : ℝ) (w : Word) : ℝ :=
  (mass e w j : ℝ) * jump (slope w - slope u) h

theorem atom_limit (e : Program) (j : State) {u : Word} (hu : reduced u) (w : Word) :
    Tendsto (fun h => atom e j u h w) (𝓝[>] 0)
      (𝓝 (if w = u then (mass e u j : ℝ) else 0)) := by
  apply EventuallyEq.tendsto
  by_cases hw : w = u
  · subst w
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp [atom, jump_center (show 0<h from hh)]
  rw [ite_eq_right hw]
  by_cases hr : reduced w
  · have hd : slope w - slope u ≠ 0 := sub_ne_zero.mpr fun h =>
      hw (reduced_injective hr hu h)
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hd)] with h hh
    simp [atom, jump_off hh.1 hh.2]
  · exact Eventually.of_forall fun h => by simp [atom, mass, hr]

theorem atoms_limit (e : Program) (j : State) {u : Word} (hu : reduced u) :
    Tendsto (fun h => ∑' w, atom e j u h w) (𝓝[>] 0) (𝓝 (mass e u j : ℝ)) := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w, ‖atom e j u t w‖ ≤ |(mass e w j : ℝ)| := by
    filter_upwards [self_mem_nhdsWithin] with t ht w
    rw [Real.norm_eq_abs, atom, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (jump_bound _ ht)
  simpa only [tsum_ite_eq] using
    tendsto_tsum_of_dominated_convergence (summable_mass e j) (atom_limit e j hu) h

theorem atoms_eq (e : Program) (j : State) (u : Word) (h : ℝ) :
    (∑' w, atom e j u h w) =
      (series e j (transverse (slope u + h)) + series e j (transverse (slope u - h)) -
       2 * series e j (transverse (slope u))) / (2*h) := by
  have hs (t : ℝ) := (term_sum e j (transverse t)).hasSum
  have H := (((hs (slope u + h)).add (hs (slope u - h))).sub
    ((hs (slope u)).mul_left 2)).div_const (2*h)
  refine (tsum_congr ?_).trans H.tsum_eq
  intro w
  simp only [atom, term, transverse_dir, jump]
  rw [show slope w - (slope u + h) = slope w - slope u - h by ring,
    show slope w - (slope u - h) = slope w - slope u + h by ring]
  ring

theorem mass_of_breadth {e : Program} {j : State} {K : Body2}
    (h : ∀ l, breadth K l = series e j l) (u : Word) : 0 ≤ mass e u j := by
  by_cases hu : reduced u
  · apply Rat.cast_nonneg (K := ℝ) |>.mp
    apply ge_of_tendsto (atoms_limit e j hu)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [atoms_eq, ← h, ← h, ← h]
    exact div_nonneg (transverse_convex K _ _) (mul_nonneg (by norm_num) (le_of_lt ht))
  · simp [mass, hu]

theorem nonhalting_of_recurrence {e : Program} {Z : State → Body2}
    (h : Recurrence e (fun j => breadth (Z j))) : ¬ CodeHalts e :=
  nonhalting_of_mass (mass_of_breadth (recurrence_unique h pivot))

theorem recurrence_iff_nonhalting (e : Program) :
    (∃ Z : State → Body2, Recurrence e (fun j => breadth (Z j))) ↔ ¬ CodeHalts e :=
  ⟨fun ⟨_,h⟩ => nonhalting_of_recurrence h, fun he => ⟨states e, states_recurrence he⟩⟩

end HeineShephard.Arithmetic.Six
