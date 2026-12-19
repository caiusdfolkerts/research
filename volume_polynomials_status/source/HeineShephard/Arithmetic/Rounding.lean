module

public import HeineShephard.Arithmetic.Law
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Rounding all the slopes with a common uniform shift preserves
both energies in expectation. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory intervalIntegral

namespace HeineShephard.Arithmetic.Shear

structure Mean (f : ℝ → ℝ) (x : ℝ) : Prop where
  integrable : IntervalIntegrable f volume 0 1
  value : (∫ r in (0:ℝ)..1, f r) = x

namespace Mean
variable {f g : ℝ → ℝ} {x y : ℝ}

theorem add (hf : Mean f x) (hg : Mean g y) :
    Mean (fun r => f r + g r) (x+y) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

theorem sub (hf : Mean f x) (hg : Mean g y) :
    Mean (fun r => f r - g r) (x-y) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

theorem scale (hf : Mean f x) (c : ℝ) :
    Mean (fun r => c * f r) (c*x) :=
  ⟨hf.1.const_mul c, by rw [intervalIntegral.integral_const_mul,hf.2]⟩

theorem congr (hf : Mean f x) (he : ∀ r, f r = g r) (hx : x = y) :
    Mean g y := by rwa [← funext he,← hx]

theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (h : ∀ i, Mean (f i) (x i)) :
    Mean (fun r => ∑ i, f i r) (∑ i, x i) := by
  have hi := fun i (_ : i ∈ (univ : Finset ι)) => (h i).1
  refine ⟨?_, ?_⟩
  · convert IntervalIntegrable.sum univ hi using 1
    ext r
    exact (Finset.sum_apply r _ _).symm
  · rw [intervalIntegral.integral_finsetSum hi]
    exact sum_congr rfl fun i _ => (h i).2

theorem lower (hf : Mean f x) (h : ∀ r, y ≤ f r) : y ≤ x := by
  have hi : IntervalIntegrable (fun _ => y) volume (0:ℝ) 1 := intervalIntegrable_const
  have hh := intervalIntegral.integral_mono zero_le_one hi hf.1 h
  simpa [hf.2] using hh

end Mean

def rounded (x r : ℝ) : ℝ := ⌊x+r⌋

theorem rounded_mono (r : ℝ) : Monotone (fun x => rounded x r) := by
  intro x y h
  exact Int.cast_le.mpr (Int.floor_mono (add_le_add_left h _))

theorem rounded_succ (x r : ℝ) : rounded (x+1) r = rounded x r + 1 := by
  unfold rounded
  rw [add_right_comm,Int.floor_add_one,Int.cast_add,Int.cast_one]

theorem rounded_mean (x : ℝ) : Mean (rounded x) x := by
  have hm : Monotone (rounded x) := by
    intro a b h
    exact Int.cast_le.mpr (Int.floor_mono (add_le_add_right h _))
  have hi (a b : ℝ) : IntervalIntegrable (rounded x) volume a b := hm.intervalIntegrable
  let t := (⌊x⌋:ℝ) + 1 - x
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  have h₁ : (∫ r in (0:ℝ)..t, rounded x r) = (∫ _ in (0:ℝ)..t, (⌊x⌋:ℝ)) := by
    apply integral_congr_Ioo_of_le (by unfold t; linarith)
    intro r hr
    rcases hr with ⟨hl, hu⟩
    unfold t at hu
    exact congrArg Int.cast (Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩)
  have h₂ : (∫ r in t..1, rounded x r) = (∫ _ in t..1, ((⌊x⌋+1:ℤ):ℝ)) := by
    apply integral_congr_Ioo_of_le (by unfold t; linarith)
    intro r hr
    rcases hr with ⟨hl,hu⟩
    unfold t at hl
    apply congrArg (Int.cast (R := ℝ))
    rw [Int.floor_eq_iff,Int.cast_add,Int.cast_one]
    constructor <;> linarith
  refine ⟨hi 0 1,?_⟩
  rw [← integral_add_adjacent_intervals (hi 0 t) (hi t 1),h₁,h₂,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,
    smul_eq_mul,Int.cast_add,Int.cast_one]
  unfold t
  ring

theorem rounded_dist (x y : ℝ) :
    Mean (fun r => |rounded x r - rounded y r|) |x-y| := by
  rcases le_total x y with h|h
  · refine ((rounded_mean y).sub (rounded_mean x)).congr (fun r => ?_) ?_
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (rounded_mono r h))]
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  · refine ((rounded_mean x).sub (rounded_mean y)).congr (fun r => ?_) ?_
    · rw [abs_of_nonneg (sub_nonneg.mpr (rounded_mono r h))]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]

theorem rounded_tent (x y : ℝ) :
    Mean (fun r => tent (rounded x r - rounded y r)) (tent (x-y)) := by
  refine ((((rounded_dist (x+1) y).add (rounded_dist x (y+1))).scale (1/2)).sub
    (rounded_dist x y)).congr (fun r => ?_) ?_
  · rw [rounded_succ,rounded_succ,tent_eq,add_sub_right_comm,sub_add_eq_sub_sub]
    ring
  · rw [tent_eq,add_sub_right_comm,sub_add_eq_sub_sub]
    ring

variable {ι : Type} [Fintype ι]

theorem Optimal.law_bound {n : ℕ} {l : ℝ} {u : Vertices} (ho : Optimal n l u)
    {w : ι → ℝ} (hw : Law w) (t : ι → ℝ) :
    2 * score n l u ≤ collision w t + l * energy w t := by
  have hc := Mean.sum fun i => Mean.sum fun j => (rounded_tent (t i) (t j)).scale (w i * w j)
  have he := Mean.sum fun i => Mean.sum fun j => (rounded_dist (t i) (t j)).scale (w i * w j)
  exact (hc.add (he.scale l)).lower fun r =>
    ho.integer_bound hw (fun i => ⌊t i + r⌋)

end HeineShephard.Arithmetic.Shear
