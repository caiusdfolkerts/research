module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The finite path functional

A path of length n contains n nonnegative increments of total mass one.
Only the vertices 0 through n are used. They represent the cumulative
weights of a distribution on n consecutive integers.
-/

@[expose] public section
noncomputable section

open Finset

namespace HeineShephard.Arithmetic.Shear

abbrev Vertices := ℕ → ℝ

def step (u : Vertices) (j : ℕ) : ℝ := u (j+1) - u j

structure Path (n : ℕ) (u : Vertices) : Prop where
  start : u 0 = 0
  finish : u n = 1
  inc : ∀ j < n, 0 ≤ step u j

def EndsZero (n : ℕ) (v : Vertices) : Prop := v 0 = 0 ∧ v n = 0

def massArea (n : ℕ) (u : Vertices) : ℝ := ∑ j ∈ range n, u j * (1-u j)

def kinetic (n : ℕ) (u : Vertices) : ℝ := ∑ j ∈ range n, (step u j)^2

def score (n : ℕ) (l : ℝ) (u : Vertices) : ℝ := kinetic n u / 2 + l * massArea n u

def normSq (n : ℕ) (v : Vertices) : ℝ := ∑ j ∈ range n, (v j)^2

def quad (n : ℕ) (l : ℝ) (v : Vertices) : ℝ := kinetic n v / 2 - l * normSq n v

def areaVariation (n : ℕ) (u v : Vertices) : ℝ :=
  ∑ j ∈ range n, (1-2*u j) * v j

def firstVariation (n : ℕ) (l : ℝ) (u v : Vertices) : ℝ :=
  (∑ j ∈ range n, step u j * step v j) + l * areaVariation n u v

def vary (u v : Vertices) (t : ℝ) : Vertices := fun j => u j + t * v j

theorem step_vary (u v : Vertices) (t : ℝ) (j : ℕ) :
    step (vary u v t) j = step u j + t * step v j := by
  unfold step vary
  ring

theorem step_neg (v : Vertices) (j : ℕ) : step (-v) j = -step v j := by
  simp [step]
  ring

theorem normSq_nonneg (n : ℕ) (v : Vertices) : 0 ≤ normSq n v :=
  sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem normSq_neg (n : ℕ) (v : Vertices) : normSq n (-v) = normSq n v := by
  simp [normSq]

@[simp] theorem kinetic_neg (n : ℕ) (v : Vertices) : kinetic n (-v) = kinetic n v := by
  simp [kinetic, step_neg]

@[simp] theorem quad_neg (n : ℕ) (l : ℝ) (v : Vertices) : quad n l (-v) = quad n l v := by
  simp [quad]

@[simp] theorem areaVariation_neg (n : ℕ) (u v : Vertices) :
    areaVariation n u (-v) = -areaVariation n u v := by
  simp [areaVariation]

@[simp] theorem firstVariation_neg (n : ℕ) (l : ℝ) (u v : Vertices) :
    firstVariation n l u (-v) = -firstVariation n l u v := by
  simp [firstVariation,step_neg]
  ring

theorem massArea_vary (n : ℕ) (u v : Vertices) (t : ℝ) :
    massArea n (vary u v t) =
      massArea n u + t * areaVariation n u v - t^2 * normSq n v := by
  simp only [massArea,areaVariation,normSq,vary,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem kinetic_vary (n : ℕ) (u v : Vertices) (t : ℝ) :
    kinetic n (vary u v t) = kinetic n u +
      2*t * (∑ j ∈ range n, step u j * step v j) + t^2 * kinetic n v := by
  simp only [kinetic,step_vary,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem score_vary (n : ℕ) (l : ℝ) (u v : Vertices) (t : ℝ) :
    score n l (vary u v t) =
      score n l u + t * firstVariation n l u v + t^2 * quad n l v := by
  rw [score, kinetic_vary, massArea_vary, score, firstVariation, quad]
  ring

variable {n : ℕ} {u v : Vertices}

theorem Path.pos (hu : Path n u) : 0 < n := by
  by_contra! h
  have h' := hu.finish
  rw [Nat.eq_zero_of_le_zero h, hu.start] at h'
  exact zero_ne_one h'

theorem Path.monotone (hu : Path n u) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih => exact (ih (by omega)).trans (sub_nonneg.mp (hu.inc j hj))

theorem Path.bounds (hu : Path n u) {j : ℕ} (hj : j ≤ n) : 0 ≤ u j ∧ u j ≤ 1 :=
  ⟨hu.start ▸ hu.monotone (Nat.zero_le j) hj, hu.finish ▸ hu.monotone hj le_rfl⟩

theorem Path.sum_steps (hu : Path n u) : ∑ j ∈ range n, step u j = 1 := by
  rw [show (∑ j ∈ range n, step u j) = u n - u 0 from sum_range_sub u n,
    hu.start,hu.finish,sub_zero]

theorem Path.vary (hu : Path n u) (hv : EndsZero n v) {t : ℝ}
    (h : ∀ j < n, 0 ≤ step u j + t * step v j) : Path n (vary u v t) := by
  refine ⟨by simp [Shear.vary,hu.start,hv.1], by simp [Shear.vary,hu.finish,hv.2], ?_⟩
  intro j hj
  rw [step_vary]
  exact h j hj

theorem EndsZero.neg (hv : EndsZero n v) : EndsZero n (-v) := by
  simp [EndsZero,hv.1,hv.2]

theorem sum_steps_parts (n : ℕ) (u v : Vertices) :
    (∑ j ∈ range (n+1), step u j * step v j) =
      step u n * v (n+1) - step u 0 * v 0 +
        ∑ j ∈ range n, (step u j-step u (j+1)) * v (j+1) := by
  have h (j : ℕ) : step v j = v (j+1)-v j := rfl
  simp only [h, mul_sub, sum_sub_distrib, sub_mul]
  rw [sum_range_succ, sum_range_succ']
  ring

end HeineShephard.Arithmetic.Shear
