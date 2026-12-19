module

public import Mathlib.Algebra.BigOperators.Field
public import mixed_volume.computability.rational_primrec
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-!
# A six-state positive realization of a quadratic word score

Use five affine coordinates for the first and second moments of two
positional values. Dilating the digit blocks makes all four transitions
map the six vertices of a common enclosing simplex into its interior.
Consequently no seventh state for homogenisation is necessary.
-/

@[expose] public section
noncomputable section
open Matrix MixedVolume MixedVolume.FractionalWords
open scoped BigOperators

namespace HeineShephard.Arithmetic.Six

abbrev Moments := Fin 5 → ℚ
abbrev Row := Fin 6 → ℚ
abbrev Trans := Matrix (Fin 6) (Fin 6) ℚ

/-- Barycentric coordinates, with the first coordinate absorbing the sum. -/
def bary (x : Moments) : Row :=
  Fin.cases (1/6 - (∑ j, x j)/60) (fun j => 1/6 + x j/60)

def vertex (i : Fin 6) : Moments :=
  fun j => (if i = j.succ then 60 else 0) - 10

theorem vertex_bound (i : Fin 6) (j : Fin 5) : |vertex i j| ≤ 60 := by
  unfold vertex
  split <;> norm_num

theorem bary_sum (x : Moments) : ∑ i, bary x i = 1 := by
  simp only [Fin.sum_univ_succ, bary, Fin.cases_zero, Fin.cases_succ,
    Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem bary_bounds {x : Moments} (hx : ∀ j, |x j| ≤ 1) (i : Fin 6) :
    1/12 ≤ bary x i ∧ bary x i ≤ 1/4 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have hlo : ∑ j, x j ≥ -5 := by
      have h := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => (abs_le.mp (hx j)).1)
      norm_num at h
      exact h
    have hhi : ∑ j, x j ≤ 5 := by
      have h := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => (abs_le.mp (hx j)).2)
      norm_num at h
      exact h
    change 1/12 ≤ 1/6 - (∑ j, x j)/60 ∧ 1/6 - (∑ j, x j)/60 ≤ 1/4
    constructor <;> linarith
  · change 1/12 ≤ 1/6 + x j/60 ∧ 1/6 + x j/60 ≤ 1/4
    constructor <;> linarith [(abs_le.mp (hx j)).1, (abs_le.mp (hx j)).2]

/-- A scalar function interpolated exactly from its vertex values. -/
def Interpolates (f : Moments → ℚ) : Prop :=
  ∀ x, ∑ i, bary x i * f (vertex i) = f x

namespace Interpolates

variable {f g : Moments → ℚ}

theorem const (c : ℚ) : Interpolates (fun _ => c) := by
  intro x
  rw [← Finset.sum_mul, bary_sum, one_mul]

theorem coord (j : Fin 5) : Interpolates (fun x => x j) := by
  intro x
  simp only [vertex, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, bary_sum]
  change (1 / 6 + x j / 60) * 60 - 1 * 10 = x j
  ring

theorem add (hf : Interpolates f) (hg : Interpolates g) :
    Interpolates (fun x => f x + g x) := by
  intro x
  simp only [mul_add, Finset.sum_add_distrib, hf x, hg x]

theorem sub (hf : Interpolates f) (hg : Interpolates g) :
    Interpolates (fun x => f x - g x) := by
  intro x
  simp only [mul_sub, Finset.sum_sub_distrib, hf x, hg x]

theorem mul (hf : Interpolates f) (c : ℚ) : Interpolates (fun x => c * f x) := by
  intro x
  simp only [mul_left_comm (bary x _) c, ← Finset.mul_sum, hf x]

theorem div (hf : Interpolates f) (c : ℚ) : Interpolates (fun x => f x / c) := by
  intro x
  simp only [← mul_div_assoc, ← Finset.sum_div, hf x]

theorem sum {ι : Type} [Fintype ι] {F : ι → Moments → ℚ}
    (hF : ∀ i, Interpolates (F i)) :
    Interpolates (fun x => ∑ i, F i x) := by
  intro x
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => hF i x)

theorem barycentric {F : Moments → Moments} (hF : ∀ j, Interpolates (fun x => F x j))
    (j : Fin 6) : Interpolates (fun x => bary (F x) j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (const (1/6)).sub ((sum hF).div 60)
  · exact (const (1/6)).add ((hF i).div 60)

end Interpolates

/-- Moments for two words. The negative correction in the second
coordinate realizes a strictly positive score for every exact match. -/
def moments (u v : List Bool) : Moments :=
  ![value u, value u ^ 2 - scale u ^ 2 / 32, value v, value v ^ 2, value u * value v]

def prepend (u v : List Bool) (p : Moments) : Moments :=
  let x := value u
  let y := value v
  let r := scale u
  let s := scale v
  ![x + r*p 0,
    x^2 + 2*x*r*p 0 + r^2*p 1,
    y + s*p 2,
    y^2 + 2*y*s*p 2 + s^2*p 3,
    x*y + y*r*p 0 + x*s*p 2 + r*s*p 4]

theorem prepend_moments (u v a b : List Bool) :
    prepend u v (moments a b) = moments (u ++ a) (v ++ b) := by
  funext i
  fin_cases i <;> simp [prepend, moments, value_append, scale_append] <;> ring

open Interpolates in
theorem prepend_interp (u v : List Bool) (j : Fin 5) :
    Interpolates (fun p => prepend u v p j) := by
    fin_cases j
    · exact (const _).add ((coord 0).mul _)
    · exact ((const _).add ((coord 0).mul _)).add ((coord 1).mul _)
    · exact (const _).add ((coord 2).mul _)
    · exact ((const _).add ((coord 2).mul _)).add ((coord 3).mul _)
    · exact (((const _).add ((coord 0).mul _)).add ((coord 2).mul _)).add ((coord 4).mul _)

def step (u v : List Bool) : Trans :=
  Matrix.of (fun i j => bary (prepend u v (vertex i)) j)

theorem step_sum (u v : List Bool) (i : Fin 6) : ∑ j, step u v i j = 1 :=
  bary_sum _

theorem step_act (u v : List Bool) (p : Moments) :
    bary p ᵥ* step u v = bary (prepend u v p) := by
  funext j
  exact Interpolates.barycentric (F := prepend u v) (prepend_interp u v) j p

end HeineShephard.Arithmetic.Six
