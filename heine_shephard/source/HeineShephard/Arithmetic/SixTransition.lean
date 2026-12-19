module

public import HeineShephard.Arithmetic.SixSimplex
public import mixed_volume.computability.prefix_source
public import Mathlib.Tactic.GCongr

/-! # A uniform bound and primitive-recursive coefficient algorithm -/

@[expose] public section
noncomputable section
open Matrix MixedVolume MixedVolume.FractionalWords MatrixMortality
open scoped BigOperators

namespace HeineShephard.Arithmetic.Six

def block (b : Bool) := [b,false,false,false,false]

def expand (u : List Bool) : List Bool := spell block u

theorem expand_append (u v : List Bool) :
    expand (u ++ v) = expand u ++ expand v := spell_append _ _ _

theorem expand_injective : Function.Injective expand := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b v => simp [expand, spell, block] at h
  | cons a u ih =>
    intro v h
    cases v with
    | nil => simp [expand, spell, block] at h
    | cons b v =>
      change a :: false :: false :: false :: false :: expand u =
        b :: false :: false :: false :: false :: expand v at h
      simp only [List.cons.injEq, true_and] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

theorem expand_primrec : Primrec expand := by
  exact (Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite block).comp₂ Primrec₂.right)).of_eq (fun _ => rfl)

/-- Positional value for a reversed, block-expanded tile. -/
def coded (u : List Bool) := expand u.reverse

theorem coded_primrec : Primrec coded :=
  expand_primrec.comp Primrec.list_reverse

@[simp] theorem coded_nil : coded [] = [] := rfl

theorem coded_append (u v : List Bool) :
    coded (u ++ v) = coded v ++ coded u := by
  simp only [coded, List.reverse_append, expand_append]

theorem coded_injective : Function.Injective coded :=
  expand_injective.comp List.reverse_injective

theorem scale_coded {u : List Bool} (hu : u ≠ []) :
    scale (coded u) ≤ 1 / 1024 := by
  have hn : u.reverse ≠ [] := by simpa using hu
  unfold coded
  cases h : u.reverse with
  | nil => exact (hn h).elim
  | cons b v =>
    change scale (b :: false :: false :: false :: false :: expand v) ≤ _
    simp only [scale_cons]
    linarith [scale_le_one (expand v)]

theorem abs_value (u : List Bool) : |value u| ≤ 2/3 := by
  rw [abs_of_nonneg (value_bounds u).1]
  exact (value_bounds u).2

theorem abs_scale {u : List Bool} (hu : u ≠ []) : |scale (coded u)| ≤ 1/1024 := by
  rw [abs_of_pos (scale_pos _)]
  exact scale_coded hu

private theorem linear_bound {x r u : ℚ} (hx : |x| ≤ 2/3) (hr : |r| ≤ 1/1024)
    (hu : |u| ≤ 60) : |x + r*u| ≤ 1 := by
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  calc
    _ ≤ 2/3 + (1/1024 : ℚ)*60 := by gcongr
    _ ≤ 1 := by norm_num

private theorem mixed_bound {x y r s u v w : ℚ} (hx : |x| ≤ 2/3) (hy : |y| ≤ 2/3)
    (hr : |r| ≤ 1/1024) (hs : |s| ≤ 1/1024)
    (hu : |u| ≤ 60) (hv : |v| ≤ 60) (hw : |w| ≤ 60) :
    |x*y + y*r*u + x*s*v + r*s*w| ≤ 1 := by
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  apply (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans
  simp only [abs_mul]
  calc
    _ ≤ (2/3:ℚ)*(2/3) + (2/3)*(1/1024)*60 + (2/3)*(1/1024)*60 +
        (1/1024)*(1/1024)*60 := by gcongr
    _ ≤ 1 := by norm_num

private theorem square_bound {x r u v : ℚ} (hx : |x| ≤ 2/3) (hr : |r| ≤ 1/1024)
    (hu : |u| ≤ 60) (hv : |v| ≤ 60) :
    |x^2 + 2*x*r*u + r^2*v| ≤ 1 := by
  rw [show x^2 + 2*x*r*u + r^2*v = x*x + x*r*u + x*r*u + r*r*v by ring]
  exact mixed_bound hx hx hr hr hu hu hv

/-- Every coded tile pair is represented by a strictly positive stochastic matrix. -/
theorem step_bound {u v : List Bool} (hu : u ≠ []) (hv : v ≠ []) (i j : Fin 6) :
    1/12 ≤ step (coded u) (coded v) i j ∧ step (coded u) (coded v) i j ≤ 1/4 := by
  apply bary_bounds (x := prepend (coded u) (coded v) (vertex i))
  intro a
  have hx := abs_value (coded u)
  have hy := abs_value (coded v)
  have hr := abs_scale hu
  have hs := abs_scale hv
  fin_cases a
  · exact linear_bound hx hr (vertex_bound i 0)
  · exact square_bound hx hr (vertex_bound i 0) (vertex_bound i 1)
  · exact linear_bound hy hs (vertex_bound i 2)
  · exact square_bound hy hs (vertex_bound i 2) (vertex_bound i 3)
  · exact mixed_bound hx hy hr hs (vertex_bound i 0) (vertex_bound i 2) (vertex_bound i 4)

variable {α : Type*} [Primcodable α]

open MixedVolume.RationalPrimrec in
theorem step_primrec {u v : α → List Bool} (hu : Primrec u) (hv : Primrec v)
    (i j : Fin 6) : RationalPrimrec (fun a => step (u a) (v a) i j) := by
  have x := word_value.comp hu
  have r := word_scale.comp hu
  have y := word_value.comp hv
  have s := word_scale.comp hv
  have hm (k : Fin 5) : RationalPrimrec (fun a => prepend (u a) (v a) (vertex i) k) := by
    fin_cases k
    · exact x.add (r.mul (const _))
    · exact (((x.pow 2).add ((((const 2).mul x).mul r).mul (const _)))).add
        ((r.pow 2).mul (const _))
    · exact y.add (s.mul (const _))
    · exact (((y.pow 2).add ((((const 2).mul y).mul s).mul (const _)))).add
        ((s.pow 2).mul (const _))
    · exact ((((x.mul y).add ((y.mul r).mul (const _))).add
        ((x.mul s).mul (const _))).add ((r.mul s).mul (const _)))
  refine Fin.cases ?_ (fun k => ?_) j
  · exact (const _).sub ((finite_sum hm).div (const _))
  · exact (const _).add ((hm k).div (const _))

end HeineShephard.Arithmetic.Six
