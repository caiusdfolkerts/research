module

public import HeineShephard.Arithmetic.General.Conjugation

/-!
# Producing the normalized automaton by primitive recursion

The map is total on the same product of rational code spaces as the input.
It preserves the entire language, the prefix promise and the zero deficit
case. All rational values of the output are specified exactly.
-/

@[expose] public section
noncomputable section
open Matrix MixedVolume MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

theorem terminal_primrec (i : Fin m) :
    RationalPrimrec (fun e : Input s m => terminal e i) :=
  RationalPrimrec.eval.comp (Primrec.fin_app.comp
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const i))

namespace Smoothing

theorem α_primrec : RationalPrimrec (α (s := s) (m := m)) :=
  (const 1).div ((const 2).add (finite_sum fun a => finite_sum fun i =>
    finite_sum fun j => ((const 1).div (transition_primrec a i j)).abs))

theorem row_primrec (i : Fin m) :
    RationalPrimrec (fun e : Input s m => row e (initial e) i) :=
  (((const 1).sub α_primrec).mul (initial_primrec i)).add (α_primrec.mul (const _))

theorem mean_primrec (a : Fin s) (j : Fin m) :
    RationalPrimrec (fun e : Input s m => mean e a j) :=
  finite_sum fun i => (const _).mul (transition_primrec a i j)

theorem step_primrec (a : Fin s) (i j : Fin m) :
    RationalPrimrec (fun e : Input s m => step e a i j) :=
  (transition_primrec a i j).add (α_primrec.mul ((const _).sub (mean_primrec a j)))

theorem midpoint_primrec : RationalPrimrec (midpoint (s := s) (m := m)) :=
  finite_sum fun i => (const _).mul (terminal_primrec i)

theorem threshold_primrec : RationalPrimrec (threshold (s := s) (m := m)) :=
  (((const 1).sub α_primrec).mul cut_primrec).add (α_primrec.mul midpoint_primrec)

theorem width_primrec : RationalPrimrec (width (s := s) (m := m)) :=
  (const 1).add (threshold_primrec.abs.add (finite_sum fun i => (terminal_primrec i).abs))

theorem affine_primrec {f : Input s m → ℚ} (hf : RationalPrimrec f) :
    RationalPrimrec (fun e => affine e (f e)) :=
  (width_primrec.add hf).div ((const 2).mul width_primrec)

def Matches (e e' : Input s m) : Prop :=
  transition e' = step e ∧ initial e' = row e (initial e) ∧
    terminal e' = column e ∧ cut e' = level e

theorem normalize : ∃ f : Input s m → Input s m, Primrec f ∧ ∀ e, Matches e (f e) := by
  classical
  choose T hT hT' using step_primrec (s := s) (m := m)
  have hm : Primrec (fun e a i j => T a i j e) := by
    apply MatrixMortality.Primrec.fin_function
    intro a
    apply MatrixMortality.Primrec.fin_function
    intro i
    exact MatrixMortality.Primrec.fin_function (hT a i)
  obtain ⟨x,hx,hx'⟩ := finite_output (f := fun e : Input s m => row e (initial e)) row_primrec
  obtain ⟨v,hv,hv'⟩ := finite_output (f := column (s := s) (m := m))
    (fun i => affine_primrec (terminal_primrec i))
  obtain ⟨y,hy,hy'⟩ := affine_primrec (s := s) (m := m) threshold_primrec
  exact ⟨fun e => (fun a i j => T a i j e,x e,v e,y e),
    hm.pair (hx.pair (hv.pair hy)),fun e =>
      ⟨funext fun a => Matrix.ext fun i j => hT' a i j e,
        funext (hx' e),funext (hv' e),hy' e⟩⟩

end Smoothing

/-- The probability range of the normalized machine. -/
structure Positive (e : Input s m) : Prop extends Stochastic e where
  strict : ∀ i, 0 < initial e i
  output : ∀ i, 0 < terminal e i ∧ terminal e i < 1
  range : 0 < cut e ∧ cut e < 1

open Smoothing

def prepare : Input s m → Input s m := Classical.choose normalize

theorem prepare_primrec : Primrec (prepare (s := s) (m := m)) :=
  (Classical.choose_spec normalize).1

theorem prepare_eq (e : Input s m) : Matches e (prepare e) :=
  (Classical.choose_spec normalize).2 e

variable {e : Input s m} [NeZero m]

theorem prepare_positive (h : Stochastic e) : Positive (prepare e) := by
  obtain ⟨hp,hx,hv,hc⟩ := prepare_eq e
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [hp]; exact step_pos e h
  · rw [hp]; exact step_sum e h
  · rw [hx]; exact fun i => (row_pos e h i).le
  · rw [hx]; exact sum_row e h.prob
  · rw [hx]; exact row_pos e h
  · rw [hv]; exact column_prob e
  · rw [hc]; exact level_prob e

theorem prepare_accept (h : Stochastic e) (w : List (Fin s)) :
    Accept (prepare e) w ↔ Accept e w := by
  obtain ⟨hp,hx,hv,hc⟩ := prepare_eq e
  rw [Accept,value,hp,hx,hv,hc]
  exact acceptance e h w

theorem prepare_empty (h : Stochastic e) : Empty (prepare e) ↔ Empty e := by
  simp only [empty_iff,prepare_accept h]

theorem prepare_promise (h : Stochastic e) : Promise (prepare e) ↔ Promise e := by
  simp only [Promise,prepare_accept h]

theorem prepare_constant (e : Input s m) : ConstantCut (prepare e) ↔ ConstantCut e := by
  obtain ⟨_,_,hv,hc⟩ := prepare_eq e
  simp only [ConstantCut,deficit,hv,hc]
  exact Smoothing.constant e

end HeineShephard.Arithmetic.General
