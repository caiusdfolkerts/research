module

public import HeineShephard.Arithmetic.Reduction

/-!
# The uniform input to the geometric construction of §6.1

All rational entries, including the cutpoint, are independent input coordinates.
The empty word is included in the language test. Each code gives one problem
of size (s,m), and every rational instance has a code.
-/

@[expose] public section
noncomputable section

open Matrix MatrixMortality MixedVolume

namespace HeineShephard.Arithmetic.General

abbrev Input (s m : ℕ) :=
  (Fin s → Fin m → Fin m → RationalCode.Code) × (Fin m → RationalCode.Code) ×
    (Fin m → RationalCode.Code) × RationalCode.Code

section Raw

variable {s m : ℕ}

def transition (e : Input s m) (a : Fin s) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => RationalCode.eval (e.1 a i j)

def initial (e : Input s m) (i : Fin m) : ℚ := RationalCode.eval (e.2.1 i)
def terminal (e : Input s m) (i : Fin m) : ℚ := RationalCode.eval (e.2.2.1 i)
def cut (e : Input s m) : ℚ := RationalCode.eval e.2.2.2

theorem coverage (P : Fin s → Matrix (Fin m) (Fin m) ℚ)
    (p f : Fin m → ℚ) (θ : ℚ) :
    ∃ e : Input s m, transition e = P ∧ initial e = p ∧ terminal e = f ∧ cut e = θ := by
  choose c hc using RationalCode.eval_surjective
  exact ⟨(fun a i j => c (P a i j),fun i => c (p i),fun i => c (f i),c θ),
    funext fun _ => Matrix.ext fun _ _ => hc _, funext fun _ => hc _,
    funext fun _ => hc _,hc _⟩

def value (e : Input s m) (w : List (Fin s)) : ℚ :=
  (initial e ᵥ* wordProduct (transition e) w) ⬝ᵥ terminal e

def Accept (e : Input s m) (w : List (Fin s)) : Prop := cut e < value e w

def Empty (e : Input s m) : Prop := ∀ w, value e w ≤ cut e

theorem empty_iff (e : Input s m) : Empty e ↔ ¬ ∃ w, Accept e w := by
  simp only [Empty, Accept, not_exists, not_lt]

/-- The promise concerns existence of one suitable witness. Other accepted
words may start with the second letter. Fin indices start at zero. -/
def Promise (e : Input s m) : Prop :=
  (∃ w, Accept e w) →
    Accept e [] ∨ ∃ (a : Fin s) (w : List (Fin s)), a.val ≠ 1 ∧ Accept e (a :: w)

structure Stochastic (e : Input s m) : Prop where
  positive : ∀ a i j, 0 < transition e a i j
  rows : ∀ a i, ∑ j, transition e a i j = 1
  nonneg : ∀ i, 0 ≤ initial e i
  prob : ∑ i, initial e i = 1

def deficit (e : Input s m) (i : Fin m) : ℚ := cut e - terminal e i
def test (e : Input s m) (w : List (Fin s)) : ℚ :=
  (initial e ᵥ* wordProduct (transition e) w) ⬝ᵥ deficit e

theorem sum_prob (e : Input s m) (h : Stochastic e) (w : List (Fin s)) :
    ∑ i, (initial e ᵥ* wordProduct (transition e) w) i = 1 := by
  induction w using List.reverseRecOn with
  | nil => simpa using h.prob
  | append_singleton w a ih =>
    rw [wordProduct_append,wordProduct_cons,wordProduct_nil,mul_one,← Matrix.vecMul_vecMul]
    simp only [vecMul,dotProduct] at ih ⊢
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h.rows, mul_one, ih]

theorem test_eq (e : Input s m) (h : Stochastic e) (w : List (Fin s)) :
    test e w = cut e - value e w := by
  simp only [test,value,dotProduct,deficit,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,sum_prob e h,one_mul]

def ConstantCut (e : Input s m) : Prop := ∀ i, deficit e i = 0

instance : DecidablePred (ConstantCut (s := s) (m := m)) := by
  intro e
  unfold ConstantCut
  infer_instance

theorem empty_of_constant {e : Input s m} (h : Stochastic e) (hc : ConstantCut e) :
    Empty e := by
  intro w
  rw [← sub_nonneg, ← test_eq e h w]
  simp [test,dotProduct,show ∀ i, deficit e i = 0 from hc]

theorem transition_primrec (a : Fin s) (i j : Fin m) :
    RationalPrimrec (fun e : Input s m => transition e a i j) :=
  RationalPrimrec.eval.comp (Primrec.fin_app.comp
    (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.fst (Primrec.const a))
      (Primrec.const i)) (Primrec.const j))

theorem initial_primrec (i : Fin m) :
    RationalPrimrec (fun e : Input s m => initial e i) :=
  RationalPrimrec.eval.comp
    (Primrec.fin_app.comp (Primrec.fst.comp Primrec.snd) (Primrec.const i))

theorem cut_primrec : RationalPrimrec (cut (s := s) (m := m)) :=
  RationalPrimrec.eval.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

theorem deficit_at {i : Input s m → Fin m} (hi : Primrec i) :
    RationalPrimrec (fun e => deficit e (i e)) :=
  cut_primrec.sub (RationalPrimrec.eval.comp (Primrec.fin_app.comp
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hi))

theorem deficit_primrec (i : Fin m) :
    RationalPrimrec (fun e : Input s m => deficit e i) :=
  deficit_at (Primrec.const i)

theorem constant_primrec : PrimrecPred (ConstantCut (s := s) (m := m)) :=
  Six.finite_all fun i => Six.rational_eq (deficit_primrec i) (RationalPrimrec.const 0)

end Raw

/-- Internal indices use successors to supply the first three labels and
two distinct state indices canonically. -/
abbrev Letter (s : ℕ) := Fin (s+3)
abbrev State (m : ℕ) := Fin (m+2)
abbrev Word (s : ℕ) := List (Letter s)
abbrev Program (s m : ℕ) := Input (s+3) (m+2)
abbrev Trans (m : ℕ) := Matrix (State m) (State m) ℚ
abbrev Row (m : ℕ) := State m → ℚ

variable {s m : ℕ}

class Proper (e : Program s m) : Prop where
  stochastic : Stochastic e
  promise : Promise e
  nonconstant : ¬ConstantCut e

def first (e : Program s m) : List (State m) → State m
  | [] => 0
  | j :: l => if deficit e j = 0 then first e l else j

def pivot (e : Program s m) : State m := first e Finset.univ.toList

theorem pivot_ne (e : Program s m) [Proper e] : deficit e (pivot e) ≠ 0 := by
  have hf (l : List (State m)) (h : deficit e (first e l) = 0) : ∀ i ∈ l, deficit e i = 0 := by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [first] at h
      split at h
      · rename_i ha
        exact List.forall_mem_cons.mpr ⟨ha, ih h⟩
      · contradiction
  intro h
  exact Proper.nonconstant (e := e) (fun i => hf _ h i (by simp))

theorem pivot_primrec : Primrec (pivot (s := s) (m := m)) := by
  have hf (l : List (State m)) : Primrec (fun e : Program s m => first e l) := by
    induction l with
    | nil => exact Primrec.const _
    | cons a t ih =>
      simp only [first]
      exact Primrec.ite (Six.rational_eq (deficit_primrec a) (RationalPrimrec.const 0))
        ih (Primrec.const _)
  exact hf _

end HeineShephard.Arithmetic.General
