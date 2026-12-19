module

public import HeineShephard.Sign.Stochastic

/-! # From stochastic matrices to the signed pair sums -/

@[expose] public section
noncomputable section
open HeineShephard.Arithmetic.General
open Matrix

namespace HeineShephard.Sign.Source

variable {s m : ℕ} (D : Source s m)

theorem mass_step (a : Letter s) (i : State m) (w : Word s) :
    D.mass i (a :: w) =
      ∑ j, ((Arithmetic.General.transition D.input a j i : ℝ) * D.rate) * D.mass j w := by
  simp only [mass,List.length_cons,pow_succ,prob_cons,vecMul,dotProduct,
    Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tensor (a : Letter s) (i : State m × Bool) (w : Word s) :
    D.vector i (a :: w) = ∑ j, (D.matrix a i j : ℝ) * D.vector j w := by
  rw [vector,mass_step, Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  cases hi : i.2 <;>
    simp only [matrix,of_apply,vector,slopeStep,hi,ite_true, Bool.false_eq_true,ite_false,
      slope_cons,digit, Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,
      Rat.cast_zero,qQ_cast] <;> ring

def model : Weights s (State m × Bool) where
  weight := D.vector
  endVec := D.start
  step := D.matrix
  base := D.origin
  recur := D.tensor
  finite := D.summable
  budget := D.budget

theorem signed_sum (A B C : ℤ) (i j : State m × Bool) :
    HasSum (fun p : Pair s => (sign (query B C A p.1 p.2) : ℝ) *
      (D.vector i p.1 * D.vector j p.2))
      (evaluate B C D.model D.model A i j : ℝ) := by
  rw [evaluate_eq]
  have h := has_value B C D.model D.model ((i,j), true, true, clip B C A)
  unfold value term at h
  simpa only [Weights.read_true,clip_correct,model] using h

/-- Evaluation by three entries of one rational resolvent. -/
def total (A B C : ℤ) (i j : State m) : ℚ :=
  A * evaluate B C D.model D.model A (i,false) (j,false) +
  B * evaluate B C D.model D.model A (i,true) (j,false) +
  C * evaluate B C D.model D.model A (i,false) (j,true)

theorem absolute_sum (A B C : ℤ) (i j : State m) :
    HasSum (fun p : Pair s =>
      |(A : ℝ) + B * slope p.1 + C * slope p.2| * (D.mass i p.1 * D.mass j p.2))
      (D.total A B C i j : ℝ) := by
  have h := (((D.signed_sum A B C (i,false) (j,false)).mul_left (A : ℝ)).add
    ((D.signed_sum A B C (i,true) (j,false)).mul_left (B : ℝ))).add
    ((D.signed_sum A B C (i,false) (j,true)).mul_left (C : ℝ))
  simp only [total,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]
  apply h.congr_fun
  intro p
  simp only [vector,ite_true,Bool.false_eq_true,ite_false,query]
  rw [← sign_times]
  ring

end HeineShephard.Sign.Source
