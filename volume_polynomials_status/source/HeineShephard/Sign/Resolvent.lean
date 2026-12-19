module

public import HeineShephard.Sign.Matrix

/-!
# Rational solution of the signed series

The fixed point equation describes the whole sum over finite pairs, including
pairs in which one word is empty. Its boundary term is the pair ([], []).
The signed value is exactly the corresponding coordinate of the rational
adjugate solution, with a proved nonzero denominator.
-/

@[expose] public section
noncomputable section
open HeineShephard.Arithmetic.General
open Matrix MixedVolume.RationalSystems

namespace HeineShephard.Sign

variable {s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (B C : ℤ) (U : Weights s ι) (V : Weights s κ)

def boundary (z : Index B C ι κ) : ℚ :=
  finish B C s z.2.2.2 * (U.endVec z.1.1 * V.endVec z.1.2)

theorem empty_pair (z : Index B C ι κ) :
    ∑' p, branch B C U V z (blank s) p = (boundary B C U V z : ℝ) := by
  rw [tsum_eq_single (([],[]) : Pair s)]
  · rw [branch_ok _ _ _ _ _ _ _ (by simp) (by simp)]
    simp [term,restore,blank,push,boundary,finish_correct]
  · rintro ⟨u,v⟩ h
    by_cases hu : u = []
    · subst u
      have hv : v ≠ [] := by rintro rfl; exact h rfl
      simp [branch,blank,Weights.shifted_none,hv]
    · simp [branch,blank,Weights.shifted_none,hu]

theorem branch_vector (z : Index B C ι κ) (c : Label s) (p : Pair s) :
    branch B C U V z c p =
      (castMatrix (update B C U V c) *ᵥ fun w => term B C U V w p) z := by
  rw [update_action]
  simp only [branch,Weights.shifted,term,next]
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem branch_value (z : Index B C ι κ) (c : Label s) :
    ∑' p, branch B C U V z c p =
      (castMatrix (update B C U V c) *ᵥ value B C U V) z := by
  have hs := hasSum_sum (s := Finset.univ) fun w _ =>
    (has_value B C U V w).mul_left (castMatrix (update B C U V c) z w)
  simp only [branch_vector]
  exact hs.tsum_eq

theorem fixed (z : Index B C ι κ) :
    value B C U V z =
      (boundary B C U V z : ℝ) + (castMatrix (transition B C U V) *ᵥ value B C U V) z := by
  rw [split_series, ← Finset.sum_erase_add _ _ (Finset.mem_univ (blank s)), empty_pair,
    add_comm]
  congr 1
  have ht : castMatrix (transition B C U V) =
      ∑ c ∈ alphabet s, castMatrix (update B C U V c) := by
    ext i j
    simp [castMatrix,transition,Matrix.sum_apply]
  rw [ht,Matrix.sum_mulVec,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun c _ => branch_value B C U V z c)

def solution : Index B C ι κ → ℚ :=
  rationalSolution (transition B C U V) (boundary B C U V)

theorem series_eq : value B C U V = castVector (solution B C U V) :=
  real_solution_is_rational _ _ (9/16) (by norm_num) (by norm_num)
    (transition_bound B C U V) _ (funext (fixed B C U V))

def evaluate (A : ℤ) (i : ι) (j : κ) : ℚ :=
  solution B C U V ((i,j),true,true,clip B C A)

theorem evaluate_eq (A : ℤ) (i : ι) (j : κ) :
    (evaluate B C U V A i j : ℝ) = ∑' p : Pair s,
      (sign (query B C A p.1 p.2) : ℝ) * (U.weight i p.1 * V.weight j p.2) := by
  have h := congrFun (series_eq B C U V) ((i,j),true,true,clip B C A)
  simpa only [value,term,clip_correct,Weights.read_true,castVector,evaluate] using h.symm

end HeineShephard.Sign
