module

public import HeineShephard.Sign.Series

/-!
# The rational transition matrix and the constant 9/16

Taking the product of the two one-word budgets gives (1 + 1/4)².
The simultaneous pair of blanks has cost one and is excluded. All
other transitions act by the tensor product, with deterministic change
of the two flags and the clipped register.
-/

@[expose] public section
noncomputable section
open HeineShephard.Arithmetic.General
open Matrix MixedVolume.RationalSystems

namespace HeineShephard.Sign

variable {s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (B C : ℤ) (U : Weights s ι) (V : Weights s κ)

def blank (s : ℕ) : Label s := (none,none)
def alphabet (s : ℕ) : Finset (Label s) := Finset.univ.erase (blank s)

def update (c : Label s) : Matrix (Index B C ι κ) (Index B C ι κ) ℚ :=
  Matrix.of fun z w => if next B C z.2 c = w.2 then
    U.move z.2.1 c.1 z.1.1 w.1.1 * V.move z.2.2.1 c.2 z.1.2 w.1.2 else 0

def transition : Matrix (Index B C ι κ) (Index B C ι κ) ℚ :=
  ∑ c ∈ alphabet s, update B C U V c

def price (z : Index B C ι κ) (c : Label s) :=
  U.cost z.2.1 z.1.1 c.1 * V.cost z.2.2.1 z.1.2 c.2

theorem update_sum (z : Index B C ι κ) (c : Label s) :
    ∑ w, |(update B C U V c z w : ℝ)| = price B C U V z c := by
  rw [Fintype.sum_prod_type]
  simp only [update,of_apply,apply_ite Rat.cast, Rat.cast_zero,apply_ite abs, abs_zero,
    Finset.sum_ite_eq, Finset.mem_univ,ite_true]
  rw [Fintype.sum_prod_type]
  simp only [price, Weights.cost, Rat.cast_mul, abs_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem update_action (z : Index B C ι κ) (c : Label s) (x : Index B C ι κ → ℝ) :
    (castMatrix (update B C U V c) *ᵥ x) z =
      ∑ i, ∑ j, ((U.move z.2.1 c.1 z.1.1 i : ℝ) * V.move z.2.2.1 c.2 z.1.2 j) *
        x ((i,j),next B C z.2 c) := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [castMatrix,update,of_apply,apply_ite Rat.cast,Rat.cast_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Rat.cast_mul]
  rw [Fintype.sum_prod_type]

theorem price_bound (z : Index B C ι κ) :
    ∑ c ∈ alphabet s, price B C U V z c ≤ 9 / 16 := by
  have h : ∑ c, price B C U V z c ≤ (5 / 4 : ℝ) * (5 / 4) := by
    rw [Fintype.sum_prod_type]
    simp only [price, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (U.cost_total _ _) (V.cost_total _ _)
      (Finset.sum_nonneg fun a _ => V.cost_nonneg _ _ a) (by norm_num)
  have h0 : price B C U V z (blank s) = 1 := by simp [price,blank]
  have he := Finset.sum_erase_add (s := Finset.univ) (price B C U V z)
    (Finset.mem_univ (blank s))
  unfold alphabet
  linarith

theorem transition_bound (z : Index B C ι κ) :
    ∑ w, |(transition B C U V z w : ℝ)| ≤ 9 / 16 := by
  simp only [transition, Matrix.sum_apply, Rat.cast_sum]
  refine (Finset.sum_le_sum fun w _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  simp only [update_sum]
  exact price_bound B C U V z

theorem determinant : (1 - transition B C U V).det ≠ 0 :=
  rational_det_ne_zero _ (9/16) (by norm_num) (by norm_num) (transition_bound B C U V)

end HeineShephard.Sign
