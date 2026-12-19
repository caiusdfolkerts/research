module

public import HeineShephard.Arithmetic.General.Input

/-!
# A rational perturbation giving strictly positive initial probabilities

We mix each probability row with the uniform distribution. The transition
matrices are adjusted so that the new evolution agrees at every word with
the original evolution followed by mixing. An affine normalization of the
cutpoint and the terminal column puts all outputs in the open unit interval.
-/

@[expose] public section
noncomputable section

open Matrix MatrixMortality

namespace HeineShephard.Arithmetic.General.Smoothing

variable {s m : ℕ} (e : Input s m)

def denom : ℚ := 2 + ∑ a, ∑ i, ∑ j, |1 / transition e a i j|
def α : ℚ := 1 / denom e

theorem denom_ge : 2 ≤ denom e :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem α_pos : 0 < α e := one_div_pos.mpr (by linarith [denom_ge e])

theorem α_lt : α e < 1 := by
  rw [α,div_lt_iff₀ (show 0 < denom e by linarith [denom_ge e])]
  linarith [denom_ge e]

theorem α_entry (h : Stochastic e) (a : Fin s) (i j : Fin m) : α e < transition e a i j := by
  have h1 : |1 / transition e a i j| ≤ ∑ b, ∑ u, ∑ v, |1 / transition e b u v| :=
    (Finset.single_le_sum (f := fun v => |1 / transition e a i v|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun u => ∑ v, |1 / transition e a u v|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun b => ∑ u, ∑ v, |1 / transition e b u v|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ a)))
  rw [abs_of_pos (one_div_pos.mpr (h.positive a i j))] at h1
  have h2 : 1 / transition e a i j < denom e := by unfold denom; linarith
  rw [div_lt_iff₀ (h.positive a i j)] at h2
  rw [α,div_lt_iff₀ (show 0 < denom e by linarith [denom_ge e]),mul_comm]
  exact h2

def unif (_ : Fin m) : ℚ := 1 / (m : ℚ)

def row (x : Fin m → ℚ) (j : Fin m) : ℚ :=
  (1-α e) * x j + α e * unif j

def mean (a : Fin s) : Fin m → ℚ := unif ᵥ* transition e a

def step (a : Fin s) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => transition e a i j + α e * (unif j - mean e a j)

theorem sum_step (h : Stochastic e) (a : Fin s) (x : Fin m → ℚ) :
    ∑ j, (x ᵥ* transition e a) j = ∑ j, x j := by
  simp only [Matrix.vecMul,dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,h.rows,mul_one]

variable [NeZero m]

theorem unif_pos (j : Fin m) : 0 < unif j := by
  unfold unif
  have hm := NeZero.pos m
  positivity

theorem unif_sum (m : ℕ) [NeZero m] : ∑ j : Fin m, unif j = 1 := by
  have hm := NeZero.pos m
  simp only [unif,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem sum_row {x : Fin m → ℚ} (hx : ∑ j, x j = 1) : ∑ j, row e x j = 1 := by
  simp only [row,Finset.sum_add_distrib,← Finset.mul_sum,hx,unif_sum]
  ring

theorem row_pos (h : Stochastic e) (j : Fin m) : 0 < row e (initial e) j :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr (α_lt e)).le (h.nonneg j))
    (mul_pos (α_pos e) (unif_pos j))

theorem mean_sum (h : Stochastic e) (a : Fin s) : ∑ j, mean e a j = 1 :=
  (sum_step e h a _).trans (unif_sum m)

theorem mean_le (h : Stochastic e) (a : Fin s) (j : Fin m) : mean e a j ≤ 1 := by
  rw [← mean_sum e h a]
  exact Finset.single_le_sum (f := mean e a)
    (fun v _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (unif_pos i).le (h.positive a i v).le) (Finset.mem_univ _)

theorem step_pos (h : Stochastic e) (a : Fin s) (i j : Fin m) : 0 < step e a i j := by
  rw [step,Matrix.of_apply]
  have h1 : -1 ≤ unif j - mean e a j := by linarith [unif_pos j,mean_le e h a j]
  linarith [α_entry e h a i j,mul_le_mul_of_nonneg_left h1 (α_pos e).le]

theorem step_sum (h : Stochastic e) (a : Fin s) (i : Fin m) : ∑ j, step e a i j = 1 := by
  simp only [step,Matrix.of_apply,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,h.rows,unif_sum,mean_sum e h,sub_self,mul_zero,add_zero]

theorem intertwine (a : Fin s) {x : Fin m → ℚ} (hx : ∑ j, x j = 1) :
    row e x ᵥ* step e a = row e (x ᵥ* transition e a) := by
  funext j
  change (∑ i, row e x i * (transition e a i j + α e * (unif j - mean e a j))) = _
  simp only [mul_add, Finset.sum_add_distrib,← Finset.sum_mul,sum_row e hx]
  simp only [row,mean,Matrix.vecMul,dotProduct,add_mul,Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum]
  ring

theorem word (h : Stochastic e) (w : List (Fin s)) :
    row e (initial e) ᵥ* wordProduct (step e) w =
      row e (initial e ᵥ* wordProduct (transition e) w) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [wordProduct_append,wordProduct_append,wordProduct_cons,wordProduct_cons,
      wordProduct_nil,wordProduct_nil,mul_one,mul_one,← Matrix.vecMul_vecMul,← Matrix.vecMul_vecMul,ih]
    exact intertwine e _ (sum_prob e h w)

end HeineShephard.Arithmetic.General.Smoothing
