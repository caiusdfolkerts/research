module

public import VolumePolynomials.Definitions

/-! Ordinary coefficient arithmetic for multiplication by one monomial. -/

@[expose] public section
noncomputable section
open VolumePolynomials
open scoped BigOperators

namespace HeineShephard.Arithmetic

variable {n d : ℕ}

/-- Index shift for multiplication by the `k`th power of variable `i`. -/
def shift (i : Fin n) (k : ℕ) (α : MultiIndex n d) : MultiIndex n (d+k) :=
  ⟨fun j => ⟨(α.1 j : ℕ) + if j = i then k else 0, by
    have h := (α.1 j).isLt
    split <;> omega⟩, by
    simp only [Finset.sum_add_distrib, α.2]
    simp⟩

@[simp] theorem shift_apply (i : Fin n) (k : ℕ) (α : MultiIndex n d) (j : Fin n) :
    ((shift i k α).1 j : ℕ) = (α.1 j : ℕ) + if j = i then k else 0 := rfl

theorem shift_injective (i : Fin n) (k : ℕ) :
    Function.Injective (shift (d := d) i k) := by
  intro α β h
  apply Subtype.ext
  funext j
  apply Fin.ext
  exact Nat.add_right_cancel (congrArg (fun γ : MultiIndex n (d+k) => (γ.1 j : ℕ)) h)

/-- Coefficients of `t_i^k F` for ordinary degree-`d` coefficients `c`.
The same formula works over any additive coefficient monoid. -/
def shifted {R : Type*} [AddCommMonoid R] (i : Fin n) (k : ℕ) (c : MultiIndex n d → R) :
    MultiIndex n (d+k) → R :=
  fun β => ∑ α, if shift i k α = β then c α else 0

@[simp] theorem shifted_shift {R : Type*} [AddCommMonoid R] (i : Fin n)
    (k : ℕ) (c : MultiIndex n d → R) (α : MultiIndex n d) :
    shifted i k c (shift i k α) = c α := by
  simp [shifted, (shift_injective i k).eq_iff]

theorem shifted_support {R : Type*} [AddCommMonoid R] (i : Fin n)
    (k : ℕ) (c : MultiIndex n d → R) {β : MultiIndex n (d+k)}
    (hβ : shifted i k c β ≠ 0) :
    ∃ α, shift i k α = β ∧ c α ≠ 0 := by
  by_contra! h
  apply hβ
  apply Finset.sum_eq_zero
  intro α _
  split
  · exact h _ ‹_›
  · rfl

theorem evaluate_shifted (i : Fin n) (k : ℕ) (c : Coefficients n d) (t : Fin n → ℝ) :
    evaluate (shifted i k c) t = t i ^ k * evaluate c t := by
  simp only [evaluate, shifted, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, shift_apply, pow_add,
    Finset.prod_mul_distrib]
  have hp : (∏ j : Fin n, t j ^ (if j = i then k else 0)) = t i ^ k := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  rw [hp]
  ring

/-- Degree at most one in the reference variable. -/
def SquarefreeAt {R : Type*} [Zero R] (i : Fin n) (c : MultiIndex n d → R) : Prop :=
  ∀ α, c α ≠ 0 → (α.1 i : ℕ) ≤ 1

end HeineShephard.Arithmetic
