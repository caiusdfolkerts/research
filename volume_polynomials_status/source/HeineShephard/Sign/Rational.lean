module

public import HeineShephard.Sign.Tensor

/-! # Clearing the denominators in an arbitrary affine expression -/

@[expose] public section
noncomputable section
open HeineShephard.Arithmetic.General

namespace HeineShephard.Sign.Source

variable {s m : ℕ} (D : Source s m)

theorem clear (A B C : ℚ) :
    ∃ (k : ℕ) (a b c : ℤ), 0 < k ∧
      (a : ℝ) = k * (A : ℝ) ∧ (b : ℝ) = k * (B : ℝ) ∧ (c : ℝ) = k * (C : ℝ) := by
  have h (x : ℚ) : (x.num : ℝ) = x.den * (x : ℝ) := by
    have hx : (x.num : ℚ) = x.den * x := by
      rw [mul_comm]
      exact (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den : ℚ) ≠ 0)).mp x.num_div_den
    exact_mod_cast hx
  refine ⟨A.den * B.den * C.den, A.num * B.den * C.den, B.num * A.den * C.den,
    C.num * A.den * B.den, Nat.mul_pos (Nat.mul_pos A.den_pos B.den_pos) C.den_pos, ?_⟩
  push_cast
  rw [h A,h B,h C]
  constructor
  · ring
  constructor <;> ring

/-- Every two-word factor on page 31, before multiplication by any
remaining one-word mass. The sign and summation both account for the
empty word. There is no hypothesis on automaton acceptance. -/
theorem rational_pair (A B C : ℚ) (i j : State m) :
    ∃ z : ℚ, HasSum (fun p : Pair s =>
      |(A : ℝ) + B * slope p.1 + C * slope p.2| * (D.mass i p.1 * D.mass j p.2)) (z : ℝ) := by
  obtain ⟨k,a,b,c,hk,ha,hb,hc⟩ := clear A B C
  refine ⟨D.total a b c i j / k, ?_⟩
  rw [Rat.cast_div,Rat.cast_natCast]
  apply ((D.absolute_sum a b c i j).div_const (k : ℝ)).congr_fun
  intro p
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [ha,hb,hc]
  rw [show (k : ℝ) * A + k * B * slope p.1 + k * C * slope p.2 =
    k * ((A : ℝ) + B * slope p.1 + C * slope p.2) by ring, abs_mul, abs_of_pos hk']
  field_simp

end HeineShephard.Sign.Source
