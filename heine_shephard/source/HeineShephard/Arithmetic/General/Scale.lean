module

public import HeineShephard.Arithmetic.General.Input

/-! # Dimension-dependent constants for the affine branches

The digit interval is [1/r,1] with r the alphabet size and q = r+1.
We bound every coefficient of the signed recurrence by
1/(4 r q m), where m is the actual state count. This leaves a uniform
contraction estimate even when the change of basis is ill-conditioned. -/

@[expose] public section
noncomputable section

namespace HeineShephard.Arithmetic.General

def r (s : ℕ) : ℝ := s + 3
def q (s : ℕ) : ℝ := r s + 1
def rQ (s : ℕ) : ℚ := s + 3
def qQ (s : ℕ) : ℚ := rQ s + 1

theorem r_ge (s : ℕ) : 3 ≤ r s := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) s]
theorem r_pos (s : ℕ) : 0 < r s := by linarith [r_ge s]
theorem r_one (s : ℕ) : 0 < r s - 1 := by linarith [r_ge s]
theorem q_ge (s : ℕ) : 1 ≤ q s := le_add_of_nonneg_left (r_pos s).le
theorem q_pos (s : ℕ) : 0 < q s := zero_lt_one.trans_le (q_ge _)
theorem rQ_pos (s : ℕ) : 0 < rQ s := by unfold rQ; positivity
theorem qQ_pos (s : ℕ) : 0 < qQ s := add_pos (rQ_pos s) zero_lt_one

@[simp] theorem rQ_cast (s : ℕ) : (rQ s : ℝ) = r s := by simp [rQ,r]
@[simp] theorem qQ_cast (s : ℕ) : (qQ s : ℝ) = q s := by simp [qQ,q]

theorem r_card (s : ℕ) : (Fintype.card (Letter s) : ℝ) = r s := by simp [Letter,r]
theorem inv_interval (s : ℕ) : 1 / r s ≤ 1 :=
  (div_le_iff₀ (r_pos s)).mpr (by linarith [r_ge s])

def delta (s m : ℕ) : ℚ := 1 / (4 * rQ s * qQ s * ((m:ℚ)+2))

theorem delta_pos (s m : ℕ) : 0 < delta s m := by
  have := rQ_pos s
  have := qQ_pos s
  unfold delta
  positivity

theorem delta_real (s m : ℕ) : 0 < (delta s m : ℝ) := Rat.cast_pos.mpr (delta_pos _ _)

theorem rate (s m : ℕ) :
    r s * q s * (delta s m : ℝ) = 1 / (4 * ((m:ℝ)+2)) := by
  have hr := r_pos s
  have hq := q_pos s
  simp only [delta, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_add,
    Rat.cast_one, Rat.cast_ofNat, rQ_cast, qQ_cast]
  field_simp

theorem rate_lt (s m : ℕ) : r s * q s * (delta s m : ℝ) < 1 := by
  rw [rate]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem contraction (s m : ℕ) :
    r s * ((m:ℝ)+2) * ((delta s m : ℝ) * q s) = 1/4 := by
  rw [show r s * ((m:ℝ)+2) * ((delta s m : ℝ) * q s) =
    (r s * q s * (delta s m : ℝ)) * ((m:ℝ)+2) by ring,rate]
  field_simp

theorem rate_pair (s m : ℕ) :
    (((m:ℝ)+2)*((m:ℝ)+2)) * (r s * ((delta s m : ℝ)*(q s * (delta s m : ℝ)))) ≤ 1/2 := by
  have hr := r_pos s
  have hq := q_pos s
  have hi : 1 ≤ r s * q s := one_le_mul_of_one_le_of_one_le
    (by linarith [r_ge s]) (q_ge s)
  apply (mul_le_mul_iff_right₀ (mul_pos hr hq)).mp
  calc
    _ = (r s * ((m:ℝ)+2) * ((delta s m : ℝ) * q s))^2 := by ring
    _ ≤ _ := by rw [contraction]; linarith

end HeineShephard.Arithmetic.General
