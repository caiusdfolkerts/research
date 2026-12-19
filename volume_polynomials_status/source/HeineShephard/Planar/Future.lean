module

public import HeineShephard.Planar.SignatureTest

/-! # The future cone of an index-one form

These lemmas work without nonsingularity. A null vector orthogonal to a
timelike vector is in the radical. This handles zero rows during reduction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {n : ℕ} {B : Mat n} {e x y : Vec n}

def Future (B : Mat n) (e x : Vec n) : Prop :=
  0 ≤ B.toBilin'Aux x x ∧ 0 ≤ B.toBilin'Aux e x

theorem IndexOne.radical (h : IndexOne B) (hb : B.IsSymm)
    (he : 0 < B.toBilin'Aux e e) (hx : 0 ≤ B.toBilin'Aux x x)
    (hex : B.toBilin'Aux e x = 0) (y : Vec n) : B.toBilin'Aux x y = 0 := by
  have hzero := le_antisymm (h.orth hb he hex) hx
  have hxe : B.toBilin'Aux x e = 0 := (pairing_symm hb _ _).trans hex
  let z := B.toBilin'Aux e e • y - B.toBilin'Aux y e • e
  have hz : B.toBilin'Aux z e = 0 := by simp [z, mul_comm]
  have hh := VolumePolynomials.bilinear_negative_cauchy_schwarz B.toBilin'Aux
    (pairing_symm hb) e (fun t ht => h.orth hb he ((pairing_symm hb e t).trans ht))
    x z hxe hz
  rw [hzero, zero_mul] at hh
  have hp := eq_zero_of_pow_eq_zero (le_antisymm hh (sq_nonneg _))
  simp only [z, map_sub, map_smul, smul_eq_mul, hxe, mul_zero, sub_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_left he.ne'

theorem IndexOne.future_pair (h : IndexOne B) (hb : B.IsSymm)
    (he : 0 < B.toBilin'Aux e e) (hx : Future B e x) (hy : Future B e y) :
    0 ≤ B.toBilin'Aux x y := by
  rcases eq_or_lt_of_le hx.2 with h0 | hpx
  · exact (h.radical hb he hx.1 h0.symm _).ge
  rcases eq_or_lt_of_le hy.2 with h0 | hpy
  · rw [pairing_symm hb x y]
    exact (h.radical hb he hy.1 h0.symm _).ge
  have hz := h.orth hb (y := B.toBilin'Aux e y • x - B.toBilin'Aux e x • y) he
    (by simp [mul_comm])
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    pairing_symm hb y x] at hz
  apply nonneg_of_mul_nonneg_right _ (mul_pos hpx hpy)
  nlinarith only [hz, mul_nonneg (sq_nonneg (B.toBilin'Aux e y)) hx.1,
    mul_nonneg (sq_nonneg (B.toBilin'Aux e x)) hy.1]

theorem IndexOne.future_test (h : IndexOne B) (hb : B.IsSymm)
    (he : 0 < B.toBilin'Aux e e) (hx : Future B e x)
    (hy : 0 < B.toBilin'Aux y y) (hey : 0 ≤ B.toBilin'Aux e y) :
    0 ≤ B.toBilin'Aux y x := h.future_pair hb he ⟨hy.le, hey⟩ hx

theorem Nonnegative.units (hn : Nonnegative B) (i j : Fin n) :
    Future B (unitVec i) (unitVec j) :=
  ⟨by rw [pairing_unitVec]; exact hn _ _, by rw [pairing_unitVec]; exact hn _ _⟩

/-- Subtract a nonnegative multiple of column `j` from a timelike column
`i` to reach the null cone. The other columns remain in the same cone. -/
theorem IndexOne.null_step (h : IndexOne B) (hb : B.IsSymm) (hn : Nonnegative B)
    (i j : Fin n) (hi : 0 < B i i) (hij : 0 < B i j) :
    ∃ a : ℝ, 0 < a ∧
      B.toBilin'Aux (unitVec i - a • unitVec j) (unitVec i - a • unitVec j) = 0 ∧
      ∀ k, 0 ≤ B.toBilin'Aux (unitVec i - a • unitVec j) (unitVec k) := by
  let r := Real.sqrt (B i j ^ 2 - B i i * B j j)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = B i j ^ 2 - B i i * B j j := Real.sq_sqrt (sub_nonneg.mpr (h.minor hb hn i j))
  let a := B i i / (B i j + r)
  have hp : 0 < B i j + r := add_pos_of_pos_of_nonneg hij hr
  have ha : 0 < a := div_pos hi hp
  have ha1 : a * (B i j + r) = B i i := div_mul_cancel₀ _ hp.ne'
  have ha2 : a * B j j = B i j - r := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_right_comm, ha1]
    nlinarith only [hr2]
  have hz : B.toBilin'Aux (unitVec i - a • unitVec j) (unitVec i - a • unitVec j) = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      pairing_unitVec, symm_entry hb j i, ha2]
    nlinarith only [ha1]
  refine ⟨a, ha, hz, fun k => h.future_pair hb (e := unitVec i) ?_ ⟨hz.ge, ?_⟩ (hn.units i k)⟩
  · rwa [pairing_unitVec]
  · simp only [map_sub, map_smul, smul_eq_mul, pairing_unitVec]
    nlinarith only [ha1, mul_nonneg ha.le hr]

end HeineShephard.Planar
