module

public import HeineShephard.Planar.Reflections

/-! # Future-pointing cyclic Gram data -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

theorem gram_pair {n m : ℕ} (B : Mat n) (W : Fin m → Vec n) (x y : Vec m) :
    (gram B W).toBilin'Aux x y = B.toBilin'Aux ((Matrix.of W)ᵀ *ᵥ x) ((Matrix.of W)ᵀ *ᵥ y) := by
  rw [gram_eq]
  simpa only [transpose_transpose] using pairing_congr (B := B) (Matrix.of W)ᵀ x y

namespace Reflections

variable {B : Mat 4}

theorem future_pos (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) {x : Vec 4} (hx : B.toBilin'Aux x x = 0) {i : Fin 4}
    (hi' : 0 < B.toBilin'Aux (unitVec i) x) (j : Fin 4) :
    0 < B.toBilin'Aux (unitVec j) x := by
  have he (k : Fin 4) : 0 < B.toBilin'Aux (unitVec k) (unitVec k) := by
    rw [pairing_unitVec]
    exact hp _
  refine lt_of_le_of_ne (hi.future_pair hb (he i) (hn.units i j) ⟨hx.ge,hi'.le⟩) ?_
  intro h
  exact hi'.ne' ((pairing_symm hb _ _).trans (hi.radical hb (he j) hx.ge h.symm _))

def cyclic (t : ℝ) : Fin 4 → Vec 4 :=
  ![unitVec 0 + unitVec 1, unitVec 1 + unitVec 2, unitVec 2 + unitVec 3, unitVec 3 + t • unitVec 0]

theorem cyclic_nonneg {t : ℝ} (ht : 0 ≤ t) (i j : Fin 4) : 0 ≤ cyclic t i j := by
  fin_cases i
  · exact add_nonneg (unitVec_nonneg 0 j) (unitVec_nonneg 1 j)
  · exact add_nonneg (unitVec_nonneg 1 j) (unitVec_nonneg 2 j)
  · exact add_nonneg (unitVec_nonneg 2 j) (unitVec_nonneg 3 j)
  · exact add_nonneg (unitVec_nonneg 3 j) (mul_nonneg ht (unitVec_nonneg 0 j))

namespace Cycle

variable (P : Cycle B)

def W (i : Fin 4) := P.w i.val
def G := gram B P.W

theorem positive (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) (h0 : 0 < B.toBilin'Aux (unitVec 0) (P.w 0))
    (k : ℕ) (hk : k ≤ 4) (i : Fin 4) : 0 < B.toBilin'Aux (unitVec i) (P.w k) := by
  induction k generalizing i with
  | zero => exact future_pos hb hn hi hp (P.null hb _ hk) h0 i
  | succ k ih =>
    let j : Fin 4 := ⟨k,hk⟩
    have hstep := congrArg (B.toBilin'Aux (unitVec j)) (P.step j)
    rw [map_add, map_smul, smul_eq_mul, pairing_unitVec, ← P.height] at hstep
    have hp' := ih (by omega) j
    have h : 0 < B.toBilin'Aux (unitVec j) (P.w (k+1)) := by
      change 0 < B.toBilin'Aux (unitVec j) (P.w (j.val+1))
      change 0 < B.toBilin'Aux (unitVec j) (P.w j.val) at hp'
      linarith only [hstep, hp']
    exact future_pos hb hn hi hp (P.null hb _ hk) h i

theorem coefficients_pos (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) (h0 : 0 < B.toBilin'Aux (unitVec 0) (P.w 0))
    (i : Fin 4) : 0 < P.c i := by
  have h := P.positive hb hn hi hp h0 i.val i.isLt.le i
  exact pos_of_mul_pos_left (by rw [← P.height]; exact mul_pos (by norm_num) h) (hp i).le

theorem G_null (hb : B.IsSymm) (i : Fin 4) : P.G i i = 0 :=
  P.null hb i.val i.isLt.le

theorem G_nonneg (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) (h0 : 0 < B.toBilin'Aux (unitVec 0) (P.w 0)) :
    Nonnegative P.G := by
  have he : 0 < B.toBilin'Aux (unitVec 0) (unitVec 0) := by rw [pairing_unitVec]; exact hp _
  have hf (i : Fin 4) : Future B (unitVec 0) (P.W i) :=
    ⟨(P.G_null hb i).ge, (P.positive hb hn hi hp h0 i.val i.isLt.le 0).le⟩
  exact fun i j => hi.future_pair hb he (hf i) (hf j)

theorem G_pos (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) (h0 : 0 < B.toBilin'Aux (unitVec 0) (P.w 0)) :
    0 < P.G 0 1 := by
  have hw : P.w 1 = P.c 0 • unitVec 0 - P.w 0 := eq_sub_of_add_eq' (P.step 0)
  change 0 < B.toBilin'Aux (P.w 0) (P.w 1)
  rw [hw, map_sub, map_smul, smul_eq_mul, P.null hb 0 (by omega), sub_zero, pairing_symm hb]
  exact mul_pos (P.coefficients_pos hb hn hi hp h0 _) h0

theorem W_mul_cyclic (i : Fin 4) : (Matrix.of P.W)ᵀ *ᵥ cyclic P.t i = P.c i • unitVec i := by
  have he (k : Fin 4) : (Matrix.of P.W)ᵀ *ᵥ unitVec k = P.W k := by
    rw [unitVec, mulVec_single_one]
    rfl
  rw [← P.step]
  fin_cases i
  · change (Matrix.of P.W)ᵀ *ᵥ (unitVec 0 + unitVec 1) = _
    rw [mulVec_add, he, he]
    rfl
  · change (Matrix.of P.W)ᵀ *ᵥ (unitVec 1 + unitVec 2) = _
    rw [mulVec_add, he, he]
    rfl
  · change (Matrix.of P.W)ᵀ *ᵥ (unitVec 2 + unitVec 3) = _
    rw [mulVec_add, he, he]
    rfl
  · change (Matrix.of P.W)ᵀ *ᵥ (unitVec 3 + P.t • unitVec 0) = P.w 3 + P.w 4
    rw [mulVec_add, he, mulVec_smul, he, P.last]
    rfl

theorem cyclic_gram (i j : Fin 4) :
    gram P.G (cyclic P.t) i j = P.c i * P.c j * B i j := by
  rw [gram_apply, G, gram_pair, P.W_mul_cyclic, P.W_mul_cyclic]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pairing_unitVec, mul_assoc, mul_left_comm]

end Cycle
end Reflections
end HeineShephard.Planar
