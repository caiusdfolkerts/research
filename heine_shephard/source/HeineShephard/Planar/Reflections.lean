module

public import HeineShephard.Planar.ReflectionParameter

/-! # The four reflection steps and their cyclic null vectors -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar.Reflections

variable {B : Mat 4} {t : ℝ} {x : Vec 4}

def updated (t : ℝ) (x : Vec 4) (k : ℕ) : Vec 4 :=
  fun j => if j.val < k then t * x j else x j

theorem updated_step (t : ℝ) (x : Vec 4) (i : Fin 4) :
    updated t x i.val - updated t x (i.val + 1) = ((1-t)*x i) • unitVec i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [updated, unitVec]
    ring
  · have hc : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [updated, hc, unitVec, h]

theorem pairing_unitVec_left (B : Mat 4) (i : Fin 4) (x : Vec 4) :
    B.toBilin'Aux (unitVec i) x = ∑ j, B i j * x j := by
  rw [pairing_dot, unitVec, single_dotProduct, one_mul]
  rfl

theorem updated_pairing (hx : system B t *ᵥ x = 0) (i : Fin 4) :
    2 * B.toBilin'Aux (unitVec i) (updated t x i.val) = (1-t)*x i * B i i := by
  have he : ∑ j, system B t i j * x j = 0 := congrFun hx i
  rw [pairing_unitVec_left, mul_sum]
  have hs (j : Fin 4) :
      2 * (B i j * updated t x i.val j) =
        system B t i j * x j + if j = i then (1-t)*x i*B i i else 0 := by
    by_cases h : j = i
    · subst j
      simp [updated, system_apply]
      ring
    · simp only [system_apply, updated, ite_eq_right h, add_zero, Fin.lt_def]
      split <;> ring
  simp_rw [hs, sum_add_distrib, he, zero_add, sum_ite_eq', mem_univ, ite_true]

structure Cycle (B : Mat 4) where
  t : ℝ
  pos : 0 < t
  lt : t < 1
  w : ℕ → Vec 4
  c : Vec 4
  ne : w 0 ≠ 0
  last : w 4 = t • w 0
  step : ∀ i : Fin 4, w i.val + w (i.val+1) = c i • unitVec i
  height : ∀ i : Fin 4, 2 * B.toBilin'Aux (unitVec i) (w i.val) = c i * B i i

theorem cycle_exists (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hne : B.det ≠ 0) (hp : ∀ i, 0 < B i i) : Nonempty (Cycle B) := by
  obtain ⟨t,ht,ht',x,hx,he⟩ := parameter hb hn hi hne hp
  let w (k : ℕ) := ((-1:ℝ)^k) • updated t x k
  let c (i : Fin 4) := (-1:ℝ)^i.val * ((1-t)*x i)
  have hw : w 0 = x := by funext j; simp [w, updated]
  refine ⟨⟨t,ht,ht',w,c,hw ▸ hx,?_,?_,?_⟩⟩
  · rw [hw]
    funext j
    norm_num [w, updated, j.isLt]
  · intro i
    simp only [w, pow_succ, mul_neg_one, neg_smul, ← sub_eq_add_neg,
      ← smul_sub, updated_step, smul_smul, c]
  · intro i
    rw [show w i.val = ((-1:ℝ)^i.val) • updated t x i.val from rfl,
      map_smul, smul_eq_mul, mul_left_comm, updated_pairing he]
    unfold c
    ring

namespace Cycle

variable (P : Cycle B)

def neg : Cycle B where
  t := P.t
  pos := P.pos
  lt := P.lt
  w i := -P.w i
  c i := -P.c i
  ne := neg_ne_zero.mpr P.ne
  last := by rw [P.last, smul_neg]
  step i := by rw [← neg_add, P.step, neg_smul]
  height i := by rw [map_neg, mul_neg, P.height, neg_mul]

theorem square_step (hb : B.IsSymm) (i : Fin 4) :
    B.toBilin'Aux (P.w (i.val+1)) (P.w (i.val+1)) =
      B.toBilin'Aux (P.w i.val) (P.w i.val) := by
  have hw : P.w (i.val+1) = P.c i • unitVec i - P.w i.val :=
    eq_sub_of_add_eq' (P.step i)
  rw [hw]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    pairing_symm hb (P.w i.val) (unitVec i), pairing_unitVec]
  linarith only [congrArg (fun a : ℝ => P.c i * a) (P.height i)]

theorem null (hb : B.IsSymm) (k : ℕ) (hk : k ≤ 4) :
    B.toBilin'Aux (P.w k) (P.w k) = 0 := by
  have he (j : ℕ) (hj : j ≤ 4) :
      B.toBilin'Aux (P.w j) (P.w j) = B.toBilin'Aux (P.w 0) (P.w 0) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (P.square_step hb ⟨j,hj⟩).trans (ih (by omega))
  have ht := he 4 le_rfl
  rw [P.last] at ht
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at ht
  rw [he k hk]
  apply eq_zero_of_ne_zero_of_mul_left_eq_zero (x := 1 - P.t^2)
  · nlinarith only [P.pos, P.lt, mul_pos P.pos (sub_pos.mpr P.lt)]
  · linarith only [ht]

include P in
theorem orient (hb : B.IsSymm) (hi : IndexOne B) (hne : B.det ≠ 0)
    (hp : ∀ i, 0 < B i i) :
    ∃ Q : Cycle B, 0 < B.toBilin'Aux (unitVec 0) (Q.w 0) := by
  have h0 : 0 < B.toBilin'Aux (unitVec 0) (unitVec 0) := by rw [pairing_unitVec]; exact hp _
  have hz : B.toBilin'Aux (unitVec 0) (P.w 0) ≠ 0 := by
    intro ho
    have hr := hi.radical hb h0 (P.null hb 0 (by decide)).ge ho
    apply hne
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨P.w 0, P.ne, funext fun i => ?_⟩
    exact ((pairing_unitVec_left B i (P.w 0)).symm.trans
      ((pairing_symm hb _ _).trans (hr _)))
  rcases lt_or_gt_of_ne hz with h | h
  · exact ⟨P.neg, by change 0 < B.toBilin'Aux _ (-P.w 0); rw [map_neg]; exact neg_pos.mpr h⟩
  · exact ⟨P,h⟩

end Cycle
end HeineShephard.Planar.Reflections
