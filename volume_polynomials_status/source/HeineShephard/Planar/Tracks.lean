module

public import HeineShephard.Planar.Gram
public import Mathlib.Order.Fin.Basic

/-! # Ordered slopes and their gaps

A track consists of horizontal lengths and slopes in increasing order.
On the upper track we measure horizontal lengths to the left. Thus
both tracks run in boundary order and both cumulative lengths increase.
The cut after edge u has state the total length through u.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace HeineShephard.Planar

variable {n l : ℕ} {m : Vec n}

structure Track (m : Vec n) (l : ℕ) where
  a : Fin (l+1) → Vec n
  r : Vec (l+1)
  nonneg : ∀ u i, 0 ≤ a u i
  total : ∀ i, ∑ u, a u i = m i
  mono : Monotone r

namespace Track

def gap (r : Vec (l+1)) (u : Fin l) := r u.succ - r u.castSucc

def tailMass (w : Vec l) (i : Fin (l+1)) :=
  ∑ u, if i ≤ u.castSucc then w u else 0

theorem tailMass_last (w : Vec l) : tailMass w (Fin.last l) = 0 := by
  apply sum_eq_zero
  intro u _
  rw [ite_eq_right (show ¬Fin.last l ≤ u.castSucc from not_le.mpr (Fin.castSucc_lt_last u))]

theorem tailMass_step (w : Vec l) (u : Fin l) :
    tailMass w u.castSucc - tailMass w u.succ = w u := by
  unfold tailMass
  rw [← sum_sub_distrib, Fintype.sum_eq_single u]
  · simp
  · intro t ht
    rcases lt_or_gt_of_ne ht with h | h
    · simp [h.not_ge, h.not_gt]
    · simp [h.le, h]

theorem tailMass_gap (r : Vec (l+1)) (i : Fin (l+1)) :
    tailMass (gap r) i = r (Fin.last l) - r i := by
  induction i using Fin.reverseInduction with
  | last => rw [tailMass_last, sub_self]
  | cast u ih =>
    have h := tailMass_step (gap r) u
    rw [ih, gap] at h
    linarith

/-- The distance between two slopes counts exactly the gaps separating them. -/
theorem abs_sub_eq_sum_cuts (r : Vec (l+1)) (hr : Monotone r)
    (i j : Fin (l+1)) :
    |r i - r j| = ∑ u : Fin l, gap r u *
      ((if i ≤ u.castSucc then (1 : ℝ) else 0) * (if j ≤ u.castSucc then 0 else 1) +
       (if j ≤ u.castSucc then 1 else 0) * (if i ≤ u.castSucc then 0 else 1)) := by
  rcases le_total i j with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (hr h))]
    calc
      _ = tailMass (gap r) i - tailMass (gap r) j := by rw [tailMass_gap, tailMass_gap]; ring
      _ = _ := by
        unfold tailMass
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro u _
        by_cases hj : j ≤ u.castSucc
        · simp [hj, h.trans hj]
        · by_cases hi : i ≤ u.castSucc <;> simp [hj, hi]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hr h))]
    calc
      _ = tailMass (gap r) j - tailMass (gap r) i := by rw [tailMass_gap, tailMass_gap]; ring
      _ = _ := by
        unfold tailMass
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro u _
        by_cases hi : i ≤ u.castSucc
        · simp [hi, h.trans hi]
        · by_cases hj : j ≤ u.castSucc <;> simp [hj, hi]

variable (T : Track m l)

def cum (u : Fin l) (i : Fin n) : ℝ := ∑ j, if j ≤ u.castSucc then T.a j i else 0

def weight (u : Fin l) : ℝ := gap T.r u / 2

def rise (i : Fin n) : ℝ := ∑ j, T.a j i * T.r j

def distanceSum (i j : Fin n) : ℝ := ∑ u, ∑ v, T.a u i * T.a v j * |T.r u - T.r v|

theorem weight_nonneg (u : Fin l) : 0 ≤ T.weight u :=
  div_nonneg (sub_nonneg.mpr (T.mono (Fin.castSucc_le_succ u))) (by norm_num)

theorem cum_box (u : Fin l) (i : Fin n) : 0 ≤ T.cum u i ∧ T.cum u i ≤ m i := by
  constructor
  · apply sum_nonneg
    intro j _
    split
    · apply T.nonneg
    · exact le_rfl
  · rw [← T.total i]
    apply sum_le_sum
    intro j _
    split
    · exact le_rfl
    · apply T.nonneg

theorem cum_inc {u v : Fin l} (h : u < v) (i : Fin n) : T.cum u i ≤ T.cum v i := by
  apply sum_le_sum
  intro j _
  by_cases hu : j ≤ u.castSucc
  · simp [hu, hu.trans (Fin.castSucc_le_castSucc_iff.mpr h.le)]
  · by_cases hv : j ≤ v.castSucc <;> simp [hu, hv, T.nonneg]

theorem rise_eq (i : Fin n) :
    T.rise i = T.r (Fin.last l) * m i - 2 * ∑ u, T.weight u * T.cum u i := by
  unfold rise
  calc
    _ = ∑ j, (T.r (Fin.last l) * T.a j i - T.a j i * tailMass (gap T.r) j) := by
      apply sum_congr rfl
      intro j _
      rw [tailMass_gap]
      ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, T.total]
      congr 1
      unfold tailMass
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      unfold weight cum
      rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_sum]
      apply sum_congr rfl
      intro j _
      split <;> ring

private theorem H_cum (u : Fin l) (i j : Fin n) :
    H m (T.cum u) i j =
      ∑ a, ∑ b, T.a a i * T.a b j *
      ((if a ≤ u.castSucc then (1 : ℝ) else 0) * (if b ≤ u.castSucc then 0 else 1) +
       (if b ≤ u.castSucc then 1 else 0) * (if a ≤ u.castSucc then 0 else 1)) := by
  unfold H cum
  rw [← T.total i, ← T.total j, ← sum_sub_distrib, ← sum_sub_distrib,
    mul_comm (∑ x, if x ≤ u.castSucc then T.a x j else 0), sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  split_ifs <;> ring

/-- Lemma 3.3 for one track, expressed with finite slope gaps. -/
theorem distanceSum_eq (i j : Fin n) :
    T.distanceSum i j = 2 * ∑ u, T.weight u * H m (T.cum u) i j := by
  unfold distanceSum
  simp_rw [abs_sub_eq_sum_cuts T.r T.mono, mul_sum]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [T.H_cum]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  unfold weight
  ring

/-- Realize one monotone list as a track. The endpoint slopes of the two
tracks will be chosen to ensure the vertical components balance. -/
theorem ofStates (hm : ∀ i, 0 ≤ m i) (z : Fin l → Vec n) (w : Vec l) (C : ℝ)
    (hw : ∀ u, 0 ≤ w u) (hbox : ∀ u i, 0 ≤ z u i ∧ z u i ≤ m i)
    (hinc : ∀ u v, u < v → ∀ i, z u i ≤ z v i) :
    ∃ T : Track m l, T.weight = w ∧ T.cum = z ∧ T.r (Fin.last l) = C := by
  let top : Fin (l+1) → Vec n := Fin.snoc z m
  let bot : Fin (l+1) → Vec n := Fin.cons 0 z
  let a (u : Fin (l+1)) (i : Fin n) := top u i - bot u i
  let r (u : Fin (l+1)) := C - 2 * tailMass w u
  have ha (u : Fin (l+1)) (i : Fin n) : 0 ≤ a u i := by
    apply sub_nonneg.mpr
    cases u using Fin.cases with
    | zero =>
      have h (v : Fin (l+1)) : 0 ≤ top v i := by
        cases v using Fin.lastCases with
        | last => simpa only [top, Fin.snoc_last] using hm i
        | cast v => simpa only [top, Fin.snoc_castSucc] using (hbox v i).1
      simpa [bot] using h 0
    | succ u =>
      have h (v : Fin (l+1)) (huv : u.castSucc < v) : z u i ≤ top v i := by
        cases v using Fin.lastCases with
        | last => simpa only [top, Fin.snoc_last] using (hbox u i).2
        | cast v => simpa only [top, Fin.snoc_castSucc] using hinc u v (Fin.castSucc_lt_castSucc_iff.mp huv) i
      simpa only [bot, Fin.cons_succ] using h u.succ Fin.castSucc_lt_succ
  have htot (i : Fin n) : ∑ u, a u i = m i := by
    unfold a
    rw [sum_sub_distrib, Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (fun u => bot u i)]
    simp [top, bot]
  have hr (u : Fin l) : gap r u = 2 * w u := by
    unfold gap r
    linarith [tailMass_step w u]
  have hmono : Monotone r := by
    apply Fin.monotone_iff_le_succ.mpr
    intro u
    have h := hr u
    unfold gap at h
    linarith [hw u]
  refine ⟨⟨a, r, ha, htot, hmono⟩, ?_, ?_, ?_⟩
  · funext u
    change gap r u / 2 = w u
    rw [hr]
    ring
  · funext u i
    change (∑ j, if j ≤ u.castSucc then a j i else 0) = z u i
    have iteSub (P : Prop) [Decidable P] (a b : ℝ) :
        (if P then a-b else 0) = (if P then a else 0) - (if P then b else 0) := by
      split <;> simp
    simp_rw [a, iteSub]
    rw [sum_sub_distrib, Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (fun j => if j ≤ u.castSucc then bot j i else 0)]
    simp only [top, bot, Fin.snoc_castSucc, Fin.castSucc_le_castSucc_iff,
      Fin.snoc_last, ite_eq_right (not_le.mpr (Fin.castSucc_lt_last u)),
      Fin.cons_zero, Pi.zero_apply, ite_self, Fin.cons_succ,
      Fin.succ_le_castSucc_iff, add_zero, zero_add]
    rw [← sum_sub_distrib, Fintype.sum_eq_single u]
    · simp
    · intro t ht
      rcases lt_or_gt_of_ne ht with h | h
      · simp [h, h.le]
      · simp [h.not_ge, h.not_gt]
  · change C - 2 * tailMass w (Fin.last l) = C
    rw [tailMass_last, mul_zero, sub_zero]

end Track
end HeineShephard.Planar
