module

public import HeineShephard.Arithmetic.Optimum
public import Mathlib.Order.Interval.Finset.Nat

/-! The two energies of a finite law. For integer locations, they
are exactly the path area and the sum of squares of its increments. -/

@[expose] public section
noncomputable section
open Finset

namespace HeineShephard.Arithmetic.Shear

def tent (x : ℝ) := max (1 - |x|) 0

theorem tent_eq (x : ℝ) : tent x = (|x+1| + |x-1|)/2 - |x| := by
  simp only [tent, abs_eq_max_neg]
  grind

variable {ι : Type} [Fintype ι]

def spacing (w t u : ι → ℝ) := ∑ i, ∑ j, w i * w j * |t i - u j|

def energy (w t : ι → ℝ) := spacing w t t

def collision (w t : ι → ℝ) := ∑ i, ∑ j, w i * w j * tent (t i - t j)

def Law (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def cumulative (w : ι → ℝ) (t : ι → ℕ) : Vertices :=
  fun k => ∑ i, if t i < k then w i else 0

theorem cumulative_step (w : ι → ℝ) (t : ι → ℕ) (k : ℕ) :
    step (cumulative w t) k = ∑ i, if t i = k then w i else 0 := by
  rw [step,cumulative,cumulative,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

variable {w : ι → ℝ} {n : ℕ} {t : ι → ℕ}

theorem Law.complement (hw : Law w) (t : ι → ℕ) (k : ℕ) :
    1 - cumulative w t k = ∑ i, if k ≤ t i then w i else 0 := by
  rw [← hw.2,cumulative,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

theorem Law.path (hw : Law w) (ht : ∀ i, t i < n) : Path n (cumulative w t) := by
  refine ⟨by simp [cumulative],by simp [cumulative,ht,hw.2],?_⟩
  intro k _
  rw [cumulative_step]
  exact sum_nonneg fun i _ => by split <;> simp [hw.1 i]

theorem tent_nat (i j : ℕ) :
    tent ((i:ℝ) - j) = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h|h|h
  · have h' : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [ite_eq_right h.ne, tent, abs_of_nonpos (by linarith),max_eq_right (by linarith)]
  · simp [h,tent]
  · have h' : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [ite_eq_right h.ne', tent, abs_of_nonneg (by linarith),max_eq_right (by linarith)]

theorem crossing_count (i j : ℕ) (hj : j < n) :
    (∑ k ∈ range n, if i < k ∧ k ≤ j then (1:ℝ) else 0) = ↑(j-i) := by
  rw [sum_boole]
  have h : (range n).filter (fun k => i < k ∧ k ≤ j) = Ioc i j := by
    ext k
    simp only [mem_filter,mem_range,mem_Ioc]
    omega
  rw [h,Nat.card_Ioc]

theorem distance_cuts (i j : ℕ) (hi : i < n) (hj : j < n) :
    |(i:ℝ)-j| = ∑ k ∈ range n,
       ((if i < k ∧ k ≤ j then (1:ℝ) else 0) + (if j < k ∧ k ≤ i then 1 else 0)) := by
  rw [sum_add_distrib,crossing_count i j hj,crossing_count j i hi]
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    ring

theorem permute (f : ι → ι → ℕ → ℝ) :
    (∑ i, ∑ j, ∑ k ∈ range n, f i j k) = ∑ k ∈ range n, ∑ i, ∑ j, f i j k := by
  simp_rw [show ∀ i, (∑ j, ∑ k ∈ range n, f i j k) =
      ∑ k ∈ range n, ∑ j, f i j k from fun _ => sum_comm]
  exact sum_comm

theorem collision_nat (w : ι → ℝ) (ht : ∀ i, t i < n) :
    collision w (fun i => (t i:ℝ)) = kinetic n (cumulative w t) := by
  have h (i j : ι) : tent ((t i:ℝ) - t j) =
      ∑ k ∈ range n, if t i = k ∧ t j = k then (1:ℝ) else 0 := by
    rw [tent_nat]
    simp [ite_and,ht,eq_comm]
  unfold collision kinetic
  simp_rw [h,mul_sum]
  rw [permute]
  apply sum_congr rfl
  intro k _
  rw [cumulative_step,sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp_all

theorem energy_nat (hw : Law w) (ht : ∀ i, t i < n) :
    energy w (fun i => (t i:ℝ)) = 2 * massArea n (cumulative w t) := by
  unfold energy spacing massArea
  simp_rw [fun i j => distance_cuts (t i) (t j) (ht i) (ht j),mul_sum]
  rw [permute]
  apply sum_congr rfl
  intro k _
  rw [two_mul,hw.complement,cumulative]
  conv_rhs => rhs; rw [mul_comm]
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : t i < k <;> by_cases hj : t j < k <;>
    simp [hi,hj,mul_comm,show (k ≤ t i) = (¬ t i < k) by simp,
      show (k ≤ t j) = (¬ t j < k) by simp]

theorem Optimal.integer_bound {m : ℕ} {l : ℝ} {u : Vertices} (ho : Optimal m l u)
    (hw : Law w) (s : ι → ℤ) :
    2 * score m l u ≤ collision w (fun i => s i) + l * energy w (fun i => s i) := by
  let b : ℤ := ∑ i, |s i|
  have hb (i : ι) : 0 ≤ s i + b := by
    have h : |s i| ≤ b := single_le_sum (f := fun j => |s j|)
      (fun j _ => abs_nonneg _) (mem_univ i)
    linarith [neg_le_abs (s i)]
  let t : ι → ℕ := fun i => (s i + b).toNat
  let n : ℕ := (∑ i, t i) + 1
  have ht (i : ι) : t i < n :=
    Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hs (i j : ι) : (s i:ℝ) - s j = (t i:ℝ) - t j := by
    have he (i : ι) : (t i : ℝ) = (s i:ℝ) + (b:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hb i)
    rw [he,he]
    ring
  unfold collision energy spacing
  simp_rw [hs]
  change _ ≤ collision w (fun i => (t i:ℝ)) + l * energy w (fun i => (t i:ℝ))
  rw [collision_nat w ht, energy_nat hw ht]
  have h := ho.lower _ _ (hw.path ht)
  unfold score at h ⊢
  linarith

end HeineShephard.Arithmetic.Shear
