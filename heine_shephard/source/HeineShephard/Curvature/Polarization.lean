module

public import HeineShephard.Curvature.CoefficientBounds
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Finite differences in the proof of Theorem 4.2

At a multi-index of full degree, the product of the forward differences
extracts the ordinary coefficient times the product of the factorials.
The absolute sum of the normalized weights is bounded by 2^d.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature.Difference

open Finset MvPolynomial VolumePolynomials

variable {n d : ℕ}

def factor (a b : ℕ) : ℝ := (-1 : ℝ) ^ (a - b) * a.choose b

theorem univariate (a m : ℕ) :
    ∑ b ∈ range (a + 1), factor a b * (b : ℝ) ^ m =
      (fwdDiff (1 : ℝ))^[a] (fun x => x ^ m) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp [factor, zsmul_eq_mul, nsmul_eq_mul]

theorem diagonal (a : ℕ) :
    ∑ b ∈ range (a + 1), factor a b * (b : ℝ) ^ a = a.factorial := by
  rw [univariate, fwdDiff_iter_eq_factorial]
  simp

theorem vanishes {a m : ℕ} (hm : m < a) :
    ∑ b ∈ range (a + 1), factor a b * (b : ℝ) ^ m = 0 := by
  rw [univariate, fwdDiff_iter_pow_eq_zero_of_lt hm, Pi.zero_apply]

def grid (a : Fin n →₀ ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i => range (a i + 1)

theorem mem_grid {a : Fin n →₀ ℕ} {b : Fin n → ℕ} :
    b ∈ grid a ↔ ∀ i, b i ≤ a i := by
  simp only [grid, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]

def weight (a : Fin n →₀ ℕ) (b : Fin n → ℕ) : ℝ := ∏ i, factor (a i) (b i)

def factorial (a : Fin n →₀ ℕ) : ℝ := ∏ i, ((a i).factorial : ℝ)

theorem factorial_ge (a : Fin n →₀ ℕ) : 1 ≤ factorial a :=
  Finset.one_le_prod₀ (fun i _ => by exact_mod_cast Nat.factorial_pos (a i))

theorem weight_eq {a : Fin n →₀ ℕ} (ha : ∑ i, a i = d) {b} (hb : b ∈ grid a) :
    weight a b = (-1 : ℝ) ^ (d - ∑ i, b i) * ∏ i, ((a i).choose (b i) : ℝ) := by
  rw [weight, ← ha, ← sum_tsub_distrib _ (fun i _ => mem_grid.mp hb i), ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  rfl

theorem monomial_weight {a m : Fin n →₀ ℕ} (h : ∑ i, a i = ∑ i, m i) :
    (∑ b ∈ grid a, weight a b * ∏ i, (b i : ℝ) ^ (m i)) =
      if m = a then factorial a else 0 := by
  simp only [weight, grid, ← prod_mul_distrib]
  rw [← prod_univ_sum (fun i => range (a i + 1))
    (fun i b => factor (a i) b * (b : ℝ) ^ (m i))]
  split
  next he =>
    rw [he]
    exact Finset.prod_congr rfl fun i _ => diagonal _
  next hne =>
    have hl : ∃ i, m i < a i := by
      by_contra! hn
      have he := (sum_eq_sum_iff_of_le (fun i _ => hn i)).mp h
      exact hne (Finsupp.ext fun i => (he i (mem_univ _)).symm)
    obtain ⟨i,hi⟩ := hl
    exact prod_eq_zero (mem_univ i) (vanishes hi)

theorem sum_weight_eval {a : Fin n →₀ ℕ} (ha : ∑ i, a i = d)
    {Q : MvPolynomial (Fin n) ℝ} (hQ : Q.IsHomogeneous d) :
    (∑ b ∈ grid a, weight a b * eval (fun i => (b i : ℝ)) Q) =
      factorial a * Q.coeff a := by
  have he (b : Fin n → ℕ) : eval (fun i => (b i : ℝ)) Q =
      ∑ m ∈ Q.support, Q.coeff m * ∏ i, (b i : ℝ) ^ (m i) := by
    conv_lhs => rw [Q.as_sum, map_sum]
    exact sum_congr rfl fun _ _ => by
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp_rw [he, Finset.mul_sum, mul_left_comm (weight a _)]
  rw [sum_comm]
  calc
    _ = ∑ m ∈ Q.support, Q.coeff m * (if m = a then factorial a else 0) := by
      apply sum_congr rfl
      intro m hm
      have hd : ∑ i, m i = d := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact hQ (mem_support_iff.mp hm)
      rw [← Finset.mul_sum, monomial_weight (ha.trans hd.symm)]
    _ = _ := by
      by_cases hs : a ∈ Q.support
      · simp [hs, mul_comm]
      · simp [hs, notMem_support_iff.mp hs]

/-- The full multivariate coefficient identity printed after Theorem 4.2. -/
theorem coefficient {a : Fin n →₀ ℕ} (ha : ∑ i, a i = d)
    {Q : MvPolynomial (Fin n) ℝ} (hQ : Q.IsHomogeneous d) :
    Q.coeff a = (1 / ∏ i, ((a i).factorial : ℝ)) * ∑ b ∈ grid a,
      (-1 : ℝ) ^ (d - ∑ i, b i) * (∏ i, ((a i).choose (b i) : ℝ)) *
        eval (fun i => (b i : ℝ)) Q := by
  change Q.coeff a = 1 / factorial a * _
  have hf := lt_of_lt_of_le zero_lt_one (factorial_ge a)
  rw [one_div]
  refine (inv_mul_cancel_left₀ hf.ne' (Q.coeff a)).symm.trans ?_
  rw [← sum_weight_eval ha hQ]
  congr 1
  apply sum_congr rfl
  intro b hb
  rw [weight_eq ha hb]

theorem abs_sum_factor (a : ℕ) :
    ∑ b ∈ range (a + 1), |factor a b| = (2 : ℝ) ^ a := by
  simp only [factor, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  exact_mod_cast Nat.sum_range_choose a

theorem abs_sum_weight {a : Fin n →₀ ℕ} (ha : ∑ i, a i = d) :
    ∑ b ∈ grid a, |weight a b| = (2 : ℝ) ^ d := by
  simp only [weight, grid, abs_prod]
  rw [← prod_univ_sum (fun i => range (a i + 1)) (fun i b => |factor (a i) b|)]
  simp_rw [abs_sum_factor, prod_pow_eq_pow_sum, ha]

theorem abs_sum_normalized {a : Fin n →₀ ℕ} (ha : ∑ i, a i = d) :
    ∑ b ∈ grid a, |(1 / factorial a) * weight a b| ≤ (2 : ℝ) ^ d := by
  have hf := factorial_ge a
  have hf' := lt_of_lt_of_le zero_lt_one hf
  simp only [abs_mul, abs_of_pos (one_div_pos.mpr hf'), ← Finset.mul_sum, abs_sum_weight ha]
  exact mul_le_of_le_one_left (by positivity) (one_div_le_one_div_of_le zero_lt_one hf
    |>.trans (by simp))

theorem coefficient_bound {a : Fin n →₀ ℕ} (ha : ∑ i, a i = d)
    {Q : MvPolynomial (Fin n) ℝ} (hQ : Q.IsHomogeneous d)
    {δ : ℝ} (h : ∀ b ∈ grid a, |eval (fun i => (b i : ℝ)) Q| ≤ δ) :
    |Q.coeff a| ≤ (2 : ℝ) ^ d * δ := by
  have hf := factorial_ge a
  calc
    _ ≤ |factorial a * Q.coeff a| := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le zero_lt_one hf)]
      exact le_mul_of_one_le_left (abs_nonneg _) hf
    _ ≤ ∑ b ∈ grid a, |weight a b| * δ := by
      rw [← sum_weight_eval ha hQ]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h b hb) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, abs_sum_weight ha]

end HeineShephard.Curvature.Difference
