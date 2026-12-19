module

public import HeineShephard.Curvature.TracePlane
public import HeineShephard.Curvature.Concentration

/-!
# Averaging the weight over a stabilizer

Cyclicity of the trace reduces a double stabilizer translate to a pair
of Haar changes of variables. The affine trace of a representative then
produces a polynomial of degree at most k in the top left entry.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Matrix.OrthogonalGroup Polynomial
open scoped RealInnerProductSpace

variable {d : ℕ}

def cosetWeight (k : ℕ) (U : Rotation (d + 1)) : ℝ :=
  ∫ B : Rotation d, peak (U * tail d B) ^ k ∂haar d

theorem cosetWeight_eq (k : ℕ) {U V : Rotation (d + 1)}
    (h : U.val 0 0 = V.val 0 0) : cosetWeight k U = cosetWeight k V := by
  obtain ⟨A, B, rfl⟩ := double_coset h
  let f := fun W : Rotation d => peak (V * tail d W) ^ k
  have he (W : Rotation d) :
      peak (tail d A * V * tail d B * tail d W) ^ k = f (B * W * A) := by
    rw [mul_assoc, mul_assoc, peak_comm, mul_assoc, mul_assoc]
    unfold f
    rw [map_mul, map_mul, mul_assoc]
  unfold cosetWeight
  simp_rw [he]
  rw [integral_mul_left_eq_self (μ := haar d) (fun W => f (W * A)) B,
    integral_mul_right_eq_self]

def binomWeight (j : Fin d) (k i : ℕ) (B : Rotation d) : ℝ :=
  (slope j B / (d + 1 : ℕ)) ^ i * (1 + intercept j B / (d + 1 : ℕ)) ^ (k - i) * k.choose i

@[fun_prop]
theorem continuous_binomWeight (j : Fin d) (k i : ℕ) : Continuous (binomWeight j k i) := by
  unfold binomWeight
  fun_prop

def cosetPolynomial (j : Fin d) (k : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (k + 1), C (∫ B, binomWeight j k i B ∂haar d) * X ^ i

theorem cosetPolynomial_degree (j : Fin d) (k : ℕ) :
    (cosetPolynomial j k).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add, natDegree_X_pow]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

theorem cosetPolynomial_eval (j : Fin d) (k : ℕ) (z : ℝ) :
    (cosetPolynomial j k).eval z =
      ∫ B : Rotation d, (1 + (intercept j B + slope j B * z) / (d + 1 : ℕ)) ^ k ∂haar d := by
  have he (B : Rotation d) :
      (1 + (intercept j B + slope j B * z) / (d + 1 : ℕ)) ^ k =
        ∑ i ∈ Finset.range (k + 1), binomWeight j k i B * z ^ i := by
    rw [show 1 + (intercept j B + slope j B * z) / (d + 1 : ℕ) =
      (slope j B / (d + 1 : ℕ)) * z + (1 + intercept j B / (d + 1 : ℕ)) by ring,
      add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, binomWeight]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_haar (by fun_prop))]
  simp only [cosetPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    integral_mul_const]

theorem cosetWeight_polynomial (j : Fin d) (k : ℕ) (U : Rotation (d + 1)) :
    cosetWeight k U = (cosetPolynomial j k).eval (U.val 0 0) := by
  have hu : |U.val 0 0| ≤ 1 := by
    rw [← column_action]
    exact abs_coordinate_le _ _
  let hw := perp_length hu
  let V := planeRotation (Fin.succ_ne_zero j).symm hw
  have hV : U.val 0 0 = V.val 0 0 := (planeRotation_entry _ _).symm
  rw [cosetWeight_eq k hV, cosetPolynomial_eval, cosetWeight]
  simp only [V, peak, trace_plane_tail]

end HeineShephard.Curvature
