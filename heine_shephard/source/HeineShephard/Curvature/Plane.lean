module

public import HeineShephard.Curvature.Directions
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Even polynomial restriction to a great circle

A polynomial of total degree at most k restricted to a fixed two-plane
and averaged over the sign of the second coordinate agrees on the unit
circle with a single-variable polynomial of degree at most k.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open Polynomial Metric
open scoped RealInnerProductSpace

variable {d k : ℕ} {a b : Fin d}

def axis (a : Fin d) : Sphere d :=
  ⟨EuclideanSpace.single a 1, by simp⟩

def plane (a b : Fin d) (z w : ℝ) : Euclid d :=
  EuclideanSpace.single a z + EuclideanSpace.single b w

theorem plane_left (hab : a ≠ b) (z w : ℝ) : plane a b z w a = z := by
  simp [plane, hab]

theorem plane_right (hab : a ≠ b) (z w : ℝ) : plane a b z w b = w := by
  simp [plane, hab.symm]

theorem plane_else {i : Fin d} (hia : i ≠ a) (hib : i ≠ b) (z w : ℝ) :
    plane a b z w i = 0 := by
  simp [plane, hia, hib]

theorem inner_axis (a : Fin d) (v : Euclid d) : ⟪(axis a).val, v⟫ = v a := by
  simp [axis, EuclideanSpace.inner_single_left]

theorem abs_coordinate_le (u : Sphere d) (a : Fin d) : |u.val a| ≤ 1 := by
  simpa [norm_eq_of_mem_sphere u] using PiLp.norm_apply_le u.val a

theorem plane_unit (hab : a ≠ b) {z w : ℝ} (h : z ^ 2 + w ^ 2 = 1) :
    plane a b z w ∈ Sphere d := by
  rw [mem_sphere_zero_iff_norm]
  have he : ‖plane a b z w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [plane]
    rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      plane_left hab, plane_right hab]
    simpa only [starRingEnd_apply, star_trivial, sq] using h
  nlinarith [norm_nonneg (plane a b z w)]

theorem perp_length {z : ℝ} (hz : |z| ≤ 1) : z ^ 2 + Real.sqrt (1 - z ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by nlinarith [sq_abs z, abs_nonneg z])]
  ring

theorem exists_rotation (u v : Sphere d) :
    ∃ A : Euclid d ≃ₗᵢ[ℝ] Euclid d, A u.val = v.val :=
  ⟨_, Submodule.reflection_sub ((norm_eq_of_mem_sphere u).trans (norm_eq_of_mem_sphere v).symm)⟩

theorem exists_rotation_fixing {x : Euclid d} (u v : Sphere d)
    (h : ⟪x, u.val⟫ = ⟪x, v.val⟫) :
    ∃ A : Euclid d ≃ₗᵢ[ℝ] Euclid d, A x = x ∧ A u.val = v.val := by
  refine ⟨(ℝ ∙ (u.val - v.val))ᗮ.reflection, ?_,
    Submodule.reflection_sub ((norm_eq_of_mem_sphere u).trans (norm_eq_of_mem_sphere v).symm)⟩
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, h, sub_self]

def residual (a b : Fin d) (m : Fin d →₀ ℕ) : ℝ :=
  ∏ i ∈ (Finset.univ.erase a).erase b, (0 : ℝ) ^ m i

theorem plane_prod (hab : a ≠ b) (m : Fin d →₀ ℕ) (z w : ℝ) :
    (∏ i, plane a b z w i ^ m i) = z ^ m a * (w ^ m b * residual a b m) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    plane_left hab, plane_right hab]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [plane_else (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1]

def evenTerm (a b : Fin d) (m : Fin d →₀ ℕ) (c : ℝ) : ℝ[X] :=
  if Even (m b) then C (c * residual a b m) * (X ^ m a * (1 - X ^ 2) ^ (m b / 2)) else 0

theorem evenTerm_eval (hab : a ≠ b) (m : Fin d →₀ ℕ) (c z w : ℝ)
    (hw : z ^ 2 + w ^ 2 = 1) :
    (evenTerm a b m c).eval z =
      (MvPolynomial.eval (plane a b z w) (MvPolynomial.monomial m c) +
       MvPolynomial.eval (plane a b z (-w)) (MvPolynomial.monomial m c)) / 2 := by
  simp only [MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), plane_prod hab]
  unfold evenTerm
  split
  next h =>
    rw [h.neg_pow, eval_mul, eval_C, eval_mul, eval_pow, eval_X, eval_pow, eval_sub,
      eval_one, eval_pow, eval_X, ← eq_sub_of_add_eq' hw, ← pow_mul,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp h)]
    ring
  next h =>
    rw [(Nat.not_even_iff_odd.mp h).neg_pow, eval_zero]
    ring

theorem evenTerm_degree (a b : Fin d) (m : Fin d →₀ ℕ) (c : ℝ) :
    (evenTerm a b m c).natDegree ≤ m a + m b := by
  unfold evenTerm
  split
  next h =>
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow, natDegree_pow]
    have he : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := natDegree_sub_le _ _ |>.trans (by simp)
    have hh : m b / 2 * 2 = m b := Nat.div_mul_cancel (even_iff_two_dvd.mp h)
    exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ he).trans hh.le) _
  next => simp

theorem plane_restriction (hab : a ≠ b) (p : MvPolynomial (Fin d) ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ p.totalDegree ∧
      ∀ z w : ℝ, z ^ 2 + w ^ 2 = 1 → q.eval z =
        (MvPolynomial.eval (plane a b z w) p + MvPolynomial.eval (plane a b z (-w)) p) / 2 := by
  refine ⟨∑ m ∈ p.support, evenTerm a b m (p.coeff m), ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro m hm
    refine (evenTerm_degree a b m _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    omega
  · intro z w hw
    rw [eval_finsetSum]
    simp_rw [evenTerm_eval hab _ _ z w hw, ← Finset.sum_div, Finset.sum_add_distrib,
      ← map_sum, ← MvPolynomial.as_sum]

end HeineShephard.Curvature
