module
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ProjectiveRigidity
open Matrix

/-- Discrete integration by parts on an oriented polygon, applied to an alternating
bilinear pairing. Reindexing by the cyclic successor cancels the diagonal terms. -/
theorem polygonMixedArea {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (next : Equiv.Perm I) (v w : I → E) (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (skew : ∀ x y, b x y = -b y x) :
    ∑ i, b (w i+w (next i)) (v (next i)-v i) =
      ∑ i, b (v i+v (next i)) (w (next i)-w i) := by
  have point (i : I) : b (w i+w (next i)) (v (next i)-v i) -
      b (v i+v (next i)) (w (next i)-w i) =
      2*(b (w (next i)) (v (next i)) - b (w i) (v i)) := by
    simp only [map_add, LinearMap.add_apply,map_sub]
    linarith [skew (v i) (w i),skew (v i) (w (next i)),
      skew (v (next i)) (w i),skew (v (next i)) (w (next i))]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [point]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Equiv.sum_comp next (fun i => b (w i) (v i))]
  ring

abbrev Vec3 := Fin 3 → ℝ

private def areaPair (p : Vec3) : Vec3 →ₗ[ℝ] Vec3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => p ⬝ᵥ (v ⨯₃ w))
    (by intros; simp [dotProduct_add]) (by intros; simp [dotProduct_smul])
    (by intros; simp [dotProduct_add]) (by intros; simp [dotProduct_smul])

/-- Rowwise compatible polarization (3.7). The input is the cyclic polar face
with its two compatible lists of support vertices and signed edge multipliers.
No positivity or convexity of either virtual polygon is required. -/
theorem compatiblePolarization {I : Type*} [Fintype I] (next : Equiv.Perm I)
    (p : Vec3) (q v w : I → Vec3) (μ ν h k : I → ℝ) (hi ki : ℝ)
    (pp : p ⬝ᵥ p ≠ 0)
    (ev : ∀ i, v (next i)-v i = μ i • (p ⨯₃ q i))
    (ew : ∀ i, w (next i)-w i = ν i • (p ⨯₃ q i))
    (pv : ∀ i, p ⬝ᵥ v i = hi) (pw : ∀ i, p ⬝ᵥ w i = ki)
    (qv : ∀ i, q i ⬝ᵥ v i = h i ∧ q i ⬝ᵥ v (next i) = h i)
    (qw : ∀ i, q i ⬝ᵥ w i = k i ∧ q i ⬝ᵥ w (next i) = k i) :
    ∑ i, μ i*(k i-(p ⬝ᵥ q i)/(p ⬝ᵥ p)*ki) =
      ∑ i, ν i*(h i-(p ⬝ᵥ q i)/(p ⬝ᵥ p)*hi) := by
  have formula (z : I → Vec3) (n : I → ℝ) (s : ℝ) (i : I)
      (hz : ∀ j, p ⬝ᵥ z j = s) (hq : q i ⬝ᵥ z i = n i ∧ q i ⬝ᵥ z (next i) = n i)
      (c : ℝ) : areaPair p (z i+z (next i)) (c • (p ⨯₃ q i)) =
        (2*(p ⬝ᵥ p))*(c*(n i-(p ⬝ᵥ q i)/(p ⬝ᵥ p)*s)) := by
    change p ⬝ᵥ (crossProduct _ _) = _
    rw [map_smul, dotProduct_smul, ← triple_product_permutation (p ⨯₃ q i) p,
      cross_dot_cross, dotProduct_add, dotProduct_add, hz, hz, hq.1, hq.2]
    rw [dotProduct_comm (q i) p]
    field_simp
    ring
  have mix := polygonMixedArea next v w (areaPair p) (fun a b => by
    change p ⬝ᵥ (a ⨯₃ b) = -(p ⬝ᵥ (b ⨯₃ a))
    rw [← dotProduct_neg, cross_anticomm])
  simp_rw [ev, ew] at mix
  simp_rw [fun i => formula w k ki i pw (qw i) (μ i),
    fun i => formula v h hi i pv (qv i) (ν i)] at mix
  rw [← Finset.mul_sum, ← Finset.mul_sum] at mix
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) pp) mix
end ProjectiveRigidity
