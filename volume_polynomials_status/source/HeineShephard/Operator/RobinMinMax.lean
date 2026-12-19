module

public import HeineShephard.Operator.RobinCompact
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Variational characterization on the orthogonal complement

After removing the first j−1 comparison modes, the best upper bound
for E is its j-th eigenvalue. This gives the sharp lower bound for
the compressed multiplier on the same subspace.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

namespace HeineShephard.Spectral.Robin

variable {r s t : ℝ} {j : ℕ} {x y : Space r}

theorem ball_bound (ht : IsGreatest (values r s j) t) (hx : Admissible s j x) :
    ⟪operator r s x,x⟫ ≤ t * ‖x‖^2 := by
  by_cases h : x = 0
  · simp [h]
  have h₁ : ⟪operator r s (‖x‖⁻¹ • x),‖x‖⁻¹ • x⟫ ≤ t :=
    ht.2 ⟨_,hx.smul _,(norm_smul_inv_norm (𝕜 := ℝ) h).le,rfl⟩
  rw [map_smul,real_inner_smul_left (operator r s x) _ (‖x‖⁻¹),
    real_inner_smul_right (operator r s x) x (‖x‖⁻¹),← mul_assoc,← sq,inv_pow,← div_eq_inv_mul] at h₁
  exact (div_le_iff₀ (by positivity)).mp h₁

theorem cross_equality (ht : IsGreatest (values r s j) t) (hx : Admissible s j x)
    (he : ⟪operator r s x,x⟫ = t * ‖x‖^2) (hy : Admissible s j y) :
    ⟪operator r s x,y⟫ = t * ⟪x,y⟫ := by
  have h (a : ℝ) : 0 ≤ (t * ‖y‖^2 - ⟪operator r s y,y⟫) * (a*a) +
      (2 * (t * ⟪x,y⟫ - ⟪operator r s x,y⟫)) * a + 0 := by
    have hv := ball_bound ht (hx.add (hy.smul a))
    have hs : ⟪operator r s y,x⟫ = ⟪operator r s x,y⟫ := by
      rw [symmetric,real_inner_comm]
    rw [map_add,map_smul,inner_add_left,real_inner_smul_left (operator r s y) _ a,
      inner_add_right,inner_add_right,real_inner_smul_right (operator r s x) y a,
      real_inner_smul_right (operator r s y) y a,hs,he,norm_add_sq_real,
      real_inner_smul_right x y a,norm_smul a y,Real.norm_eq_abs,mul_pow,sq_abs] at hv
    linarith only [hv]
  have hd := discrim_le_zero h
  rw [discrim,mul_zero,sub_zero] at hd
  have hz := sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
  linarith

theorem maximizing_eigen (hr : 0 < r) (hs : 0 < s) (ht : IsGreatest (values r s j) t)
    (hx : Admissible s j x) (he : ⟪operator r s x,x⟫ = t * ‖x‖^2) :
    operator r s x = t • x := by
  let y := operator r s x - t • x
  have hy : Admissible s j y := (hx.invariant hr hs).sub (hx.smul _)
  have h : ⟪y,y⟫ = 0 := by
    change ⟪operator r s x - t • x,y⟫ = _
    rw [inner_sub_left,real_inner_smul_left x y t,cross_equality ht hx he hy,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

theorem best_green (hr : 0 < r) (hs : 0 < s) (hj : 0 < j) :
    IsGreatest (values r s j) (greenLevel r s j) := by
  have h₀ : 0 ∈ values r s j := ⟨0,fun _ _ _ => inner_zero_left _,by simp,by simp⟩
  obtain ⟨t,ht⟩ := (values_compact r s j).exists_isGreatest ⟨0,h₀⟩
  have hlow : greenLevel r s j ≤ t := by
    have h := ball_bound ht (vector_admissible hr hs hj)
    rw [vector_eq hr hs hj,real_inner_smul_left (vector r s j) _ (greenLevel r s j),
      real_inner_self_eq_norm_sq] at h
    exact le_of_mul_le_mul_right h (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (vector_nonzero hr hs hj)))
  have hp := (greenLevel_positive r s j).trans_le hlow
  obtain ⟨x,hx,hn,he⟩ := ht.1
  have hxn : x ≠ 0 := by
    intro hz
    simp [hz] at he
    linarith
  have he' : ⟪operator r s x,x⟫ = t * ‖x‖^2 := by
    refine le_antisymm (ball_bound ht hx) ?_
    rw [he]
    exact mul_le_of_le_one_right hp.le (by simpa using pow_le_pow_left₀ (norm_nonneg _) hn 2)
  obtain ⟨i,hi,ht',c,hc,hc'⟩ := operator_eigen hr hs hxn (maximizing_eigen hr hs ht hx he')
  have hji : j ≤ i := by
    by_contra! h
    have ho := hx i hi h
    rw [hc',real_inner_smul_left (vector r s i) _ c,real_inner_self_eq_norm_sq] at ho
    exact (mul_ne_zero hc (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vector_nonzero hr hs hi)))) ho
  rwa [le_antisymm hlow (ht'.trans_le ((greenLevel_antitone hr hs).antitone hji))]

theorem minmax (hr : 0 < r) (hs : 0 < s) (hj : 0 < j) (hx : Admissible s j x) :
    level r s j * ‖x‖^2 ≤ (‖x‖^2 - ⟪operator r s x,x⟫)/s^2 := by
  have h := ball_bound (best_green hr hs hj) hx
  rw [greenLevel] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem exact_mode (hr : 0 < r) (hs : 0 < s) (hj : 0 < j) :
    level r s j * ‖vector r s j‖^2 =
      (‖vector r s j‖^2 - ⟪operator r s (vector r s j),vector r s j⟫)/s^2 := by
  rw [vector_eq hr hs hj,real_inner_smul_left (vector r s j) _ (greenLevel r s j),
    real_inner_self_eq_norm_sq,greenLevel,eq_div_iff (by positivity)]
  ring

end HeineShephard.Spectral.Robin
