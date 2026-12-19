module

public import HeineShephard.Curvature.FirstArea

/-!
# Uniform bounds for curvature moments

A sphere coordinate has absolute value at most one, so every basis
polynomial is bounded by its rational coefficient norm. The constant
harmonic controls the mass of the positive curvature measure.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory MvPolynomial Set

variable {d l : ℕ} {K : EBody d} {μ : FiniteMeasure (Sphere d)}

theorem coeffNorm_nonneg (p : Poly d) : 0 ≤ (coeffNorm p : ℝ) := by
  rw [Rat.cast_nonneg, coeffNorm]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem value_le_coeffNorm (p : Poly d) (u : Sphere d) : |value p u| ≤ (coeffNorm p : ℝ) := by
  have he : value p u = ∑ a ∈ p.support, (p.coeff a : ℝ) * ∏ i, u.val i ^ a i := by
    conv_lhs => rw [value, castPoly, p.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [he, coeffNorm, Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, Finset.abs_prod, Rat.cast_abs]
  apply mul_le_of_le_one_right (abs_nonneg _)
  refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_coordinate_le u i)

theorem WithinRadius.mass (hd : 0 < d) (hK : WithinRadius K) (hμ : IsCurvatureMeasure K μ) :
    (μ.mass : ℝ) ≤ ((d : ℝ) - 1) * (radius d : ℝ) := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [hμ.mass]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast hd))
  have hi := (continuous_spherical_support K).integrable_of_hasCompactSupport
    (μ := σ d) (.of_compactSpace _)
  simpa using integral_mono hi (integrable_const (radius d : ℝ)) (fun u => (hK.support u).2)

theorem WithinRadius.moment (hd : 2 ≤ d) (hK : WithinRadius K)
    {p : Poly d} (hp : p ∈ harmonicSubmodule (Fin d) ℚ l) :
    |Curvature.moment l p K| ≤ ((d : ℝ) - 1) * (radius d : ℝ) * (coeffNorm p : ℝ) := by
  obtain ⟨μ, hμ, _⟩ := exists_unique_curvatureMeasure hd K
  rw [← hμ.moment hp, ← Real.norm_eq_abs, mul_comm _ (coeffNorm p : ℝ)]
  refine (norm_integral_le_of_norm_le_const (C := (coeffNorm p : ℝ)) ?_).trans
    (mul_le_mul_of_nonneg_left (hK.mass (by omega) hμ) (coeffNorm_nonneg _))
  exact ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact value_le_coeffNorm _ u

theorem Tables.Valid.bodyMoments_bound {B : Tables d} (hB : B.Valid)
    (hK : WithinRadius K) (a : B.Mode) :
    |B.bodyMoments K a| ≤ (B.bound a : ℝ) := by
  rw [Tables.bodyMoments, Tables.bound]
  push_cast
  exact hK.moment hB.dimension (hB.harmonic a)

end HeineShephard.Curvature
