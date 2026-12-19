module

public import HeineShephard.Curvature.Increment
public import HeineShephard.Curvature.Polarization
public import HeineShephard.Curvature.RecoveryUniform

/-!
# The finite-difference proof of (4.8)

This supplies a second proof of the coefficient estimate, following the
integer evaluations in the paper. The main completion theorem uses the
direct (and slightly stronger) mixed-volume estimate of CoefficientBounds.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature.Difference

open ConvexBody MeasureTheory Metric MvPolynomial VolumePolynomials

variable {n d : ℕ}

theorem power_bound {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 2 * d) :
    (1 + ε) ^ d - 1 ≤ d * (1 + 2 * (d : ℝ)) ^ (d - 1) * ε := by
  rw [← geom_sum_mul, add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_right _ he
  calc
    _ ≤ ∑ _i ∈ Finset.range d, (1 + 2 * (d : ℝ)) ^ (d - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact (pow_le_pow_left₀ (by positivity) (add_le_add_right hu 1) _).trans
        (pow_le_pow_right₀ (by simp) (by omega))
    _ = _ := by simp

theorem bound_tolerance {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 2 * d) :
    let D := d * (radius d : ℝ)
    (2 : ℝ) ^ d * ((D + D * ε) ^ d - D ^ d) ≤ (tolerance d : ℝ) * ε := by
  dsimp only
  generalize hdR : (d : ℝ) * (radius d : ℝ) = D
  have hD : 0 ≤ D := hdR ▸ mul_nonneg (Nat.cast_nonneg d) (radius_nonneg d)
  calc
    _ = (2 : ℝ)^d * D^d * ((1 + ε)^d - 1) := by
      rw [show D + D * ε = D * (1 + ε) by ring, mul_pow]
      ring
    _ ≤ 2^d * D^d * (d * (1 + 2 * (d : ℝ)) ^ (d - 1) * ε) :=
      mul_le_mul_of_nonneg_left (power_bound he hu) (by positivity)
    _ = _ := by
      rw [← hdR]
      unfold tolerance
      push_cast
      ring

theorem scaled_sum_le {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) (ht' : ∑ i, t i ≤ d)
    {K : Fin n → EBody d} (hK : ∀ i, WithinRadius (K i)) :
    (∑ i, t i • K i) ≤ ((d : ℝ) * (radius d : ℝ)) • unitBall d := by
  have hD := mul_nonneg (Nat.cast_nonneg d) (radius_nonneg d)
  intro x hx
  change x ∈ (↑(((d : ℝ) * (radius d : ℝ)) • unitBall d) : Set (Euclid d))
  rw [coe_eq_halfspaces]
  intro v
  refine ((∑ i, t i • K i).inner_le_innerSupportFun v hx).trans ?_
  by_cases hv : v = 0
  · simp [hv, innerSupportFun_zero]
  rw [support_direction _ v, support_direction _ v]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [innerSupportFun_smul hD, innerSupportFun_unitBall, direction_norm hv, mul_one,
    innerSupportFun_finset_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht' (radius_nonneg d))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [innerSupportFun_smul (ht i)]
  exact mul_le_mul_of_nonneg_left ((hK i).support (unitDir hv)).2 (ht i)

theorem scaled_distance {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) (ht' : ∑ i, t i ≤ d)
    {K L : Fin n → EBody d} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i, ∀ u : Sphere d, |support (K i) u - support (L i) u| ≤ (radius d : ℝ) * ε) :
    dist (∑ i, t i • K i) (∑ i, t i • L i) ≤ (d : ℝ) * (radius d : ℝ) * ε := by
  have hR := radius_nonneg d
  apply dist_le_of_support (by positivity)
  intro u
  rw [support, support, innerSupportFun_finset_sum, innerSupportFun_finset_sum,
    ← Finset.sum_sub_distrib, mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right ht' (mul_nonneg hR he)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [innerSupportFun_smul (ht i), innerSupportFun_smul (ht i), ← mul_sub, abs_mul,
    abs_of_nonneg (ht i)]
  exact mul_le_mul_of_nonneg_left (h i u) (ht i)

theorem coefficient_error (hd : 0 < d) {K L : Fin n → EBody d}
    (hK : ∀ i, WithinRadius (K i)) (hL : ∀ i, WithinRadius (L i))
    {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 2 * d)
    (h : ∀ i, ∀ u : Sphere d, |support (K i) u - support (L i) u| ≤ (radius d : ℝ) * ε)
    (a : MultiIndex n d) :
    |normalized K a - normalized L a| ≤ (tolerance d : ℝ) * ε := by
  have ha : ∑ i, exponent a i = d := by simpa using a.property
  have hom (B : Fin n → EBody d) : (volumePolynomial volume B).IsHomogeneous d := by
    simpa [Euclid] using volumePolynomial_homogeneous volume B
  let D := (d : ℝ) * (radius d : ℝ)
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (radius_nonneg _)
  have hk := kappa_pos d
  have bound (b : Fin n → ℕ) (hb : b ∈ grid (exponent a)) :
      |eval (fun i => (b i : ℝ)) (volumePolynomial volume K - volumePolynomial volume L)| ≤
        ((D + D * ε)^d - D^d) * kappa d := by
    let t : Fin n → ℝ := fun i => b i
    have ht : ∀ i, 0 ≤ t i := fun i => Nat.cast_nonneg _
    have ht' : ∑ i, t i ≤ d := by
      have h₁ : ∑ i, b i ≤ d := ha ▸ Finset.sum_le_sum (fun i _ => mem_grid.mp hb i)
      dsimp only [t]
      exact_mod_cast h₁
    rw [map_sub, volumePolynomial_eval volume K t ht, volumePolynomial_eval volume L t ht]
    have hs := volume_shell hd hD (scaled_sum_le ht ht' hK) (scaled_sum_le ht ht' hL)
      (scaled_distance ht ht' he h)
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hk] at hs
    exact hs
  have hc := coefficient_bound ha ((hom K).sub (hom L)) bound
  rw [coeff_sub, ← mul_assoc] at hc
  rw [normalized, normalized, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hk), mul_comm,
    ← div_eq_mul_inv, div_le_iff₀ hk]
  exact hc.trans (mul_le_mul_of_nonneg_right (bound_tolerance he hu) hk.le)

theorem error_bound (hd : 0 < d) (k : ℕ) :
    Real.sqrt (errorSq d k) ≤ 2 * Real.sqrt d ∧
    Real.sqrt (errorSq d k) ≤ 2 * d := by
  have h₁ : errorSq d k ≤ 4 * d := by
    have h := div_nonneg (mass_pos hd (k + 1)).le (mass_pos hd k).le
    unfold errorSq
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h]
  have h₂ : Real.sqrt (errorSq d k) ≤ 2 * Real.sqrt d := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, h₁.trans_eq ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  refine ⟨h₂, h₂.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [Real.sqrt_le_iff]
  exact ⟨Nat.cast_nonneg _, le_self_pow₀ (by exact_mod_cast hd : (1 : ℝ) ≤ d) (by decide)⟩

/-- The actual squared inequality (4.8) by the finite-difference route. -/
theorem volume_bound {B : Tables d} (hB : B.Valid) {K : Fin n → EBody d}
    (hK : ∀ i, Centered (K i) ∧ WithinRadius (K i)) (k : ℕ) (a : MultiIndex n d) :
    (normalized K a - predicted (fun i => B.candidate (B.bodyMoments (K i)) k) (exponent a)) ^ 2 ≤
      (tolerance d : ℝ) ^ 2 * (B.errorSq k : ℝ) := by
  have h := coefficient_error hB.pos (fun i => (hK i).2)
    (fun i => (hK i).2.smooth_bound hB.pos k) (Real.sqrt_nonneg _)
    (error_bound hB.pos k).2 (fun i => (hK i).2.smooth_error hB.pos k) a
  rw [normalized_of_supports hB.pos (fun i => hB.candidate_supports (hK i).1 k)] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (errorSq_nonneg hB.pos k)] at hh
  rw [hB.errorSq]
  exact hh

end HeineShephard.Curvature.Difference
