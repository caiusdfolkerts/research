module

public import HeineShephard.Planar.Cubic
public import VolumePolynomials.HigherLiftConverse

/-! # An explicit lift over the standard simplex

Adapted from Caius Folkerts' VolumePolynomials.HigherLiftConverse.
The four parameters in §5.1 are independent, in particular the two
coefficients b and c can differ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Module VolumePolynomials
open scoped Pointwise BigOperators
namespace HeineShephard.Interaction

open MvPolynomial
open VolumePolynomials.HigherLift (correction rawTuple raw_sum productEquiv rawScale coordinateTuple rawScale_pos dilation liftedTuple)
open SimplexCoordinates SimplexCone ConvexFibers FiberVolume

theorem integrated_cubic {R u b c : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (Cubic.coefficients R u b c))
    (k : ℕ) (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∫ y in simplex k, bodyVolume
      ((t 0 * coneHeight y) • K 0 + t 1 • K 1 + t 2 • K 2)) =
      volume.real (simplex k) * Cubic.value R (correction k * u) b c t := by
  let a₂ : ℝ := u * t 0 ^ 2 * t 1 + u * t 0 ^ 2 * t 2
  let a₁ : ℝ := b * t 0 * t 1 ^ 2 + c * R * t 0 * t 2 ^ 2 +
    (R + 1) * t 0 * t 1 * t 2
  let a₀ : ℝ := b * t 1 ^ 2 * t 2 + c * t 1 * t 2 ^ 2
  have heval (y : Space k) (hy : y ∈ simplex k) :
      bodyVolume ((t 0 * coneHeight y) • K 0 + t 1 • K 1 + t 2 • K 2) =
        a₂ * coneHeight y ^ 2 + a₁ * coneHeight y + a₀ := by
    have h := (Cubic.realizes_iff R u b c K).mp hK
      ![t 0 * coneHeight y, t 1, t 2] (by
        intro i
        fin_cases i
        · exact mul_nonneg (ht 0) (coneHeight_nonnegative hy)
        · exact ht 1
        · exact ht 2)
    simp only [volumeFunction, weightedSum, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    rw [h]
    dsimp only [Cubic.value, a₂, a₁, a₀]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hρ : IntegrableOn (coneHeight : Space k → ℝ) (simplex k) :=
    (continuous_coneHeight k).continuousOn.integrableOn_compact (simplex_compact k)
  have hρ₂ : IntegrableOn (fun y : Space k => coneHeight y ^ 2) (simplex k) :=
    ((continuous_coneHeight k).pow 2).continuousOn.integrableOn_compact (simplex_compact k)
  have hconst : IntegrableOn (fun _ : Space k => a₀) (simplex k) :=
    integrableOn_const (simplex_compact k).measure_ne_top
  calc
    _ = ∫ y in simplex k, a₂ * coneHeight y ^ 2 + a₁ * coneHeight y + a₀ := by
      apply setIntegral_congr_fun (simplex_compact k).measurableSet
      exact heval
    _ = a₂ * (∫ y in simplex k, coneHeight y ^ 2) +
        a₁ * (∫ y in simplex k, coneHeight y) + a₀ * volume.real (simplex k) := by
      rw [integral_add
        (f := fun y : Space k => a₂ * coneHeight y ^ 2 + a₁ * coneHeight y)
        (g := fun _ : Space k => a₀)
        ((hρ₂.const_mul a₂).add (hρ.const_mul a₁)) hconst,
        integral_add (f := fun y : Space k => a₂ * coneHeight y ^ 2)
          (g := fun y : Space k => a₁ * coneHeight y)
          (hρ₂.const_mul a₂) (hρ.const_mul a₁),
        integral_const_mul, integral_const_mul, setIntegral_const]
      simp only [smul_eq_mul, mul_comm a₀]
    _ = _ := by
      rw [integral_coneHeight_sq, integral_coneHeight]
      dsimp only [a₂, a₁, a₀, Cubic.value, correction]
      ring

/-- The full volume identity before the harmless common dilation. -/
theorem raw_volume {R u b c : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (Cubic.coefficients R u b c))
    {k : ℕ} (hk : 0 < k) (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    volume.real ((∑ i, t i • rawTuple k K i : ConvexBody (Space 3 × Space k)) : Set (Space 3 × Space k)) =
      volume.real (simplex k) * evaluate (coefficients k R u b c) t := by
  rw [raw_sum, realVolume_scaled_sum (by simpa [Space] using hk)
    (coneBody (K 0) k) (t 1 • K 1 + t 2 • K 2) (ht 0), cone_projection]
  have hinner : (∫ y in simplex k, volume.real
      ((t 0 • fiberBody (coneBody (K 0) k) y +
        (t 1 • K 1 + t 2 • K 2) : Body 3) : Set (Space 3))) =
      ∫ y in simplex k, bodyVolume
        ((t 0 * coneHeight y) • K 0 + t 1 • K 1 + t 2 • K 2) := by
    apply setIntegral_congr_fun (simplex_compact k).measurableSet
    intro y hy
    dsimp only
    rw [cone_fiberBody (K 0) k hy, smul_smul, ← add_assoc]
    rfl
  rw [hinner, integrated_cubic hK k t ht, evaluate_coefficients]
  simp only [Space, Module.finrank_pi,
    Fintype.card_fin]
  ring

theorem coordinate_realizes {R u b c : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (Cubic.coefficients R u b c)) {k : ℕ} (hk : 0 < k) :
    Realizes (coordinateTuple k K) (rawScale k • coefficients k R u b c) := by
  intro t ht
  rw [evaluate_smul]
  have hsum : weightedSum (coordinateTuple k K) t =
      mapBody (productEquiv k).toContinuousLinearMap (∑ i, t i • rawTuple k K i) := by
    rw [show mapBody (productEquiv k).toContinuousLinearMap (∑ i, t i • rawTuple k K i) =
        ∑ i, mapBody (productEquiv k).toContinuousLinearMap (t i • rawTuple k K i) from
      map_sum (mapBodyHom (productEquiv k).toContinuousLinearMap) _ _]
    simp only [weightedSum, coordinateTuple, mapBody_smul]
  have hmeasure := LinearFrame.realVolume_eq_factor_mul_image (productEquiv k)
    ((∑ i, t i • rawTuple k K i : ConvexBody (Space 3 × Space k)) : Set (Space 3 × Space k))
  rw [raw_volume hK hk t ht] at hmeasure
  rw [volumeFunction, hsum]
  change rawScale k * evaluate (coefficients k R u b c) t =
    volume.real (productEquiv k '' ((∑ i, t i • rawTuple k K i : ConvexBody _) : Set _))
  have hf : (LinearFrame.volumeFactor (productEquiv k) : ℝ) ≠ 0 :=
    (show 0 < (LinearFrame.volumeFactor (productEquiv k) : ℝ) by
      exact_mod_cast LinearFrame.volumeFactor_pos (productEquiv k)).ne'
  unfold rawScale
  field_simp
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hmeasure

/-- Every cubic realization lifts, without restrictions on its shape or
on the parameters beyond the original realization itself. -/
theorem lifted_realizes {R u b c : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (Cubic.coefficients R u b c)) {k : ℕ} (hk : 0 < k) :
    Realizes (liftedTuple k K) (coefficients k R u b c) := by
  have hr : 0 ≤ dilation k := Real.rpow_nonneg (inv_pos.mpr (rawScale_pos k)).le _
  have hpow : dilation k ^ (3 + k) = (rawScale k)⁻¹ := by
    exact Real.rpow_inv_natCast_pow (inv_pos.mpr (rawScale_pos k)).le (by omega)
  have h := (coordinate_realizes hK hk).dilate hr
  rw [hpow, smul_smul, inv_mul_cancel₀ (rawScale_pos k).ne', one_smul] at h
  exact h

theorem mem_volumeLocus_of_cubic {R u b c : ℝ}
    (h : Cubic.coefficients R u b c ∈ VolumeLocus 3 3) {k : ℕ} (hk : 0 < k) :
    coefficients k R u b c ∈ VolumeLocus 3 (3 + k) := by
  obtain ⟨K, hK⟩ := h
  exact ⟨liftedTuple k K, lifted_realizes hK hk⟩


theorem lift {R u b c : ℝ} (k : ℕ)
    (h : Cubic.coefficients R u b c ∈ VolumeLocus 3 3) :
    coefficients k R u b c ∈ VolumeLocus 3 (3+k) := by
  cases k with
  | zero =>
    change coefficientsOfPolynomial (X 0 ^ 0 * Cubic.polynomial R (correction 0 * u) b c) ∈
      VolumeLocus 3 3
    norm_num [correction]
    exact h
  | succ k => exact mem_volumeLocus_of_cubic h (Nat.succ_pos _)

end HeineShephard.Interaction
