module

public import HeineShephard.Curvature.Limits
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import VolumePolynomials.MixedVolume
public import VolumePolynomials.RealizationCone

/-!
# Euclidean realization and normalization by unit-ball volume

The volume-polynomial development uses the product norm for the coordinate
realization predicate. All differential calculations take place in Euclidean
space. The two coordinate maps here are genuine volume-preserving maps.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open VolumePolynomials MvPolynomial MeasureTheory Metric Filter Set
open scoped Topology Pointwise

variable {n d : ℕ}

def coord (d : ℕ) : Euclid d ≃L[ℝ] Space d :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

def toCoord (K : EBody d) : Body d := mapBody (coord d).toContinuousLinearMap K

def toEuclid (K : Body d) : EBody d := mapBody (coord d).symm.toContinuousLinearMap K

theorem realVolume_toCoord (K : EBody d) :
    bodyVolume (toCoord K) = volume.real (K : Set (Euclid d)) := by
  change volume.real ((coord d) '' (K : Set (Euclid d))) = _
  rw [(coord d).image_eq_preimage_symm]
  exact (PiLp.volume_preserving_toLp (Fin d)).measureReal_preimage
    K.isCompact.measurableSet.nullMeasurableSet

theorem realVolume_toEuclid (K : Body d) :
    volume.real (toEuclid K : Set (Euclid d)) = bodyVolume K := by
  change volume.real ((coord d).symm '' (K : Set (Space d))) = _
  rw [(coord d).symm.image_eq_preimage_symm]
  exact (PiLp.volume_preserving_ofLp (Fin d)).measureReal_preimage
    K.isCompact.measurableSet.nullMeasurableSet

theorem toCoord_sum (K : Fin n → EBody d) (t : Fin n → ℝ) :
    toCoord (∑ i, t i • K i) = weightedSum (fun i => toCoord (K i)) t := by
  have hs : ∀ f : Fin n → EBody d, toCoord (∑ i, f i) = ∑ i, toCoord (f i) :=
    fun f => map_sum (mapBodyHom (coord d).toContinuousLinearMap) f Finset.univ
  rw [hs]
  simp only [toCoord, weightedSum, mapBody_smul]

theorem toEuclid_sum (K : Fin n → Body d) (t : Fin n → ℝ) :
    toEuclid (weightedSum K t) = ∑ i, t i • toEuclid (K i) := by
  have hs : ∀ f : Fin n → Body d, toEuclid (∑ i, f i) = ∑ i, toEuclid (f i) :=
    fun f => map_sum (mapBodyHom (coord d).symm.toContinuousLinearMap) f Finset.univ
  rw [weightedSum, hs]
  simp only [toEuclid, mapBody_smul]

def kappa (d : ℕ) := volume.real (closedBall (0 : Euclid d) 1)

theorem kappa_pos (d : ℕ) : 0 < kappa d :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne

theorem kappa_le (d : ℕ) : kappa d ≤ 2 ^ d := by
  let Q := Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => (1 : ℝ))
  have hi : (coord d) '' closedBall (0 : Euclid d) 1 ⊆ Q := by
    rintro _ ⟨x, hx, rfl⟩
    have hu (i : Fin d) : |x i| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.mp hx)
    exact ⟨fun i => (abs_le.mp (hu i)).1, fun i => (abs_le.mp (hu i)).2⟩
  rw [(coord d).image_eq_preimage_symm] at hi
  have hq : volume.real Q = (2 : ℝ) ^ d := by
    unfold Q
    rw [measureReal_def, Real.volume_Icc_pi_toReal
      (show (fun _ : Fin d => (-1 : ℝ)) ≤ (fun _ => (1 : ℝ)) from fun _ => by norm_num)]
    norm_num
  rw [← hq, kappa, ← (PiLp.volume_preserving_toLp (Fin d)).measureReal_preimage
    measurableSet_closedBall.nullMeasurableSet]
  exact measureReal_mono hi isCompact_Icc.measure_lt_top.ne

def scale (d : ℕ) := (kappa d) ^ (d : ℝ)⁻¹

theorem scale_pos (d : ℕ) : 0 < scale d := Real.rpow_pos_of_pos (kappa_pos d) _

theorem scale_pow (hd : 0 < d) : scale d ^ d = kappa d :=
  Real.rpow_inv_natCast_pow (kappa_pos d).le hd.ne'

theorem scale_le_two (hd : 0 < d) : scale d ≤ 2 :=
  le_of_pow_le_pow_left₀ hd.ne' zero_le_two ((scale_pow hd).trans_le (kappa_le d))

/-- Coefficients for the precise normalization (4.3). -/
def normalized (K : Fin n → EBody d) : Coefficients n d :=
  fun α => (kappa d)⁻¹ * (volumePolynomial volume K).coeff (exponent α)

theorem continuous_normalized (n d : ℕ) :
    Continuous (normalized (n := n) (d := d)) := by
  apply continuous_pi
  intro a
  exact continuous_const.mul (continuous_volumePolynomial_coeff volume (exponent a))

theorem eval_normalized (K : Fin n → EBody d) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    evaluate (normalized K) t =
      (kappa d)⁻¹ * volume.real ((∑ i, t i • K i : EBody d) : Set (Euclid d)) := by
  have hh : (volumePolynomial volume K).IsHomogeneous d := by
    simpa [Euclid] using volumePolynomial_homogeneous volume K
  change evaluate ((kappa d)⁻¹ • coefficientsOfPolynomial (d := d) (volumePolynomial volume K)) t = _
  rw [evaluate_smul, evaluate_eq_polynomial_eval, coefficientPolynomial_coefficientsOfPolynomial _ hh,
    volumePolynomial_eval volume K t ht]

theorem normalized_realizes (hd : 0 < d) (K : Fin n → EBody d) :
    Realizes (fun i => (scale d)⁻¹ • toCoord (K i)) (normalized K) := by
  intro t ht
  rw [eval_normalized K t ht]
  unfold volumeFunction
  rw [weightedSum_smul, bodyVolume_smul _ (inv_nonneg.mpr (scale_pos d).le),
    inv_pow, scale_pow hd, ← toCoord_sum, realVolume_toCoord]

theorem normalized_mem (hd : 0 < d) (K : Fin n → EBody d) : normalized K ∈ VolumeLocus n d :=
  ⟨_, normalized_realizes hd K⟩

theorem normalized_translate (K : Fin n → EBody d) (v : Fin n → Euclid d) :
    normalized (fun i => translateBody (v i) (K i)) = normalized K := by
  funext a
  simp only [normalized, volumePolynomial_translate]

theorem normalized_of_realizes (hd : 0 < d) {K : Fin n → Body d} {c : Coefficients n d}
    (hc : Realizes K c) : normalized (fun i => scale d • toEuclid (K i)) = c := by
  have hpoly : volumePolynomial volume (fun i => toEuclid (K i)) = coefficientPolynomial c := by
    apply volumePolynomial_eq_of_eval
    intro t ht
    rw [← evaluate_eq_polynomial_eval, hc t ht, ← toEuclid_sum, realVolume_toEuclid]
    rfl
  funext a
  unfold normalized
  rw [volumePolynomial_common_smul volume (fun i => toEuclid (K i)) (scale_pos d).le,
    hpoly, coeff_C_mul, coefficientPolynomial_coeff]
  rw [show Module.finrank ℝ (Euclid d) = d by simp [Euclid], scale_pow hd,
    inv_mul_cancel_left₀ (kappa_pos d).ne']

/-- Convert a determinant-integral identity on all nonnegative weights to the
ordinary coefficient identity, including all repeated-index monomials. -/
theorem normalized_eq_predicted {K : Fin n → EBody d}
    {p : Fin n → MvPolynomial (Fin d) ℝ}
    (he : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      determinantIntegral (∑ i, C (t i) * p i) =
        (kappa d)⁻¹ * volume.real ((∑ i, t i • K i : EBody d) : Set (Euclid d))) :
    normalized K = fun a => predicted p (exponent a) := by
  have hpol : C (kappa d)⁻¹ * volumePolynomial volume K =
      determinantIntegral (combine p) := by
    apply MvPolynomial.funext_set (fun _ => Ici (0 : ℝ)) (fun _ => Ici_infinite 0)
    intro t ht
    have h₀ : ∀ i, 0 ≤ t i := fun i => ht i (Set.mem_univ i)
    rw [eval_mul, eval_C, volumePolynomial_eval volume K t h₀, specialize_det, he t h₀]
  funext a
  rw [predicted, ← hpol, coeff_C_mul]
  rfl

end HeineShephard.Curvature
