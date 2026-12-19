module

public import HeineShephard.Curvature.System
public import Mathlib.Algebra.Algebra.Rat

/-!
# Specialization of the curvature polynomials

The same formulas can be used symbolically and after numerical substitution.
In particular coefficient extraction is performed in the weight variables,
not on the moments, and commutes with specialization of the moment variables.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial

variable {d n : ℕ} {A S : Type} [CommRing A] [CommRing S] [Algebra ℚ A] [Algebra ℚ S]

theorem map_sphereMean (φ : A →+* S) (p : MvPolynomial (Fin d) A) :
    φ (sphereMean p) = sphereMean (MvPolynomial.map φ p) := by
  unfold sphereMean
  rw [map_sum]
  symm
  calc
    _ = ∑ m ∈ p.support, (MvPolynomial.map φ p).coeff m * algebraMap ℚ S (sphereMonomial m) := by
      apply Finset.sum_subset (support_map_subset φ p)
      intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
    _ = _ := by simp only [coeff_map, map_mul, RingHom.map_rat_algebraMap]

theorem Tables.map_candidate (B : Tables d) (φ : A →+* S) (y : B.Mode → A) (k : ℕ) :
    MvPolynomial.map φ (B.candidate y k) = B.candidate (φ ∘ y) k := by
  have hx : φ.comp (algebraMap ℚ A) = algebraMap ℚ S := Subsingleton.elim _ _
  simp only [candidate, map_sum, map_mul, map_C, RingHom.map_rat_algebraMap, map_map,
    hx, Function.comp_apply]

omit [Algebra ℚ A] [Algebra ℚ S] in
theorem map_radial (φ : A →+* S) :
    (MvPolynomial.map φ).mapMatrix (radial d A) = radial d S := by
  ext i j : 2
  simp [radial, RingHom.mapMatrix_apply]

omit [Algebra ℚ A] [Algebra ℚ S] in
theorem map_radialDeriv (φ : A →+* S) (p : MvPolynomial (Fin d) A) :
    MvPolynomial.map φ (radialDeriv p) = radialDeriv (MvPolynomial.map φ p) := by
  simp only [radialDeriv, map_sum, map_mul, map_X, pderiv_map]

omit [Algebra ℚ A] [Algebra ℚ S] in
theorem map_hessian (φ : A →+* S) (p : MvPolynomial (Fin d) A) :
    (MvPolynomial.map φ).mapMatrix (hessian p) = hessian (MvPolynomial.map φ p) := by
  ext i j : 2
  simp [hessian, RingHom.mapMatrix_apply, pderiv_map]

omit [Algebra ℚ A] [Algebra ℚ S] in
theorem map_curvature (φ : A →+* S) (p : MvPolynomial (Fin d) A) :
    (MvPolynomial.map φ).mapMatrix (curvature p) = curvature (MvPolynomial.map φ p) := by
  have hs (c : MvPolynomial (Fin d) A) (M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) A)) :
      (MvPolynomial.map φ).mapMatrix (c • M) =
        MvPolynomial.map φ c • (MvPolynomial.map φ).mapMatrix M := by
    ext i j : 2
    simp [RingHom.mapMatrix_apply]
  simp only [curvature, map_add, map_mul, hs, map_sub, map_one, map_radial, map_hessian,
    map_radialDeriv]

omit [Algebra ℚ A] [Algebra ℚ S] in
theorem map_eval (φ : A →+* S) (p : MvPolynomial (Fin d) A) (u : Fin d → A) :
    φ (eval u p) = eval (φ ∘ u) (MvPolynomial.map φ p) := by
  rw [eval_map, eval₂_comp]

omit [Algebra ℚ A] [Algebra ℚ S] in
theorem map_curvatureAt (φ : A →+* S) (p : MvPolynomial (Fin d) A) (u : Fin d → A) :
    φ.mapMatrix (curvatureAt p u) = curvatureAt (MvPolynomial.map φ p) (φ ∘ u) := by
  unfold curvatureAt
  rw [← map_curvature]
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_eval]

theorem map_determinantIntegral (φ : A →+* S) (p : MvPolynomial (Fin d) A) :
    φ (determinantIntegral p) = determinantIntegral (MvPolynomial.map φ p) := by
  simp only [determinantIntegral, map_sphereMean, map_mul, RingHom.map_det,
    map_add, map_curvature, map_radial]

omit [Algebra ℚ A] [Algebra ℚ S] in
theorem map_combine (φ : A →+* S) (p : Fin n → MvPolynomial (Fin d) A) :
    MvPolynomial.map (MvPolynomial.map φ) (combine p) =
      combine (fun i => MvPolynomial.map φ (p i)) := by
  have hC : (MvPolynomial.map (σ := Fin n) φ).comp C = C.comp φ :=
    RingHom.ext fun a => map_C φ a
  simp only [combine, map_sum, map_mul, map_C, map_X, map_map, hC]

theorem map_predicted (φ : A →+* S) (p : Fin n → MvPolynomial (Fin d) A)
    (a : Fin n →₀ ℕ) :
    φ (predicted p a) = predicted (fun i => MvPolynomial.map φ (p i)) a := by
  rw [predicted, predicted, ← coeff_map, map_determinantIntegral, map_combine]

omit [Algebra ℚ A] in
theorem specialize_combine (p : Fin n → MvPolynomial (Fin d) A) (t : Fin n → A) :
    MvPolynomial.map (eval t) (combine p) = ∑ i, C (t i) * p i := by
  have hC : (eval t).comp C = RingHom.id A := RingHom.ext fun a => eval_C a
  simp only [combine, map_sum, map_mul, map_C, eval_X, map_map, hC, map_id]

theorem specialize_det (p : Fin n → MvPolynomial (Fin d) A) (t : Fin n → A) :
    eval t (determinantIntegral (combine p)) =
      determinantIntegral (∑ i, C (t i) * p i) := by
  rw [map_determinantIntegral, specialize_combine]

end HeineShephard.Curvature
