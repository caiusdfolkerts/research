module

public import HeineShephard.Curvature.Minors

/-!
# The formal Jacobian of the homogeneous gradient

On the sphere the gradient of the extension is represented by
g = ∇p + u (p - u · ∇p). The projection factor on the right comes from
differentiating the normalization x ↦ x/‖x‖ at a unit vector.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial Matrix
open scoped Matrix

variable {d : ℕ} {A : Type} [CommRing A]

def gradientPoly (p : MvPolynomial (Fin d) A) (i : Fin d) : MvPolynomial (Fin d) A :=
  pderiv i p + X i * (p - radialDeriv p)

def gradientJac (p : MvPolynomial (Fin d) A) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) A) :=
  Matrix.of fun i j => pderiv j (gradientPoly p i)

theorem pderiv_radialDeriv (p : MvPolynomial (Fin d) A) (j : Fin d) :
    pderiv j (radialDeriv p) = pderiv j p + ∑ l, X l * pderiv l (pderiv j p) := by
  simp only [radialDeriv, map_sum, pderiv_X, pderiv_mul, Finset.sum_add_distrib]
  have hx : (∑ l : Fin d, Pi.single (M := fun _ => MvPolynomial (Fin d) A) j 1 l *
      pderiv l p) = pderiv j p := by
    simp [Pi.single_apply]
  simp only [hx]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [pderiv_comm j l]

theorem gradientJac_eq (p : MvPolynomial (Fin d) A) :
    gradientJac p = (1 - radial d A) * hessian p + (p - radialDeriv p) • 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  apply Matrix.ext
  intro i j
  simp only [gradientJac, gradientPoly, Matrix.of_apply, map_add, pderiv_mul, pderiv_X,
    map_sub, pderiv_radialDeriv, pderiv_comm j i p, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, hessian, radial,
    Pi.single_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  split_ifs <;> ring

theorem gradientJac_projected (p : MvPolynomial (Fin d) A) :
    gradientJac p * (1 - radial d A) = curvature p := by
  rw [gradientJac_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  rfl

theorem curvatureAt_gradientJac (p : MvPolynomial (Fin d) A) (u : Fin d → A) :
    curvatureAt p u = (eval u).mapMatrix (gradientJac p) *
      (1 - (eval u).mapMatrix (radial d A)) := by
  rw [curvatureAt, ← gradientJac_projected, map_mul, map_sub, map_one]

end HeineShephard.Curvature
