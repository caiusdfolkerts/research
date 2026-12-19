module

public import HeineShephard.Curvature.HaarPolynomial
public import HeineShephard.Curvature.Spectrum

/-!
# Rational multipliers

Apply the rotation average to the degree-l zonal harmonic at the first
coordinate vector. Expanding in a rational orthogonal basis turns its
value into the average of an explicit polynomial in the matrix entries.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial Matrix.OrthogonalGroup MeasureTheory

variable {d l N : ℕ} {F : ℕ → Poly d}

def axisValue (a : Fin d) (p : Poly d) : ℚ := eval (fun i => if i = a then 1 else 0) p

theorem axisValue_eq (a : Fin d) (p : Poly d) : (axisValue a p : ℝ) = value p (axis a) := by
  let x : Fin d → ℚ := fun i => if i = a then 1 else 0
  have he : (axis a).val.ofLp = (algebraMap ℚ ℝ) ∘ x := by
    ext i
    simp [axis, x, PiLp.single_apply]
  rw [value, he, castPoly, eval_map]
  exact eval₂_comp (algebraMap ℚ ℝ) x p

theorem rotEval_column (a : Fin d) (U : Rotation d) (p : Poly d) :
    rotEval U (rename (fun i => (i, a)) p) = value p (actSphere U (axis a)) := by
  have he : (actSphere U (axis a)).val.ofLp = entries U ∘ (fun i => (i, a)) :=
    funext fun i => column_action U a i
  rw [rotEval, coe_eval₂Hom, eval₂_rename, value, he, castPoly, eval_map]

def zonalMatrix (a : Fin d) (N : ℕ) (F : ℕ → Poly d) : MatrixPoly d :=
  ∑ b : Fin N, C (axisValue a (F b) / energy (F b)) *
    rename (fun i => (i, a)) (F b)

theorem RationalBasis.rotEval_zonal (R : RationalBasis d l N F) (a : Fin d) (U : Rotation d) :
    rotEval U (zonalMatrix a N F) = zonal l (axis a) (actSphere U (axis a)) := by
  rw [R.zonal_eq_sum (Nat.zero_lt_of_lt a.isLt), zonalMatrix, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, rotEval_column, rotEval, eval₂Hom_C, eq_ratCast, Rat.cast_div, axisValue_eq]

def multiplierQ (d k l N : ℕ) (F : ℕ → Poly d) : ℚ :=
  if hd : 0 < d then
    (massQ d k)⁻¹ * haarEval (peakPoly d ^ k * zonalMatrix ⟨0, hd⟩ N F) / harmonicDim d l
  else 0

theorem RationalBasis.multiplierQ_eq (R : RationalBasis d l N F) (hd : 0 < d) (k : ℕ) :
    (multiplierQ d k l N F : ℝ) = multiplier d k l := by
  rw [multiplierQ, dite_eq_left hd, Rat.cast_div, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast,
    massQ_eq, ← integral_haarEval, multiplier_eq hd]
  simp only [map_mul, map_pow, rotEval_peakPoly, R.rotEval_zonal, average, pole]

end HeineShephard.Curvature
