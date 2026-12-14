module
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ProjectiveRigidity
open Matrix

/-- Inverse homogeneous transformation in the witness chart (equation 7.2). -/
def witnessInverse (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s,0,0,0;0,s,0,0;0,0,0,1;0,0,1,0]

def metricProjection : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,0]

def witnessForm (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ε,0,0,0;0,ε,0,0;0,0,0,0;0,0,0,1]

theorem witnessPullback (s : ℝ) :
    witnessInverse s * metricProjection * (witnessInverse s).transpose = witnessForm (s*s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessInverse,metricProjection,witnessForm,Matrix.mul_apply,Fin.sum_univ_four]

theorem witnessInverse_mul (s : ℝ) (hs : s ≠ 0) :
    witnessInverse s * witnessInverse s⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessInverse,Matrix.mul_apply,Fin.sum_univ_four,hs]

theorem witnessInvertible (s : ℝ) (hs : s ≠ 0) : (witnessInverse s).det ≠ 0 := by
  have h := congrArg Matrix.det (witnessInverse_mul s hs)
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact fun hz => by simp [hz] at h

end ProjectiveRigidity
