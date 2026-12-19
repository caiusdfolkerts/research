module

public import HeineShephard.Planar.Heine

/-! # The three linear forms and the realizing zonotope in Proposition 3.4 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset MeasureTheory
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarCorner

namespace HeineShephard.Planar

def generatorMatrix : Mat 3 := Matrix.of fun i j => if i = j then 0 else 1/2

def generators : Fin 3 → Point := ![(1,0),(0,1),(1,1)]

theorem generator_mixed : mixedMatrix (segmentBody ∘ generators) = generatorMatrix := by
  ext i j
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mixedMatrix_apply,Function.comp_apply,Function.comp_apply,mixedArea_segments]
  fin_cases i <;> fin_cases j <;> norm_num [generatorMatrix,generators,determinant]

variable {m n : ℕ} {B : Mat n} {C : Mat m}

def ThreeForms (B : Mat n) :=
  ∃ V : Matrix (Fin n) (Fin 3) ℝ, (∀ i j, 0 ≤ V i j) ∧ B = gram generatorMatrix V

def zonotope (V : Matrix (Fin n) (Fin 3) ℝ) : Tuple n :=
  fun i => ∑ k, V i k • segmentBody (generators k)

theorem zonotope_mixed {V : Matrix (Fin n) (Fin 3) ℝ} (hv : ∀ i j, 0 ≤ V i j) :
    mixedMatrix (zonotope V) = gram generatorMatrix V := by
  ext i j
  have he := form_eq_mixedArea volume (segmentBody ∘ generators) (V i) (V j) (hv i) (hv j)
  rw [form_apply] at he
  erw [mixedMatrix_apply,gram_apply,pairing_sum,← generator_mixed]
  exact he.symm

theorem ThreeForms.realized (h : ThreeForms B) : Realized B := by
  obtain ⟨V,hv,rfl⟩ := h
  exact ⟨zonotope V,zonotope_mixed hv⟩

theorem ThreeForms.of_gram (h : ThreeForms B) (W : Fin m → Vec n) (hw : ∀ i j, 0 ≤ W i j)
    (he : ∀ i j, C i j = B.toBilin'Aux (W i) (W j)) : ThreeForms C := by
  obtain ⟨V,hv,rfl⟩ := h
  refine ⟨Matrix.of W * V, fun i j => ?_,?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw i k) (hv k j)
  · erw [show C = gram (gram generatorMatrix V) W from Matrix.ext he,gram_eq,gram_eq,gram_eq]
    change Matrix.of W * (V * generatorMatrix * Vᵀ) * (Matrix.of W)ᵀ =
      (Matrix.of W * V) * generatorMatrix * (Matrix.of W * V)ᵀ
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

theorem ThreeForms.product (u v : Vec n) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i j, B i j = u i * v j + v i * u j) : ThreeForms B := by
  refine ⟨Matrix.of (fun i => ![2*u i,v i,0]),?_,?_⟩
  · intro i j
    fin_cases j
    · exact mul_nonneg (by norm_num) (hu _)
    · exact hv _
    · exact le_rfl
  · ext i j
    erw [h,gram_apply,pairing_sum]
    norm_num [generatorMatrix,Fin.sum_univ_three]
    ring

theorem ThreeForms.reindex (h : ThreeForms B) (φ : Fin m → Fin n) :
    ThreeForms (B.submatrix φ φ) := by
  obtain ⟨V,hv,rfl⟩ := h
  exact ⟨V.submatrix φ id,fun i j => hv _ _,rfl⟩

def linearCoeffs (V : Matrix (Fin n) (Fin 3) ℝ) (j : Fin 3) (t : Vec n) := ∑ i, V i j * t i

theorem zonotope_quad (V : Matrix (Fin n) (Fin 3) ℝ) (t : Vec n) :
    quad (gram generatorMatrix V) t = linearCoeffs V 0 t * linearCoeffs V 1 t +
      linearCoeffs V 0 t * linearCoeffs V 2 t + linearCoeffs V 1 t * linearCoeffs V 2 t := by
  erw [quad_bilin,gram_eq]
  have h := pairing_congr (B := generatorMatrix) Vᵀ t t
  rw [transpose_transpose] at h
  change (V * generatorMatrix * Vᵀ).toBilin'Aux t t = _
  rw [h,pairing_sum]
  norm_num [Fin.sum_univ_three,generatorMatrix,mulVec,dotProduct,linearCoeffs]
  ring

end HeineShephard.Planar
