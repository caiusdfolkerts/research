module

public import Diagonal.Geometry
public import Diagonal.GridBounds

@[expose] public section

/-! # The multiplicities in the mesh comparison

Grid dominance controls ordinary coefficients. The numerator and diagonal energy
both transform exactly, including on faces where entries vanish.
-/

open Set VolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def fromOrdinary {n d : ℕ} (p : Coefficients n d) : Coefficients n d :=
  fun i => p i / (multiplicity i : ℝ)

theorem ordinary_fromOrdinary {n d : ℕ} (p : Coefficients n d) :
    ordinary (fromOrdinary p) = p := by
  funext i
  have hm : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
  unfold ordinary fromOrdinary
  field_simp

def meshWeight {n d : ℕ} (w : Coefficients n d) : Coefficients n d :=
  fun i => w i / (multiplicity i : ℝ)^2

def meshNumerator {n d : ℕ} (J : Finset (MultiIndex n d)) : Coefficients n d :=
  fun i => if i ∈ J then (multiplicity i : ℝ)⁻¹ else 0

theorem meshWeight_pos {n d : ℕ} {w : Coefficients n d} (hw : ∀ i, 0 < w i)
    (i : MultiIndex n d) : 0 < meshWeight w i := by
  have hm : (0 : ℝ) < multiplicity i := by exact_mod_cast multiplicity_pos i
  exact div_pos (hw i) (sq_pos_of_pos hm)

theorem meshNumerator_nonneg {n d : ℕ} (J : Finset (MultiIndex n d)) (i) :
    0 ≤ meshNumerator J i := by
  unfold meshNumerator
  split_ifs <;> positivity

theorem ratio_ordinary {n d : ℕ} (J : Finset (MultiIndex n d)) (w v : Coefficients n d) :
    GridBounds.ratio (meshWeight w) (meshNumerator J) (ordinary v) = ratio J w v := by
  classical
  have hnum : GridBounds.linearValue (meshNumerator J) (ordinary v) = ∑ i ∈ J, v i := by
    calc
      _ = ∑ i, if i ∈ J then v i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have hm : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
        by_cases hi : i ∈ J <;> simp [meshNumerator, ordinary, hi, ← mul_assoc, hm]
      _ = _ := by simp
  have hen : Separation.energy (meshWeight w) (ordinary v) = Separation.energy w v := by
    apply Finset.sum_congr rfl
    intro i _
    have hm : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
    unfold meshWeight ordinary
    field_simp
  rw [GridBounds.ratio, hnum, hen, ratio]

theorem ordinaryRayRatio_smul {ι : Type*} [Fintype ι] (h ℓ p : ι → ℝ)
    {a : ℝ} (ha : a ≠ 0) : GridBounds.ratio h ℓ (a • p) = GridBounds.ratio h ℓ p := by
  have hlin : GridBounds.linearValue ℓ (a • p) = a * GridBounds.linearValue ℓ p := by
    unfold GridBounds.linearValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ℓ i * (a * p i) = _
    ring
  simp only [GridBounds.ratio, hlin, energy_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ha)

end Diagonal.Geometry
