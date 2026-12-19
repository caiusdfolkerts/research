module

public import HeineShephard.Arithmetic.GroupFrame

/-! Coordinate changes preserving both standard planes. -/

@[expose] public section
noncomputable section

open VolumePolynomials VolumePolynomials.Holonomy MeasureTheory

namespace HeineShephard.Arithmetic

def adjust (r s t c d : ℝ) : P3 →L[ℝ] P3 where
  toFun x := ![r*x 0 + s*x 1 + t*x 2, c*x 1, d*x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' k x := by ext i; fin_cases i <;> simp <;> ring
  cont := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop

theorem adjust_apply (r s t c d : ℝ) (x : P3) :
    adjust r s t c d x = ![r*x 0 + s*x 1 + t*x 2, c*x 1, d*x 2] := rfl

theorem adjust_det (r s t c d : ℝ) :
    LinearMap.det (adjust r s t c d).toLinearMap = r*c*d := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, adjust_apply]
  norm_num [Pi.single_apply]

theorem volume_endomorphism (T : P3 →L[ℝ] P3) (K : K3) :
    volume.real (mapBody T K : Set P3) = |LinearMap.det T.toLinearMap| * volume.real (K : Set P3) := by
  change volume.real (T.toLinearMap '' (K : Set P3)) = _
  simp only [measureReal_def]
  rw [Measure.addHaar_image_linearMap volume T.toLinearMap _, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

theorem triple_endomorphism (T : P3 →L[ℝ] P3) (K L M : K3) :
    triple (mapBody T K) (mapBody T L) (mapBody T M) =
      |LinearMap.det T.toLinearMap| * triple K L M := by
  rw [triple_difference dim3, triple_difference dim3]
  simp only [← mapBody_add, volume_endomorphism]
  ring

theorem triple_adjust (r s t c d : ℝ) (K L M : K3) :
    triple (mapBody (adjust r s t c d) K) (mapBody (adjust r s t c d) L)
      (mapBody (adjust r s t c d) M) = |r*c*d| * triple K L M := by
  rw [triple_endomorphism, adjust_det]

/-- The x scale absorbs the Haar factor. The y and z scales and one
shear send the transverse reference to (0,-1,1). -/
theorem adjust_central {v : P3} (h₁ : v 1 ≠ 0) (h₂ : v 2 ≠ 0)
    {J : ℝ} (hJ : 0 < J) :
    ∃ T : P3 →L[ℝ] P3, T v = refVec 0 1 ∧
      (∀ x, x 1 = 0 → T x 1 = 0) ∧ (∀ x, x 2 = 0 → T x 2 = 0) ∧
      (∀ K L M, triple (mapBody T K) (mapBody T L) (mapBody T M) = J * triple K L M) := by
  let r := J * v 1 * v 2
  let t := -(r * v 0) / v 2
  let c := -(1 / v 1)
  let d := 1 / v 2
  have he : r*c*d = -J := by
    unfold r c d
    field_simp
  refine ⟨adjust r 0 t c d, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [adjust_apply, refVec,t,c,d] <;> field_simp; ring
  · intro x hx
    simp [adjust_apply,hx]
  · intro x hx
    simp [adjust_apply,hx]
  · intro K L M
    rw [triple_adjust, he, abs_neg, abs_of_pos hJ]

end HeineShephard.Arithmetic
