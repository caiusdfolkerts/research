module

public import VolumePolynomials.PlanarNormalization

/-! # Keeping the two areas independent in diagonal normalization

Adapted from Caius Folkerts' VolumePolynomials.PlanarNormalization.
The four parameters in §5.1 are independent, in particular the two
coefficients b and c can differ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Module VolumePolynomials
open scoped Pointwise BigOperators
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarCorner PlanarEdges
open PlanarInteraction (normalizeA normalizeB normalizeC triple triple_diagonal)

/-- These are literal coefficient equalities, with no abstract mixed-volume
operation. In the lifted case `τ` is the mean fiber area and `κ = cₖ`.
In the cubic case `τ = area A` and `κ = 1`. -/
structure RepeatedCoefficientData (R u b c κ : ℝ) where
  A : ConvexBody Plane
  B : ConvexBody Plane
  C : ConvexBody Plane
  M : ℝ
  τ : ℝ
  M_pos : 0 < M
  τ_nonneg : 0 ≤ τ
  AAB : M * τ * height B = κ * u
  AAC : M * τ * height C = κ * u
  BBA : M * volume.real (B : Set Plane) * width A = b
  BBC : M * volume.real (B : Set Plane) * width C = b
  CCA : M * volume.real (C : Set Plane) * height A = c * R
  CCB : M * volume.real (C : Set Plane) * width B = c
  area_lower : τ / κ ≤ volume.real (A : Set Plane)
  ABC : M * (6 * triple A B C) = R + 1

structure NormalizedPlanarData (R u b c : ℝ) where
  A : ConvexBody Plane
  B : ConvexBody Plane
  C : ConvexBody Plane
  T : ℝ
  T_pos : 0 < T
  A_width : width A = 1
  A_height : height A = R
  A_area : u * T ≤ volume.real (A : Set Plane)
  B_width : width B = 1
  B_height : height B = 1
  C_width : width C = 1
  C_height : height C = 1
  B_area : volume.real (B : Set Plane) = b * T
  C_area : volume.real (C : Set Plane) = c * T
  triple_value : 6 * triple A B C = (R+1) * T

theorem RepeatedCoefficientData.positive_factors {R u b c κ : ℝ}
    (D : RepeatedCoefficientData R u b c κ) (hu : 0 < u) (hb₀ : 0 < b) (hc₀ : 0 < c) (hκ : 0 < κ) :
    0 < width D.A ∧ 0 < width D.B ∧ 0 < height D.B ∧ 0 < D.τ := by
  have ha : 0 < width D.A := by
    by_contra! h
    have hz : width D.A = 0 := le_antisymm h measureReal_nonneg
    have he := D.BBA
    rw [hz, mul_zero] at he
    linarith only [he,hb₀,hc₀]
  have hc : 0 < width D.B := by
    by_contra! h
    have hz : width D.B = 0 := le_antisymm h measureReal_nonneg
    have he := D.CCB
    rw [hz, mul_zero] at he
    linarith only [he,hb₀,hc₀]
  have hτ : 0 < D.τ := by
    by_contra! h
    have hz : D.τ = 0 := le_antisymm h D.τ_nonneg
    have he := D.AAB
    rw [hz, mul_zero, zero_mul] at he
    have : 0 < κ * u := by positivity
    linarith
  have hl : 0 < height D.B := by
    by_contra! h
    have hz : height D.B = 0 := le_antisymm h measureReal_nonneg
    have he := D.AAB
    rw [hz, mul_zero] at he
    have : 0 < κ * u := by positivity
    linarith
  exact ⟨ha, hc, hl, hτ⟩

theorem RepeatedCoefficientData.width_relations {R u b c κ : ℝ}
    (D : RepeatedCoefficientData R u b c κ) (hu : 0 < u) (hb₀ : 0 < b) (hc₀ : 0 < c) (hκ : 0 < κ) :
    height D.C = height D.B ∧ width D.C = width D.A ∧ height D.A = R * width D.B := by
  obtain ⟨ha, hc, hl, hτ⟩ := D.positive_factors hu hb₀ hc₀ hκ
  have hB : D.M * volume.real (D.B : Set Plane) ≠ 0 := by
    intro h
    have he := D.BBA
    rw [h, zero_mul] at he
    linarith only [he,hb₀,hc₀]
  have hC : D.M * volume.real (D.C : Set Plane) ≠ 0 := by
    intro h
    have he := D.CCB
    rw [h, zero_mul] at he
    linarith only [he,hb₀,hc₀]
  refine ⟨mul_left_cancel₀ (mul_ne_zero D.M_pos.ne' hτ.ne')
    (D.AAC.trans D.AAB.symm), mul_left_cancel₀ hB (D.BBC.trans D.BBA.symm), ?_⟩
  apply mul_left_cancel₀ hC
  calc
    _ = c * R := D.CCA
    _ = R * (D.M * volume.real (D.C : Set Plane) * width D.B) := by rw [D.CCB]; ring
    _ = _ := by ring

def normalizationScale {R u b c κ : ℝ} (D : RepeatedCoefficientData R u b c κ) : ℝ :=
  1 / (D.M * width D.A * width D.B * height D.B)

theorem normalizationScale_pos {R u b c κ : ℝ}
    (D : RepeatedCoefficientData R u b c κ) (hu : 0 < u) (hb₀ : 0 < b) (hc₀ : 0 < c) (hκ : 0 < κ) :
    0 < normalizationScale D := by
  obtain ⟨ha, hc, hl, _⟩ := D.positive_factors hu hb₀ hc₀ hκ
  exact div_pos (by norm_num) (mul_pos (mul_pos (mul_pos D.M_pos ha) hc) hl)

theorem RepeatedCoefficientData.normalized_area_identities {R u b c κ : ℝ}
    (D : RepeatedCoefficientData R u b c κ) (hu : 0 < u) (hb₀ : 0 < b) (hc₀ : 0 < c) (hκ : 0 < κ) :
    volume.real (normalizeB (width D.B) (height D.B) D.B : Set Plane) = b * normalizationScale D ∧
    volume.real (normalizeC (width D.A) (height D.B) D.C : Set Plane) = c * normalizationScale D ∧
    D.τ / κ / (width D.A * width D.B) = u * normalizationScale D := by
  obtain ⟨ha, hc, hl, hτ⟩ := D.positive_factors hu hb₀ hc₀ hκ
  have hBa := D.BBA
  have hCb := D.CCB
  have hAa := D.AAB
  constructor
  · rw [normalizeB, area_mapBody, diagonalLinear_det,
      abs_of_pos (mul_pos (inv_pos.mpr hc) (inv_pos.mpr hl))]
    unfold normalizationScale
    field_simp [D.M_pos.ne', ha.ne', hc.ne', hl.ne']
    nlinarith [congrArg (fun x : ℝ => x * height D.B * width D.B) hBa]
  constructor
  · rw [normalizeC, area_mapBody, diagonalLinear_det,
      abs_of_pos (mul_pos (inv_pos.mpr ha) (inv_pos.mpr hl))]
    unfold normalizationScale
    field_simp [D.M_pos.ne', ha.ne', hc.ne', hl.ne']
    nlinarith [congrArg (fun x : ℝ => x * height D.B * width D.A) hCb]
  · unfold normalizationScale
    field_simp [D.M_pos.ne', ha.ne', hc.ne', hl.ne', hκ.ne']
    nlinarith [congrArg (fun x : ℝ => x * width D.A * width D.B) hAa]

/-- The same diagonal normalization proves the cubic statement and the
averaged higher-dimensional statement, without discarding its Jacobian. -/
def RepeatedCoefficientData.normalize {R u b c κ : ℝ}
    (D : RepeatedCoefficientData R u b c κ) (hu : 0 < u) (hb₀ : 0 < b) (hc₀ : 0 < c) (hκ : 0 < κ) :
    NormalizedPlanarData R u b c := by
  obtain ⟨ha, hc, hl, hτ⟩ := D.positive_factors hu hb₀ hc₀ hκ
  obtain ⟨hf, he, hb⟩ := D.width_relations hu hb₀ hc₀ hκ
  obtain ⟨hBa, hCa, hAa⟩ := D.normalized_area_identities hu hb₀ hc₀ hκ
  refine ⟨normalizeA (width D.A) (width D.B) D.A,
    normalizeB (width D.B) (height D.B) D.B,
    normalizeC (width D.A) (height D.B) D.C,
    normalizationScale D, normalizationScale_pos D hu hb₀ hc₀ hκ, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hBa, hCa, ?_⟩
  · rw [normalizeA, width_map_diagonal, abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
  · rw [normalizeA, height_map_diagonal, abs_of_pos (inv_pos.mpr hc), hb]
    field_simp [hc.ne']
  · rw [normalizeA, area_mapBody, diagonalLinear_det,
      abs_of_pos (mul_pos (inv_pos.mpr ha) (inv_pos.mpr hc)), ← hAa]
    have h := div_le_div_of_nonneg_right D.area_lower (mul_pos ha hc).le
    simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using h
  · rw [normalizeB, width_map_diagonal, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
  · rw [normalizeB, height_map_diagonal, abs_of_pos (inv_pos.mpr hl), inv_mul_cancel₀ hl.ne']
  · rw [normalizeC, width_map_diagonal, abs_of_pos (inv_pos.mpr ha), he, inv_mul_cancel₀ ha.ne']
  · rw [normalizeC, height_map_diagonal, abs_of_pos (inv_pos.mpr hl), hf, inv_mul_cancel₀ hl.ne']
  · rw [normalizeA, normalizeB, normalizeC, triple_diagonal,
      abs_of_pos (mul_pos (inv_pos.mpr hl) (mul_pos (inv_pos.mpr ha) (inv_pos.mpr hc)))]
    unfold normalizationScale
    have habc := D.ABC
    field_simp [D.M_pos.ne', ha.ne', hc.ne', hl.ne']
    nlinarith [congrArg (fun x : ℝ => x * width D.A * width D.B * height D.B) habc]

theorem RepeatedCoefficientData.normalize_area_eq {R u b c κ : ℝ}
    (D : RepeatedCoefficientData R u b c κ) (hu : 0 < u) (hb₀ : 0 < b) (hc₀ : 0 < c) (hκ : 0 < κ)
    (harea : volume.real (D.A : Set Plane) = D.τ / κ) :
    volume.real ((D.normalize hu hb₀ hc₀ hκ).A : Set Plane) = u * (D.normalize hu hb₀ hc₀ hκ).T := by
  obtain ⟨ha, hc, hl, _⟩ := D.positive_factors hu hb₀ hc₀ hκ
  change volume.real (normalizeA (width D.A) (width D.B) D.A : Set Plane) =
    u * normalizationScale D
  rw [normalizeA, area_mapBody, diagonalLinear_det,
    abs_of_pos (mul_pos (inv_pos.mpr ha) (inv_pos.mpr hc)), harea,
    ← (D.normalized_area_identities hu hb₀ hc₀ hκ).2.2]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end HeineShephard.Interaction
