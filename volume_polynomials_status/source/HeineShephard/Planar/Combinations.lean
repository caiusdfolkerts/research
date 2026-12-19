module

public import HeineShephard.Planar.Future

/-! # Nonnegative combinations of planar bodies and segments -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset MeasureTheory
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
namespace HeineShephard.Planar

variable {n m : ℕ} {B : Mat n}

def Realized (B : Mat n) : Prop := ∃ K : Tuple n, mixedMatrix K = B

theorem Realized.isMixed (h : Realized B) : IsMixedArea B := by
  obtain ⟨K, hK⟩ := h
  exact ⟨fromPlane ∘ K, realize_fromPlane hK⟩

theorem Realized.symm (h : Realized B) : B.IsSymm := by
  obtain ⟨K, rfl⟩ := h
  exact mixedMatrix_symm K

theorem Realized.reindex (h : Realized B) (φ : Fin m → Fin n) :
    Realized (B.submatrix φ φ) := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K ∘ φ, rfl⟩

theorem realized_zero (n : ℕ) : Realized (0 : Mat n) := by
  refine ⟨0, ?_⟩
  ext i j
  simp [mixedMatrix_apply]

def gram (B : Mat n) (V : Fin m → Vec n) : Mat m :=
  Matrix.of fun i j => B.toBilin'Aux (V i) (V j)

theorem gram_apply (V : Fin m → Vec n) (i j : Fin m) :
    gram B V i j = B.toBilin'Aux (V i) (V j) := rfl

theorem gram_symm (hb : B.IsSymm) (V : Fin m → Vec n) : (gram B V).IsSymm :=
  Matrix.ext fun _ _ => pairing_symm hb _ _

theorem gram_eq (V : Fin m → Vec n) :
    gram B V = (Matrix.of V) * B * (Matrix.of V)ᵀ := by
  ext i j
  let A := (Matrix.of V)ᵀ
  have he (k : Fin m) : A *ᵥ unitVec k = V k := by rw [unitVec, mulVec_single_one]; rfl
  have h := pairing_congr (B := B) A (unitVec i) (unitVec j)
  rw [pairing_unitVec, he, he, show Aᵀ = Matrix.of V by simp [A]] at h
  exact h.symm

theorem IndexOne.pullback (h : IndexOne B) (V : Fin m → Vec n) :
    IndexOne (gram B V) := by
  rw [gram_eq]
  simpa only [transpose_transpose] using h.congr (Matrix.of V)ᵀ

theorem Realized.pullback (h : Realized B) (V : Fin m → Vec n) (hv : ∀ i j, 0 ≤ V i j) :
    Realized (gram B V) := by
  obtain ⟨K, rfl⟩ := h
  refine ⟨fun i => ∑ j, (V i j) • K j, ?_⟩
  ext i j
  have he := form_eq_mixedArea volume K _ _ (hv i) (hv j)
  rw [form_apply] at he
  rw [mixedMatrix_apply, gram_apply, pairing_sum]
  exact he.symm

theorem Realized.of_gram (h : Realized B) {C : Mat m}
    (V : Fin m → Vec n) (hv : ∀ i j, 0 ≤ V i j)
    (he : ∀ i j, C i j = B.toBilin'Aux (V i) (V j)) : Realized C := by
  rw [show C = gram B V from Matrix.ext he]
  exact h.pullback V hv

theorem mixedArea_segments (u v : Point) :
    2 * mixedArea volume (segmentBody u) (segmentBody v) = |determinant u v| := by
  rw [mixedArea_symm, twice_mixedArea_segment]
  exact length_determinant_centeredSegment u v

theorem Realized.segments (v : Fin n → Point)
    (h : ∀ i j, 2 * B i j = |determinant (v i) (v j)|) : Realized B := by
  refine ⟨segmentBody ∘ v, ?_⟩
  ext i j
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    ((mixedArea_segments _ _).trans (h i j).symm)

theorem Realized.product (u v : Vec n) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i j, B i j = u i * v j + v i * u j) : Realized B := by
  let w : Fin 2 → Point := ![(1,0), (0,2)]
  let C : Mat 2 := !![0,1;1,0]
  have hc : Realized C := by
    apply Realized.segments w
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [C, w, determinant]
  apply hc.of_gram (fun i => ![u i, v i])
  · intro i j
    fin_cases j
    · exact hu i
    · exact hv i
  · intro i j
    rw [pairing_sum]
    simp [Fin.sum_univ_two, C, h]

theorem Realized.rankOne (u : Vec n) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i j, B i j = u i * u j) : Realized B := by
  apply Realized.product u (fun i => u i / 2) hu (fun i => div_nonneg (hu i) (by norm_num))
  intro i j
  rw [h]
  ring

theorem Realized.determinants (hb : B.IsSymm) (hn : Nonnegative B)
    (hz : ∀ i, B i i = 0) (i j : Fin n) (hp : 0 < B i j)
    (h : ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → k ≠ l →
      |B j k * B i l - B i k * B j l| = B i j * B k l) : Realized B := by
  have ha (k l : Fin n) : |B j k * B i l - B i k * B j l| = B i j * B k l := by
    by_cases hik : k = i
    · subst k
      simp [hz, symm_entry hb j i, abs_of_nonneg (hn _ _)]
    by_cases hjk : k = j
    · subst k
      simp [hz, abs_of_nonneg (hn _ _)]
    by_cases hil : l = i
    · subst l
      simp [hz, symm_entry hb j i, symm_entry hb k i, abs_of_nonneg (hn _ _), mul_comm]
    by_cases hjl : l = j
    · subst l
      simp [hz, symm_entry hb k j, abs_of_nonneg (hn _ _), mul_comm]
    by_cases hkl : k = l
    · subst l
      simp [hz, mul_comm]
    exact h k l hik hjk hil hjl hkl
  apply Realized.segments (fun k => (B j k / B i j, 2 * B i k))
  intro k l
  have he : determinant (B j k / B i j, 2 * B i k) (B j l / B i j, 2 * B i l) =
      2 * (B j k * B i l - B i k * B j l) / B i j := by
    unfold determinant
    ring
  rw [he, abs_div, abs_mul, ha, abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  field_simp

end HeineShephard.Planar
