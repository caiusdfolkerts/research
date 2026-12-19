module

public import HeineShephard.Planar.ThreeSegments

/-! # Degenerate cases of the three-segment criterion -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {B : Mat 4}

/-- All three pairwise mixed areas vanish. The fourth column is unrestricted
apart from entrywise nonnegativity. -/
theorem parallel_probes (hb : B.IsSymm) (hn : Nonnegative B) (hz : ThreeProbes B)
    (h01 : B 0 1 = 0) (h02 : B 0 2 = 0) (h12 : B 1 2 = 0) : Realized B := by
  obtain ⟨h0,h1,h2⟩ := hz
  apply Realized.product ![B 0 3,B 1 3,B 2 3,B 3 3 / 2] ![0,0,0,1]
  · intro i
    fin_cases i
    · exact hn _ _
    · exact hn _ _
    · exact hn _ _
    · exact div_nonneg (hn _ _) (by norm_num)
  · intro i
    fin_cases i <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [symm_entry hb 1 0,symm_entry hb 2 0,symm_entry hb 2 1,
        symm_entry hb 3 0,symm_entry hb 3 1,symm_entry hb 3 2,h0,h1,h2,h01,h02,h12]

theorem Triangle.eq_xy (ht : Triangle B) (h12 : B 1 2 = 0) :
    B 0 1 * B 2 3 = B 0 2 * B 1 3 := by
  obtain ⟨hx,hy,_⟩ := ht
  simp only [X,Y,Z,h12,mul_zero,add_zero] at hx hy
  exact le_antisymm hx hy

theorem two_probes_realize (hb : B.IsSymm) (hn : Nonnegative B) (hz : ThreeProbes B)
    (hp : 0 < B 0 1) (h12 : B 1 2 = 0) (he : B 0 1 * B 2 3 = B 0 2 * B 1 3)
    (ha : B 0 1 * B 3 3 ≤ 2*B 0 3 * B 1 3) : Realized B := by
  obtain ⟨h0,h1,h2⟩ := hz
  let φ : Fin 3 → Fin 4 := ![0,1,3]
  let C := B.submatrix φ φ
  have hC : C.IsSymm := symm_reindex hb _
  have hminor (i j : Fin 3) (hij : i < j) : C i i * C j j ≤ C i j ^ 2 := by
    have h : C i i = 0 := by
      fin_cases i
      · exact h0
      · exact h1
      · change (2 : Fin 3) < j at hij
        omega
    rw [h,zero_mul]
    exact sq_nonneg _
  have hd : 0 ≤ C.det := by
    rw [det_fin_three]
    norm_num [C,φ,h0,h1,symm_entry hb 1 0,symm_entry hb 3 0,symm_entry hb 3 1]
    linarith only [mul_le_mul_of_nonneg_left ha hp.le]
  have hr : Realized C := (isMixedArea_iff_matrix hC).mp
    ((heine_three hC (hn.reindex φ)).mpr ⟨hminor,hd⟩)
  let f : Fin 4 → Fin 3 := ![0,1,1,2]
  let s : Vec 4 := ![1,1,B 0 2 / B 0 1,1]
  have hs (i) : 0 ≤ s i := by
    fin_cases i
    · exact zero_le_one
    · exact zero_le_one
    · exact div_nonneg (hn _ _) hp.le
    · exact zero_le_one
  apply hr.of_gram (fun i => s i • unitVec (f i))
  · exact fun i j => mul_nonneg (hs i) (unitVec_nonneg _ _)
  · intro i j
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,pairing_unitVec]
    fin_cases i <;> fin_cases j <;>
      norm_num [C,φ,s,f,h0,h1,h2,h12,symm_entry hb 1 0,symm_entry hb 2 0,
        symm_entry hb 2 1,symm_entry hb 3 0,symm_entry hb 3 1,symm_entry hb 3 2] <;>
      field_simp <;> linarith only [he]

/-- The two conditions on page 11 after relabeling the probes. -/
theorem two_probes (hb : B.IsSymm) (hn : Nonnegative B) (hz : ThreeProbes B)
    (hp : 0 < B 0 1) (h12 : B 1 2 = 0) :
    IsMixedArea B ↔ B 0 1 * B 2 3 = B 0 2 * B 1 3 ∧ B 0 1 * B 3 3 ≤ 2*B 0 3 * B 1 3 := by
  constructor
  · intro h
    have hh : Realized B := (isMixedArea_iff_matrix hb).mp h
    exact ⟨hh.triangle.eq_xy h12, by linarith only [hh.plucker 0 1 3 3]⟩
  · rintro ⟨he,ha⟩
    exact (two_probes_realize hb hn hz hp h12 he ha).isMixed

end HeineShephard.Planar
