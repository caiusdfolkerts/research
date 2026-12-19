module

public import HeineShephard.Planar.Zonotope

/-! Three nonnegative forms for hollow matrices and isolated rows. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {n : ℕ} {B : Mat n} {A : Mat 3}

theorem ThreeForms.star (hb : B.IsSymm) (hn : Nonnegative B) (i : Fin n)
    (hz : ∀ k l, k ≠ i → l ≠ i → B k l = 0) : ThreeForms B := by
  apply ThreeForms.product (unitVec i) (fun k => if k = i then B i i/2 else B i k)
    (unitVec_nonneg i)
  · intro k
    split
    · exact div_nonneg (hn i i) (by norm_num)
    · exact hn _ _
  intro k l
  by_cases hk : k = i <;> by_cases hl : l = i
  · subst k l
    simp [unitVec]
  · subst k
    simp [unitVec,hl]
  · subst l
    simp [unitVec,hk,symm_entry hb k i]
  · simp [unitVec,hk,hl,hz k l hk hl]

theorem ThreeForms.isolated (h : IndexOne B) (hb : B.IsSymm) (hn : Nonnegative B)
    (i : Fin n) (hi : 0 < B i i) (hz : ∀ j, j ≠ i → B i j = 0) : ThreeForms B := by
  apply ThreeForms.star hb hn i
  intro k l hk _
  have hp : 0 < B.toBilin'Aux (unitVec i) (unitVec i) := by rwa [pairing_unitVec]
  have hor : B.toBilin'Aux (unitVec i) (unitVec k) = 0 := by rw [pairing_unitVec,hz k hk]
  simpa only [pairing_unitVec] using h.radical hb hp (hn.units i k).1 hor (unitVec l)

theorem ThreeForms.hollow (hb : A.IsSymm) (hn : Nonnegative A)
    (hz : ∀ i, A i i = 0) : ThreeForms A := by
  rcases (hn 0 1).eq_or_lt with h01|h01
  · apply star hb hn 2
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [symm_entry hb 1 0]
  rcases (hn 0 2).eq_or_lt with h02|h02
  · apply star hb hn 1
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [symm_entry hb 2 0]
  rcases (hn 1 2).eq_or_lt with h12|h12
  · apply star hb hn 0
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [symm_entry hb 2 1]
  let a := Real.sqrt (2*A 0 1*A 0 2/A 1 2)
  let b := 2*A 0 1/a
  let c := 2*A 0 2/a
  have ha : 0 < a := by unfold a; positivity
  have hx : 0 < b := by unfold b; positivity
  have hy : 0 < c := by unfold c; positivity
  have hab : a*b = 2*A 0 1 := mul_div_cancel₀ _ ha.ne'
  have hac : a*c = 2*A 0 2 := mul_div_cancel₀ _ ha.ne'
  have hbc : b*c = 2*A 1 2 := by
    have ht : a^2 = 2*A 0 1*A 0 2/A 1 2 := Real.sq_sqrt (by positivity)
    unfold b c
    rw [div_mul_div_comm,← sq,ht]
    field_simp
  refine ⟨Matrix.diagonal ![a,b,c],?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply] <;> positivity
  · ext i j
    erw [gram_apply,pairing_sum]
    fin_cases i <;> fin_cases j <;>
      norm_num [generatorMatrix,Fin.sum_univ_three,Matrix.diagonal_apply,hz,
        symm_entry hb 1 0,symm_entry hb 2 0,symm_entry hb 2 1] <;>
      linarith only [hab,hac,hbc]

end HeineShephard.Planar
