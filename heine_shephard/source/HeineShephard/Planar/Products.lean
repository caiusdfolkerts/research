module

public import HeineShephard.Planar.Plucker
public import HeineShephard.Planar.HeineDeterminant

/-! # Permutations of the four labels and the three products -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {n m : ℕ} {A : Mat n} {B : Mat 4}

theorem IndexOne.reindex (h : IndexOne A) (φ : Fin m → Fin n) :
    IndexOne (A.submatrix φ φ) := by
  have he : A.submatrix φ φ = gram A (unitVec ∘ φ) := by
    ext i j
    rw [Matrix.submatrix_apply, gram_apply, Function.comp_apply, Function.comp_apply,
      pairing_unitVec]
  rw [he]
  exact h.pullback _

theorem Nonnegative.reindex (h : Nonnegative A) (φ : Fin m → Fin n) :
    Nonnegative (A.submatrix φ φ) := fun _ _ => h _ _

theorem Realized.of_reindex (φ : Equiv.Perm (Fin n)) (h : Realized (A.submatrix φ φ)) :
    Realized A := by
  simpa [Matrix.submatrix_submatrix] using h.reindex φ.symm

theorem symm_reindex (hb : A.IsSymm) (φ : Fin m → Fin n) :
    (A.submatrix φ φ).IsSymm :=
  Matrix.ext fun _ _ => symm_entry hb _ _

set_option maxHeartbeats 800000 in
theorem Triangle.distinct (h : Triangle B) (hb : B.IsSymm) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    B i j * B k l ≤ B i k * B j l + B i l * B j k := by
  have hzero (a b c : Fin 4) (ha : a ≠ 0) (hb' : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
      (hac : a ≠ c) (hbc : b ≠ c) :
      B 0 a * B b c ≤ B 0 b * B a c + B 0 c * B a b := by
    have hs : (a=1 ∧ b=2 ∧ c=3) ∨ (a=1 ∧ b=3 ∧ c=2) ∨
        (a=2 ∧ b=1 ∧ c=3) ∨ (a=2 ∧ b=3 ∧ c=1) ∨
        (a=3 ∧ b=1 ∧ c=2) ∨ (a=3 ∧ b=2 ∧ c=1) := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> first | contradiction | decide
    obtain ⟨h₁,h₂,h₃⟩ := h
    unfold X Y Z at h₁ h₂ h₃
    rcases hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
        (try simp only [symm_entry hb 2 1, symm_entry hb 3 1, symm_entry hb 3 2]) <;> linarith only [h₁,h₂,h₃]
  by_cases hi : i = 0
  · subst i
    exact hzero j k l (Ne.symm hij) (Ne.symm hik) (Ne.symm hil) hjk hjl hkl
  by_cases hj : j = 0
  · subst j
    rw [symm_entry hb i 0]
    linarith only [hzero i k l hi (Ne.symm hjk) (Ne.symm hjl) hik hil hkl]
  by_cases hk : k = 0
  · subst k
    rw [symm_entry hb i 0, symm_entry hb j 0, symm_entry hb i l, symm_entry hb j l]
    linarith only [hzero l i j (Ne.symm hkl) hi hj (Ne.symm hil) (Ne.symm hjl) hij]
  have hl : l = 0 := by omega
  subst l
  rw [symm_entry hb i 0, symm_entry hb j 0, symm_entry hb k 0, symm_entry hb i k,
    symm_entry hb j k]
  linarith only [hzero k i j hk hi hj (Ne.symm hik) (Ne.symm hjk) hij]

theorem equality_relabel (hb : B.IsSymm) (he : TriangleEquality B) :
    ∃ φ : Equiv.Perm (Fin 4), Y (B.submatrix φ φ) = X (B.submatrix φ φ) + Z (B.submatrix φ φ) := by
  rcases he with h | h | h
  · refine ⟨Equiv.swap 1 2, ?_⟩
    norm_num [X,Y,Z,Equiv.swap_apply_def,symm_entry hb 2 1] at h ⊢
    exact h
  · exact ⟨Equiv.refl _, h⟩
  · refine ⟨Equiv.swap 2 3, ?_⟩
    norm_num [X,Y,Z,Equiv.swap_apply_def,symm_entry hb 3 2] at h ⊢
    exact h

theorem hollow_equality (hb : B.IsSymm) (hn : Nonnegative B)
    (hz : ∀ i, B i i = 0) (hp : 0 < B 0 1) (he : Y B = X B + Z B) : Realized B := by
  apply Realized.determinants hb hn hz 0 1 hp
  intro k l hk0 hk1 hl0 hl1 hkl
  unfold X Y Z at he
  rcases (show (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 2) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [show B 1 2 * B 0 3 - B 0 2 * B 1 3 = -(B 0 1 * B 2 3) by linarith,
      abs_neg, abs_of_nonneg (mul_nonneg hp.le (hn _ _))]
  · rw [symm_entry hb 3 2,
      show B 1 3 * B 0 2 - B 0 3 * B 1 2 = B 0 1 * B 2 3 by linarith,
      abs_of_nonneg (mul_nonneg hp.le (hn _ _))]

end HeineShephard.Planar
