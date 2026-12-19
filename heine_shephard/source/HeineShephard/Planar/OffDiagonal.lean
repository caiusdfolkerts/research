module

public import HeineShephard.Planar.DegenerateProbes

/-! # The six off-diagonal mixed areas

For prescribed off-diagonal entries we can take the first three bodies
to be segments. When two of those probes are parallel we can take all
four to be segments. This gives the unnumbered characterization in §3.2.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {B C : Mat 4}

theorem Triangle.reindex (h : Triangle B) (hb : B.IsSymm) (φ : Equiv.Perm (Fin 4)) :
    Triangle (B.submatrix φ φ) := by
  have h' (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      B (φ i) (φ j) * B (φ k) (φ l) ≤
        B (φ i) (φ k) * B (φ j) (φ l) + B (φ i) (φ l) * B (φ j) (φ k) :=
    h.distinct hb (φ.injective.ne hij) (φ.injective.ne hik) (φ.injective.ne hil)
      (φ.injective.ne hjk) (φ.injective.ne hjl) (φ.injective.ne hkl)
  constructor
  · apply h' 0 1 2 3 <;> decide
  constructor
  · have he := h' 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [symm_entry hb (φ 2) (φ 1)] at he
    exact he
  · have he := h' 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [symm_entry hb (φ 3) (φ 1),symm_entry hb (φ 3) (φ 2)] at he
    exact he

theorem Triangle.congr (ht : Triangle B) (h : ∀ i j, i ≠ j → C i j = B i j) : Triangle C := by
  unfold Triangle X Y Z
  rw [h 0 1 (by decide),h 2 3 (by decide),h 0 2 (by decide),h 1 3 (by decide),
    h 0 3 (by decide),h 1 2 (by decide)]
  exact ht

theorem hollow_degenerate (hb : B.IsSymm) (hn : Nonnegative B) (hz : ∀ i, B i i = 0)
    (ht : Triangle B) (hd : D B = 0) : Realized B := by
  have relabel (φ : Equiv.Perm (Fin 4)) (hp : B (φ 0) (φ 1) ≠ 0)
      (h12 : B (φ 1) (φ 2) = 0) : Realized B := by
    apply Realized.of_reindex φ
    refine two_probes_realize (symm_reindex hb _) (hn.reindex _) ⟨hz _,hz _,hz _⟩
      (lt_of_le_of_ne (hn _ _) hp.symm) h12 ((ht.reindex hb φ).eq_xy h12) ?_
    rw [submatrix_apply,submatrix_apply,hz,mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (hn _ _)) (hn _ _)
  by_cases h01 : B 0 1 = 0
  · by_cases h12 : B 1 2 = 0
    · by_cases h02 : B 0 2 = 0
      · exact parallel_probes hb hn ⟨hz _,hz _,hz _⟩ h01 h02 h12
      · apply relabel (Equiv.swap 1 2)
        · simpa [Equiv.swap_apply_def] using h02
        · simpa [Equiv.swap_apply_def,symm_entry hb 2 1] using h12
    · apply relabel (Equiv.swap 0 2)
      · simpa [Equiv.swap_apply_def,symm_entry hb 2 1] using h12
      · simpa [Equiv.swap_apply_def,symm_entry hb 1 0] using h01
  · by_cases h12 : B 1 2 = 0
    · exact relabel (Equiv.refl _) h01 h12
    · have h02 : B 0 2 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right h12)).resolve_left h01
      apply relabel (Equiv.swap 0 1)
      · simpa [Equiv.swap_apply_def,symm_entry hb 1 0] using h01
      · simpa [Equiv.swap_apply_def] using h02

def completion (B : Mat 4) (a : ℝ) : Mat 4 :=
  Matrix.of fun i j => if i = j then (if i = 3 then a else 0) else B i j

theorem completion_off (B : Mat 4) (a : ℝ) (i j : Fin 4) (h : i ≠ j) :
    completion B a i j = B i j := by simp [completion,h]

theorem completion_symm (hb : B.IsSymm) (a : ℝ) : (completion B a).IsSymm := by
  ext i j
  rw [transpose_apply]
  by_cases h : i = j
  · rw [h]
  · rw [completion_off _ _ _ _ (Ne.symm h),completion_off _ _ _ _ h,symm_entry hb]

theorem completion_nonneg (hn : Nonnegative B) {a : ℝ} (ha : 0 ≤ a) :
    Nonnegative (completion B a) := by
  intro i j
  simp only [completion,of_apply]
  split_ifs <;> first | exact ha | exact le_rfl | exact hn _ _

theorem Triangle.complete (ht : Triangle B) (hb : B.IsSymm) (hn : Nonnegative B) :
    ∃ a : ℝ, Realized (completion B a) := by
  rcases (mul_nonneg (mul_nonneg (hn 0 1) (hn 0 2)) (hn 1 2)).eq_or_lt with hd | hd
  · refine ⟨0,hollow_degenerate (completion_symm hb _) (completion_nonneg hn le_rfl)
      (fun i => by simp [completion]) (ht.congr (completion_off B _)) ?_⟩
    norm_num [D,completion]
    simpa using hd.symm
  obtain ⟨p,q,r,hp,hq,hr,hx,hy,hz⟩ := Probes.split ht
  change 0 < D B at hd
  let a := 2*Probes.S p q r / D B
  have ha : 0 ≤ a := by unfold a Probes.S; positivity
  have hD : D (completion B a) = D B := by norm_num [D,completion]
  have he : D (completion B a) * completion B a 3 3 = 2*Probes.S p q r := by
    rw [hD,show completion B a 3 3 = a from rfl]
    exact mul_div_cancel₀ _ hd.ne'
  refine ⟨a,Probes.realize (completion_symm hb a) (completion_nonneg hn ha)
    (hD.trans_gt hd) (by norm_num [ThreeProbes,completion]) ?_⟩
  rw [he,show X (completion B a) = X B by norm_num [X,completion],
    show Y (completion B a) = Y B by norm_num [Y,completion],
    show Z (completion B a) = Z B by norm_num [Z,completion],hx,hy,hz]
  exact Probes.hexagon hp hq hr

/-- The six prescribed off-diagonal entries have mixed-area realizations
exactly when the three products satisfy the triangle inequalities. -/
theorem six_off_diagonal (hb : B.IsSymm) (hn : Nonnegative B) :
    (∃ K : Tuple 4, ∀ i j, i ≠ j → mixedMatrix K i j = B i j) ↔ Triangle B := by
  constructor
  · rintro ⟨K,hK⟩
    exact (Realized.triangle (A := mixedMatrix K) ⟨K,rfl⟩).congr fun i j h => (hK i j h).symm
  · intro ht
    obtain ⟨a,K,hK⟩ := ht.complete hb hn
    exact ⟨K, by rw [hK]; exact completion_off _ _⟩

end HeineShephard.Planar
