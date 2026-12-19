module

public import HeineShephard.Planar.Failure

/-! # Pairs of plane directions and open sectors -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Plucker

variable {u v w p q : Point} {r s : ℝ}

def Along (u d : Point) : Prop := ∃ a : ℝ, 0 < a ∧ d = a • u

def Sector (u v d : Point) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ d = a • u + b • v

def ClosedSector (u v d : Point) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ d = a • u + b • v

theorem Along.refl (u : Point) : Along u u := ⟨1, one_pos, (one_smul _ _).symm⟩

theorem Along.symm (h : Along u v) : Along v u := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a⁻¹, inv_pos.mpr ha, (inv_smul_smul₀ ha.ne' _).symm⟩

theorem Along.trans (h : Along u v) (h' : Along v w) : Along u w := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  exact ⟨b*a, mul_pos hb ha, smul_smul _ _ _⟩

theorem Sector.symm (h : Sector u v w) : Sector v u w := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨b,a,hb,ha,add_comm _ _⟩

theorem Sector.scale (h : Sector u v w) (hw : Along w p) : Sector u v p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := hw
  exact ⟨c*a,c*b,mul_pos hc ha,mul_pos hc hb, by rw [smul_add, smul_smul, smul_smul]⟩

theorem Sector.change_left (h : Sector p v w) (hp : Along u p) : Sector u v w := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := hp
  exact ⟨a*c,b,mul_pos ha hc,hb, by rw [smul_smul]⟩

theorem Sector.change (h : Sector p q w) (hp : Along u p) (hq : Along v q) :
    Sector u v w := ((h.change_left hp).symm.change_left hq).symm

theorem Sector.nested (h : Sector u v w) (hp : Sector u w p) : Sector u v p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := hp
  refine ⟨c+d*a, d*b, add_pos hc (mul_pos hd ha), mul_pos hd hb, ?_⟩
  rw [smul_add, smul_smul, smul_smul, add_smul, add_assoc]

theorem Sector.split (h : Sector u v w) (hp : ClosedSector u v p) :
    ClosedSector u w p ∨ ClosedSector v w p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := hp
  rcases le_total (d*a) (c*b) with he | he
  · refine Or.inl ⟨c - d / b * a, d / b, sub_nonneg.mpr ?_, div_nonneg hd hb.le, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hb]
      exact he
    · rw [sub_smul, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hb.ne']
      abel
  · refine Or.inr ⟨d - c / a * b, c / a, sub_nonneg.mpr ?_, div_nonneg hc ha.le, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ ha]
      exact he
    · rw [sub_smul, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ ha.ne']
      abel

theorem det_swap (u v : Point) : determinant v u = -determinant u v := by
  unfold determinant
  ring

theorem det_self (u : Point) : determinant u u = 0 := by unfold determinant; ring

theorem det_combo (u v : Point) (r s : ℝ) :
    determinant u (r • u + s • v) = s * determinant u v := by
  simp only [determinant, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem det_smul (u v : Point) (a : ℝ) :
    determinant u (a • v) = a * determinant u v := by
  simpa using det_combo u v 0 a

theorem Sector.independent (h : Sector u v w) (hd : determinant u v ≠ 0) :
    determinant u w ≠ 0 := by
  obtain ⟨_, _, _, hb, rfl⟩ := h
  rw [det_combo]
  exact mul_ne_zero hb.ne' hd

theorem Sector.nonzero (h : Sector u v w) (hd : determinant u v ≠ 0) : w ≠ 0 := by
  intro hz
  exact h.independent hd (by simp [hz, determinant])

theorem Sector.not_along (h : Sector u v w) (hd : determinant u v ≠ 0) :
    ¬ Along u w := by
  rintro ⟨a,_,rfl⟩
  exact h.independent hd (by rw [det_smul, det_self, mul_zero])

theorem coordinates (hd : determinant u v ≠ 0) (p : Point) :
    ∃ r s : ℝ, p = r • u + s • v := by
  refine ⟨determinant p v / determinant u v, determinant u p / determinant u v, ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  all_goals field_simp; unfold determinant; ring

theorem collinear (hu : u ≠ 0) (hd : determinant u v = 0) : ∃ a : ℝ, v = a • u := by
  unfold determinant at hd
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun h => hu (Prod.ext hx h)
    have hv : v.1 = 0 := (mul_eq_zero.mp (show u.2*v.1=0 by rw [hx] at hd; linarith)).resolve_left hy
    exact ⟨v.2 / u.2, by ext <;> simp [hx, hv, hy]⟩
  · refine ⟨v.1/u.1, ?_⟩
    ext
    · simp [hx]
    · rw [Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith

theorem det_swap_ne (h : determinant u v ≠ 0) : determinant v u ≠ 0 := by
  rw [det_swap u v]
  exact neg_ne_zero.mpr h

theorem third {i j : Fin 3} (hij : i ≠ j) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem triple_sum {E : Type} [AddCommMonoid E] (e : Fin 3 → E) {i j k : Fin 3}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    e i + e j + e k = ∑ a, e a := by
  have he : ({i,j,k} : Finset (Fin 3)) = Finset.univ := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    omega
  rw [← he, Finset.sum_insert (by simp [hij, Ne.symm hki]), Finset.sum_insert (by simp [Ne.symm hkj]),
    Finset.sum_singleton, add_assoc]

end HeineShephard.Planar.Plucker
