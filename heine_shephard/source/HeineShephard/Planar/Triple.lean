module

public import HeineShephard.Planar.SupportSector

/-! # Three balanced edge vectors in a putative counterexample -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Plucker

abbrev Three := Fin 3 → Point

structure Triple (e : Three) : Prop where
  balanced : ∑ i, e i = 0
  indep : ∀ i j, i ≠ j → determinant (e i) (e j) ≠ 0

variable {A B C D : PlanarBody} {e f : Three} {i j k : Fin 3} {p : Point}

theorem Bad.no_common (h : Bad A B C D) (ha : Represents A e) (hc : Polygon C)
    (hd : Polygon D) (hij : i ≠ j) : ¬ Common B (e i) (e j) := by
  rintro ⟨p,hp,hi,hj⟩
  obtain ⟨k,hki,hkj⟩ := third hij
  obtain ⟨q,hq,hk⟩ := hit B (e k)
  apply h.no_two ha hc hd hp hq
  intro l
  rcases (show l = i ∨ l = j ∨ l = k by omega) with rfl | rfl | rfl
  · exact Or.inl hi
  · exact Or.inl hj
  · exact Or.inr hk

theorem Bad.nonparallel (h : Bad A B C D) (ha : Represents A e) (hc : Polygon C)
    (hd : Polygon D) (hij : i ≠ j) {a : ℝ} (ha' : 0 ≤ a) :
    e j ≠ a • e i := by
  intro he
  apply h.no_common ha hc hd hij
  rw [he]
  exact Common.scale _ _ ha'

theorem Bad.triple (h : Bad A B C D) (ha : Represents A e) (hc : Polygon C)
    (hd : Polygon D) : Triple e := by
  refine ⟨rep_balance ha, fun i j hij he => ?_⟩
  have hi : e i ≠ 0 := by simpa using h.nonparallel ha hc hd (Ne.symm hij) (show (0:ℝ) ≤ 0 from le_rfl)
  obtain ⟨a, ha'⟩ := collinear hi he
  have hn : a < 0 := lt_of_not_ge fun hh => h.nonparallel ha hc hd hij hh ha'
  obtain ⟨k,hki,hkj⟩ := third hij
  have hs := (triple_sum e hij hki hkj).trans (rep_balance ha)
  have hk : e k = (-1-a) • e i := by
    rw [sub_smul, neg_one_smul, ← ha']
    exact eq_neg_of_add_eq_zero_right hs |>.trans (by abel)
  rcases le_or_gt 0 (-1-a) with hp | hp
  · exact h.nonparallel ha hc hd (Ne.symm hki) hp hk
  · apply h.nonparallel ha hc hd (Ne.symm hkj) (div_pos_of_neg_of_neg hp hn).le
    rw [hk, ha', smul_smul, div_mul_cancel₀ _ hn.ne]

theorem Triple.third (he : Triple e) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    e k = -e i - e j := by
  have hs := (triple_sum e hij hki hkj).trans he.balanced
  exact eq_neg_of_add_eq_zero_right hs |>.trans (by abel)

theorem Triple.det_third (he : Triple e) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    determinant (e i) (e k) = -determinant (e i) (e j) := by
  rw [he.third hij hki hkj]
  simp only [determinant, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  ring

theorem Triple.no_sector (he : Triple e) (hij : i ≠ j) (k : Fin 3) :
    ¬ Sector (e i) (e j) (e k) := by
  intro h
  by_cases hi : k = i
  · subst k
    exact h.not_along (he.indep _ _ hij) (Along.refl _)
  by_cases hj : k = j
  · subst k
    exact h.symm.not_along (he.indep _ _ (Ne.symm hij)) (Along.refl _)
  obtain ⟨r,s,_,hs,hk⟩ := h
  have hd := he.det_third hij hi hj
  rw [hk, det_combo] at hd
  have hz : (1+s) * determinant (e i) (e j) = 0 := by linarith
  exact mul_ne_zero (add_pos one_pos hs).ne' (he.indep _ _ hij) hz

theorem Triple.disjoint (he : Triple e) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hp : Sector (e i) (e j) p) : ¬ Sector (e i) (e k) p := by
  obtain ⟨r,s,_,hs,hs'⟩ := hp
  rintro ⟨a,b,_,hb,hb'⟩
  have hd := congrArg (determinant (e i)) (hs'.symm.trans hb')
  rw [det_combo, det_combo, he.det_third hij hki hkj] at hd
  have hz : (s+b) * determinant (e i) (e j) = 0 := by linarith
  exact mul_ne_zero (add_pos hs hb).ne' (he.indep _ _ hij) hz

theorem Triple.cover (he : Triple e) (p : Point) :
    ∃ i j : Fin 3, i ≠ j ∧ ClosedSector (e i) (e j) p := by
  obtain ⟨r, s, rfl⟩ := coordinates (he.indep 0 1 (by decide)) p
  have he2 := he.third (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  by_cases hp : 0 ≤ r ∧ 0 ≤ s
  · exact ⟨0,1,by decide,r,s,hp.1,hp.2,rfl⟩
  rcases le_total r s with h | h
  · refine ⟨1,2,by decide,s-r,-r,sub_nonneg.mpr h,neg_nonneg.mpr (le_of_not_gt fun hh => hp ⟨hh.le, hh.le.trans h⟩),?_⟩
    rw [he2, neg_smul, smul_sub, smul_neg, sub_smul]
    abel
  · refine ⟨0,2,by decide,r-s,-s,sub_nonneg.mpr h,neg_nonneg.mpr (le_of_not_gt fun hh => hp ⟨hh.le.trans h, hh.le⟩),?_⟩
    rw [he2, neg_smul, smul_sub, smul_neg, sub_smul]
    abel

theorem Triple.distinct (he : Triple e) (hij : i ≠ j) : ¬ Along (e i) (e j) := by
  rintro ⟨r,_,hr⟩
  apply he.indep _ _ hij
  rw [hr, det_smul, det_self, mul_zero]

end HeineShephard.Planar.Plucker
