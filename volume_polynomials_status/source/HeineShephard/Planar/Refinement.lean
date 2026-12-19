module

public import HeineShephard.Planar.Reduction

/-! # Refinement to the six directions of the first pair

On any adjacent sector of the first two triples both their support
functions are linear. The remaining support function is sublinear.
Splitting edges on that sector therefore preserves failure.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Plucker

variable {A B C D : PlanarBody} {e f g z : Three}

theorem Interlace.split_score (h : Interlace e f) (ha : Represents A e) (hb : Represents B f)
    (D : PlanarBody) (p : Point) :
    ∃ u v : Point, p = u+v ∧ score D A B p ≤ score D A B u + score D A B v ∧
      (u ≠ 0 → InDirections e f u) ∧ (v ≠ 0 → InDirections e f v) := by
  obtain ⟨i,k,hd,⟨r,s,hr,hs,rfl⟩,hn⟩ := h.refine p
  refine ⟨r • e i, s • f k, rfl, ?_, ?_, ?_⟩
  · have h1 := support_linear ha hd
      (fun j => hn _ (Or.inl ⟨j, Along.refl _⟩)) hr hs
    have h2 := support_linear hb hd
      (fun j => hn _ (Or.inr ⟨j, Along.refl _⟩)) hr hs
    have h3 := support_combo_le D (e i) (f k) hr hs
    simp only [score, h1, h2, edgeSupport_smul _ _ hr, edgeSupport_smul _ _ hs]
    linarith only [mul_le_mul_of_nonneg_right h3 (M_nonneg A B)]
  · intro hne
    exact Or.inl ⟨i, r, hr.lt_of_ne (by rintro h0; rw [← h0, zero_smul] at hne; contradiction), rfl⟩
  · intro hne
    exact Or.inr ⟨k, s, hs.lt_of_ne (by rintro h0; rw [← h0, zero_smul] at hne; contradiction), rfl⟩

theorem Interlace.restrict (h : Interlace e f) (ha : Represents A e) (hb : Represents B f)
    (hc : Polygon C) (hbad : Bad C D A B) :
    ∃ P : PlanarBody, ∃ g : Three, Represents P g ∧ Bad P D A B ∧
      ∀ i, InDirections e f (g i) := by
  obtain ⟨n,d,hd⟩ := hc
  choose u v hu hv hdu hdv using fun i => h.split_score ha hb D (d i)
  let y : Fin n ⊕ Fin n → Point := Sum.elim u v
  have hy : ∑ i, y i = 0 := by
    rw [Fintype.sum_sum_type]
    change (∑ i, u i) + (∑ i, v i) = 0
    rw [← sum_add_distrib]
    simp_rw [← hu]
    exact rep_balance hd
  have hp : 0 < ∑ i, score D A B (y i) := by
    rw [Fintype.sum_sum_type]
    change 0 < (∑ i, score D A B (u i)) + (∑ i, score D A B (v i))
    rw [← sum_add_distrib]
    exact lt_of_lt_of_le ((bad_iff hd).mp hbad) (sum_le_sum fun i _ => hv i)
  have ha' := Polygon.of_rep ha
  have hb' := Polygon.of_rep hb
  obtain ⟨P,g,hg,hbad',hdir⟩ := realize_score y hy hp ha' hb'
  refine ⟨P,g,hg,hbad',fun i => ?_⟩
  have ht := hbad'.triple hg ha' hb'
  obtain ⟨j,hj⟩ := hdir i
  have hne : y j ≠ 0 := by
    intro hz
    obtain ⟨r,_,hr⟩ := hj
    have hi : i ≠ (if i = 0 then 1 else 0) := by split <;> omega
    exact ht.indep _ _ hi (by simp [hr, hz, determinant])
  have hmem : InDirections e f (y j) := by
    cases j with
    | inl j => exact hdu j hne
    | inr j => exact hdv j hne
  exact hmem.scale hj

theorem Bad.reduced (h : Bad A B C D) (ha : Polygon A) (hb : Polygon B)
    (hc : Polygon C) (hd : Polygon D) :
    ∃ A' B' C' D' : PlanarBody, ∃ e f g z : Three,
      Represents A' e ∧ Represents B' f ∧ Represents C' g ∧ Represents D' z ∧
        Bad A' B' C' D' ∧ Interlace e f ∧ Interlace g z ∧
        (∀ i, InDirections e f (g i)) ∧ (∀ i, InDirections e f (z i)) := by
  obtain ⟨A',e,he,h'⟩ := h.sparsify ha hc hd
  obtain ⟨B',f,hf,h''⟩ := h'.swap.sparsify hb hc hd
  have hi := h''.swap.interlace he hf hc hd
  obtain ⟨C',g,hg,h₁,hg'⟩ := hi.restrict he hf hc h''.swap.flip
  obtain ⟨D',z,hz,h₂,hz'⟩ := hi.restrict he hf hd h₁.swap
  exact ⟨A', B', C', D', e, f, g, z, he, hf, hg, hz, h₂.swap.flip, hi,
    h₂.swap.interlace hg hz (Polygon.of_rep he) (Polygon.of_rep hf), hg', hz'⟩

end HeineShephard.Planar.Plucker
