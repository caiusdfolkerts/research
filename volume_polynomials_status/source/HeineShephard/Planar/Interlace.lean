module

public import HeineShephard.Planar.Triple

/-! # Interlacing of paired triples

Every open sector between two edges of one triple contains exactly one
edge of the other. The resulting six smaller closed sectors cover the
plane and have no edge of either triple strictly inside them.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Plucker

structure Interlace (e f : Three) : Prop where
  left : Triple e
  right : Triple f
  inside : ∀ i j, i ≠ j → ∃ k, Sector (e i) (e j) (f k)
  inside' : ∀ i j, i ≠ j → ∃ k, Sector (f i) (f j) (e k)

variable {A B C D : PlanarBody} {e f g z : Three} {i j k l : Fin 3} {p : Point}

theorem Bad.interlace (h : Bad A B C D) (ha : Represents A e) (hb : Represents B f)
    (hc : Polygon C) (hd : Polygon D) : Interlace e f := by
  have he := h.triple ha hc hd
  have hf := h.swap.triple hb hc hd
  exact ⟨he,hf,
    fun i j hij => sector_edge hb (he.indep i j hij) (h.no_common ha hc hd hij),
    fun i j hij => sector_edge ha (hf.indep i j hij) (h.swap.no_common hb hc hd hij)⟩

theorem Interlace.swap (h : Interlace e f) : Interlace f e :=
  ⟨h.right, h.left, h.inside', h.inside⟩

theorem Interlace.others (h : Interlace e f) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hl : Sector (e i) (e j) (f l)) :
    ∃ a b : Fin 3, a ≠ l ∧ b ≠ l ∧ b ≠ a ∧
      Sector (e i) (e k) (f a) ∧ Sector (e j) (e k) (f b) := by
  obtain ⟨a,ha⟩ := h.inside i k (Ne.symm hki)
  obtain ⟨b,hb⟩ := h.inside j k (Ne.symm hkj)
  refine ⟨a,b,?_,?_,?_,ha,hb⟩
  · rintro rfl
    exact h.left.disjoint hij hki hkj hl ha
  · rintro rfl
    exact h.left.disjoint (Ne.symm hij) hkj hki hl.symm hb
  · rintro rfl
    exact h.left.disjoint hki (Ne.symm hkj) (Ne.symm hij) ha.symm hb.symm

theorem Interlace.unique (h : Interlace e f) (hij : i ≠ j)
    (hk : Sector (e i) (e j) (f k)) (hl : Sector (e i) (e j) (f l)) : k = l := by
  obtain ⟨r,hri,hrj⟩ := third hij
  obtain ⟨a,b,hal,hbl,hba,ha,hb⟩ := h.others hij hri hrj hl
  have hka : k ≠ a := by rintro rfl; exact h.left.disjoint hij hri hrj hk ha
  have hkb : k ≠ b := by
    rintro rfl
    exact h.left.disjoint (Ne.symm hij) hrj hri hk.symm hb
  omega

theorem Interlace.exhaust (h : Interlace e f) (l : Fin 3) :
    ∃ i j : Fin 3, i ≠ j ∧ Sector (e i) (e j) (f l) := by
  obtain ⟨k, hk⟩ := h.inside 0 1 (by decide)
  obtain ⟨a,b,hak,hbk,hba,ha,hb⟩ :=
    h.others (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hk
  rcases (show l = k ∨ l = a ∨ l = b by omega) with rfl | rfl | rfl
  · exact ⟨0,1,by decide,hk⟩
  · exact ⟨0,2,by decide,ha⟩
  · exact ⟨1,2,by decide,hb⟩

def InDirections (e f : Three) (p : Point) : Prop :=
  (∃ i, Along (e i) p) ∨ (∃ j, Along (f j) p)

theorem InDirections.swap (h : InDirections e f p) : InDirections f e p := Or.symm h

theorem InDirections.scale (h : InDirections e f p) {q : Point} (hq : Along p q) :
    InDirections e f q := by
  rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
  · exact Or.inl ⟨i,hi.trans hq⟩
  · exact Or.inr ⟨j,hj.trans hq⟩

theorem Interlace.adjacent (h : Interlace e f) (hij : i ≠ j)
    (hk : Sector (e i) (e j) (f k)) (hp : InDirections e f p) :
    ¬ Sector (e i) (f k) p := by
  intro hsec
  have hfull := hk.nested hsec
  rcases hp with ⟨l, hl⟩ | ⟨l, hl⟩
  · exact h.left.no_sector hij l (hfull.scale hl.symm)
  · have hkl := h.unique hij hk (hfull.scale hl.symm)
    subst l
    exact hsec.symm.not_along (det_swap_ne (hk.independent (h.left.indep _ _ hij))) hl

theorem Interlace.refine (h : Interlace e f) (p : Point) :
    ∃ i k : Fin 3, determinant (e i) (f k) ≠ 0 ∧ ClosedSector (e i) (f k) p ∧
      ∀ q, InDirections e f q → ¬ Sector (e i) (f k) q := by
  obtain ⟨i,j,hij,hp⟩ := h.left.cover p
  obtain ⟨k,hk⟩ := h.inside i j hij
  rcases hk.split hp with hi | hj
  · exact ⟨i,k,hk.independent (h.left.indep _ _ hij),hi,fun _ => h.adjacent hij hk⟩
  · exact ⟨j,k,hk.symm.independent (h.left.indep _ _ (Ne.symm hij)),hj,
      fun _ => h.adjacent (Ne.symm hij) hk.symm⟩

/-- Two rays from the first triple and one from the second would force
an intervening ray in one adjacent sector. -/
theorem Interlace.no_mixture (h : Interlace e f) (h' : Interlace g z)
    (hz : ∀ i, InDirections e f (z i)) {a b c : Fin 3}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : Along (e i) (g a)) (hb : Along (e j) (g b)) (hc : Along (f k) (g c)) :
    False := by
  have hij : i ≠ j := by
    rintro rfl
    exact h'.left.distinct hab (ha.symm.trans hb)
  obtain ⟨u,v,huv,hk⟩ := h.exhaust k
  obtain ⟨r,hr⟩ := h'.inside a c (Ne.symm hca)
  obtain ⟨s,hs⟩ := h'.inside b c (Ne.symm hcb)
  have hir := hr.change ha hc
  have hjs := hs.change hb hc
  rcases (show i = u ∨ i = v ∨ j = u ∨ j = v by omega) with rfl | rfl | rfl | rfl
  · exact h.adjacent huv hk (hz r) hir
  · exact h.adjacent (Ne.symm huv) hk.symm (hz r) hir
  · exact h.adjacent huv hk (hz s) hjs
  · exact h.adjacent (Ne.symm huv) hk.symm (hz s) hjs

theorem Interlace.pure (h : Interlace e f) (h' : Interlace g z)
    (hg : ∀ i, InDirections e f (g i)) (hz : ∀ i, InDirections e f (z i)) :
    (∀ a, ∃ i, Along (e i) (g a)) ∨ (∀ a, ∃ i, Along (f i) (g a)) := by
  by_contra! he
  obtain ⟨⟨a,ha⟩, ⟨b,hb⟩⟩ := he
  obtain ⟨i,hi⟩ := (hg a).resolve_left (fun ⟨i,h⟩ => ha i h)
  obtain ⟨j,hj⟩ := (hg b).resolve_right (fun ⟨j,h⟩ => hb j h)
  have hab : a ≠ b := by rintro rfl; exact hb i hi
  obtain ⟨c,hca,hcb⟩ := third hab
  rcases hg c with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact h.no_mixture h' hz (Ne.symm hcb) hab (Ne.symm hca) hj hk hi
  · exact h.swap.no_mixture h' (fun i => (hz i).swap) (Ne.symm hca) (Ne.symm hab)
      (Ne.symm hcb) hi hk hj

end HeineShephard.Planar.Plucker
