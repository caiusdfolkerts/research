module

public import HeineShephard.Planar.Tracks
public import HeineShephard.Planar.Compression

/-! # Conversion between two tracks and the finite cone of states -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace HeineShephard.Planar

variable {n k s t : ℕ} {B : Mat n}

/-- Lower and upper tracks with equal widths and cancelling heights.
The fourth field is the finite determinant formula for the mixed areas. -/
structure Boundary (B : Mat n) (s t : ℕ) where
  m : Vec n
  lo : Track m s
  hi : Track m t
  closed : ∀ i, lo.rise i + hi.rise i = 0
  dist : ∀ i j, 4 * B i j = lo.distanceSum i j + hi.distanceSum i j

theorem Boundary.states (P : Boundary B s t) : ∃ l ≤ s + t, Nonempty (States B l) := by
  let z := Fin.append P.lo.cum P.hi.cum
  let w := Fin.append P.lo.weight P.hi.weight
  let c := (P.lo.r (Fin.last s) + P.hi.r (Fin.last t)) / 2
  refine ⟨(univ.filter (fun u => 0 < w u)).card,
    (card_filter_le _ _).trans (by simp), states_of_nonnegative P.m z w c s ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    rw [← P.lo.total]
    exact sum_nonneg fun u _ => P.lo.nonneg u i
  · intro u
    refine Fin.addCases (m := s) (n := t) ?_ ?_ u
    · intro i
      simpa only [w, Fin.append_left] using P.lo.weight_nonneg i
    · intro i
      simpa only [w, Fin.append_right] using P.hi.weight_nonneg i
  · intro u
    refine Fin.addCases (m := s) (n := t) ?_ ?_ u
    · intro i _
      simpa only [z, Fin.append_left] using P.lo.cum_box i
    · intro i _
      simpa only [z, Fin.append_right] using P.hi.cum_box i
  · intro u v _ _ huv hsplit i
    by_cases hu : u.val < s
    · have hv := hsplit.mp hu
      have h := P.lo.cum_inc (u := ⟨u.val, hu⟩) (v := ⟨v.val, hv⟩)
        (show u.val < v.val from huv) i
      have ha : Fin.castAdd t (⟨u.val, hu⟩ : Fin s) = u := rfl
      have hb : Fin.castAdd t (⟨v.val, hv⟩ : Fin s) = v := rfl
      rw [← ha, ← hb]
      simpa only [z, Fin.append_left] using h
    · have hv := mt hsplit.mpr hu
      let a : Fin t := ⟨u.val - s, by omega⟩
      let b : Fin t := ⟨v.val - s, by omega⟩
      have ha : Fin.natAdd s a = u := Fin.ext (by simp [a]; omega)
      have hb : Fin.natAdd s b = v := Fin.ext (by simp [b]; omega)
      have hab : a < b := by change u.val - s < v.val - s; omega
      rw [← ha, ← hb]
      simpa only [z, Fin.append_right] using P.hi.cum_inc hab i
  · intro i
    rw [Fin.sum_univ_add]
    simp only [w, z, c, Fin.append_left, Fin.append_right]
    have h := P.closed i
    rw [Track.rise_eq, Track.rise_eq] at h
    linarith
  · intro i j
    rw [Fin.sum_univ_add]
    simp only [w, z, Fin.append_left, Fin.append_right]
    have h := P.dist i j
    rw [Track.distanceSum_eq, Track.distanceSum_eq] at h
    linarith

theorem States.boundary_of_split (D : States B (s+t)) (hs : D.split = s) :
    Nonempty (Boundary B s t) := by
  let u : Fin s → Fin (s+t) := Fin.castAdd t
  let v : Fin t → Fin (s+t) := Fin.natAdd s
  obtain ⟨lo, hlo, hlo', hlast⟩ := Track.ofStates D.nonneg (D.z ∘ u) (D.w ∘ u)
    (2 * D.c) (fun i => (D.pos (u i)).le) (fun i => D.box (u i))
    (fun i j hij => D.inc (u i) (u j) (show i.val < j.val from hij)
      (by simp [u, hs, i.isLt, j.isLt]))
  obtain ⟨hi, hhi, hhi', hlast'⟩ := Track.ofStates D.nonneg (D.z ∘ v) (D.w ∘ v)
    0 (fun i => (D.pos (v i)).le) (fun i => D.box (v i))
    (fun i j hij => D.inc (v i) (v j) (by simpa [v] using hij)
      (by simp [v, hs]))
  refine ⟨⟨D.m, lo, hi, ?_, ?_⟩⟩
  · intro i
    rw [lo.rise_eq, hi.rise_eq, hlo, hlo', hhi, hhi', hlast, hlast']
    simp only [Function.comp_apply, u, v]
    have h := D.mean i
    rw [Fin.sum_univ_add] at h
    linarith
  · intro i j
    rw [lo.distanceSum_eq, hi.distanceSum_eq, hlo, hlo', hhi, hhi']
    simp only [Function.comp_apply, u, v]
    have h := D.energy i j
    rw [Fin.sum_univ_add] at h
    linarith

theorem States.boundary (D : States B k) : ∃ s t, s + t = k ∧ Nonempty (Boundary B s t) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le D.split_le
  generalize hs : D.split = s at ht ⊢
  subst k
  exact ⟨s, t, rfl, D.boundary_of_split hs⟩

theorem Boundary.orderedGram (P : Boundary B s t) (hn : 0 < n) :
    OrderedGram B := by
  obtain ⟨_, _, ⟨D⟩⟩ := P.states
  exact D.toGram hn

theorem Boundary.compress (P : Boundary B s t) (hne : B ≠ 0) :
    ∃ a b, a + b + 2 ≤ R B.rank ∧ Nonempty (Boundary B a b) := by
  obtain ⟨_, _, ⟨D⟩⟩ := P.states
  obtain ⟨l, hl, ⟨D'⟩⟩ := D.compress hne
  obtain ⟨a, b, ha, P'⟩ := D'.boundary
  have hr : 0 < B.rank := by
    by_contra! h
    have hz : B.rank = 0 := by omega
    rw [hz, show N 0 = 0 from rfl] at hl
    exact (not_lt_of_ge hl) (D'.exists_slot hne)
  exact ⟨a, b, by rw [ha, ← N_add_two hr]; omega, P'⟩

end HeineShephard.Planar
