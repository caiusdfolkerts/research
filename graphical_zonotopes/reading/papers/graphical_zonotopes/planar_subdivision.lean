/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The ordering arguments adapt Álvaro Begué's Schoenflies/Realization.lean.
The subdivision construction was developed jointly with the crossing inequalities.
Two elementary path lemmas adapt PaperLib.Topology.Path.Arc.
-/
module

public import Mathlib.Topology.Subpath
public import Mathlib.Order.Interval.Set.Monotone
public import Papers.GraphicalZonotopes.PlanarDrawing

/-!
# Resolving finite contacts of plane arcs

This supplement to the drawing criterion allows edges to meet along their interiors,
including at multiple or tangential contacts. Mark every such point and one more point
in each remaining gap. Each new edge then has an endpoint belonging to only one
original edge. This rules out parallel edges even if two arcs meet several times.
-/

@[expose] public section
noncomputable section

open Equiv Function Set SimpleGraph Schoenflies
open scoped unitInterval

namespace GraphicalZonotopes.PlaneDrawing

namespace Subdivision

/-- Extend a bundled path constantly outside the unit interval. -/
private lemma path_arc {x y : Plane} (p : _root_.Path x y) (hi : Injective p) :
    IsArcBetween (range p) x y := by
  refine ⟨p.extend, p.continuous_extend.continuousOn, ?_, p.image_extend_of_subset
    (Set.Subset.refl _), p.extend_zero, p.extend_one⟩
  intro s hs t ht he
  rw [p.extend_apply hs, p.extend_apply ht] at he
  exact congrArg Subtype.val (hi he)

-- Adapted from PaperLib.Topology.Path.Arc (Apache-2.0), lines 103–117 and 157–179.
private lemma injective_subpath_iff {x y : Plane} {γ : _root_.Path x y}
    (hγ : Injective γ) (s t : I) : Injective (γ.subpath s t) ↔ s ≠ t := by
  change Injective (γ ∘ Icc.convexComb s t) ↔ s ≠ t
  rw [hγ.of_comp_iff]
  constructor
  · rintro h rfl
    exact zero_ne_one (h (by simp))
  · intro hne u v huv
    have affine (r : I) : (Icc.convexComb s t r : ℝ) =
        (s : ℝ) + r * ((t : ℝ) - s) := by
      change (1 - (r : ℝ)) * (s : ℝ) + (r : ℝ) * (t : ℝ) = _
      rw [sub_mul, one_mul, sub_add_eq_add_sub, add_sub_assoc, mul_sub]
    have h := congrArg Subtype.val huv
    rw [affine, affine] at h
    have hts : (t : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr fun he ↦ hne (Subtype.ext he.symm)
    exact Subtype.ext (mul_right_cancel₀ hts (add_left_cancel h))

private lemma range_sdiff_endpoints_eq_image_Ioo {x y : Plane} {γ : _root_.Path x y}
    (hγ : Injective γ) : range γ \ {x, y} = γ '' Ioo (0 : I) 1 := by
  have hI : Icc (0 : I) 1 = Set.univ := Set.eq_univ_of_forall fun t ↦ t.property
  rw [← Icc_sdiff_both, image_sdiff hγ, hI, image_univ, image_pair, γ.source, γ.target]

/-- With no loops or parallel arcs, oriented labels are exactly the darts
of the simple graph on the given endpoints. -/
private lemma exists_dart_equiv {W D : Type*} (start : D → W) (rev : Perm D)
    (hinv : Involutive rev) (hne : ∀ d, start d ≠ start (rev d))
    (hinj : ∀ d b, start d = start b → start (rev d) = start (rev b) → d = b) :
    ∃ (G : SimpleGraph W) (e : G.Dart ≃ D), (∀ d, d.fst = start (e d)) ∧
      (∀ d, d.snd = start (rev (e d))) ∧ ∀ d, e d.symm = rev (e d) := by
  let G : SimpleGraph W :=
    { Adj := fun x y ↦ ∃ d, x = start d ∧ y = start (rev d)
      symm := ⟨by
        rintro x y ⟨d, rfl, rfl⟩
        exact ⟨rev d, rfl, congrArg start (hinv d).symm⟩⟩
      loopless := ⟨by
        rintro x ⟨d, rfl, he⟩
        exact hne d he⟩ }
  -- Each ordered pair of adjacent vertices determines a unique dart label.
  let toDart (d : D) : G.Dart := ⟨(start d, start (rev d)), d, rfl, rfl⟩
  have hbij : Bijective toDart := by
    constructor
    · exact fun d b h ↦ hinj d b (congrArg (·.fst) h) (congrArg (·.snd) h)
    · intro a
      obtain ⟨d, hx, hy⟩ := a.adj
      exact ⟨d, Dart.ext _ _ (Prod.ext hx.symm hy.symm)⟩
  let e : G.Dart ≃ D := (Equiv.ofBijective toDart hbij).symm
  have hfst (d : G.Dart) : d.fst = start (e d) := congrArg (·.fst) (e.symm_apply_apply d).symm
  have hsnd (d : G.Dart) : d.snd = start (rev (e d)) :=
    congrArg (·.snd) (e.symm_apply_apply d).symm
  have hrev (d : G.Dart) : e d.symm = rev (e d) := by
    apply hinj
    · exact (hfst d.symm).symm.trans (hsnd d)
    · rw [hinv]
      exact (hsnd d.symm).symm.trans (hfst d)
  exact ⟨G, e, hfst, hsnd, hrev⟩

/-! ### Ordering a finite set of cuts -/

private lemma exists_parameters {S : Set I} (hs : S.Finite) (hi : S ⊆ Ioo 0 1) :
    ∃ p : ℕ → I, p 0 = 0 ∧ p (S.ncard + 1) = 1 ∧ StrictMonoOn p (Iic (S.ncard + 1)) ∧
      ∀ t, t ∈ S ↔ ∃ i, 0 < i ∧ i < S.ncard + 1 ∧ p i = t := by
  classical
  let T := insert (0 : I) hs.toFinset
  have ht : T.card = S.ncard + 1 := by
    have h0 : (0 : I) ∉ hs.toFinset := fun h ↦
      (lt_irrefl (0 : I)) (hi (hs.mem_toFinset.mp h)).1
    rw [Set.ncard_eq_toFinset_card S hs, Finset.card_insert_of_notMem h0]
  let p : ℕ → I := fun i ↦ if h : i < S.ncard + 1 then T.orderEmbOfFin ht ⟨i, h⟩ else 1
  have mem (i : ℕ) (h : i < S.ncard + 1) : p i = 0 ∨ p i ∈ S := by
    have := T.orderEmbOfFin_mem ht ⟨i, h⟩
    simpa only [p, dite_eq_left h, T, Finset.mem_insert, hs.mem_toFinset] using this
  have mono : StrictMonoOn p (Iic (S.ncard + 1)) := by
    intro i hi' j hj hij
    have hlt : i < S.ncard + 1 := hij.trans_le hj
    by_cases hj' : j < S.ncard + 1
    · simp only [p, dite_eq_left hlt, dite_eq_left hj']
      exact (T.orderEmbOfFin ht).strictMono (Fin.mk_lt_mk.mpr hij)
    · rw [show p j = 1 by simp only [p, dite_eq_right hj']]
      rcases mem i hlt with hz | h
      · rw [hz]
        exact zero_lt_one
      · exact (hi h).2
  have hit {t : I} (h : t ∈ T) : ∃ i, i < S.ncard + 1 ∧ p i = t := by
    obtain ⟨⟨i, hi'⟩, rfl⟩ := (show t ∈ range (T.orderEmbOfFin ht) by
      rw [Finset.range_orderEmbOfFin]
      exact h)
    exact ⟨i, hi', dite_eq_left hi'⟩
  have hz : p 0 = 0 := by
    obtain ⟨i, hi', he⟩ := hit (Finset.mem_insert_self (0 : I) hs.toFinset)
    exact le_antisymm ((mono.monotoneOn (Nat.zero_le _) hi'.le (Nat.zero_le _)).trans he.le)
      (unitInterval.nonneg _)
  refine ⟨p, hz, by simp [p], mono, fun t ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · obtain ⟨i, hi', he⟩ := hit (Finset.mem_insert_of_mem (hs.mem_toFinset.mpr h))
    exact ⟨i, Nat.pos_of_ne_zero fun eq ↦ (hi h).1.ne (hz.symm.trans (eq ▸ he)), hi', he⟩
  · rintro ⟨i, hpos, hi', rfl⟩
    exact (mem i hi').resolve_left (hz ▸ (mono (Nat.zero_le _) hi'.le hpos).ne')

private lemma exists_marked_parameters {S : Set I} (hs : S.Finite) (hi : S ⊆ Ioo 0 1) :
    ∃ p : ℕ → I, p 0 = 0 ∧ p (2 * (S.ncard + 1)) = 1 ∧
      StrictMonoOn p (Iic (2 * (S.ncard + 1))) ∧
      ∀ t, t ∈ S ↔ ∃ i, 0 < i ∧ i < 2 * (S.ncard + 1) ∧ i % 2 = 0 ∧ p i = t := by
  obtain ⟨f, hf, hl, hm, hit⟩ := exists_parameters hs hi
  have gaps : ∀ i : ℕ, ∃ t : I, i < S.ncard + 1 → f i < t ∧ t < f (i + 1) := by
    intro i
    by_cases h : i < S.ncard + 1
    · obtain ⟨t, ht⟩ := exists_between (hm h.le h (Nat.lt_succ_self i))
      exact ⟨t, fun _ ↦ ht⟩
    exact ⟨0, fun h' ↦ (h h').elim⟩
  choose g hg using gaps
  let p (i : ℕ) := if i % 2 = 0 then f (i / 2) else g (i / 2)
  have he (i : ℕ) : p (2 * i) = f i := by simp [p]
  refine ⟨p, hf, (he _).trans hl, ?_, ?_⟩
  · apply strictMonoOn_Iic_of_lt_succ
    intro i h
    change p i < p (i + 1)
    have ht := hg (i / 2) (by omega)
    dsimp only [p]
    split_ifs
    · omega
    · simpa only [show (i + 1) / 2 = i / 2 by omega] using ht.1
    · simpa only [show (i + 1) / 2 = i / 2 + 1 by omega] using ht.2
    · omega
  · intro t
    rw [hit]
    constructor
    · rintro ⟨i, h0, hi', rfl⟩
      exact ⟨2 * i, by omega, by omega, by omega, he i⟩
    · rintro ⟨i, h0, hi', hi2, rfl⟩
      exact ⟨i / 2, by omega, by omega, (ite_eq_left hi2).symm⟩

private lemma notMem_gap {n : ℕ} {p : ℕ → I} (hm : StrictMonoOn p (Iic n))
    {i j : ℕ} (hi : i < n) (hj : j ≤ n) : p j ∉ Ioo (p i) (p (i + 1)) := by
  intro h
  have hij := (hm.lt_iff_lt hi.le hj).mp h.1
  exact h.2.not_ge (hm.monotoneOn hi hj hij)

private lemma gap_disjoint {n : ℕ} {p : ℕ → I} (hm : StrictMonoOn p (Iic n))
    {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    Disjoint (Ioo (p i) (p (i + 1))) (Ioo (p j) (p (j + 1))) := by
  rw [Set.disjoint_left]
  intro t ht ht'
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ht'.1.not_ge (ht.2.le.trans (hm.monotoneOn hi hj.le hij))
  · exact ht.1.not_ge (ht'.2.le.trans (hm.monotoneOn hj hi.le hji))

variable {V : Type*} {G : SimpleGraph V} {ν : V → Plane}
  {γ : ∀ e : G.edgeSet, _root_.Path (ν e.val.out.1) (ν e.val.out.2)}

private def interiorArc (γ : ∀ e : G.edgeSet, _root_.Path (ν e.val.out.1) (ν e.val.out.2))
    (e : G.edgeSet) : Set Plane := γ e '' Ioo (0 : I) 1

private def cuts (γ : ∀ e : G.edgeSet, _root_.Path (ν e.val.out.1) (ν e.val.out.2))
    (e : G.edgeSet) : Set I :=
  {t | t ∈ Ioo (0 : I) 1 ∧ ∃ f : G.edgeSet, f ≠ e ∧ γ e t ∈ interiorArc γ f}

private abbrev width (γ : ∀ e : G.edgeSet, _root_.Path (ν e.val.out.1) (ν e.val.out.2))
    (e : G.edgeSet) : ℕ := 2 * ((cuts γ e).ncard + 1)

private structure CutData (γ : ∀ e : G.edgeSet, _root_.Path (ν e.val.out.1) (ν e.val.out.2)) where
  inj : ∀ e, Injective (γ e)
  avoids : ∀ e v, ν v ∉ interiorArc γ e
  time : G.edgeSet → ℕ → I
  zero : ∀ e, time e 0 = 0
  last : ∀ e, time e (width γ e) = 1
  mono : ∀ e, StrictMonoOn (time e) (Iic (width γ e))
  hit : ∀ e t, t ∈ cuts γ e ↔ ∃ i, 0 < i ∧ i < width γ e ∧ i % 2 = 0 ∧ time e i = t

/-! ### Oriented segments

The rank starts at zero at the original endpoint behind the dart. Reversing the
orientation of the edge reads the list of times in the opposite order. -/

private structure Piece (γ : ∀ e : G.edgeSet, _root_.Path (ν e.val.out.1) (ν e.val.out.2)) where
  edge : G.edgeSet
  dir : Bool
  rank : ℕ
  bound : rank < width γ edge

namespace Piece

private lemma eq_of_fields {a b : Piece γ} (he : a.edge = b.edge) (hd : a.dir = b.dir)
    (hi : a.rank = b.rank) : a = b := by
  cases a
  cases b
  congr

private instance [Finite V] : Finite (Piece γ) :=
  Finite.of_injective
    (fun d : Piece γ ↦ (⟨d.edge, d.dir, ⟨d.rank, d.bound⟩⟩ :
      Σ e : G.edgeSet, Bool × Fin (width γ e))) (by
        rintro ⟨e, b, i, hi⟩ ⟨f, c, j, hj⟩ h
        cases h
        rfl)

private def reverse (d : Piece γ) : Piece γ :=
  ⟨d.edge, !d.dir, width γ d.edge - 1 - d.rank, by have := d.bound; omega⟩

private lemma reverse_involutive : Involutive (reverse (γ := γ)) := by
  intro d
  exact eq_of_fields rfl (Bool.not_not _) (Nat.sub_sub_self (Nat.le_sub_one_of_lt d.bound))

private abbrev revSeg : Perm (Piece γ) := Involutive.toPerm reverse reverse_involutive

private lemma revSeg_apply (d : Piece γ) : revSeg d = reverse d := rfl

private lemma revSeg_revSeg (d : Piece γ) : revSeg (revSeg d) = d := reverse_involutive d

private def endpt (d : Piece γ) : V := if d.dir then d.edge.val.out.2 else d.edge.val.out.1

private def idx (d : Piece γ) : ℕ := if d.dir then width γ d.edge - d.rank else d.rank

private lemma idx_le (d : Piece γ) : d.idx ≤ width γ d.edge := by
  have := d.bound
  unfold idx
  split <;> omega

private lemma idx_inner (d : Piece γ) (h : d.rank ≠ 0) :
    0 < d.idx ∧ d.idx < width γ d.edge := by
  have := d.bound
  unfold idx
  split <;> omega

private lemma idx_even_iff (d : Piece γ) : d.idx % 2 = 0 ↔ d.rank % 2 = 0 := by
  have := d.bound
  unfold idx width at *
  split <;> omega

private lemma idx_step (d : Piece γ) :
    (d.dir = false ∧ (revSeg d).idx = d.idx + 1) ∨ (d.dir = true ∧ d.idx = (revSeg d).idx + 1) := by
  rw [revSeg_apply]
  have := d.bound
  cases hd : d.dir <;> simp only [idx, reverse, hd, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false, true_and, false_and, or_false] <;> omega

private lemma eq_of_idx_dir {a b : Piece γ} (he : a.edge = b.edge) (hi : a.idx = b.idx)
    (hd : a.dir = b.dir) : a = b := by
  apply eq_of_fields he hd
  have ha := a.bound
  have hb := b.bound
  rw [he] at ha
  simp only [idx, he, hd] at hi
  split_ifs at hi <;> omega

private def lo (d : Piece γ) : ℕ := min d.idx (revSeg d).idx

private lemma lo_lt (d : Piece γ) : d.lo < width γ d.edge := by
  have ha := d.idx_le
  have hb : (revSeg d).idx ≤ width γ d.edge := (revSeg d).idx_le
  unfold lo
  rcases d.idx_step with h | h <;> omega

private lemma eq_of_idx_pair {a b : Piece γ} (he : a.edge = b.edge) (hi : a.idx = b.idx)
    (hj : (revSeg a).idx = (revSeg b).idx) : a = b := by
  have dir_iff (d : Piece γ) : d.dir = true ↔ (revSeg d).idx < d.idx := by
    rcases d.idx_step with ⟨hd, h⟩ | ⟨hd, h⟩ <;> rw [hd, h] <;> simp
  refine eq_of_idx_dir he hi ?_
  rw [Bool.eq_iff_iff, dir_iff, dir_iff, hi, hj]

end Piece

namespace CutData

open Piece

private def point (C : CutData γ) (d : Piece γ) : Plane := γ d.edge (C.time d.edge d.idx)

private lemma point_idx (C : CutData γ) {a b : Piece γ} (he : a.edge = b.edge) :
    C.point a = C.point b ↔ a.idx = b.idx := by
  have ha := a.idx_le
  rw [he] at ha
  have hinj : Injective (γ b.edge) := C.inj _
  rw [point, point, he, hinj.eq_iff]
  exact ⟨fun h ↦ (C.mono b.edge).injOn ha b.idx_le h, congrArg _⟩

private lemma point_ne_rev (C : CutData γ) (d : Piece γ) : C.point d ≠ C.point (revSeg d) := by
  rw [Ne, C.point_idx (show d.edge = (revSeg d).edge from rfl)]
  rcases d.idx_step with h | h <;> omega

private lemma point_original (C : CutData γ) {d : Piece γ} (hd : d.rank = 0) :
    C.point d = ν d.endpt := by
  cases h : d.dir <;> simp [point, endpt, idx, hd, h, C.zero, C.last]

private lemma time_interior (C : CutData γ) {d : Piece γ} (hd : d.rank ≠ 0) :
    C.time d.edge d.idx ∈ Ioo (0 : I) 1 := by
  obtain ⟨h0, hn⟩ := d.idx_inner hd
  rw [mem_Ioo, ← C.zero d.edge, ← C.last d.edge]
  exact ⟨C.mono _ (Nat.zero_le _) hn.le h0, C.mono _ hn.le (mem_Iic.mpr le_rfl) hn⟩

private lemma point_interior (C : CutData γ) {d : Piece γ} (hd : d.rank ≠ 0) :
    C.point d ∈ interiorArc γ d.edge := ⟨_, C.time_interior hd, rfl⟩

private lemma point_mem_range (C : CutData γ) (d : Piece γ) : C.point d ∈ range ν ↔ d.rank = 0 := by
  refine ⟨?_, fun hd ↦ ⟨_, (C.point_original hd).symm⟩⟩
  rintro ⟨v, hv⟩
  by_contra hn
  exact C.avoids d.edge v
    (hv.symm ▸ C.point_interior hn)

private lemma rank_zero_iff (C : CutData γ) {a b : Piece γ} (he : C.point a = C.point b) :
    a.rank = 0 ↔ b.rank = 0 := by
  rw [← C.point_mem_range, ← C.point_mem_range, he]

private lemma point_even (C : CutData γ) {a b : Piece γ} (he : a.edge ≠ b.edge)
    (hp : C.point a = C.point b) : a.rank % 2 = 0 := by
  by_cases ha : a.rank = 0
  · simp [ha]
  have hb := (C.rank_zero_iff hp).not.mp ha
  have hcut : C.time a.edge a.idx ∈ cuts γ a.edge :=
    ⟨C.time_interior ha, b.edge, he.symm, show C.point a ∈ _ from hp.symm ▸ C.point_interior hb⟩
  obtain ⟨i, -, hi, hi2, ht⟩ := (C.hit _ _).mp hcut
  have eq := (C.mono a.edge).injOn hi.le a.idx_le ht
  exact a.idx_even_iff.mp (eq ▸ hi2)

/-- At least one end of each segment has odd index, so belongs to just one original edge.
The two endpoint indices on that edge then determine the dart. -/
private lemma point_pair_injective (C : CutData γ) (a b : Piece γ) (hp : C.point a = C.point b)
    (hq : C.point (revSeg a) = C.point (revSeg b)) : a = b := by
  have he : a.edge = b.edge := by
    by_contra hne
    have he := a.idx_even_iff.mpr (C.point_even hne hp)
    have he' := (revSeg a).idx_even_iff.mpr (C.point_even (b := revSeg b) hne hq)
    rcases a.idx_step with h | h <;> omega
  exact eq_of_idx_pair he ((C.point_idx he).mp hp)
    ((C.point_idx (a := revSeg a) (b := revSeg b) he).mp hq)

/-! ### The planar subdivision -/

private def vertices (C : CutData γ) : Set Plane := range ν ∪ range C.point

private instance [Finite V] (C : CutData γ) : Finite C.vertices :=
  ((finite_range ν).union (finite_range C.point)).to_subtype

private def pieceArc (C : CutData γ) (d : Piece γ) :
    _root_.Path (C.point d) (C.point (revSeg d)) :=
  (γ d.edge).subpath (C.time d.edge d.idx) (C.time d.edge (revSeg d).idx)

private lemma injective_pieceArc (C : CutData γ) (d : Piece γ) : Injective (C.pieceArc d) := by
  apply (injective_subpath_iff (C.inj _)
    (C.time d.edge d.idx) (C.time d.edge (revSeg d).idx)).mpr
  exact fun eq ↦ C.point_ne_rev d (congrArg (γ d.edge) eq)

private lemma pieceArc_rev (C : CutData γ) (d : Piece γ) :
    range (C.pieceArc (revSeg d)) = range (C.pieceArc d) := by
  change range ((γ d.edge).subpath (C.time d.edge (revSeg d).idx)
    (C.time d.edge (revSeg (revSeg d)).idx)) =
      range ((γ d.edge).subpath (C.time d.edge d.idx) (C.time d.edge (revSeg d).idx))
  rw [_root_.Path.range_subpath, _root_.Path.range_subpath,
    revSeg_revSeg, uIcc_comm]

/-- Both orientations of a piece lift to the same open parameter gap. Changing the
edge label by `he` lets two lifts use the very same parametrization. -/
private lemma pieceArc_lift (C : CutData γ) {d : Piece γ} {e : G.edgeSet} (he : d.edge = e) :
    SurjOn (γ e) (Ioo (C.time e d.lo) (C.time e (d.lo + 1)))
      (C.pieceArc d '' Ioo (0 : I) 1) := by
  subst e
  have hi : Injective (γ d.edge) := C.inj _
  intro z hz
  have ht := C.mono d.edge d.lo_lt.le d.lo_lt (Nat.lt_succ_self _)
  change z ∈ γ d.edge '' Ioo (C.time d.edge d.lo) (C.time d.edge (d.lo + 1))
  rw [← Icc_sdiff_both, image_sdiff hi, image_pair]
  rw [← range_sdiff_endpoints_eq_image_Ioo (C.injective_pieceArc d)] at hz
  change z ∈ range ((γ d.edge).subpath (C.time d.edge d.idx)
    (C.time d.edge (revSeg d).idx)) \
    {γ d.edge (C.time d.edge d.idx), γ d.edge (C.time d.edge (revSeg d).idx)} at hz
  rcases d.idx_step with ⟨_, h⟩ | ⟨_, h⟩
  · have eq : d.lo = d.idx := min_eq_left (by omega)
    rwa [← eq, h, ← eq, _root_.Path.range_subpath_of_le _ _ _ ht.le] at hz
  · have eq : d.lo = (revSeg d).idx := min_eq_right (by omega)
    rwa [← eq, h, ← eq, _root_.Path.range_subpath_of_ge _ _ _ ht.le, pair_comm] at hz

private lemma pieceArc_subset (C : CutData γ) {d : Piece γ} {z : Plane}
    (hz : z ∈ C.pieceArc d '' Ioo (0 : I) 1) :
    z ∈ interiorArc γ d.edge ∧ ∀ f, f ≠ d.edge → z ∉ interiorArc γ f := by
  obtain ⟨t, ht, rfl⟩ := C.pieceArc_lift (d := d) rfl hz
  have hi : t ∈ Ioo (0 : I) 1 :=
    ⟨lt_of_le_of_lt (unitInterval.nonneg _) ht.1, lt_of_lt_of_le ht.2 (unitInterval.le_one _)⟩
  refine ⟨⟨t, hi, rfl⟩, ?_⟩
  intro f hne hf
  obtain ⟨i, -, hu, -, rfl⟩ := (C.hit d.edge t).mp ⟨hi, f, hne, hf⟩
  exact notMem_gap (C.mono _) d.lo_lt hu.le ht

private lemma pieceArc_avoids (C : CutData γ) (d : Piece γ) :
    Disjoint (C.pieceArc d '' Ioo (0 : I) 1) C.vertices := by
  rw [Set.disjoint_left]
  intro z hz
  obtain ⟨hi, hne⟩ := C.pieceArc_subset hz
  have hv : z ∉ range ν := by
    rintro ⟨v, rfl⟩
    exact C.avoids _ v hi
  rintro (h | ⟨b, rfl⟩)
  · exact hv h
  have hb := (C.point_mem_range b).not.mp hv
  have he : b.edge = d.edge := by_contra fun h ↦ hne _ h (C.point_interior hb)
  have hinj := C.inj b.edge
  exact notMem_gap (C.mono _) (he.symm ▸ d.lo_lt) b.idx_le
    (hinj.mem_set_image.mp (C.pieceArc_lift he.symm hz))

private lemma pieceArc_disjoint (C : CutData γ) (d b : Piece γ) (h : d ≠ b)
    (h' : revSeg d ≠ b) :
    Disjoint (C.pieceArc d '' Ioo (0 : I) 1) (C.pieceArc b '' Ioo (0 : I) 1) := by
  rw [Set.disjoint_left]
  intro z hd hb
  have he : d.edge = b.edge :=
    by_contra fun hh ↦ (C.pieceArc_subset hb).2 d.edge hh (C.pieceArc_subset hd).1
  have hinj := C.inj b.edge
  have meet := (C.pieceArc_lift he).inter_inter (C.pieceArc_lift (d := b) rfl) hinj.injOn
  obtain ⟨p, ⟨hp, hq⟩, -⟩ := meet ⟨hd, hb⟩
  have hmin : d.lo = b.lo := by_contra fun hne ↦
    Set.disjoint_left.mp (gap_disjoint (C.mono _) (he ▸ d.lo_lt) b.lo_lt hne) hp hq
  have hpair : (d.idx = b.idx ∧ (revSeg d).idx = (revSeg b).idx) ∨
      (d.idx = (revSeg b).idx ∧ (revSeg d).idx = b.idx) := by
    have hu := d.idx_step
    have hv := b.idx_step
    unfold lo at hmin
    omega
  rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact h (eq_of_idx_pair he hi hj)
  · refine h' (eq_of_idx_pair he hj ?_)
    rw [revSeg_revSeg, hi]

/-- Every point on the original arc is covered, including the final endpoint. -/
private lemma covers (C : CutData γ) (e : G.edgeSet) (z : Plane) :
    z ∈ range (γ e) ↔ ∃ d : Piece γ, d.edge = e ∧ z ∈ range (C.pieceArc d) := by
  constructor
  · rintro ⟨t, rfl⟩
    have hex : ∃ i, i < width γ e ∧ t ≤ C.time e (i + 1) := by
      have hw : 0 < width γ e := by
        unfold width
        omega
      refine ⟨width γ e - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hw, C.last]
      exact unitInterval.le_one _
    let i := Nat.find hex
    obtain ⟨hi, hu⟩ := Nat.find_spec hex
    change i < width γ e at hi
    have hl : C.time e i ≤ t := by
      by_cases h : i = 0
      · rw [h, C.zero]
        exact unitInterval.nonneg _
      by_contra! hlt
      refine Nat.find_min hex (show i - 1 < i by omega) ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
      exact hlt.le
    let d : Piece γ := ⟨e, false, i, hi⟩
    refine ⟨d, rfl, ?_⟩
    have hr := (d.idx_step.resolve_right (fun h ↦ Bool.false_ne_true h.1)).2
    change γ e t ∈ range ((γ e).subpath (C.time e d.idx) (C.time e (revSeg d).idx))
    rw [hr, _root_.Path.range_subpath]
    exact ⟨t, Set.Icc_subset_uIcc ⟨hl, hu⟩, rfl⟩
  · rintro ⟨d, rfl, h⟩
    change z ∈ range ((γ d.edge).subpath (C.time d.edge d.idx)
      (C.time d.edge (revSeg d).idx)) at h
    rw [_root_.Path.range_subpath] at h
    exact image_subset_range _ _ h

end CutData

end Subdivision

open Subdivision Subdivision.Piece in
/-- Subdivide a finite family of simple plane paths into a drawing of a finite simple
graph. Each dart keeps its original edge label, and the pieces with a given label
cover precisely that path. Only the set of contact times on each path must be finite.
The subdivision is of the traces. All original vertex positions are retained, coincident
endpoints are identified, and a contact becomes a shared vertex. -/
theorem exists_subdivision {V : Type*} [Finite V] (G : SimpleGraph V) (ν : V → Plane)
    (γ : ∀ e : G.edgeSet, _root_.Path (ν e.val.out.1) (ν e.val.out.2))
    (hi : ∀ e, Injective (γ e)) (hv : ∀ e v, ν v ∉ γ e '' Ioo (0 : I) 1)
    (hf : ∀ e, {t | t ∈ Ioo (0 : I) 1 ∧ ∃ f : G.edgeSet, f ≠ e ∧
      γ e t ∈ γ f '' Ioo (0 : I) 1}.Finite) :
    ∃ (W : Set Plane) (H : SimpleGraph W) (draw : Sym2 W → ℝ → Plane) (label : H.Dart → G.edgeSet),
      W.Finite ∧ range ν ⊆ W ∧ Graph.IsDrawing (planeGraph H Subtype.val) draw ∧
      (∀ d, label d.symm = label d) ∧ ∀ e z, z ∈ range (γ e) ↔
        ∃ d : H.Dart, label d = e ∧ z ∈ Graph.edgeArc draw d.edge := by
  have params (e : G.edgeSet) :=
    exists_marked_parameters (S := cuts γ e) (hf e) (fun _ ht ↦ ht.1)
  choose p hp hq hm ht using params
  let C : CutData γ := ⟨hi, hv, p, hp, hq, hm, ht⟩
  let start (d : Piece γ) : C.vertices := ⟨C.point d, Or.inr ⟨d, rfl⟩⟩
  obtain ⟨H, e, hfst, hsnd, hrev⟩ := exists_dart_equiv start revSeg reverse_involutive
    (fun d hd ↦ C.point_ne_rev d (congrArg Subtype.val hd))
    (fun a b hp hq ↦ C.point_pair_injective a b (congrArg Subtype.val hp) (congrArg Subtype.val hq))
  let A (d : H.Dart) := range (C.pieceArc (e d))
  have interior (d : H.Dart) {z : Plane} (hz : z ∈ A d) (hw : z ≠ d.fst.val)
      (hw' : z ≠ d.snd.val) : z ∈ C.pieceArc (e d) '' Ioo (0 : I) 1 := by
    rw [← range_sdiff_endpoints_eq_image_Ioo (C.injective_pieceArc _)]
    rw [hfst] at hw
    rw [hsnd] at hw'
    exact ⟨hz, fun h ↦ (mem_insert_iff.mp h).elim hw hw'⟩
  obtain ⟨draw, hd, he⟩ := (exists_isDrawing_iff_dartArcs H Subtype.val
      Subtype.val_injective A).mpr (by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d
      rw [hfst, hsnd]
      exact path_arc _ (C.injective_pieceArc (e d))
    · intro d
      unfold A
      rw [hrev, C.pieceArc_rev]
    · intro d w hw
      by_contra! h
      exact Set.disjoint_left.mp (C.pieceArc_avoids _) (interior d hw
        (mt Subtype.ext h.1) (mt Subtype.ext h.2)) w.property
    · rintro d b h z ⟨hz, hb⟩
      by_contra hn
      have hw (v : C.vertices) : z ≠ v.val := fun he ↦ hn ⟨v, he.symm⟩
      refine Set.disjoint_left.mp (C.pieceArc_disjoint (e d) (e b)
        (fun eq ↦ h (congrArg Dart.edge (e.injective eq))) ?_)
        (interior d hz (hw _) (hw _)) (interior b hb (hw _) (hw _))
      rw [← hrev]
      exact fun eq ↦ h (d.edge_symm.symm.trans (congrArg Dart.edge (e.injective eq))))
  refine ⟨C.vertices, H, draw, fun d ↦ (e d).edge, Set.toFinite _, subset_union_left, hd, ?_, ?_⟩
  · intro d
    change (e d.symm).edge = (e d).edge
    rw [hrev]
    rfl
  intro f z
  simp only [C.covers f z, he, A]
  exact e.symm.exists_congr_left

end GraphicalZonotopes.PlaneDrawing

end
end
