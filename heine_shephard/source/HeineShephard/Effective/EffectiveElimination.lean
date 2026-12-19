/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import HeineShephard.Effective.RepresentedLists

/-! Uniform rational list algorithms for Fourier--Motzkin elimination.

The elimination coordinate is an ordinary natural-number input. In particular,
the number of vertices and barycentric variables is not fixed or bounded,
even when the ambient dimension is fixed.
The geometric identification with the typed halfspace algorithm is proved
separately, so these computability proofs need no convex-geometric imports.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace MixedVolume.EffectiveElimination
open Represented Represented.Primitive

abbrev Inequality := List ℚ × ℚ

def coefficient (p : Inequality) (j : ℕ) : ℚ := p.1.getD j 0

def tail (j : ℕ) (p : Inequality) : Inequality := (p.1.take j,p.2)

def combine (j : ℕ) (l u : Inequality) : Inequality :=
  ((List.range j).map (fun i => coefficient u j * coefficient l i -
    coefficient l j * coefficient u i),
    coefficient u j * l.2 - coefficient l j * u.2)

def eliminate (j : ℕ) (S : List Inequality) : List Inequality :=
  ((S.filter fun p => coefficient p j = 0).map (tail j)) ++
    (S.filter fun p => coefficient p j < 0).flatMap (fun l =>
      (S.filter fun p => 0 < coefficient p j).map (combine j l))

def eliminateSuffix (n : ℕ) : ℕ → List Inequality → List Inequality
  | 0,S => S
  | m+1,S => eliminateSuffix n m (eliminate (n+m) S)

def negative (p : Inequality) : Inequality := (p.1.map (fun q => -q),-p.2)

def equality (a : List ℚ) (b : ℚ) : List Inequality := [(a,b),negative (a,b)]

def barycentricSystem (n : ℕ) (L : List (Fin n → ℚ)) : List Inequality :=
  (List.range L.length).map (fun j =>
    ((List.range (n+L.length)).map (fun i => if i=n+j then -1 else 0),0)) ++
  equality ((List.range (n+L.length)).map (fun i => if i<n then 0 else 1)) 1 ++
  (List.ofFn fun i : Fin n =>
    equality ((List.ofFn fun k : Fin n => if k=i then 1 else 0) ++
      L.map (fun v => -v i)) 0).flatten

def hullHalfspaces (n : ℕ) (L : List (Fin n → ℚ)) : List Inequality :=
  eliminateSuffix n L.length (barycentricSystem n L)

theorem coefficient_primitive :
    Primitive (fun p : Inequality × ℕ => coefficient p.1 p.2) :=
  list_getD 0 (fst.comp fst) snd

theorem tail_primitive : Primitive (fun p : ℕ × Inequality => tail p.1 p.2) :=
  (list_take (fst.comp snd) fst).pair (snd.comp snd)

theorem combine_primitive :
    Primitive (fun p : ℕ × (Inequality × Inequality) => combine p.1 p.2.1 p.2.2) := by
  have hj : Primitive (fun p : ℕ × (Inequality × Inequality) => p.1) := fst
  have hl : Primitive (fun p : ℕ × (Inequality × Inequality) => p.2.1) := fst.comp snd
  have hu : Primitive (fun p : ℕ × (Inequality × Inequality) => p.2.2) := snd.comp snd
  have hlj := coefficient_primitive.comp (hl.pair hj)
  have huj := coefficient_primitive.comp (hu.pair hj)
  apply pair
  · apply list_map (g := fun p : (ℕ × (Inequality × Inequality)) × ℕ =>
      coefficient p.1.2.2 p.1.1 * coefficient p.1.2.1 p.2 -
        coefficient p.1.2.1 p.1.1 * coefficient p.1.2.2 p.2) (list_range hj)
    exact ((huj.comp fst).mul
      (coefficient_primitive.comp ((hl.comp fst).pair snd))).sub
      ((hlj.comp fst).mul
        (coefficient_primitive.comp ((hu.comp fst).pair snd)))
  · exact (huj.mul (snd.comp hl)).sub (hlj.mul (snd.comp hu))

theorem eliminate_primitive :
    Primitive (fun p : ℕ × List Inequality => eliminate p.1 p.2) := by
  let H : (ℕ × List Inequality) × Inequality → ℚ :=
    fun p => coefficient p.2 p.1.1
  have hH : Primitive H := coefficient_primitive.comp (snd.pair (fst.comp fst))
  have hz : Primitive (fun p : ℕ × List Inequality =>
      p.2.filter (fun q => coefficient q p.1=0)) :=
    list_filter snd (PrimitivePred.eq hH (const 0))
  have hn : Primitive (fun p : ℕ × List Inequality =>
      p.2.filter (fun q => coefficient q p.1<0)) :=
    list_filter snd (PrimitivePred.lt hH (const 0))
  have hp : Primitive (fun p : ℕ × List Inequality =>
      p.2.filter (fun q => 0<coefficient q p.1)) :=
    list_filter snd (PrimitivePred.lt (const 0) hH)
  apply list_append
  · exact list_map hz (tail_primitive.comp ((fst.comp fst).pair snd))
  · apply list_flatMap (g := fun p : (ℕ × List Inequality) × Inequality =>
      (p.1.2.filter (fun q => 0 < coefficient q p.1.1)).map (combine p.1.1 p.2)) hn
    apply list_map (g := fun p : ((ℕ × List Inequality) × Inequality) × Inequality =>
      combine p.1.1.1 p.1.2 p.2) (hp.comp fst)
    exact combine_primitive.comp
      ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))

private def eliminationStep (n : ℕ) (p : ℕ × List Inequality) : ℕ × List Inequality :=
  (p.1-1,eliminate (n+(p.1-1)) p.2)

private theorem iterate_eliminationStep (n m : ℕ) (S : List Inequality) :
    (eliminationStep n)^[m] (m,S) = (0,eliminateSuffix n m S) := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    simpa only [eliminationStep,Nat.add_sub_cancel,eliminateSuffix] using
      ih (eliminate (n+m) S)

theorem eliminateSuffix_primitive (n : ℕ) :
    Primitive (fun p : ℕ × List Inequality => eliminateSuffix n p.1 p.2) := by
  have hstep : Primitive (eliminationStep n) :=
    (nat_sub fst (const 1)).pair
      (eliminate_primitive.comp
        ((nat_add (const n) (nat_sub fst (const 1))).pair snd))
  have h := nat_rec (f := fun p : ℕ × List Inequality => p.1) fst id
    (hstep.comp (snd.comp snd))
  have hi : Primitive (fun p : ℕ × List Inequality =>
      (eliminationStep n)^[p.1] p) := h.of_eq fun p => by
    induction p.1 with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply',ih]
  exact (snd.comp hi).of_eq fun p => congrArg Prod.snd (iterate_eliminationStep n p.1 p.2)

theorem negative_primitive : Primitive negative :=
  (list_map fst (snd.neg)).pair snd.neg

theorem equality_primitive :
    Primitive (fun p : List ℚ × ℚ => equality p.1 p.2) :=
  list_cons id (list_cons negative_primitive (const []))

theorem barycentricSystem_primitive (n : ℕ) : Primitive (barycentricSystem n) := by
  have hlen : Primitive (fun L : List (Fin n → ℚ) => L.length) := list_length id
  have hfirst : Primitive (fun L : List (Fin n → ℚ) =>
      (List.range L.length).map (fun j =>
        ((List.range (n+L.length)).map (fun i => if i=n+j then (-1 : ℚ) else 0),
          (0 : ℚ)))) := by
    apply list_map (g := fun p : List (Fin n → ℚ) × ℕ =>
      ((List.range (n+p.1.length)).map (fun i => if i=n+p.2 then (-1 : ℚ) else 0),
        (0 : ℚ))) (list_range hlen)
    apply pair
    · apply list_map (g := fun p : (List (Fin n → ℚ) × ℕ) × ℕ =>
        if p.2=n+p.1.2 then (-1 : ℚ) else 0)
        (list_range ((nat_add (const n) hlen).comp fst))
      apply Primitive.ite
      · apply ((PrimitivePred.nat_le snd
            ((nat_add (const n) snd).comp fst)).and
          (PrimitivePred.nat_le ((nat_add (const n) snd).comp fst) snd)).of_eq
        intro x
        exact le_antisymm_iff.symm
      · exact const (-1)
      · exact const 0
    · exact const 0
  have hsum : Primitive (fun L : List (Fin n → ℚ) =>
      equality ((List.range (n+L.length)).map (fun i => if i<n then 0 else 1)) 1) := by
    apply equality_primitive.comp (g := fun L : List (Fin n → ℚ) =>
      ((List.range (n+L.length)).map (fun i => if i<n then 0 else 1),1))
    apply pair
    · apply list_map (g := fun p : List (Fin n → ℚ) × ℕ =>
        if p.2<n then (0 : ℚ) else 1) (list_range (nat_add (const n) hlen))
      exact Primitive.ite (PrimitivePred.nat_lt snd (const n)) (const 0) (const 1)
    · exact const 1
  have hcoords : Primitive (fun L : List (Fin n → ℚ) => List.ofFn fun i : Fin n =>
      equality ((List.ofFn fun k : Fin n => if k=i then 1 else 0) ++
        L.map (fun v => -v i)) 0) := by
    apply list_ofFn
    intro i
    apply equality_primitive.comp (g := fun L : List (Fin n → ℚ) =>
      ((List.ofFn fun k : Fin n => if k=i then 1 else 0) ++
        L.map (fun v => -v i),0))
    apply pair
    · apply list_append (const _)
      exact list_map id ((fin_app.comp (snd.pair (const i))).neg)
    · exact const 0
  have hlast := (list_flatMap hcoords snd).of_eq fun _ => List.flatMap_id
  exact (hfirst.list_append hsum).list_append hlast

theorem hullHalfspaces_primitive (n : ℕ) : Primitive (hullHalfspaces n) :=
  (eliminateSuffix_primitive n).comp ((list_length id).pair (barycentricSystem_primitive n))

end MixedVolume.EffectiveElimination

end
