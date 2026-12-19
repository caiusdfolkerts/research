/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import HeineShephard.Effective.EffectiveElimination

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace MixedVolume.EffectiveGrids
open Represented Represented.Primitive
open EffectiveElimination

def selections {α : Type} : {n : ℕ} → (Fin n → List α) → List (Fin n → α)
  | 0,_ => [Fin.elim0]
  | _n+1,L => (L 0).flatMap (fun a => (selections (Fin.tail L)).map (Fin.cons a))

theorem fin_cons_primitive {α : Type} [Representation α] (n : ℕ) :
    Primitive (fun p : α × (Fin n → α) => Fin.cons p.1 p.2) := by
  apply fin_function
  intro i
  induction i using Fin.cases with
  | zero => exact fst
  | succ j => exact fin_app.comp (snd.pair (const j))

theorem selections_primitive {α : Type} [Representation α] (n : ℕ) :
    Primitive (@selections α n) := by
  induction n with
  | zero => exact const _
  | succ n ih =>
    have ht : Primitive (fun L : Fin (n+1) → List α => Fin.tail L) :=
      fin_function fun i => fin_app.comp (id.pair (const i.succ))
    apply list_flatMap (g := fun p : (Fin (n+1) → List α) × α =>
      (selections (Fin.tail p.1)).map (Fin.cons p.2))
      (fin_app.comp (id.pair (const 0)))
    apply list_map (g := fun p : ((Fin (n+1) → List α) × α) × (Fin n → α) =>
      Fin.cons p.1.2 p.2) ((ih.comp ht).comp fst)
    exact (fin_cons_primitive n).comp ((snd.comp fst).pair snd)

def coordinateGrid (R k : ℕ) : List ℚ :=
  (List.range (2*R*(k+1)+1)).map (fun j : ℕ =>
    ((j : ℚ)-(R : ℚ)*((k : ℚ)+1))/((k : ℚ)+1))

def vertexGrid (d R k : ℕ) : List (Fin d → ℚ) :=
  selections (fun _ : Fin d => coordinateGrid R k)

def candidates (d R k : ℕ) : List (List (Fin d → ℚ)) :=
  (vertexGrid d R k).sublists.filter (fun L => 0 ∈ L)

def candidateTuples (n d R k : ℕ) : List (Fin n → List (Fin d → ℚ)) :=
  selections (fun _ : Fin n => candidates d R k)

def indexList (d R k : ℕ) : List (Fin d → ℕ) :=
  selections (fun _ : Fin d => List.range (2*(R+1)*(k+1)))

def corner (d : ℕ) (outer : Bool) (p : Inequality) (R k : ℕ)
    (v : Fin d → ℕ) : Fin d → ℚ :=
  fun i => (((v i : ℚ)-((R+1)*(k+1) : ℕ)) +
    if (if outer then coefficient p i ≤ 0 else 0 ≤ coefficient p i)
      then 1 else 0) / ((k : ℚ)+1)

def value (d : ℕ) (p : Inequality) (x : Fin d → ℚ) : ℚ :=
  ∑ i : Fin d, coefficient p i * x i

def Test (d : ℕ) (outer : Bool) (S : List Inequality) (R k : ℕ)
    (v : Fin d → ℕ) : Prop :=
  ∀ p ∈ S, value d p (corner d outer p R k v) ≤ p.2

instance (d : ℕ) (outer : Bool) (S : List Inequality) (R k : ℕ) (v : Fin d → ℕ) :
    Decidable (Test d outer S R k v) := inferInstanceAs (Decidable (∀ p ∈ S, _))

def boxVolume (d : ℕ) (outer : Bool) (S : List Inequality) (R k : ℕ) : ℚ :=
  (((indexList d R k).filter (fun v => Test d outer S R k v)).length : ℚ) /
    ((k : ℚ)+1)^d

theorem coordinateGrid_primitive (R : ℕ) : Primitive (coordinateGrid R) := by
  unfold coordinateGrid
  apply list_map (g := fun p : ℕ × ℕ =>
    ((p.2 : ℚ)-(R : ℚ)*((p.1 : ℚ)+1))/((p.1 : ℚ)+1))
    (list_range (nat_add (nat_mul (const (2*R)) (nat_add id (const 1))) (const 1)))
  exact (snd.nat.sub ((const (R : ℚ)).mul ((fst.nat).add (const 1)))).div
    (fst.nat.add (const 1))

theorem vertexGrid_primitive (d R : ℕ) : Primitive (vertexGrid d R) :=
  (selections_primitive d).comp (fin_function (fun _ => coordinateGrid_primitive R))

theorem vector_zero_primitive (d : ℕ) :
    PrimitivePred (fun v : Fin d → ℚ => v=0) := by
  have h : PrimitivePred (fun v : Fin d → ℚ =>
      ∀ q ∈ List.ofFn v, q=0) :=
    PrimitivePred.forall_mem
      (PrimitivePred.eq snd (const 0)) (list_ofFn fun i => fin_app.comp (id.pair (const i)))
  apply h.of_eq
  intro v
  constructor
  · intro hv
    funext i
    exact hv (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · rintro rfl q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    rfl

theorem candidates_primitive (d R : ℕ) : Primitive (candidates d R) := by
  apply list_filter (p := fun p : ℕ × List (Fin d → ℚ) => 0 ∈ p.2)
    ((vertexGrid_primitive d R).list_sublists)
  have h : PrimitivePred (fun p : ℕ × List (Fin d → ℚ) =>
      ¬∀ v ∈ p.2, ¬v=0) := (PrimitivePred.forall_mem
    ((vector_zero_primitive d).comp snd).not snd).not
  classical
  exact h.of_eq fun p => by simp

theorem candidateTuples_primitive (n d R : ℕ) : Primitive (candidateTuples n d R) :=
  (selections_primitive n).comp (fin_function fun _ => candidates_primitive d R)

theorem indexList_primitive (d : ℕ) :
    Primitive (fun p : ℕ × ℕ => indexList d p.1 p.2) :=
  (selections_primitive d).comp (fin_function fun _ =>
    list_range (nat_mul (nat_mul (const 2) (nat_add fst (const 1)))
      (nat_add snd (const 1))))

theorem value_primitive (d : ℕ) :
    Primitive (fun p : Inequality × (Fin d → ℚ) => value d p.1 p.2) := by
  unfold value
  apply finite_sum
  intro i
  exact (coefficient_primitive.comp (fst.pair (const i.val))).mul
    (fin_app.comp (snd.pair (const i)))

theorem corner_primitive (d : ℕ) (outer : Bool) :
    Primitive (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) =>
      corner d outer p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hR : Primitive (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) => p.2.1) :=
    fst.comp snd
  have hk : Primitive (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) => p.2.2.1) :=
    fst.comp (snd.comp snd)
  have hv : Primitive (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) => p.2.2.2) :=
    snd.comp (snd.comp snd)
  apply fin_function
  intro i
  have hc : Primitive (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) =>
      coefficient p.1 i) := coefficient_primitive.comp (fst.pair (const i.val))
  have hsign : PrimitivePred (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) =>
      if outer then coefficient p.1 i ≤ 0 else 0 ≤ coefficient p.1 i) := by
    cases outer
    · exact PrimitivePred.le (const 0) hc
    · exact PrimitivePred.le hc (const 0)
  exact (((fin_app.comp (hv.pair (const i))).nat.sub
    ((nat_mul (nat_add hR (const 1)) (nat_add hk (const 1))).nat)).add
      (Primitive.ite hsign (const 1) (const 0))).div (hk.nat.add (const 1))

theorem test_primitive (d : ℕ) (outer : Bool) :
    PrimitivePred (fun p : (List Inequality × (ℕ × ℕ)) × (Fin d → ℕ) =>
      Test d outer p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply PrimitivePred.forall_mem
    (p := fun p : ((List Inequality × (ℕ × ℕ)) × (Fin d → ℕ)) × Inequality =>
      value d p.2 (corner d outer p.2 p.1.1.2.1 p.1.1.2.2 p.1.2) ≤ p.2.2)
    (f := fun p => p.1.1)
  · apply PrimitivePred.le _ (snd.comp snd)
    apply (value_primitive d).comp
      (g := fun p : ((List Inequality × (ℕ × ℕ)) × (Fin d → ℕ)) × Inequality =>
        (p.2,corner d outer p.2 p.1.1.2.1 p.1.1.2.2 p.1.2))
    apply pair snd
    apply (corner_primitive d outer).comp
      (g := fun p : ((List Inequality × (ℕ × ℕ)) × (Fin d → ℕ)) × Inequality =>
        (p.2,(p.1.1.2.1,(p.1.1.2.2,p.1.2))))
    exact snd.pair
      ((fst.comp (snd.comp (fst.comp fst))).pair
        ((snd.comp (snd.comp (fst.comp fst))).pair (snd.comp fst)))
  · exact fst.comp fst

theorem boxVolume_primitive (d : ℕ) (outer : Bool) :
    Primitive (fun p : List Inequality × (ℕ × ℕ) => boxVolume d outer p.1 p.2.1 p.2.2) := by
  apply div
  · apply nat
    apply list_length
    apply list_filter
      (p := fun p : (List Inequality × (ℕ × ℕ)) × (Fin d → ℕ) =>
        Test d outer p.1.1 p.1.2.1 p.1.2.2 p.2)
      ((indexList_primitive d).comp snd)
    exact test_primitive d outer
  · exact ((snd.comp snd).nat.add (const 1)).pow d

end MixedVolume.EffectiveGrids

end
