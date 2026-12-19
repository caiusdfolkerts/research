module

public import HeineShephard.Uniform.Lists

/-! # Uniform rational halfspaces

Barycentric equations on an arbitrary finite vertex list are projected by
eliminating the auxiliary coordinates from last to first. The size of the
ambient coordinate block is itself a program input.
-/

@[expose] public section

namespace HeineShephard.Uniform

open MixedVolume Represented EffectiveElimination

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_equality {a : α → List ℚ} {b : α → ℚ}
    (ha : Primitive a) (hb : Primitive b) :
    Primitive (fun x => equality (a x) (b x)) :=
  equality_primitive.comp (ha.pair hb)

@[fun_prop] theorem primitive_eliminate {j : α → ℕ} {S : α → List Inequality}
    (hj : Primitive j) (hS : Primitive S) :
    Primitive (fun x => eliminate (j x) (S x)) :=
  eliminate_primitive.comp (hj.pair hS)

@[fun_prop] theorem primitive_eliminateSuffix {n m : α → ℕ} {S : α → List Inequality}
    (hn : Primitive n) (hm : Primitive m) (hS : Primitive S) :
    Primitive (fun x => eliminateSuffix (n x) (m x) (S x)) := by
  have hp : Primitive (fun x =>
      (List.range (m x)).foldr (fun i T => eliminate (n x + i) T) (S x)) := by fun_prop
  apply hp.of_eq
  intro x
  generalize S x = T
  induction m x generalizing T with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldr_append, eliminateSuffix]
    exact ih _

def barycentric (n : ℕ) (L : List (List ℚ)) : List Inequality :=
  (List.range L.length).map (fun j =>
    ((List.range (n + L.length)).map (fun i => if i = n + j then -1 else 0), 0)) ++
  equality ((List.range (n + L.length)).map (fun i => if i < n then 0 else 1)) 1 ++
  (List.range n).flatMap fun i =>
    equality ((List.range n).map (fun k => if k = i then 1 else 0) ++
      L.map (fun v => -v.getD i 0)) 0

@[fun_prop] theorem primitive_barycentric {n : α → ℕ} {L : α → List (List ℚ)}
    (hn : Primitive n) (hL : Primitive L) :
    Primitive (fun x => barycentric (n x) (L x)) := by
  unfold barycentric
  fun_prop

theorem barycentric_eq (d : ℕ) (L : List (List ℚ)) :
    barycentric d L = barycentricSystem d (L.map (read d 0)) := by
  unfold barycentric barycentricSystem
  simp only [List.length_map, List.map_map, Function.comp_def, List.flatMap_def,
    EliminationCorrectness.range_map, Fin.val_inj, read]

def halfspaces (d : ℕ) (L : List (List ℚ)) : List Inequality :=
  eliminateSuffix d L.length (barycentric d L)

theorem halfspaces_eq (d : ℕ) (L : List (List ℚ)) :
    halfspaces d L = hullHalfspaces d (L.map (read d 0)) := by
  rw [halfspaces, barycentric_eq, hullHalfspaces, List.length_map]

@[fun_prop] theorem primitive_halfspaces {d : α → ℕ} {L : α → List (List ℚ)}
    (hd : Primitive d) (hL : Primitive L) :
    Primitive (fun x => halfspaces (d x) (L x)) := by
  unfold halfspaces
  fun_prop

end HeineShephard.Uniform
