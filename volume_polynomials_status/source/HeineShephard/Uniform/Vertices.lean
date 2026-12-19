module

public import HeineShephard.Uniform.Bounds

/-! # Uniform vertex grids and interpolation samples

In this file a point is a list of rationals, a polytope is a list of
points, and a tuple is a list of polytopes. The equalities retain the
ordering and all repetitions in the original finite constructions.
-/

@[expose] public section

namespace HeineShephard.Uniform

open MixedVolume Represented UniformInterpolation VolumePolynomials
open VolumePolynomials.RationalHulls

def grid (d R k : ℕ) : List (List ℚ) :=
  powers d (EffectiveGrids.coordinateGrid R k)

def hulls (d R k : ℕ) : List (List (List ℚ)) :=
  (grid d R k).sublists.filter fun L =>
    ¬ AllMem L fun v => ¬ AllMem v fun x => x = 0

def tuples (n d R k : ℕ) := powers n (hulls d R k)

def pack {n d : ℕ} (L : Fin n → List (Fin d → ℚ)) :=
  List.ofFn fun i => (L i).map List.ofFn

theorem hulls_eq (d R k : ℕ) :
    hulls d R k = (candidates d R k).map (List.map List.ofFn) := by
  rw [hulls, grid, GridCorrectness.coordinateGrid_eq, powers_eq, List.sublists_map,
    List.filter_map, candidates, vertexGrid]
  congr 1
  apply List.filter_congr
  intro L _
  simp only [Function.comp_apply, decide_eq_decide, AllMem, List.forall_mem_map]
  have hz (v : Fin d → ℚ) : (∀ x ∈ List.ofFn v, x = 0) ↔ v = 0 := by
    simp [List.mem_ofFn, funext_iff]
  simp only [hz]
  simp

theorem tuples_eq (n d R k : ℕ) :
    tuples n d R k = (candidateTuples n d R k).map pack := by
  rw [tuples, hulls_eq, powers_pack]
  rfl

def weighted (n d j : ℕ) (L : List (List (List ℚ))) : List (List ℚ) :=
  (choices L).map fun v => (List.range d).map fun a =>
    ((List.range n).map fun i => sampleWeight (d + 2) j i * (v.getD i []).getD a 0).sum

theorem weighted_eq {n d : ℕ} (L : Fin n → List (Fin d → ℚ))
    (j : Fin (interpolationSize n d)) :
    weighted n d j (pack L) = (weightedVertices L (interpolationWeight j)).map List.ofFn := by
  rw [weighted, pack, choices_pack, weightedVertices, List.map_map, List.map_map]
  congr 1
  funext v
  simp only [Function.comp_apply, EliminationCorrectness.range_map, List.sum_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, dite_true, Fin.eta,
    Option.getD_some, sampleWeight_eq]
  congr 1
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_tuples {n d R k : α → ℕ}
    (hn : Primitive n) (hd : Primitive d) (hR : Primitive R) (hk : Primitive k) :
    Primitive (fun x => tuples (n x) (d x) (R x) (k x)) := by
  unfold tuples hulls grid EffectiveGrids.coordinateGrid
  fun_prop

@[fun_prop] theorem primitive_weighted {n d j : α → ℕ} {L : α → List (List (List ℚ))}
    (hn : Primitive n) (hd : Primitive d) (hj : Primitive j) (hL : Primitive L) :
    Primitive (fun x => weighted (n x) (d x) (j x) (L x)) := by
  unfold weighted
  fun_prop

end HeineShephard.Uniform
