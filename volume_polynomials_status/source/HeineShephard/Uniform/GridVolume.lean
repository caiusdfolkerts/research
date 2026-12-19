module

public import HeineShephard.Uniform.Elimination
public import HeineShephard.Uniform.EffectiveRules

/-! # Lower and upper sums with variable dimension

The extremum of each affine constraint on a rational box occurs at a
specified corner. A box is counted once when the corresponding tests pass.
-/

@[expose] public section

namespace HeineShephard.Uniform

open MixedVolume Represented EffectiveElimination VolumePolynomials

def cornerValue (d : ℕ) (outer : Bool) (p : Inequality) (R k : ℕ) (v : List ℕ) : ℚ :=
  ((List.range d).map fun i =>
    coefficient p i * ((((v.getD i 0 : ℕ) : ℚ) - ((R + 1) * (k + 1) : ℕ) +
      if (if outer then coefficient p i ≤ 0 else 0 ≤ coefficient p i)
        then 1 else 0) / ((k : ℚ) + 1))).sum

def volumeSum (d : ℕ) (outer : Bool) (S : List Inequality) (R k : ℕ) : ℚ :=
  (((powers d (List.range (2 * (R + 1) * (k + 1)))).filter fun v =>
    AllMem S (fun p => cornerValue d outer p R k v ≤ p.2)).length : ℚ) / ((k : ℚ) + 1)^d

theorem cornerValue_ofFn (d : ℕ) (outer : Bool) (p : Inequality) (R k : ℕ) (v : Fin d → ℕ) :
    cornerValue d outer p R k (List.ofFn v) =
    EffectiveGrids.value d p (EffectiveGrids.corner d outer p R k v) := by
  rw [cornerValue, range_sum]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, dite_true,
    Fin.eta, Option.getD_some]
  rfl

theorem volumeSum_eq (d : ℕ) (outer : Bool) (S : List Inequality) (R k : ℕ) :
    volumeSum d outer S R k = EffectiveGrids.boxVolume d outer S R k := by
  rw [volumeSum, powers_eq, List.filter_map, List.length_map, EffectiveGrids.boxVolume,
    EffectiveGrids.indexList, GridCorrectness.selections_eq]
  have he : (fun v : Fin d → ℕ =>
      decide (AllMem S fun p => cornerValue d outer p R k (List.ofFn v) ≤ p.2)) =
      (fun v => decide (EffectiveGrids.Test d outer S R k v)) := by
    funext v
    apply decide_eq_decide.mpr
    simp only [AllMem, EffectiveGrids.Test, cornerValue_ofFn]
  simp only [Function.comp_def, he]

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_corner (outer : Bool) {d R k : α → ℕ}
    {p : α → Inequality} {v : α → List ℕ}
    (hd : Primitive d) (hR : Primitive R) (hk : Primitive k)
    (hp : Primitive p) (hv : Primitive v) :
    Primitive (fun x => cornerValue (d x) outer (p x) (R x) (k x) (v x)) := by
  cases outer <;> simp only [cornerValue, coefficient, Bool.false_eq_true, ite_false, ite_true] <;>
    fun_prop

@[fun_prop] theorem primitive_volumeSum (outer : Bool) {d R k : α → ℕ}
    {S : α → List Inequality} (hd : Primitive d) (hR : Primitive R) (hk : Primitive k)
    (hS : Primitive S) :
    Primitive (fun x => volumeSum (d x) outer (S x) (R x) (k x)) := by
  unfold volumeSum
  fun_prop

def radius (d : ℕ) (L : List (List ℚ)) : ℚ :=
  (L.map fun v => ((List.range d).map fun i => |v.getD i 0|).sum).sum

theorem radius_eq (d : ℕ) (L : List (List ℚ)) :
    radius d L = RationalHulls.radiusBound (L.map (read d 0)) := by
  simp only [radius, range_sum, RationalHulls.radiusBound, List.map_map, Function.comp_def, read]

@[fun_prop] theorem primitive_radius {d : α → ℕ} {L : α → List (List ℚ)}
    (hd : Primitive d) (hL : Primitive L) :
    Primitive (fun x => radius (d x) (L x)) := by
  unfold radius
  fun_prop

end HeineShephard.Uniform
