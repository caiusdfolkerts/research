module

public import HeineShephard.Curvature.UniformWords
public import HeineShephard.Curvature.Probes

/-!
# A single primitive-recursive program for the dense probe sequence

The dimension, index and requested coordinate are all natural-number
inputs. The program is total even outside the valid coordinate range.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume.Represented HeineShephard.Uniform

def chartCoordinate (j i : ℕ) : ℚ := (enumerate (List ℚ) j).getD i 0

def otherSquares (d j : ℕ) : ℚ :=
  ((List.range d).map fun i => if i = 0 then 0 else chartCoordinate j i ^ 2).sum

def probeCoordinate (d j i : ℕ) : ℚ :=
  if j < 2 then (if i = 0 then 1 else 0)
  else if i = 0 then (otherSquares d (j - 2) - 1) / (otherSquares d (j - 2) + 1)
  else 2 * chartCoordinate (j - 2) i / (otherSquares d (j - 2) + 1)

theorem otherSquares_eq {d : ℕ} (hd : 0 < d) (j : ℕ) :
    otherSquares d j = otherSq ⟨0, hd⟩ (chart d j) := by
  rw [otherSquares, range_sum, otherSq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
  rw [ite_eq_left rfl, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ite_eq_right (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h))]
  rfl

theorem probeCoordinate_eq {d : ℕ} (hd : 0 < d) (j : ℕ) (i : Fin d) :
    probeCoordinate d j i.val = probe ⟨0, hd⟩ j i := by
  match j with
  | 0 | 1 => simp [probe, probeCoordinate, Fin.ext_iff]
  | k + 2 => simp [probe, probeCoordinate, stereo, otherSquares_eq hd,
      chartCoordinate, chart, Fin.ext_iff]

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_chartCoordinate {j i : α → ℕ}
    (hj : Primitive j) (hi : Primitive i) :
    Primitive (fun x => chartCoordinate (j x) (i x)) := by
  unfold chartCoordinate
  fun_prop

@[fun_prop] theorem primitive_otherSquares {d j : α → ℕ}
    (hd : Primitive d) (hj : Primitive j) :
    Primitive (fun x => otherSquares (d x) (j x)) := by
  unfold otherSquares
  fun_prop

@[fun_prop] theorem primitive_probeCoordinate {d j i : α → ℕ}
    (hd : Primitive d) (hj : Primitive j) (hi : Primitive i) :
    Primitive (fun x => probeCoordinate (d x) (j x) (i x)) := by
  unfold probeCoordinate
  fun_prop

end HeineShephard.Curvature.Data
