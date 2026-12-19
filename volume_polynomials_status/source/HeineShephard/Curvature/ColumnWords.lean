module

public import HeineShephard.Curvature.SphereData
public import HeineShephard.Curvature.WeightedWords
public import HeineShephard.Curvature.RationalSpectrum

/-!
# Program for weighted column averages

A word of exponents is expanded into repeated row indices. Appending the
constant zero column computes the value of the monomial at Ue₀ with the
same Haar weights that define the smoothing operators.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume MixedVolume.Represented HeineShephard.Uniform MeasureTheory MvPolynomial
open Matrix.OrthogonalGroup VolumePolynomials

variable {d l : ℕ}

def rows (w : Word) : Word :=
  (List.range w.length).flatMap fun i => (List.range (w.getD i 0)).map fun _ => i

def expand (a : Fin d →₀ ℕ) : List (Fin d) :=
  (List.ofFn fun i => List.replicate (a i) i).flatten

theorem rows_eq (a : Fin d →₀ ℕ) :
    rows (exponentList a) = (expand a).map Fin.val := by
  rw [rows, exponentList_length, List.flatMap_def, EliminationCorrectness.range_map,
    expand, List.map_flatten, List.map_ofFn]
  simp [List.getD_eq_getElem?_getD, exponentList, Function.comp_def]

theorem prod_expand (a : Fin d →₀ ℕ) (f : Fin d → ℝ) :
    (∏ r : Fin (expand a).length, f (expand a)[r.val]) = ∏ i, f i ^ (a i) := by
  rw [Fin.prod_univ_fun_getElem]
  simp only [expand, List.map_flatten, List.prod_flatten, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, List.map_replicate, List.prod_replicate]

def weightedColumn (d k : ℕ) (w : Word) : ℚ :=
  weightedWords d k (rows w) ((rows w).map fun _ => 0)

theorem weightedColumn_eq (hd : 0 < d) (k : ℕ) (a : Fin d →₀ ℕ) :
    (∫ U : Rotation d, peak U ^ k * (∏ i, U.val i ⟨0, hd⟩ ^ a i) ∂haar d) =
      (weightedColumn d k (exponentList a) : ℝ) := by
  let i : Fin (expand a).length → Fin d := fun r => (expand a)[r.val]
  let j : Fin (expand a).length → Fin d := fun _ => ⟨0, hd⟩
  have hi : pack i = rows (exponentList a) := by
    rw [rows_eq, pack]
    exact List.ofFn_getElem_eq_map (expand a) Fin.val
  have hj : pack j = (rows (exponentList a)).map (fun _ => 0) := by
    rw [← hi, pack, pack, List.map_ofFn]
    rfl
  rw [weightedColumn, ← hi, ← show pack j = (pack i).map (fun _ => 0) by rw [hi, hj],
    ← weightedWords_eq]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  exact congrArg (fun t => peak U ^ k * t)
    (prod_expand a (fun i => U.val i ⟨0, hd⟩)).symm

def columnData (d k l : ℕ) (c : List ℚ) : ℚ :=
  ((indices d l).map fun w => coordinate l c w * weightedColumn d k w).sum

theorem columnData_eq (hd : 0 < d) (k l : ℕ) (c : List ℚ) :
    (∫ U : Rotation d, peak U ^ k * value (polynomial d l c) (actSphere U (pole hd)) ∂haar d) =
      (columnData d k l c : ℝ) := by
  have he (U : Rotation d) :
      peak U ^ k * value (polynomial d l c) (actSphere U (pole hd)) =
        ∑ a : MultiIndex d l, (coordinate l c (multi a) : ℝ) *
          (peak U ^ k * ∏ i, U.val i ⟨0, hd⟩ ^ exponent a i) := by
    rw [value, castPoly, polynomial, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      mul_left_comm]
    simp only [pole, column_action, eq_ratCast]
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => integrable_haar (by fun_prop)),
    columnData, sum_indices, Rat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, weightedColumn_eq, exponentList_exponent, Rat.cast_mul]

def axisData (d l : ℕ) (c : List ℚ) : ℚ :=
  ((indices d l).map fun w => coordinate l c w *
    ((List.range d).map fun i => (if i = 0 then (1 : ℚ) else 0) ^ w.getD i 0).prod).sum

theorem axisData_eq (hd : 0 < d) (l : ℕ) (c : List ℚ) :
    (axisData d l c : ℝ) = value (polynomial d l c) (pole hd) := by
  rw [pole, ← axisValue_eq, axisData, axisValue, polynomial, map_sum, sum_indices]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    EliminationCorrectness.range_map, List.prod_ofFn]
  simp only [multi, pack_getD, exponent_apply, Fin.ext_iff]

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_rows {w : α → Word} (hw : Primitive w) :
    Primitive (fun x => rows (w x)) := by
  unfold rows
  fun_prop

@[fun_prop] theorem effective_rows {w : α → Word} (hw : Effective w) :
    Effective (fun x => rows (w x)) := (primitive_rows Primitive.id).effective.comp hw

@[fun_prop] theorem effective_weightedColumn {d k : α → ℕ} {w : α → Word}
    (hd : Effective d) (hk : Effective k) (hw : Effective w) :
    Effective (fun x => weightedColumn (d x) (k x) (w x)) := by
  unfold weightedColumn
  fun_prop

@[fun_prop] theorem effective_columnData {d k l : α → ℕ} {c : α → List ℚ}
    (hd : Effective d) (hk : Effective k) (hl : Effective l) (hc : Effective c) :
    Effective (fun x => columnData (d x) (k x) (l x) (c x)) := by
  unfold columnData
  fun_prop

@[fun_prop] theorem primitive_axisData {d l : α → ℕ} {c : α → List ℚ}
    (hd : Primitive d) (hl : Primitive l) (hc : Primitive c) :
    Primitive (fun x => axisData (d x) (l x) (c x)) := by
  unfold axisData
  fun_prop

@[fun_prop] theorem effective_axisData {d l : α → ℕ} {c : α → List ℚ}
    (hd : Effective d) (hl : Effective l) (hc : Effective c) :
    Effective (fun x => axisData (d x) (l x) (c x)) :=
  (primitive_axisData (Primitive.fst.comp Primitive.fst) (Primitive.snd.comp Primitive.fst)
    Primitive.snd).effective.comp ((hd.pair hl).pair hc)

end HeineShephard.Curvature.Data
